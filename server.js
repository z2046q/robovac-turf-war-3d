'use strict';

const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = Number(process.env.PORT) || 8080;
const HOST = process.env.HOST || '0.0.0.0';
const INDEX_FILE = path.join(__dirname, 'index.html');
const WS_GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';

// ==================== HTTP STATIC & HEALTH SERVER ====================
const server = http.createServer((req, res) => {
  const urlPath = (req.url || '/').split('?')[0];
  if (urlPath === '/healthz' || urlPath === '/api/status') {
    res.writeHead(200, {
      'Content-Type': 'application/json; charset=utf-8',
      'Access-Control-Allow-Origin': '*'
    });
    res.end(JSON.stringify({ ok: true, online: clients.size, rooms: rooms.size }));
    return;
  }
  if (urlPath !== '/' && urlPath !== '/index.html') {
    res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
    res.end('Not Found');
    return;
  }
  fs.readFile(INDEX_FILE, (err, content) => {
    if (err) {
      res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' });
      res.end('Internal Server Error');
      return;
    }
    res.writeHead(200, {
      'Content-Type': 'text/html; charset=utf-8',
      'Cache-Control': 'no-cache'
    });
    res.end(content);
  });
});

// ==================== ZERO-DEPENDENCY RFC 6455 WEBSOCKET ====================
function encodeWsFrame(opcode, payloadBuf) {
  const len = payloadBuf.length;
  let hdr;
  if (len < 126) {
    hdr = Buffer.allocUnsafe(2);
    hdr[0] = 0x80 | opcode;
    hdr[1] = len;
  } else if (len < 65536) {
    hdr = Buffer.allocUnsafe(4);
    hdr[0] = 0x80 | opcode;
    hdr[1] = 126;
    hdr.writeUInt16BE(len, 2);
  } else {
    hdr = Buffer.allocUnsafe(10);
    hdr[0] = 0x80 | opcode;
    hdr[1] = 127;
    hdr.writeBigUInt64BE(BigInt(len), 2);
  }
  return Buffer.concat([hdr, payloadBuf]);
}

function makeJsonFrame(obj) {
  return encodeWsFrame(0x1, Buffer.from(JSON.stringify(obj), 'utf8'));
}

function sendClient(client, obj) {
  if (!client || client.closed || !client.socket.writable) return;
  try { client.socket.write(makeJsonFrame(obj)); } catch {}
}

function broadcastRoom(room, obj, excludeId = null) {
  const frame = makeJsonFrame(obj);
  for (const c of room.clients) {
    if (c.id === excludeId || c.closed || !c.socket.writable) continue;
    try { c.socket.write(frame); } catch {}
  }
}

// ==================== MULTIPLAYER ROOM & MATCHMAKING STATE ====================
let nextClientSeq = 1;
const clients = new Map(); // clientId -> client
const rooms = new Map();   // roomCode -> room
const queues = { '1v1': [], '2v2': [] };
const VALID_WEAPONS = new Set(['shooter', 'roller', 'charger']);
const VALID_MAPS = new Set(['skatepark', 'port']);
const VALID_THEMES = new Set(['classic', 'pop', 'sunset']);
const VALID_DIFFS = new Set(['easy', 'normal', 'pro']);

const cleanName = (s) => String(s || '暴走扫地机').trim().slice(0, 14) || '暴走扫地机';
const cleanWeapon = (w) => (VALID_WEAPONS.has(w) ? w : 'shooter');
const cleanMap = (m) => (VALID_MAPS.has(m) ? m : 'skatepark');
const cleanTheme = (t) => (VALID_THEMES.has(t) ? t : 'classic');
const cleanDiff = (d) => (VALID_DIFFS.has(d) ? d : 'normal');

function genRoomCode() {
  for (let tries = 0; tries < 50; tries++) {
    const code = String(1000 + Math.floor(Math.random() * 9000));
    if (!rooms.has(code)) return code;
  }
  return String(Date.now()).slice(-4);
}

function removeFromQueues(client) {
  for (const k of ['1v1', '2v2']) {
    const idx = queues[k].indexOf(client);
    if (idx !== -1) queues[k].splice(idx, 1);
  }
  client.inQueue = null;
}

function serializeRoom(room) {
  return {
    t: 'room_update',
    code: room.code,
    hostId: room.hostId,
    state: room.state,
    mode: room.mode,
    mapId: room.mapId,
    themeId: room.themeId,
    fillBots: room.fillBots,
    botDiff: room.botDiff,
    members: room.clients.map((c) => ({
      id: c.id,
      name: c.name,
      weapon: c.weapon,
      team: c.team
    }))
  };
}

function pickBalancedTeam(room) {
  const maxPerTeam = room.mode === '2v2' ? 2 : 1;
  let t1 = 0, t2 = 0;
  for (const c of room.clients) {
    if (c.team === 1) t1++; else t2++;
  }
  if (t1 <= t2 && t1 < maxPerTeam) return 1;
  if (t2 < maxPerTeam) return 2;
  return 1;
}

function createRoom(host, opts = {}) {
  leaveCurrentRoom(host);
  removeFromQueues(host);
  const mode = opts.mode === '2v2' ? '2v2' : '1v1';
  const code = genRoomCode();
  const room = {
    code,
    hostId: host.id,
    state: 'waiting',
    mode,
    mapId: cleanMap(opts.mapId),
    themeId: cleanTheme(opts.themeId),
    fillBots: opts.fillBots !== false,
    botDiff: cleanDiff(opts.botDiff),
    clients: [host],
    roster: [],
    countdownEnd: 0,
    matchEnd: 0,
    turf: { c1: 0, c2: 0, total: 1 }
  };
  host.roomCode = code;
  host.team = 1;
  rooms.set(code, room);
  return room;
}

function launchRoomMatch(room) {
  if (room.state === 'playing') return;
  const maxPerTeam = room.mode === '2v2' ? 2 : 1;
  const team1Humans = room.clients.filter((c) => c.team === 1).slice(0, maxPerTeam);
  const team2Humans = room.clients.filter((c) => c.team === 2).slice(0, maxPerTeam);

  if (!room.fillBots && (team1Humans.length === 0 || team2Humans.length === 0)) {
    const host = clients.get(room.hostId);
    sendClient(host, { t: 'err', msg: '两队至少各需 1 名玩家，或开启「AI 机器人补位」' });
    return;
  }

  const wList = ['shooter', 'roller', 'charger'];
  const botLabels = ['AI·涡轮号', 'AI·飓风号', 'AI·脉冲号', 'AI·激光号'];
  const now = Date.now();
  const roster = [];
  const totalSlots = room.mode === '2v2' ? 4 : 2;

  for (let slot = 0; slot < totalSlots; slot++) {
    const team = (slot % 2) + 1;
    const teamIdx = Math.floor(slot / 2);
    const human = (team === 1 ? team1Humans : team2Humans)[teamIdx] || null;
    if (!human && !room.fillBots) continue;
    const actualSlot = roster.length;
    if (human) human.slot = actualSlot;
    roster.push({
      slot: actualSlot,
      team,
      clientId: human ? human.id : null,
      isAI: !human,
      name: human ? human.name : botLabels[slot % botLabels.length],
      weapon: human ? human.weapon : wList[Math.floor(Math.random() * 3)],
      hp: 100,
      alive: true,
      invulnUntil: now + 4500,
      respawnAt: 0,
      splats: 0,
      deaths: 0
    });
  }

  room.roster = roster;
  room.state = 'playing';
  room.countdownEnd = now + 3000;
  room.matchEnd = now + 93000;
  room.turf = { c1: 20, c2: 20, total: 8000 };

  broadcastRoom(room, {
    t: 'match_start',
    code: room.code,
    hostId: room.hostId,
    mode: room.mode,
    mapId: room.mapId,
    themeId: room.themeId,
    botDiff: room.botDiff,
    durationSec: 90,
    roster: roster.map((r) => ({
      slot: r.slot,
      team: r.team,
      clientId: r.clientId,
      isAI: r.isAI,
      name: r.name,
      weapon: r.weapon
    }))
  });
}

function leaveCurrentRoom(client) {
  if (!client.roomCode) return;
  const room = rooms.get(client.roomCode);
  client.roomCode = null;
  client.slot = -1;
  if (!room) return;

  const idx = room.clients.indexOf(client);
  if (idx !== -1) room.clients.splice(idx, 1);

  if (room.clients.length === 0) {
    rooms.delete(room.code);
    return;
  }

  if (room.hostId === client.id) {
    room.hostId = room.clients[0].id;
  }

  if (room.state === 'playing') {
    const slotObj = room.roster.find((r) => r.clientId === client.id);
    if (slotObj) {
      slotObj.clientId = null;
      slotObj.isAI = true;
      slotObj.name = slotObj.name + '(AI接管)';
      broadcastRoom(room, {
        t: 'bot_takeover',
        slot: slotObj.slot,
        hostId: room.hostId,
        name: slotObj.name
      });
    }
  } else {
    broadcastRoom(room, serializeRoom(room));
  }
}

function tryMatchQueue(mode) {
  const q = queues[mode];
  const need = mode === '2v2' ? 4 : 2;
  while (q.length >= need) {
    const group = q.splice(0, need);
    const host = group[0];
    group.forEach((c) => { c.inQueue = null; });
    const room = createRoom(host, {
      mode,
      mapId: host.prefMap || 'skatepark',
      themeId: host.prefTheme || 'classic',
      fillBots: true,
      botDiff: 'normal'
    });
    for (let i = 1; i < group.length; i++) {
      const p = group[i];
      p.roomCode = room.code;
      p.team = (i % 2) + 1;
      room.clients.push(p);
    }
    // Ensure balanced teams: 0->1, 1->2, 2->1, 3->2
    room.clients.forEach((c, idx) => { c.team = (idx % 2) + 1; });
    broadcastRoom(room, serializeRoom(room));
    launchRoomMatch(room);
  }
}

function handleClientMsg(client, msg) {
  if (!msg || typeof msg.t !== 'string') return;
  const t = msg.t;

  if (t === 'ping') {
    sendClient(client, { t: 'pong', c: msg.c, online: clients.size });
    return;
  }

  if (t === 'hello') {
    client.name = cleanName(msg.name);
    client.weapon = cleanWeapon(msg.weapon);
    sendClient(client, { t: 'welcome', id: client.id, online: clients.size });
    if (client.roomCode) {
      const room = rooms.get(client.roomCode);
      if (room && room.state === 'waiting') broadcastRoom(room, serializeRoom(room));
    }
    return;
  }

  if (t === 'quick_match') {
    leaveCurrentRoom(client);
    removeFromQueues(client);
    client.name = cleanName(msg.name);
    client.weapon = cleanWeapon(msg.weapon);
    client.prefMap = cleanMap(msg.mapId);
    client.prefTheme = cleanTheme(msg.themeId);
    const mode = msg.mode === '2v2' ? '2v2' : '1v1';
    client.inQueue = mode;
    queues[mode].push(client);
    const need = mode === '2v2' ? 4 : 2;
    for (const qc of queues[mode]) {
      sendClient(qc, { t: 'queue_status', mode, count: queues[mode].length, need });
    }
    tryMatchQueue(mode);
    return;
  }

  if (t === 'cancel_queue') {
    const prevMode = client.inQueue;
    removeFromQueues(client);
    sendClient(client, { t: 'queue_cancelled' });
    if (prevMode) {
      const need = prevMode === '2v2' ? 4 : 2;
      for (const qc of queues[prevMode]) {
        sendClient(qc, { t: 'queue_status', mode: prevMode, count: queues[prevMode].length, need });
      }
    }
    return;
  }

  if (t === 'queue_fill_bots') {
    const mode = client.inQueue || (msg.mode === '2v2' ? '2v2' : '1v1');
    // Gather everyone currently waiting in this mode queue (up to need) into one match with AI bots filling remaining slots!
    const need = mode === '2v2' ? 4 : 2;
    const q = queues[mode];
    if (!q.includes(client)) {
      removeFromQueues(client);
      q.unshift(client);
    }
    const group = q.splice(0, Math.min(q.length, need));
    group.forEach((c) => { c.inQueue = null; });
    const host = group[0];
    const room = createRoom(host, {
      mode,
      mapId: host.prefMap || cleanMap(msg.mapId),
      themeId: host.prefTheme || cleanTheme(msg.themeId),
      fillBots: true,
      botDiff: 'normal'
    });
    for (let i = 1; i < group.length; i++) {
      const p = group[i];
      p.roomCode = room.code;
      p.team = (i % 2) + 1;
      room.clients.push(p);
    }
    room.clients.forEach((c, idx) => { c.team = (idx % 2) + 1; });
    broadcastRoom(room, serializeRoom(room));
    launchRoomMatch(room);
    return;
  }

  if (t === 'create_room') {
    client.name = cleanName(msg.name);
    client.weapon = cleanWeapon(msg.weapon);
    const room = createRoom(client, msg);
    sendClient(client, serializeRoom(room));
    return;
  }

  if (t === 'join_room') {
    const code = String(msg.code || '').trim();
    const room = rooms.get(code);
    if (!room) {
      sendClient(client, { t: 'err', msg: `房间 ${code || ''} 不存在或已解散` });
      return;
    }
    if (room.state === 'playing') {
      sendClient(client, { t: 'err', msg: `房间 ${code} 正在对战中，请稍后加入` });
      return;
    }
    const cap = room.mode === '2v2' ? 4 : 2;
    if (!room.clients.includes(client) && room.clients.length >= cap) {
      sendClient(client, { t: 'err', msg: `房间 ${code} 人数已满 (${cap}/${cap})` });
      return;
    }
    leaveCurrentRoom(client);
    removeFromQueues(client);
    client.name = cleanName(msg.name);
    client.weapon = cleanWeapon(msg.weapon);
    client.roomCode = room.code;
    client.team = pickBalancedTeam(room);
    room.clients.push(client);
    broadcastRoom(room, serializeRoom(room));
    return;
  }

  if (t === 'leave_room') {
    leaveCurrentRoom(client);
    sendClient(client, { t: 'left_room' });
    return;
  }

  const room = client.roomCode ? rooms.get(client.roomCode) : null;
  if (!room) return;

  if (t === 'room_cfg' && room.state !== 'playing' && room.hostId === client.id) {
    if (msg.mode === '1v1' || msg.mode === '2v2') {
      if (msg.mode === '1v1' && room.clients.length > 2) {
        sendClient(client, { t: 'err', msg: '当前房间超过 2 人，无法切回 1v1' });
      } else {
        room.mode = msg.mode;
        const maxPer = room.mode === '2v2' ? 2 : 1;
        let c1 = 0, c2 = 0;
        for (const c of room.clients) {
          if (c.team === 1 && c1 < maxPer) c1++;
          else if (c.team === 2 && c2 < maxPer) c2++;
          else if (c1 < maxPer) { c.team = 1; c1++; }
          else { c.team = 2; c2++; }
        }
      }
    }
    if (msg.mapId) room.mapId = cleanMap(msg.mapId);
    if (msg.themeId) room.themeId = cleanTheme(msg.themeId);
    if (typeof msg.fillBots === 'boolean') room.fillBots = msg.fillBots;
    if (msg.botDiff) room.botDiff = cleanDiff(msg.botDiff);
    broadcastRoom(room, serializeRoom(room));
    return;
  }

  if (t === 'switch_team' && room.state !== 'playing') {
    const targetTeam = client.team === 1 ? 2 : 1;
    const maxPer = room.mode === '2v2' ? 2 : 1;
    const cnt = room.clients.filter((c) => c.team === targetTeam).length;
    if (cnt < maxPer) {
      client.team = targetTeam;
      broadcastRoom(room, serializeRoom(room));
    } else {
      sendClient(client, { t: 'err', msg: `${targetTeam === 1 ? 'A队' : 'B队'}席位已满` });
    }
    return;
  }

  if (t === 'set_profile' && room.state !== 'playing') {
    if (msg.name) client.name = cleanName(msg.name);
    if (msg.weapon) client.weapon = cleanWeapon(msg.weapon);
    broadcastRoom(room, serializeRoom(room));
    return;
  }

  if (t === 'start_match' && room.hostId === client.id && room.state !== 'playing') {
    launchRoomMatch(room);
    return;
  }

  // ==================== IN-MATCH REALTIME SYNC & AUTHORITATIVE COMBAT ====================
  if (room.state !== 'playing') return;

  if (t === 'st') {
    const s = room.roster[msg.slot];
    if (!s) return;
    if (s.clientId !== client.id && !(s.isAI && room.hostId === client.id)) return;
    broadcastRoom(room, msg, client.id);
    return;
  }

  if (t === 'evt') {
    const s = room.roster[msg.slot];
    if (!s) return;
    if (s.clientId !== client.id && !(s.isAI && room.hostId === client.id)) return;
    broadcastRoom(room, msg, client.id);
    return;
  }

  if (t === 'hit') {
    const now = Date.now();
    if (now < room.countdownEnd) return;
    const vic = room.roster[msg.targetSlot];
    const atk = room.roster[msg.atkSlot];
    if (!vic || !atk || vic.team === atk.team || !vic.alive || now < vic.invulnUntil) return;
    // Only the attacker owner (or host for AI attacker) reports hits
    if (atk.clientId !== client.id && !(atk.isAI && room.hostId === client.id)) return;

    const dmg = Math.max(1, Math.min(150, Number(msg.dmg) || 0));
    vic.hp = Math.max(0, vic.hp - dmg);
    let killed = false;
    if (vic.hp <= 0) {
      killed = true;
      vic.hp = 0;
      vic.alive = false;
      vic.respawnAt = now + 3200;
      vic.deaths++;
      atk.splats++;
    }
    broadcastRoom(room, {
      t: 'hurt',
      targetSlot: vic.slot,
      atkSlot: atk.slot,
      hp: vic.hp,
      dmg,
      killed,
      x: Number(msg.x) || 0,
      z: Number(msg.z) || 0,
      atkSplats: atk.splats,
      vicDeaths: vic.deaths
    });
    return;
  }

  if (t === 'turf_report' && room.hostId === client.id) {
    room.turf.c1 = Math.max(0, Number(msg.c1) || 0);
    room.turf.c2 = Math.max(0, Number(msg.c2) || 0);
    room.turf.total = Math.max(1, Number(msg.total) || 1);
  }
}

// 20 Hz Authoritative Room Lifecycle Loop (Respawns & Match Time-Up)
setInterval(() => {
  const now = Date.now();
  for (const room of rooms.values()) {
    if (room.state !== 'playing') continue;
    for (const r of room.roster) {
      if (!r.alive && r.respawnAt > 0 && now >= r.respawnAt) {
        r.alive = true;
        r.hp = 100;
        r.respawnAt = 0;
        r.invulnUntil = now + 1800;
        broadcastRoom(room, { t: 'respawn', slot: r.slot });
      }
    }
    if (now >= room.matchEnd) {
      room.state = 'waiting';
      const { c1, c2, total } = room.turf;
      const winner = c1 > c2 ? 1 : c2 > c1 ? 2 : 0;
      broadcastRoom(room, {
        t: 'match_over',
        winner,
        c1,
        c2,
        total,
        stats: room.roster.map((r) => ({
          slot: r.slot,
          team: r.team,
          name: r.name,
          splats: r.splats,
          deaths: r.deaths
        }))
      });
      broadcastRoom(room, serializeRoom(room));
    }
  }
}, 50);

// WebSocket Upgrade Handler
server.on('upgrade', (req, socket) => {
  const upg = (req.headers.upgrade || '').toLowerCase();
  const key = req.headers['sec-websocket-key'];
  if (upg !== 'websocket' || !key) {
    socket.destroy();
    return;
  }

  const accept = crypto.createHash('sha1').update(key + WS_GUID).digest('base64');
  socket.setNoDelay(true);
  socket.write(
    'HTTP/1.1 101 Switching Protocols\r\n' +
    'Upgrade: websocket\r\n' +
    'Connection: Upgrade\r\n' +
    `Sec-WebSocket-Accept: ${accept}\r\n\r\n`
  );

  const client = {
    id: 'p' + (nextClientSeq++),
    socket,
    closed: false,
    name: '暴走扫地机',
    weapon: 'shooter',
    roomCode: null,
    inQueue: null,
    team: 1,
    slot: -1,
    prefMap: 'skatepark',
    prefTheme: 'classic'
  };
  clients.set(client.id, client);

  let rxBuf = Buffer.alloc(0);

  socket.on('data', (chunk) => {
    rxBuf = rxBuf.length === 0 ? chunk : Buffer.concat([rxBuf, chunk]);
    while (rxBuf.length >= 2) {
      const b0 = rxBuf[0], b1 = rxBuf[1];
      const opcode = b0 & 0x0f;
      const masked = (b1 & 0x80) !== 0;
      let len = b1 & 0x7f;
      let offset = 2;
      if (len === 126) {
        if (rxBuf.length < 4) break;
        len = rxBuf.readUInt16BE(2);
        offset = 4;
      } else if (len === 127) {
        if (rxBuf.length < 10) break;
        len = Number(rxBuf.readBigUInt64BE(2));
        offset = 10;
      }
      if (len > 65536) {
        socket.destroy();
        return;
      }
      const maskBytes = masked ? 4 : 0;
      if (rxBuf.length < offset + maskBytes + len) break;

      const payload = Buffer.from(rxBuf.subarray(offset + maskBytes, offset + maskBytes + len));
      if (masked) {
        const m0 = rxBuf[offset], m1 = rxBuf[offset + 1], m2 = rxBuf[offset + 2], m3 = rxBuf[offset + 3];
        for (let i = 0; i < len; i++) {
          payload[i] ^= (i & 3) === 0 ? m0 : (i & 3) === 1 ? m1 : (i & 3) === 2 ? m2 : m3;
        }
      }
      rxBuf = rxBuf.subarray(offset + maskBytes + len);

      if (opcode === 0x8) {
        try { socket.end(encodeWsFrame(0x8, Buffer.alloc(0))); } catch {}
        socket.destroy();
        return;
      } else if (opcode === 0x9) {
        if (!client.closed && socket.writable) {
          try { socket.write(encodeWsFrame(0xA, payload)); } catch {}
        }
      } else if (opcode === 0x1) {
        let parsed = null;
        try { parsed = JSON.parse(payload.toString('utf8')); } catch {}
        if (parsed) handleClientMsg(client, parsed);
      }
    }
  });

  const cleanup = () => {
    if (client.closed) return;
    client.closed = true;
    removeFromQueues(client);
    leaveCurrentRoom(client);
    clients.delete(client.id);
  };
  socket.on('close', cleanup);
  socket.on('end', cleanup);
  socket.on('error', cleanup);
});

server.listen(PORT, HOST, () => {
  console.log(`扫地机器人大作战 3D (HTTP + WebSocket 联机服) listening on http://${HOST}:${PORT}`);
});
