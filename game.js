// ================================================================
//  BOX PUSHER — PewPlay
//  @bg #2a2620
//  @accent #f2b544
//  @files art.js levels.js
//  Spingi le casse sulle croci del magazzino. Si spinge e basta:
//  una cassa contro il muro resta lì. Tutti i livelli sono risolvibili.
// ================================================================
(function () {
  'use strict';
  const { clamp, sfx, store, lerp } = PP;
  const A = PP.art;

  const GAME_ID = 'box-pusher';
  const LEVELS = window.BOX_LEVELS;

  let idx, walls, goals, boxes, player, W0, H0, moves, pushes, history, anim, path, done, facing, time;
  let geo = {}, btns = {};

  function load(i) {
    idx = clamp(i, 0, LEVELS.length - 1);
    const rows = LEVELS[idx].map;
    H0 = rows.length; W0 = Math.max(...rows.map(r => r.length));
    walls = new Set(); goals = new Set(); boxes = new Set();
    rows.forEach((row, y) => [...row].forEach((ch, x) => {
      const k = y * W0 + x;
      if (ch === '#') walls.add(k);
      if (ch === '.' || ch === '*' || ch === '+') goals.add(k);
      if (ch === '$' || ch === '*') boxes.add(k);
      if (ch === '@' || ch === '+') player = k;
    }));
    moves = 0; pushes = 0; history = []; anim = null; path = []; done = false; facing = [0, 1]; time = 0;
  }
  function start() { load(store.get('cur', 0)); store.set('played', store.get('played', 0) + 1); }

  const solved = () => [...boxes].every(b => goals.has(b));
  function step(dx, dy) {
    if (done || anim) return false;
    const x = player % W0, y = (player / W0) | 0, n = (y + dy) * W0 + x + dx;
    facing = [dx, dy];
    if (walls.has(n)) return false;
    if (boxes.has(n)) {
      const b2 = (y + 2 * dy) * W0 + x + 2 * dx;
      if (walls.has(b2) || boxes.has(b2)) { sfx.tone(140, 0.05, 'square', 0.04); return false; }
      history.push({ boxes: new Set(boxes), player, moves, pushes });
      boxes.delete(n); boxes.add(b2);
      anim = { from: player, to: n, box: [n, b2], t: 0 };
      player = n; moves++; pushes++;
      sfx.noise(0.08, 0.06, 500);
      if (goals.has(b2)) sfx.tone(660, 0.08, 'triangle', 0.08);
      return true;
    }
    history.push({ boxes: new Set(boxes), player, moves, pushes });
    anim = { from: player, to: n, t: 0 };
    player = n; moves++;
    sfx.tone(220 + (moves % 2) * 30, 0.02, 'triangle', 0.03);
    return true;
  }
  function undo() {
    const h = history.pop(); if (!h || done) return;
    boxes = h.boxes; player = h.player; moves = h.moves; pushes = h.pushes; anim = null; path = [];
    sfx.tone(420, 0.06, 'sine', 0.06, 300);
  }
  function win() {
    done = true;
    const best = store.get('best', {}), prev = best[idx], rec = prev === undefined || pushes < prev;
    if (rec) best[idx] = pushes; store.set('best', best);
    store.set('cur', Math.min(LEVELS.length - 1, idx + 1));
    store.set('max', Math.max(store.get('max', 0), idx + 1));
    sfx.win();
    PP.burst(PP.W / 2, PP.H / 2, ['#f2b544', '#fff', '#7cf0a4'], 60, 400, 5, 1.4, 300);
    PP.game.overDelay = 1000;
    PP.result({ title: `Level ${idx + 1} complete`, score: pushes, label: 'pushes', record: false,
      stats: [{ label: 'Moves', value: moves }, { label: 'Best pushes', value: Math.min(prev ?? pushes, pushes) }, { label: 'Par', value: LEVELS[idx].par }],
      buttons: idx < LEVELS.length - 1 ? [{ label: 'Next level', onClick: () => { PP.hideMenu(); PP.state = 'playing'; load(idx + 1); } }] : [] });
  }
  // cammino più breve verso una casella libera
  function walkTo(t) {
    const prev = new Map([[player, -1]]), q = [player];
    for (let k = 0; k < q.length; k++) {
      const c = q[k]; if (c === t) break;
      const x = c % W0, y = (c / W0) | 0;
      for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) { const n = (y + dy) * W0 + x + dx; if (x + dx < 0 || x + dx >= W0 || prev.has(n) || walls.has(n) || boxes.has(n)) continue; prev.set(n, c); q.push(n); }
    }
    if (!prev.has(t)) return false;
    const steps = []; for (let c = t; prev.get(c) !== -1; c = prev.get(c)) { const p = prev.get(c); steps.unshift([c % W0 - p % W0, ((c / W0) | 0) - ((p / W0) | 0)]); }
    path = steps; return true;
  }

  // ── GEOMETRIA E DISEGNO ─────────────────────────
  function layout() {
    const W = PP.W, H = PP.H, top = 58;
    const c = Math.floor(Math.min((W - 20) / W0, (H - top - 78) / H0, 72));
    geo = { W, H, c, x0: Math.round((W - c * W0) / 2), y0: Math.round(top + (H - top - 78 - c * H0) / 2) };
  }
  const cxy = k => ({ x: geo.x0 + (k % W0) * geo.c, y: geo.y0 + ((k / W0) | 0) * geo.c });
  // pavimento: solo le caselle raggiungibili dall'interno
  let floorCache = null;
  function floorSet() {
    if (floorCache && floorCache.idx === idx) return floorCache.s;
    const s = new Set([player]), q = [player];
    for (let k = 0; k < q.length; k++) { const c = q[k], x = c % W0, y = (c / W0) | 0; for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) { const n = (y + dy) * W0 + x + dx; if (x + dx < 0 || x + dx >= W0 || y + dy < 0 || y + dy >= H0 || s.has(n) || walls.has(n)) continue; s.add(n); q.push(n); } }
    floorCache = { idx, s }; return s;
  }
  function crate(ctx, x, y, s, onGoal) {
    const m = s * 0.06;
    A.shadow(ctx, x + s / 2, y + s * 0.92, s * 0.5, s * 0.14, 0.45);
    ctx.save(); ctx.beginPath(); ctx.roundRect(x + m, y + m, s - 2 * m, s - 2 * m, s * 0.08); ctx.clip();
    A.fillTex(ctx, 'wood', { color: onGoal ? '#c98d3c' : '#b8813f', dark: '#7a4a1e', rings: 22, seed: 5, warp: 0.5 }, x, y, s, s);
    ctx.restore();
    ctx.strokeStyle = '#5a3412'; ctx.lineWidth = Math.max(2, s * 0.07);
    ctx.beginPath(); ctx.roundRect(x + m * 1.5, y + m * 1.5, s - 3 * m, s - 3 * m, s * 0.06); ctx.stroke();
    ctx.lineWidth = Math.max(2, s * 0.06);
    ctx.beginPath(); ctx.moveTo(x + s * 0.18, y + s * 0.18); ctx.lineTo(x + s * 0.82, y + s * 0.82); ctx.moveTo(x + s * 0.82, y + s * 0.18); ctx.lineTo(x + s * 0.18, y + s * 0.82); ctx.stroke();
    ctx.fillStyle = 'rgba(255,240,210,.18)'; ctx.fillRect(x + m * 2, y + m * 2, s - m * 4, s * 0.06);
    // chiodi
    ctx.fillStyle = '#3a2410'; for (const [a, b] of [[0.16, 0.16], [0.84, 0.16], [0.16, 0.84], [0.84, 0.84]]) { ctx.beginPath(); ctx.arc(x + s * a, y + s * b, s * 0.025, 0, Math.PI * 2); ctx.fill(); }
    if (onGoal) { ctx.fillStyle = 'rgba(124,240,164,.22)'; ctx.beginPath(); ctx.roundRect(x + m, y + m, s - 2 * m, s - 2 * m, s * 0.08); ctx.fill(); }
  }
  function worker(ctx, x, y, s) {
    const cx = x + s / 2, cy = y + s / 2, r = s * 0.3;
    A.shadow(ctx, cx, cy + r * 0.9, r * 1.1, r * 0.35, 0.45);
    const [fx, fy] = facing, bob = anim ? Math.sin(anim.t * Math.PI) * s * 0.04 : 0;
    // corpo (tuta da lavoro)
    A.ball(ctx, cx, cy + r * 0.25 - bob, r, '#2f6db5', { spec: false });
    // testa con casco giallo
    const hx = cx + fx * r * 0.25, hy = cy - r * 0.35 + fy * r * 0.2 - bob;
    ctx.fillStyle = '#f1c9a5'; ctx.beginPath(); ctx.arc(hx, hy, r * 0.62, 0, Math.PI * 2); ctx.fill();
    A.ball(ctx, hx - fx * r * 0.08, hy - r * 0.25, r * 0.6, '#f2b544', { light: 0.5 });
    ctx.fillStyle = '#d99a1f'; ctx.beginPath(); ctx.ellipse(hx + fx * r * 0.35, hy - r * 0.08 + fy * r * 0.2, r * 0.45, r * 0.18, Math.atan2(fy, fx), 0, Math.PI * 2); ctx.fill();
    if (fy >= 0) { ctx.fillStyle = '#2a2018'; ctx.beginPath(); ctx.arc(hx - r * 0.2 + fx * r * 0.15, hy + r * 0.1, r * 0.07, 0, 7); ctx.arc(hx + r * 0.2 + fx * r * 0.15, hy + r * 0.1, r * 0.07, 0, 7); ctx.fill(); }
  }

  function draw(ctx, W, H) {
    if (idx === undefined) load(store.get('cur', 0));
    layout();
    A.fillTex(ctx, 'stone', { color: '#3a352e', seed: 41 }, 0, 0, W, H);
    A.vignette(ctx, W, H, 0.65);
    const { c } = geo, fl = floorSet();
    // pavimento a piastrelle di cemento
    for (const k of fl) {
      const p = cxy(k);
      ctx.save(); ctx.beginPath(); ctx.rect(p.x, p.y, c, c); ctx.clip();
      A.fillTex(ctx, 'stone', { color: '#8d8578', seed: 2 }, p.x, p.y, c, c, -p.x * 0.7, -p.y * 0.7);
      ctx.restore();
      ctx.strokeStyle = 'rgba(40,34,28,.35)'; ctx.lineWidth = 1; ctx.strokeRect(p.x + 0.5, p.y + 0.5, c - 1, c - 1);
    }
    // muri in mattoni con spessore
    for (const k of walls) {
      const x = k % W0, y = (k / W0) | 0;
      if (![[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [-1, -1], [1, -1], [-1, 1]].some(([dx, dy]) => fl.has((y + dy) * W0 + x + dx) && x + dx >= 0 && x + dx < W0)) continue;
      const p = cxy(k);
      ctx.fillStyle = '#5a3a2a'; ctx.fillRect(p.x, p.y, c, c);
      const bh = c / 3;
      for (let r = 0; r < 3; r++) for (let b = -1; b < 2; b++) {
        const bx = p.x + b * c / 2 + (r % 2 ? c / 4 : 0), by = p.y + r * bh;
        const tone = ((x * 7 + y * 13 + r * 3 + b * 5) % 4) * 0.05;
        ctx.fillStyle = A.shade('#9a4f35', tone - 0.08);
        ctx.fillRect(Math.max(p.x, bx + 1), by + 1, Math.min(c / 2 - 2, p.x + c - bx - 1, bx + c / 2 - p.x - 1), bh - 2);
      }
      ctx.fillStyle = 'rgba(255,220,190,.12)'; ctx.fillRect(p.x, p.y, c, 2);
      if (fl.has(k + W0)) { ctx.fillStyle = 'rgba(0,0,0,.35)'; ctx.fillRect(p.x, p.y + c, c, c * 0.12); }
    }
    // croci di arrivo
    for (const g of goals) {
      const p = cxy(g);
      ctx.save(); ctx.translate(p.x + c / 2, p.y + c / 2);
      ctx.strokeStyle = 'rgba(242,181,68,.85)'; ctx.lineWidth = c * 0.08; ctx.lineCap = 'round';
      ctx.beginPath(); ctx.moveTo(-c * 0.2, -c * 0.2); ctx.lineTo(c * 0.2, c * 0.2); ctx.moveTo(c * 0.2, -c * 0.2); ctx.lineTo(-c * 0.2, c * 0.2); ctx.stroke();
      ctx.restore();
      A.glow(ctx, p.x + c / 2, p.y + c / 2, c * 0.5, '#f2b544', 0.15);
    }
    // casse e omino
    const t = anim ? clamp(anim.t, 0, 1) : 1;
    const items = [];
    for (const b of boxes) {
      let p = cxy(b);
      if (anim && anim.box && anim.box[1] === b) { const a = cxy(anim.box[0]); p = { x: lerp(a.x, p.x, t), y: lerp(a.y, p.y, t) }; }
      items.push({ y: p.y, f: () => crate(ctx, p.x, p.y, c, goals.has(b) && t >= 1) });
    }
    let pp = cxy(player);
    if (anim) { const a = cxy(anim.from); pp = { x: lerp(a.x, pp.x, t), y: lerp(a.y, pp.y, t) }; }
    items.push({ y: pp.y + 0.1, f: () => worker(ctx, pp.x, pp.y, c) });
    items.sort((a, b) => a.y - b.y).forEach(i => i.f());
    PP.drawFx();
    // intestazione
    PP.text(`Level ${idx + 1} of ${LEVELS.length}`, 14, 24, 17, '#fff', 'left', 850);
    PP.text(`${moves} moves · ${pushes} pushes · par ${LEVELS[idx].par} · ${[...boxes].filter(b => goals.has(b)).length}/${goals.size} on target`, 14, 44, 11.5, 'rgba(255,255,255,.72)', 'left', 650);
    const by = H - 58;
    btns.prev = A.button(ctx, W / 2 - 176, by, 64, 42, '◀', { disabled: idx === 0, size: 16 });
    btns.undo = A.button(ctx, W / 2 - 104, by, 100, 42, 'Undo', { disabled: !history.length || done });
    btns.reset = A.button(ctx, W / 2 + 4, by, 100, 42, 'Restart', { disabled: !moves || done });
    btns.next = A.button(ctx, W / 2 + 112, by, 64, 42, '▶', { disabled: idx >= store.get('max', 0) || idx >= LEVELS.length - 1, size: 16 });
    A.grain(ctx, W, H, 0.04);
  }

  // ── INPUT ───────────────────────────────────────
  const KEYS = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1], KeyA: [-1, 0], KeyD: [1, 0], KeyW: [0, -1], KeyS: [0, 1] };
  let held = null, repT = 0;
  function keyDown(code) {
    if (idx === undefined) return;
    if (code === 'KeyZ' || code === 'Backspace') return undo();
    if (code === 'KeyR') return load(idx);
    const d = KEYS[code]; if (d) { path = []; queued = d; held = d; repT = 0.22; }
  }
  function keyUp(code) { if (KEYS[code] && held === KEYS[code]) held = null; }
  let queued = null, sw = null;
  function pointerDown(p) {
    if (idx === undefined) return;
    if (A.hit(p, btns.undo)) return undo();
    if (A.hit(p, btns.reset)) return load(idx);
    if (A.hit(p, btns.prev)) return load(idx - 1);
    if (A.hit(p, btns.next)) return load(idx + 1);
    sw = { x: p.x, y: p.y };
  }
  function pointerUp(p) {
    if (!sw || done) return;
    const dx = p.x - sw.x, dy = p.y - sw.y; sw = null;
    if (Math.hypot(dx, dy) > 24) { queued = Math.abs(dx) > Math.abs(dy) ? [Math.sign(dx), 0] : [0, Math.sign(dy)]; path = []; return; }
    // tocco: cammina fin lì, o spingi la cassa accanto
    const x = Math.floor((p.x - geo.x0) / geo.c), y = Math.floor((p.y - geo.y0) / geo.c);
    if (x < 0 || y < 0 || x >= W0 || y >= H0) return;
    const k = y * W0 + x, px = player % W0, py = (player / W0) | 0;
    if (boxes.has(k) && Math.abs(x - px) + Math.abs(y - py) === 1) { queued = [x - px, y - py]; return; }
    if (!walls.has(k) && !boxes.has(k)) walkTo(k);
  }
  function update(dt) {
    if (idx === undefined) return;
    if (!done) time += dt;
    if (anim) { anim.t += dt * 11; if (anim.t >= 1) { anim = null; if (solved() && !done) return win(); } return; }
    if (queued) { const q = queued; queued = null; step(...q); return; }
    if (path.length) { step(...path.shift()); return; }
    if (held) { repT -= dt; if (repT <= 0) { repT = 0.09; step(...held); } }
  }

  function demo(n) {
    load([0, 3, 17, 1][n]);
    const sol = LEVELS[idx].hint || '';
    const steps = [0, 6, 14, 2][n];
    for (const ch of sol.slice(0, steps)) { const d = { l: [-1, 0], r: [1, 0], u: [0, -1], d: [0, 1] }[ch.toLowerCase()]; if (d) { step(...d); anim = null; } }
  }

  function icon(c, S) {
    A.fillTex(c, 'stone', { color: '#8d8578', seed: 2 }, 0, 0, S, S);
    A.vignette(c, S, S, 0.5);
    const s = S * 0.36;
    crate(c, S * 0.12, S * 0.32, s, false);
    crate(c, S * 0.52, S * 0.32, s, true);
    facing = [1, 0];
    worker(c, S * 0.02, S * 0.62, s * 0.9);
  }

  PP.run({
    id: GAME_ID,
    title: 'Box Pusher',
    intro: 'Push every crate onto a marked spot in the warehouse.\nYou can push but never pull — a crate in a corner is stuck for good.',
    stats: () => [{ label: 'Level', value: `${store.get('cur', 0) + 1}/${LEVELS.length}`, hi: true }, { label: 'Cleared', value: Object.keys(store.get('best', {})).length }],
    pauseText: () => `Level ${idx + 1} · ${pushes} pushes`,
    start, update, draw, keyDown, keyUp, pointerDown, pointerUp, demo, icon,
  });
})();
