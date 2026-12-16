// ================================================================
//  BOX PUSHER — PewPlay original
//  Push every crate onto a marked spot. You can push, never pull.
//  80 levels in levels.js, generated backwards from solved rooms
//  and verified by a solver; par is the minimum number of pushes.
//  Endless mode generates fresh rooms the same backwards way, so
//  every endless room is solvable by construction, forever.
//  Graphics and sounds are drawn/played from code. No network.
//  Zero-bar HUD (Tank Duel standard, adapted): mode panel top-left,
//  big pushes / on-target scoreboard top-centre, red fullscreen +
//  pause/sound top-right (also in the menu), tools panel bottom-centre.
//  Swipe to step or tap a tile to walk there: no d-pad, no touch buttons.
//  Panels barely rounded, never pills.
// ================================================================
(function () {
  'use strict';
  var LEVELS = window.BOX_LEVELS;
  var $ = function (id) { return document.getElementById(id); };
  var canvas = $('game'), ctx = canvas.getContext('2d');
  var reduced = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  // ---- storage (same keys as the previous version) ----
  var store = {
    get: function (k, fb) {
      try { var v = localStorage.getItem('box-pusher:' + k); return v === null ? fb : JSON.parse(v); }
      catch (e) { return fb; }
    },
    set: function (k, v) { try { localStorage.setItem('box-pusher:' + k, JSON.stringify(v)); } catch (e) { /* full/blocked */ } }
  };
  var muted = store.get('muted', false);

  // ---- sound, all from code ----
  var AC = null;
  function tone(f, dur, type, vol, slide) {
    if (muted) return;
    try {
      AC = AC || new (window.AudioContext || window.webkitAudioContext)();
      if (AC.state === 'suspended') AC.resume();
      var o = AC.createOscillator(), g = AC.createGain(), t = AC.currentTime;
      o.type = type || 'sine'; o.frequency.setValueAtTime(f, t);
      if (slide) o.frequency.exponentialRampToValueAtTime(Math.max(40, slide), t + dur);
      g.gain.setValueAtTime(vol || 0.06, t);
      g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
      o.connect(g); g.connect(AC.destination); o.start(t); o.stop(t + dur);
    } catch (e) { /* no audio */ }
  }
  function scrape() {
    if (muted) return;
    try {
      AC = AC || new (window.AudioContext || window.webkitAudioContext)();
      var len = AC.sampleRate * 0.09, buf = AC.createBuffer(1, len, AC.sampleRate), d = buf.getChannelData(0);
      for (var i = 0; i < len; i++) d[i] = (Math.random() * 2 - 1) * (1 - i / len);
      var src = AC.createBufferSource(), f = AC.createBiquadFilter(), g = AC.createGain();
      f.type = 'lowpass'; f.frequency.value = 520; g.gain.value = 0.10;
      src.buffer = buf; src.connect(f); f.connect(g); g.connect(AC.destination); src.start();
    } catch (e) { /* no audio */ }
  }
  var sfx = {
    step: function (n) { tone(210 + (n % 2) * 30, 0.03, 'triangle', 0.025); },
    push: scrape,
    blocked: function () { tone(140, 0.06, 'square', 0.035); },
    onGoal: function () { tone(660, 0.09, 'triangle', 0.07); setTimeout(function () { tone(880, 0.1, 'triangle', 0.06); }, 70); },
    undo: function () { tone(420, 0.07, 'sine', 0.05, 300); },
    hint: function () { tone(990, 0.08, 'sine', 0.05); },
    dead: function () { tone(180, 0.16, 'sawtooth', 0.04, 110); },
    win: function () { [523, 659, 784, 1047].forEach(function (f, i) { setTimeout(function () { tone(f, 0.16, 'triangle', 0.07); }, i * 95); }); }
  };

  // ---- modes ----
  var MODES = {
    gentle:  { label: 'Gentle',  hints: Infinity, undos: Infinity, warn: true,  mult: 1 },
    classic: { label: 'Classic', hints: 3,        undos: Infinity, warn: false, mult: 1 },
    expert:  { label: 'Expert',  hints: 0,        undos: 5,        warn: false, mult: 1.5 },
    endless: { label: 'Endless ∞', hints: Infinity, undos: Infinity, warn: true, mult: 1 }
  };
  var mode = MODES[store.get('mode', 'classic')] ? store.get('mode', 'classic') : 'classic';

  // ---- state ----
  var idx = 0, W0 = 0, H0 = 0, walls, goals, boxes, player, floorSet;
  var moves = 0, pushes = 0, history = [], done = false, paused = false, playing = false;
  var facing = [0, 1], anim = null, path = [], queued = null, held = null, repT = 0;
  var hintsLeft = 0, undosLeft = 0, hintMark = null, deadSet = new Set(), particles = [];
  // endless run: generated rooms, cumulative score, separate best keys
  var endless = false, roomNo = 0, endlessScore = 0, runSeed = 0;
  var curRows = null, curPar = 0, curSolution = null;

  function load(i) {
    idx = Math.max(0, Math.min(LEVELS.length - 1, i));
    curRows = LEVELS[idx].map; curPar = LEVELS[idx].par; curSolution = null;
    loadRows(curRows);
  }
  function loadCurrent() { if (endless) loadRows(curRows); else load(idx); }
  function loadRows(rows) {
    H0 = rows.length; W0 = Math.max.apply(null, rows.map(function (r) { return r.length; }));
    walls = new Set(); goals = new Set(); boxes = new Set();
    rows.forEach(function (row, y) {
      row.split('').forEach(function (ch, x) {
        var k = y * W0 + x;
        if (ch === '#') walls.add(k);
        if (ch === '.' || ch === '*' || ch === '+') goals.add(k);
        if (ch === '$' || ch === '*') boxes.add(k);
        if (ch === '@' || ch === '+') player = k;
      });
    });
    // floor = cells reachable from the player ignoring crates
    floorSet = new Set([player]);
    var q = [player];
    while (q.length) {
      var c = q.pop(), cx = c % W0, cy = (c / W0) | 0;
      [[1, 0], [-1, 0], [0, 1], [0, -1]].forEach(function (d) {
        var nx = cx + d[0], ny = cy + d[1], n = ny * W0 + nx;
        if (nx < 0 || ny < 0 || nx >= W0 || ny >= H0 || floorSet.has(n) || walls.has(n)) return;
        floorSet.add(n); q.push(n);
      });
    }
    moves = 0; pushes = 0; history = []; done = false; anim = null; path = []; queued = null;
    facing = [0, 1]; hintMark = null; particles = [];
    hintsLeft = MODES[mode].hints; undosLeft = MODES[mode].undos;
    refreshDead();
    updateHud(); setMessage('');
  }
  function solved() { var ok = true; boxes.forEach(function (b) { if (!goals.has(b)) ok = false; }); return ok; }
  function onTarget() { var n = 0; boxes.forEach(function (b) { if (goals.has(b)) n++; }); return n; }

  // ---- deadlock detection (corner, wall segment, 2x2 block) ----
  function isWall(x, y) { return x < 0 || y < 0 || x >= W0 || y >= H0 || walls.has(y * W0 + x); }
  function crateDead(k) {
    if (goals.has(k)) return false;
    var x = k % W0, y = (k / W0) | 0;
    var up = isWall(x, y - 1), dn = isWall(x, y + 1), lf = isWall(x - 1, y), rt = isWall(x + 1, y);
    if ((up || dn) && (lf || rt)) return true; // corner
    // against a horizontal wall: dead if the whole segment is walled, goal-free, closed
    if (up || dn) {
      var side = up ? -1 : 1, a = x, b = x, segGoal = goals.has(k), open = false;
      while (!isWall(a - 1, y)) { a--; if (goals.has(y * W0 + a)) segGoal = true; if (!isWall(a, y + side)) open = true; }
      while (!isWall(b + 1, y)) { b++; if (goals.has(y * W0 + b)) segGoal = true; if (!isWall(b, y + side)) open = true; }
      if (!segGoal && !open) return true;
    }
    if (lf || rt) {
      var side2 = lf ? -1 : 1, a2 = y, b2 = y, segGoal2 = goals.has(k), open2 = false;
      while (!isWall(x, a2 - 1)) { a2--; if (goals.has(a2 * W0 + x)) segGoal2 = true; if (!isWall(x + side2, a2)) open2 = true; }
      while (!isWall(x, b2 + 1)) { b2++; if (goals.has(b2 * W0 + x)) segGoal2 = true; if (!isWall(x + side2, b2)) open2 = true; }
      if (!segGoal2 && !open2) return true;
    }
    // 2x2 block of crates/walls containing a crate off target
    for (var oy = -1; oy <= 0; oy++) for (var ox = -1; ox <= 0; ox++) {
      var cells = [[x + ox, y + oy], [x + ox + 1, y + oy], [x + ox, y + oy + 1], [x + ox + 1, y + oy + 1]];
      var solid = cells.every(function (c) { return isWall(c[0], c[1]) || boxes.has(c[1] * W0 + c[0]); });
      var anyOff = cells.some(function (c) { var kk = c[1] * W0 + c[0]; return boxes.has(kk) && !goals.has(kk); });
      if (solid && anyOff) return true;
    }
    return false;
  }
  function refreshDead() {
    deadSet = new Set();
    boxes.forEach(function (b) { if (crateDead(b)) deadSet.add(b); });
  }

  // ---- solver for hints: BFS over pushes, player region normalised ----
  function solveHint() {
    function region(start, boxSet) {
      var seen = new Set([start]), q = [start], rep = start;
      while (q.length) {
        var c = q.pop(); if (c < rep) rep = c;
        var cx = c % W0, cy = (c / W0) | 0;
        [[1, 0], [-1, 0], [0, 1], [0, -1]].forEach(function (d) {
          var nx = cx + d[0], ny = cy + d[1], n = ny * W0 + nx;
          if (nx < 0 || ny < 0 || nx >= W0 || ny >= H0 || seen.has(n) || walls.has(n) || boxSet.has(n)) return;
          seen.add(n); q.push(n);
        });
      }
      return { seen: seen, rep: rep };
    }
    function walkPath(from, to, boxSet) {
      var prev = new Map([[from, -1]]), q = [from];
      for (var i = 0; i < q.length; i++) {
        var c = q[i]; if (c === to) break;
        var cx = c % W0, cy = (c / W0) | 0;
        [[1, 0], [-1, 0], [0, 1], [0, -1]].forEach(function (d) {
          var nx = cx + d[0], ny = cy + d[1], n = ny * W0 + nx;
          if (nx < 0 || ny < 0 || nx >= W0 || ny >= H0 || prev.has(n) || walls.has(n) || boxSet.has(n)) return;
          prev.set(n, c); q.push(n);
        });
      }
      if (!prev.has(to)) return null;
      var steps = [], c2 = to;
      while (prev.get(c2) !== -1) { var p = prev.get(c2); steps.unshift([c2 % W0 - p % W0, ((c2 / W0) | 0) - ((p / W0) | 0)]); c2 = p; }
      return steps;
    }
    var startBoxes = new Set(boxes);
    var keyOf = function (bs, rep) { return Array.from(bs).sort(function (a, b) { return a - b; }).join(',') + '|' + rep; };
    var r0 = region(player, startBoxes);
    var seen = new Set([keyOf(startBoxes, r0.rep)]);
    var queue = [{ boxes: startBoxes, player: player, first: null }];
    var DIRS = [[1, 0], [-1, 0], [0, 1], [0, -1]];
    while (queue.length) {
      var cur = queue.shift();
      var reg = region(cur.player, cur.boxes);
      var doneAll = true;
      cur.boxes.forEach(function (b) { if (!goals.has(b)) doneAll = false; });
      if (doneAll) return cur.first; // first walk+push of an optimal-push solution
      var blist = Array.from(cur.boxes);
      for (var bi = 0; bi < blist.length; bi++) {
        var b = blist[bi], bx = b % W0, by = (b / W0) | 0;
        for (var di = 0; di < 4; di++) {
          var dx = DIRS[di][0], dy = DIRS[di][1];
          var stand = (by - dy) * W0 + (bx - dx), dest = (by + dy) * W0 + (bx + dx);
          if (bx - dx < 0 || by - dy < 0 || bx + dx < 0 || by + dy < 0) continue;
          if (!reg.seen.has(stand) || walls.has(dest) || cur.boxes.has(dest)) continue;
          var nb = new Set(cur.boxes); nb.delete(b); nb.add(dest);
          var nr = region(b, nb);
          var k = keyOf(nb, nr.rep);
          if (seen.has(k)) continue;
          seen.add(k);
          var first = cur.first;
          if (!first) {
            var walk = walkPath(cur.player, stand, cur.boxes) || [];
            first = { walk: walk, push: [dx, dy], crate: b, dest: dest };
          }
          queue.push({ boxes: nb, player: b, first: first });
        }
      }
      if (seen.size > 400000) return null; // safety net, rooms are tiny
    }
    return null;
  }


  // ---- endless room generator: backwards pulls from a solved room ----
  // Crates start on their spots; each reverse pull is a legal move, so
  // replaying the pulls backwards (negated) always solves the room.
  function mulberry32(seed) {
    var a = seed >>> 0;
    return function () {
      a |= 0; a = a + 0x6D2B79F5 | 0;
      var t = Math.imul(a ^ a >>> 15, 1 | a);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }
  function generateRoom(n, seed) {
    var rnd = mulberry32(seed);
    var size = 7 + Math.min(2, Math.floor((n - 1) / 3));        // 7 -> 9
    var crates = 2 + Math.min(2, Math.floor((n - 1) / 2));      // 2 -> 4
    var wantPulls = Math.min(30, 6 + n * 2);                    // longer rooms
    var wantWalls = Math.min(7, 2 + Math.floor(n / 2));
    for (var attempt = 0; attempt < 300; attempt++) {
      var wallSet = new Set(), x, y, k;
      for (x = 0; x < size; x++) { wallSet.add(x); wallSet.add((size - 1) * size + x); }
      for (y = 0; y < size; y++) { wallSet.add(y * size); wallSet.add(y * size + size - 1); }
      var inner = [];
      for (y = 1; y < size - 1; y++) for (x = 1; x < size - 1; x++) inner.push(y * size + x);
      // scatter interior wall blocks, keeping the floor fully connected
      var shuffled = inner.slice().sort(function () { return rnd() - 0.5; });
      var placed = 0;
      for (var si = 0; si < shuffled.length && placed < wantWalls; si++) {
        var cand = shuffled[si];
        wallSet.add(cand);
        var floorCells = inner.filter(function (c) { return !wallSet.has(c); });
        var seenF = new Set([floorCells[0]]), qf = [floorCells[0]];
        while (qf.length) {
          var cf = qf.pop(), cfx = cf % size, cfy = (cf / size) | 0;
          [[1,0],[-1,0],[0,1],[0,-1]].forEach(function (d) {
            var nf = (cfy + d[1]) * size + cfx + d[0];
            if (cfx + d[0] < 0 || cfy + d[1] < 0 || cfx + d[0] >= size || cfy + d[1] >= size) return;
            if (wallSet.has(nf) || seenF.has(nf)) return;
            seenF.add(nf); qf.push(nf);
          });
        }
        if (seenF.size === floorCells.length) placed++;
        else wallSet.delete(cand);
      }
      var free = inner.filter(function (c) { return !wallSet.has(c); })
        .sort(function () { return rnd() - 0.5; });
      if (free.length < crates + 6) continue;
      var goalSet = new Set(free.slice(0, crates));
      var boxSet = new Set(goalSet);
      var pl = free[crates + Math.floor(rnd() * Math.min(6, free.length - crates))];
      var movesLog = [], pulls = 0, guard = 0;
      function walkDirs(from, to) {
        var prev = new Map([[from, -1]]), q = [from];
        for (var i = 0; i < q.length; i++) {
          var c = q[i]; if (c === to) break;
          var cx = c % size, cy = (c / size) | 0;
          [[1,0],[-1,0],[0,1],[0,-1]].forEach(function (d) {
            var nx = cx + d[0], ny = cy + d[1], nn = ny * size + nx;
            if (nx < 0 || ny < 0 || nx >= size || ny >= size || prev.has(nn) || wallSet.has(nn) || boxSet.has(nn)) return;
            prev.set(nn, c); q.push(nn);
          });
        }
        if (!prev.has(to)) return null;
        var steps = [], c2 = to;
        while (prev.get(c2) !== -1) {
          var pp = prev.get(c2);
          steps.unshift([c2 % size - pp % size, ((c2 / size) | 0) - ((pp / size) | 0)]);
          c2 = pp;
        }
        return steps;
      }
      while (pulls < wantPulls && guard++ < 600) {
        var bl = Array.from(boxSet);
        var b = bl[Math.floor(rnd() * bl.length)];
        var bx = b % size, by = (b / size) | 0;
        var dirs = [[1,0],[-1,0],[0,1],[0,-1]].sort(function () { return rnd() - 0.5; });
        var did = false;
        for (var di = 0; di < 4 && !did; di++) {
          var dx = dirs[di][0], dy = dirs[di][1];
          var stand = (by + dy) * size + bx + dx;       // player next to crate
          var dest = (by + 2 * dy) * size + bx + 2 * dx; // player steps away
          if (bx + 2 * dx < 0 || by + 2 * dy < 0 || bx + 2 * dx >= size || by + 2 * dy >= size) continue;
          if (wallSet.has(stand) || boxSet.has(stand) || wallSet.has(dest) || boxSet.has(dest)) continue;
          var walk = walkDirs(pl, stand);
          if (!walk) continue;
          walk.forEach(function (w) { movesLog.push(w); });
          movesLog.push([dx, dy]);                       // the pull itself
          boxSet.delete(b); boxSet.add(stand); pl = dest; pulls++; did = true;
        }
        if (!did && guard > 200) break;
      }
      var offGoal = 0;
      boxSet.forEach(function (b2) { if (!goalSet.has(b2)) offGoal++; });
      if (pulls < Math.max(4, wantPulls - 6) || offGoal < Math.min(2, crates)) continue;
      var rows = [];
      for (y = 0; y < size; y++) {
        var row = '';
        for (x = 0; x < size; x++) {
          k = y * size + x;
          if (wallSet.has(k)) row += '#';
          else if (boxSet.has(k)) row += goalSet.has(k) ? '*' : '$';
          else if (k === pl) row += goalSet.has(k) ? '+' : '@';
          else row += goalSet.has(k) ? '.' : ' ';
        }
        rows.push(row);
      }
      // forward solution: reverse the recorded player moves, negated
      var solution = movesLog.slice().reverse().map(function (m) { return [-m[0], -m[1]]; });
      return { map: rows, par: pulls, solution: solution, crates: crates, size: size };
    }
    return null;
  }
  function nextEndlessRoom() {
    var gen = generateRoom(roomNo, (runSeed ^ Math.imul(roomNo, 2654435761)) >>> 0);
    if (!gen) { // practically unreachable; fall back to a campaign room
      gen = { map: LEVELS[(roomNo - 1) % LEVELS.length].map, par: LEVELS[(roomNo - 1) % LEVELS.length].par, solution: null };
    }
    curRows = gen.map; curPar = gen.par; curSolution = gen.solution;
    loadRows(curRows);
  }

  // ---- moves ----
  function step(dx, dy) {
    if (done || paused || !playing) return false;
    var x = player % W0, y = (player / W0) | 0;
    var nx = x + dx, ny = y + dy, n = ny * W0 + nx;
    facing = [dx, dy];
    if (nx < 0 || ny < 0 || nx >= W0 || ny >= H0 || walls.has(n)) { sfx.blocked(); return false; }
    if (boxes.has(n)) {
      var b2 = (y + 2 * dy) * W0 + (x + 2 * dx);
      if (x + 2 * dx < 0 || y + 2 * dy < 0 || x + 2 * dx >= W0 || y + 2 * dy >= H0 || walls.has(b2) || boxes.has(b2)) {
        sfx.blocked(); return false;
      }
      history.push({ boxes: new Set(boxes), player: player, moves: moves, pushes: pushes });
      boxes.delete(n); boxes.add(b2);
      anim = { from: player, to: n, boxFrom: n, boxTo: b2, t: 0 };
      player = n; moves++; pushes++; hintMark = null;
      sfx.push();
      if (goals.has(b2)) sfx.onGoal();
      refreshDead();
      if (MODES[mode].warn && deadSet.size) { sfx.dead(); setMessage('That crate is stuck ✕ — undo or restart.'); }
      else setMessage('');
      updateHud();
      return true;
    }
    history.push({ boxes: new Set(boxes), player: player, moves: moves, pushes: pushes });
    anim = { from: player, to: n, t: 0 };
    player = n; moves++;
    sfx.step(moves);
    updateHud();
    return true;
  }
  function undo() {
    if (done || paused || !playing) return;
    if (!history.length) { setMessage('Nothing to undo.'); return; }
    if (undosLeft <= 0) { setMessage('No undos left in Expert — restart the level.'); sfx.blocked(); return; }
    var h = history.pop();
    boxes = h.boxes; player = h.player; moves = h.moves; pushes = h.pushes;
    anim = null; path = []; queued = null; hintMark = null;
    if (undosLeft !== Infinity) undosLeft--;
    refreshDead(); sfx.undo(); setMessage('');
    updateHud();
  }
  function useHint() {
    if (done || paused || !playing || anim) return;
    if (hintsLeft <= 0) { setMessage(mode === 'expert' ? 'No hints in Expert.' : 'No hints left on this level.'); sfx.blocked(); return; }
    var h = solveHint();
    if (!h) { setMessage('No way through from here — undo or restart.'); sfx.dead(); return; }
    if (hintsLeft !== Infinity) hintsLeft--;
    hintMark = h;
    var names = { '1,0': 'right', '-1,0': 'left', '0,1': 'down', '0,-1': 'up' };
    setMessage(h.walk.length
      ? 'Hint: walk to the dashed tile, then push ' + names[h.push.join(',')] + '.'
      : 'Hint: push the crate ' + names[h.push.join(',')] + '.');
    sfx.hint(); updateHud();
  }
  function walkTo(t) {
    var prev = new Map([[player, -1]]), q = [player];
    for (var i = 0; i < q.length; i++) {
      var c = q[i]; if (c === t) break;
      var cx = c % W0, cy = (c / W0) | 0;
      [[1, 0], [-1, 0], [0, 1], [0, -1]].forEach(function (d) {
        var nx = cx + d[0], ny = cy + d[1], n = ny * W0 + nx;
        if (nx < 0 || ny < 0 || nx >= W0 || ny >= H0 || prev.has(n) || walls.has(n) || boxes.has(n)) return;
        prev.set(n, c); q.push(n);
      });
    }
    if (!prev.has(t)) return false;
    var steps = [], c2 = t;
    while (prev.get(c2) !== -1) { var p = prev.get(c2); steps.unshift([c2 % W0 - p % W0, ((c2 / W0) | 0) - ((p / W0) | 0)]); c2 = p; }
    path = steps; return true;
  }
  function win() {
    done = true; path = []; queued = null; held = null;
    if (endless) { winEndless(); return; }
    var par = curPar;
    var stars = pushes <= par ? 3 : (pushes <= par + 3 ? 2 : 1);
    var score = Math.round(Math.max(200, 1000 - 40 * Math.max(0, pushes - par)) * MODES[mode].mult);
    var best = store.get('best', {}), prevBest = best[idx];
    if (prevBest === undefined || pushes < prevBest) best[idx] = pushes;
    store.set('best', best);
    var bs = store.get('bestScore', {});
    if (!bs[mode] || score > bs[mode]) bs[mode] = score;
    store.set('bestScore', bs);
    store.set('cur', Math.min(LEVELS.length - 1, idx + 1));
    store.set('max', Math.max(store.get('max', 0), Math.min(LEVELS.length - 1, idx + 1)));
    sfx.win();
    burst();
    var last = idx >= LEVELS.length - 1;
    showOverlay(
      last ? 'Warehouse cleared' : 'Level ' + (idx + 1) + ' complete',
      '★★★'.slice(0, stars) + '☆☆☆'.slice(0, 3 - stars) + '  ·  ' + pushes + ' pushes (par ' + par + ') · ' + moves + ' moves\n' +
      'Score ' + score.toLocaleString('en') + (MODES[mode].mult > 1 ? ' (Expert ×1.5)' : '') +
      ' · Best pushes ' + Math.min(prevBest === undefined ? pushes : prevBest, pushes) +
      (last ? '\nAll 80 levels done — replay any of them from the menu.' : ''),
      last ? 'Main menu' : 'Next level',
      function () { if (last) toMenu(); else { hideOverlay(); load(idx + 1); } },
      'Main menu', toMenu,
      'Replay level', function () { hideOverlay(); load(idx); }
    );
    updateHud();
  }

  function winEndless() {
    var stars = pushes <= curPar ? 3 : (pushes <= curPar + 3 ? 2 : 1);
    var gained = Math.max(200, 1000 - 40 * Math.max(0, pushes - curPar)) + roomNo * 25;
    endlessScore += gained;
    if (endlessScore > store.get('endlessBest', 0)) store.set('endlessBest', endlessScore);
    if (roomNo > store.get('endlessBestRooms', 0)) store.set('endlessBestRooms', roomNo);
    sfx.win(); burst();
    showOverlay(
      '∞ Room ' + roomNo + ' cleared',
      '★★★'.slice(0, stars) + '☆☆☆'.slice(0, 3 - stars) + '  ·  ' + pushes + ' pushes (target ' + curPar + ') · ' + moves + ' moves\n' +
      '+' + gained.toLocaleString('en') + ' · Run score ' + endlessScore.toLocaleString('en') +
      ' · Best ' + store.get('endlessBest', 0).toLocaleString('en') + '\n' +
      'The next room is generated fresh — rooms keep coming, and keep growing.',
      'Next room ∞',
      function () { hideOverlay(); roomNo++; nextEndlessRoom(); },
      'Main menu', toMenu,
      'Replay room', function () { hideOverlay(); endlessScore -= gained; loadRows(curRows); }
    );
    updateHud();
  }
  function burst() {
    if (reduced) return;
    for (var i = 0; i < 46; i++) {
      particles.push({
        x: view.x0 + view.c * W0 / 2, y: view.y0 + view.c * H0 / 2,
        vx: (Math.random() - 0.5) * 420, vy: -Math.random() * 340 - 60,
        life: 0.9 + Math.random() * 0.5, t: 0,
        col: ['#f2b544', '#ef5b3a', '#2ea8a0', '#f7ead2'][i % 4]
      });
    }
  }

  // ---- drawing (all from code) ----
  function theme() { return document.documentElement.getAttribute('data-theme') === 'light' ? 'light' : 'dark'; }
  var view = { c: 40, x0: 0, y0: 0, vw: 0, vh: 0 };
  function resize() {
    var dpr = Math.min(2, window.devicePixelRatio || 1);
    canvas.width = Math.round(window.innerWidth * dpr);
    canvas.height = Math.round(window.innerHeight * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  }
  // room fitted between scoreboard (top) and tools (bottom), both measured
  function layout() {
    var vw = window.innerWidth, vh = window.innerHeight;
    var sb = $('scoreboard'), tools = $('tools');
    var top = sb.classList.contains('hidden') ? 96 : sb.getBoundingClientRect().bottom + 14;
    var bottom = tools.getBoundingClientRect().top - 16;
    if (bottom - top < 160) { top = 96; bottom = vh - 96; }
    var side = Math.max(18, Math.min(64, vw * 0.04));
    var c = Math.min((vw - side * 2) / W0, (bottom - top) / H0);
    view = { c: c, x0: (vw - c * W0) / 2, y0: top + (bottom - top - c * H0) / 2, vw: vw, vh: vh };
    return view;
  }
  function draw() {
    var light = theme() === 'light';
    if (!W0) return;
    var L = layout(), W = L.vw, H = L.vh, c = L.c, x0 = L.x0, y0 = L.y0;
    // warehouse floor fills the whole screen: warm concrete, expansion
    // joints, a painted safety line around the room, lamp glow pools
    var fg = ctx.createLinearGradient(0, 0, 0, H);
    fg.addColorStop(0, light ? '#e3d7bf' : '#33241a');
    fg.addColorStop(1, light ? '#c9b48d' : '#241a12');
    ctx.fillStyle = fg;
    ctx.fillRect(0, 0, W, H);
    ctx.strokeStyle = light ? 'rgba(90,74,52,.20)' : 'rgba(0,0,0,.4)';
    ctx.lineWidth = 2;
    var joint = Math.max(90, c * 1.6);
    ctx.beginPath();
    for (var jx = (W / 2) % joint; jx < W; jx += joint) { ctx.moveTo(jx, 0); ctx.lineTo(jx, H); }
    for (var jy = (H / 2) % joint; jy < H; jy += joint) { ctx.moveTo(0, jy); ctx.lineTo(W, jy); }
    ctx.stroke();
    [0.14, 0.86].forEach(function (fx) {
      var gx = W * fx, gy = H * 0.3, gr = Math.max(W, H) * 0.42;
      var glow = ctx.createRadialGradient(gx, gy, 0, gx, gy, gr);
      glow.addColorStop(0, light ? 'rgba(255,233,176,.35)' : 'rgba(255,217,138,.16)');
      glow.addColorStop(1, 'rgba(255,233,176,0)');
      ctx.fillStyle = glow;
      ctx.fillRect(0, 0, W, H);
    });
    // pallet stacks of spare crates wherever the floor has room
    var stack = function (sx, sy, s) {
      ctx.fillStyle = 'rgba(40,24,10,.3)';
      ctx.beginPath(); ctx.ellipse(sx + s / 2, sy + s * 1.98, s * 0.62, s * 0.14, 0, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#8a5a24';
      for (var sl = 0; sl < 3; sl++) ctx.fillRect(sx - s * 0.06, sy + s * 1.86 + sl * s * 0.07, s * 1.12, s * 0.045);
      drawCrate(sx, sy + s * 0.92, s, false, false);
      drawCrate(sx + s * 0.08, sy, s * 0.9, false, false);
    };
    if (x0 > c * 2.2) {
      stack(c * 0.4, y0 + c * 0.3, c * 0.95);
      stack(W - c * 1.35, y0 + c * 0.3, c * 0.95);
    }
    var slackBelow = H - (y0 + c * H0);
    if (slackBelow > c * 3.4) {
      var sy2 = y0 + c * H0 + c * 0.9;
      stack(Math.max(14, x0 - c * 0.2), sy2, c * 0.95);
      stack(Math.min(W - c * 1.1, x0 + c * W0 - c * 0.75), sy2, c * 0.95);
      // painted floor chevrons between the stacks
      ctx.strokeStyle = light ? 'rgba(181,80,47,.5)' : 'rgba(239,91,58,.55)';
      ctx.lineWidth = Math.max(4, c * 0.12); ctx.lineCap = 'round';
      for (var ch = 0; ch < 3; ch++) {
        var cy2 = sy2 + c * (0.35 + ch * 0.55);
        ctx.beginPath();
        ctx.moveTo(W / 2 - c * 0.55, cy2);
        ctx.lineTo(W / 2, cy2 + c * 0.38);
        ctx.lineTo(W / 2 + c * 0.55, cy2);
        ctx.stroke();
      }
    }
    // soft shadow + painted safety line around the room
    ctx.fillStyle = 'rgba(40,24,10,.28)';
    ctx.fillRect(x0 - c * 0.12, y0 - c * 0.04, c * W0 + c * 0.24, c * H0 + c * 0.3);
    ctx.strokeStyle = light ? 'rgba(217,154,31,.75)' : 'rgba(242,181,68,.6)';
    ctx.lineWidth = Math.max(3, c * 0.07);
    ctx.setLineDash([c * 0.42, c * 0.26]);
    ctx.strokeRect(x0 - c * 0.34, y0 - c * 0.34, c * W0 + c * 0.68, c * H0 + c * 0.68);
    ctx.setLineDash([]);
    var pos = function (k) { return { x: x0 + (k % W0) * c, y: y0 + ((k / W0) | 0) * c }; };
    // floor
    floorSet.forEach(function (k) {
      var p = pos(k), alt = ((k % W0) + ((k / W0) | 0)) % 2;
      ctx.fillStyle = light ? (alt ? '#cfc4ae' : '#d9cfba') : (alt ? '#4a3a2c' : '#54422f');
      ctx.fillRect(p.x, p.y, c + 0.5, c + 0.5);
      ctx.strokeStyle = light ? 'rgba(90,74,52,.28)' : 'rgba(0,0,0,.35)';
      ctx.lineWidth = Math.max(1, c * 0.02);
      ctx.strokeRect(p.x + 0.5, p.y + 0.5, c - 1, c - 1);
    });
    // target spots: amber ring + cross
    goals.forEach(function (g) {
      var p = pos(g), cx = p.x + c / 2, cy = p.y + c / 2;
      ctx.strokeStyle = '#f2b544'; ctx.lineWidth = c * 0.07;
      ctx.beginPath(); ctx.arc(cx, cy, c * 0.32, 0, Math.PI * 2); ctx.stroke();
      ctx.lineCap = 'round';
      ctx.beginPath();
      ctx.moveTo(cx - c * 0.16, cy - c * 0.16); ctx.lineTo(cx + c * 0.16, cy + c * 0.16);
      ctx.moveTo(cx + c * 0.16, cy - c * 0.16); ctx.lineTo(cx - c * 0.16, cy + c * 0.16);
      ctx.stroke();
    });
    // hint ghost: dashed stand tile + arrow on the crate
    if (hintMark) {
      var standK = hintMark.crate - hintMark.push[1] * W0 - hintMark.push[0];
      var sp = pos(standK);
      ctx.save();
      ctx.strokeStyle = '#2ea8a0'; ctx.lineWidth = c * 0.06; ctx.setLineDash([c * 0.14, c * 0.1]);
      ctx.strokeRect(sp.x + c * 0.08, sp.y + c * 0.08, c * 0.84, c * 0.84);
      ctx.restore();
    }
    // walls: bricks, only where they touch the room
    walls.forEach(function (k) {
      var x = k % W0, y = (k / W0) | 0, near = false;
      for (var dy = -1; dy <= 1 && !near; dy++) for (var dx = -1; dx <= 1; dx++) {
        if (floorSet.has((y + dy) * W0 + x + dx) && x + dx >= 0 && x + dx < W0) { near = true; break; }
      }
      if (!near) return;
      var p = pos(k);
      ctx.fillStyle = light ? '#7a4a38' : '#5a3a2a';
      ctx.fillRect(p.x, p.y, c + 0.5, c + 0.5);
      var bh = c / 3;
      for (var r = 0; r < 3; r++) for (var b = -1; b < 2; b++) {
        var bx = p.x + b * c / 2 + (r % 2 ? c / 4 : 0), by = p.y + r * bh;
        var tone = ((x * 7 + y * 13 + r * 3 + b * 5) % 4) * 0.05;
        ctx.fillStyle = 'rgba(' + (154 + tone * 300 | 0) + ',' + (79 + tone * 160 | 0) + ',53,1)';
        var rx = Math.max(p.x, bx + 1), rw = Math.min(p.x + c - 1, bx + c / 2 - 1) - rx;
        if (rw > 0) ctx.fillRect(rx, by + 1, rw, bh - 2);
      }
      ctx.fillStyle = 'rgba(255,220,190,.14)';
      ctx.fillRect(p.x, p.y, c, Math.max(2, c * 0.04));
      if (floorSet.has(k + W0)) { ctx.fillStyle = 'rgba(0,0,0,.30)'; ctx.fillRect(p.x, p.y + c, c, c * 0.12); }
    });
    var t = anim ? Math.min(1, anim.t) : 1;
    var ease = t * t * (3 - 2 * t);
    var items = [];
    boxes.forEach(function (b) {
      var p = pos(b);
      if (anim && anim.boxTo === b) { var a = pos(anim.boxFrom); p = { x: a.x + (p.x - a.x) * ease, y: a.y + (p.y - a.y) * ease }; }
      items.push({ y: p.y, f: function () { drawCrate(p.x, p.y, c, goals.has(b) && t >= 1, MODES[mode].warn && deadSet.has(b)); } });
    });
    var pp = pos(player);
    if (anim) { var a2 = pos(anim.from); pp = { x: a2.x + (pp.x - a2.x) * ease, y: a2.y + (pp.y - a2.y) * ease }; }
    items.push({ y: pp.y + 0.1, f: function () { drawWorker(pp.x, pp.y, c); } });
    items.sort(function (a, b) { return a.y - b.y; }).forEach(function (i) { i.f(); });
    // hint arrow over the crate to push
    if (hintMark) {
      var hp = pos(hintMark.crate), hx = hp.x + c / 2, hy = hp.y + c / 2;
      var dx2 = hintMark.push[0], dy2 = hintMark.push[1];
      ctx.save();
      ctx.strokeStyle = '#2ea8a0'; ctx.fillStyle = '#2ea8a0'; ctx.lineWidth = c * 0.09; ctx.lineCap = 'round';
      ctx.beginPath();
      ctx.moveTo(hx - dx2 * c * 0.28, hy - dy2 * c * 0.28);
      ctx.lineTo(hx + dx2 * c * 0.30, hy + dy2 * c * 0.30);
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(hx + dx2 * c * 0.46, hy + dy2 * c * 0.46);
      ctx.lineTo(hx + dx2 * c * 0.22 - dy2 * c * 0.16, hy + dy2 * c * 0.22 + dx2 * c * 0.16);
      ctx.lineTo(hx + dx2 * c * 0.22 + dy2 * c * 0.16, hy + dy2 * c * 0.22 - dx2 * c * 0.16);
      ctx.closePath(); ctx.fill();
      ctx.restore();
    }
    // particles
    particles.forEach(function (pt) {
      ctx.globalAlpha = Math.max(0, 1 - pt.t / pt.life);
      ctx.fillStyle = pt.col;
      ctx.beginPath(); ctx.arc(pt.x, pt.y, c * 0.07, 0, Math.PI * 2); ctx.fill();
    });
    ctx.globalAlpha = 1;
  }
  function drawCrate(x, y, s, onGoal, dead) {
    var m = s * 0.07;
    ctx.fillStyle = 'rgba(0,0,0,.32)';
    ctx.beginPath(); ctx.ellipse(x + s / 2, y + s * 0.93, s * 0.42, s * 0.11, 0, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = onGoal ? '#c98d3c' : '#b8813f';
    roundRect(x + m, y + m, s - 2 * m, s - 2 * m, s * 0.09); ctx.fill();
    ctx.strokeStyle = 'rgba(122,74,30,.55)'; ctx.lineWidth = Math.max(1.5, s * 0.035);
    [0.36, 0.64].forEach(function (f) {
      ctx.beginPath(); ctx.moveTo(x + m, y + s * f); ctx.lineTo(x + s - m, y + s * f); ctx.stroke();
    });
    ctx.strokeStyle = '#5a3412'; ctx.lineWidth = Math.max(2, s * 0.07);
    roundRect(x + m * 1.4, y + m * 1.4, s - 2.8 * m, s - 2.8 * m, s * 0.07); ctx.stroke();
    ctx.lineWidth = Math.max(2, s * 0.06); ctx.lineCap = 'round';
    ctx.beginPath();
    ctx.moveTo(x + s * 0.2, y + s * 0.2); ctx.lineTo(x + s * 0.8, y + s * 0.8);
    ctx.moveTo(x + s * 0.8, y + s * 0.2); ctx.lineTo(x + s * 0.2, y + s * 0.8);
    ctx.stroke();
    ctx.fillStyle = 'rgba(255,240,210,.20)';
    ctx.fillRect(x + m * 2, y + m * 2, s - m * 4, s * 0.06);
    ctx.fillStyle = '#3a2410';
    [[0.17, 0.17], [0.83, 0.17], [0.17, 0.83], [0.83, 0.83]].forEach(function (pt) {
      ctx.beginPath(); ctx.arc(x + s * pt[0], y + s * pt[1], s * 0.028, 0, Math.PI * 2); ctx.fill();
    });
    if (onGoal) {
      ctx.fillStyle = 'rgba(46,168,160,.26)';
      roundRect(x + m, y + m, s - 2 * m, s - 2 * m, s * 0.09); ctx.fill();
      badge(x + s * 0.82, y + s * 0.18, s * 0.17, '#2ea8a0', '✓');
    }
    if (dead) badge(x + s * 0.82, y + s * 0.18, s * 0.17, '#d0302a', '✕');
  }
  function badge(cx, cy, r, col, ch) {
    ctx.fillStyle = col;
    ctx.beginPath(); ctx.arc(cx, cy, r, 0, Math.PI * 2); ctx.fill();
    ctx.strokeStyle = '#fff'; ctx.lineWidth = r * 0.22; ctx.stroke();
    ctx.fillStyle = '#fff';
    ctx.font = '900 ' + (r * 1.25) + 'px system-ui, sans-serif';
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    ctx.fillText(ch, cx, cy + r * 0.06);
  }
  function drawWorker(x, y, s) {
    var cx = x + s / 2, cy = y + s / 2, r = s * 0.31;
    var bob = anim && !reduced ? Math.sin(Math.min(1, anim.t) * Math.PI) * s * 0.045 : 0;
    ctx.fillStyle = 'rgba(0,0,0,.32)';
    ctx.beginPath(); ctx.ellipse(cx, cy + r * 1.05, r * 0.95, r * 0.32, 0, 0, Math.PI * 2); ctx.fill();
    // overalls body
    ctx.fillStyle = '#2f6db5';
    ctx.beginPath(); ctx.arc(cx, cy + r * 0.3 - bob, r, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = 'rgba(255,255,255,.16)';
    ctx.beginPath(); ctx.arc(cx - r * 0.35, cy - bob, r * 0.42, 0, Math.PI * 2); ctx.fill();
    // coral scarf
    ctx.fillStyle = '#ef5b3a';
    ctx.beginPath(); ctx.ellipse(cx, cy - r * 0.18 - bob, r * 0.72, r * 0.3, 0, 0, Math.PI * 2); ctx.fill();
    ctx.beginPath();
    ctx.moveTo(cx + r * 0.4, cy - r * 0.1 - bob);
    ctx.lineTo(cx + r * 0.95, cy + r * 0.55 - bob);
    ctx.lineTo(cx + r * 0.45, cy + r * 0.62 - bob);
    ctx.closePath(); ctx.fill();
    // head + amber hard hat
    var hx = cx + facing[0] * r * 0.22, hy = cy - r * 0.48 + facing[1] * r * 0.16 - bob;
    ctx.fillStyle = '#f1c9a5';
    ctx.beginPath(); ctx.arc(hx, hy, r * 0.62, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#f2b544';
    ctx.beginPath(); ctx.arc(hx - facing[0] * r * 0.06, hy - r * 0.22, r * 0.6, Math.PI, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#d99a1f';
    ctx.beginPath();
    ctx.ellipse(hx + facing[0] * r * 0.3, hy - r * 0.2 + facing[1] * r * 0.18, r * 0.48, r * 0.17, Math.atan2(facing[1], facing[0]), 0, Math.PI * 2);
    ctx.fill();
    if (facing[1] >= 0) {
      ctx.fillStyle = '#2a2018';
      ctx.beginPath();
      ctx.arc(hx - r * 0.2 + facing[0] * r * 0.14, hy + r * 0.14, r * 0.075, 0, Math.PI * 2);
      ctx.arc(hx + r * 0.2 + facing[0] * r * 0.14, hy + r * 0.14, r * 0.075, 0, Math.PI * 2);
      ctx.fill();
    }
  }
  function roundRect(x, y, w, h, r) {
    ctx.beginPath();
    ctx.moveTo(x + r, y);
    ctx.arcTo(x + w, y, x + w, y + h, r);
    ctx.arcTo(x + w, y + h, x, y + h, r);
    ctx.arcTo(x, y + h, x, y, r);
    ctx.arcTo(x, y, x + w, y, r);
    ctx.closePath();
  }

  // ---- HUD / screens ----
  function setMessage(t) { $('message').textContent = t; }
  function setHudVisible(v) {
    $('hud-mode').classList.toggle('hidden', !v);
    $('scoreboard').classList.toggle('hidden', !v);
    $('btn-pause').classList.toggle('hidden', !v);
  }
  function updateHud() {
    if (!W0) return;
    $('hud-mode-name').textContent = endless ? 'Endless ∞' : MODES[mode].label;
    $('hud-mode-sub').textContent = endless
      ? 'Room ' + roomNo + ' · swipe, or tap a tile'
      : 'Level ' + (idx + 1) + ' of ' + LEVELS.length + ' · swipe, or tap a tile';
    $('sb-pushes').textContent = pushes;
    $('sb-target').textContent = onTarget() + '/' + goals.size;
    $('hud-level').textContent = endless
      ? '∞ Room ' + roomNo + ' · Score ' + endlessScore.toLocaleString('en')
      : 'Level ' + (idx + 1) + ' of ' + LEVELS.length + ' · ' + MODES[mode].label;
    $('hud-pushes').textContent = pushes + ' pushes · ' + (endless ? 'target ' : 'par ') + curPar + ' · ' + moves + ' moves';
    $('hud-target').textContent = onTarget() + '/' + goals.size + ' on target';
    $('btn-prev').disabled = endless || idx === 0;
    $('btn-next').disabled = endless || idx >= Math.min(LEVELS.length - 1, store.get('max', 0));
    $('btn-undo').disabled = !history.length || done;
    $('btn-undo').textContent = undosLeft === Infinity ? 'Undo' : 'Undo (' + undosLeft + ')';
    $('btn-hint').disabled = done || hintsLeft <= 0;
    $('btn-hint').textContent = hintsLeft === Infinity ? 'Hint' : 'Hint (' + hintsLeft + ')';
    $('btn-restart').disabled = done || moves === 0;
  }
  function refreshStart() {
    var cleared = Object.keys(store.get('best', {})).length;
    var cur = Math.min(LEVELS.length - 1, store.get('cur', 0));
    var bs = store.get('bestScore', {});
    var bits = ['Level ' + (cur + 1) + ' of ' + LEVELS.length, cleared + ' cleared'];
    ['gentle', 'classic', 'expert'].forEach(function (m) {
      if (bs[m]) bits.push(MODES[m].label + ' best ' + bs[m].toLocaleString('en'));
    });
    if (store.get('endlessBest', 0)) {
      bits.push('Endless ∞ best ' + store.get('endlessBest', 0).toLocaleString('en') +
        ' (' + store.get('endlessBestRooms', 0) + ' rooms)');
    }
    $('btn-endless').textContent = store.get('endlessBest', 0)
      ? 'Play ∞ · best ' + store.get('endlessBest', 0).toLocaleString('en') : 'Play ∞';
    $('record').textContent = bits.join(' · ');
    var sel = $('level-select'), max = Math.min(LEVELS.length - 1, store.get('max', 0));
    sel.innerHTML = '';
    for (var i = 0; i <= max; i++) {
      var o = document.createElement('option');
      o.value = i; o.textContent = 'Level ' + (i + 1) + (store.get('best', {})[i] !== undefined ? ' ✓' : '');
      sel.appendChild(o);
    }
    sel.value = cur;
  }
  function startGame(m) {
    endless = false;
    mode = m; store.set('mode', m);
    store.set('played', store.get('played', 0) + 1);
    playing = true; paused = false;
    $('start').classList.add('hidden');
    setHudVisible(true);
    $('stage').classList.remove('hidden');
    hideOverlay();
    load(parseInt($('level-select').value, 10) || 0);
    resize();
  }
  function startEndless() {
    endless = true; mode = 'endless'; store.set('mode', 'endless');
    store.set('played', store.get('played', 0) + 1);
    roomNo = 1; endlessScore = 0;
    runSeed = (Date.now() ^ Math.floor(Math.random() * 0xffffffff)) >>> 0;
    playing = true; paused = false;
    $('start').classList.add('hidden');
    setHudVisible(true);
    $('stage').classList.remove('hidden');
    hideOverlay();
    nextEndlessRoom();
    resize();
    setMessage('∞ Endless: clear the room, the next one is generated fresh.');
  }
  function toMenu() {
    playing = false; paused = false; held = null;
    hideOverlay();
    setHudVisible(false);
    $('stage').classList.add('hidden');
    $('start').classList.remove('hidden');
    refreshStart();
  }
  var ovPrimaryFn = null, ovSecondaryFn = null, ovTertiaryFn = null;
  function showOverlay(title, text, primary, primaryFn, secondary, secondaryFn, tertiary, tertiaryFn) {
    $('ov-title').textContent = endless ? 'Endless ∞ · Room ' + roomNo : MODES[mode].label + ' · Level ' + (idx + 1);
    $('ov-name').textContent = title;
    $('ov-text').textContent = text;
    $('ov-primary').textContent = primary; ovPrimaryFn = primaryFn;
    $('ov-secondary').textContent = secondary; ovSecondaryFn = secondaryFn;
    if (tertiary) { $('ov-tertiary').textContent = tertiary; $('ov-tertiary').classList.remove('hidden'); ovTertiaryFn = tertiaryFn; }
    else $('ov-tertiary').classList.add('hidden');
    $('overlay').classList.remove('hidden');
    $('ov-primary').focus();
  }
  function hideOverlay() { $('overlay').classList.add('hidden'); }
  function pauseGame() {
    if (!playing || done || paused) return;
    paused = true; held = null;
    showOverlay('Paused',
      (endless ? '∞ Room ' + roomNo + ' · run score ' + endlessScore.toLocaleString('en')
               : 'Level ' + (idx + 1)) +
      ' · ' + pushes + ' pushes (' + (endless ? 'target ' : 'par ') + curPar + ') · ' + onTarget() + '/' + goals.size + ' crates on target.',
      'Resume', function () { paused = false; hideOverlay(); },
      'Main menu', toMenu,
      endless ? 'Restart room' : 'Restart level',
      function () { paused = false; hideOverlay(); loadCurrent(); });
  }

  // ---- input ----
  var KEYS = {
    ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1],
    KeyA: [-1, 0], KeyD: [1, 0], KeyW: [0, -1], KeyS: [0, 1]
  };
  document.addEventListener('keydown', function (e) {
    if (e.code === 'Escape' && fsElement()) return; // Esc exits fullscreen, no pause
    if (!playing) return;
    if (e.code === 'Escape' || e.code === 'KeyP') {
      if (paused) { paused = false; hideOverlay(); } else pauseGame();
      return;
    }
    if (paused || done) return;
    if (KEYS[e.code]) {
      e.preventDefault();
      if (!e.repeat) { path = []; queued = KEYS[e.code]; held = KEYS[e.code]; repT = 0.24; }
    } else if (e.code === 'KeyZ' || e.code === 'Backspace') { e.preventDefault(); undo(); }
    else if (e.code === 'KeyR') loadCurrent();
    else if (e.code === 'KeyH') useHint();
  });
  document.addEventListener('keyup', function (e) {
    if (KEYS[e.code] && held === KEYS[e.code]) held = null;
  });
  var swipe = null;
  canvas.addEventListener('pointerdown', function (e) {
    swipe = { x: e.clientX, y: e.clientY };
    canvas.setPointerCapture && e.pointerId !== undefined && canvas.setPointerCapture(e.pointerId);
  });
  canvas.addEventListener('pointerup', function (e) {
    if (!swipe || done || paused || !playing) { swipe = null; return; }
    var dx = e.clientX - swipe.x, dy = e.clientY - swipe.y; swipe = null;
    if (Math.hypot(dx, dy) > 24) {
      queued = Math.abs(dx) > Math.abs(dy) ? [Math.sign(dx), 0] : [0, Math.sign(dy)];
      path = []; return;
    }
    var L = layout();
    var x = Math.floor((e.clientX - L.x0) / L.c), y = Math.floor((e.clientY - L.y0) / L.c);
    if (x < 0 || y < 0 || x >= W0 || y >= H0) return;
    var k = y * W0 + x, px = player % W0, py = (player / W0) | 0;
    if (boxes.has(k) && Math.abs(x - px) + Math.abs(y - py) === 1) { queued = [x - px, y - py]; path = []; return; }
    if (!walls.has(k) && !boxes.has(k)) walkTo(k);
  });
  $('btn-gentle').addEventListener('click', function () { startGame('gentle'); });
  $('btn-classic').addEventListener('click', function () { startGame('classic'); });
  $('btn-expert').addEventListener('click', function () { startGame('expert'); });
  $('btn-endless').addEventListener('click', startEndless);
  $('btn-undo').addEventListener('click', undo);
  $('btn-hint').addEventListener('click', useHint);
  $('btn-restart').addEventListener('click', function () { if (!done) loadCurrent(); });
  $('btn-prev').addEventListener('click', function () { if (idx > 0) load(idx - 1); });
  $('btn-next').addEventListener('click', function () { if (idx < LEVELS.length - 1) load(idx + 1); });
  $('btn-pause').addEventListener('click', pauseGame);
  var btnFs = $('btn-fullscreen');
  function fsElement() { return document.fullscreenElement || document.webkitFullscreenElement || null; }
  function fsSupported() {
    var el = document.documentElement;
    return !!((document.fullscreenEnabled || document.webkitFullscreenEnabled) &&
              (el.requestFullscreen || el.webkitRequestFullscreen));
  }
  function syncFs() { btnFs.setAttribute('aria-label', fsElement() ? 'Exit fullscreen' : 'Enter fullscreen'); }
  if (!fsSupported()) btnFs.classList.add('hidden');
  document.addEventListener('fullscreenchange', syncFs);
  document.addEventListener('webkitfullscreenchange', syncFs);
  btnFs.addEventListener('click', function (e) {
    e.currentTarget.blur();
    try {
      var pr;
      if (fsElement()) pr = document.exitFullscreen ? document.exitFullscreen() : document.webkitExitFullscreen();
      else {
        var el = document.documentElement;
        pr = el.requestFullscreen ? el.requestFullscreen() : el.webkitRequestFullscreen();
      }
      if (pr && pr.catch) pr.catch(function () { btnFs.classList.add('hidden'); });
    } catch (err) { btnFs.classList.add('hidden'); }
  });
  [$('btn-pause'), btnFs].forEach(function (b) {
    b.addEventListener('pointerdown', function (e) { e.stopPropagation(); });
  });
  $('ov-primary').addEventListener('click', function () { if (ovPrimaryFn) ovPrimaryFn(); });
  $('ov-secondary').addEventListener('click', function () { if (ovSecondaryFn) ovSecondaryFn(); });
  $('ov-tertiary').addEventListener('click', function () { if (ovTertiaryFn) ovTertiaryFn(); });
  function refreshSound() {
    $('btn-sound').setAttribute('aria-pressed', String(!muted));
    $('btn-sound').setAttribute('aria-label', muted ? 'Sound off' : 'Sound on');
  }
  $('btn-sound').addEventListener('click', function () {
    muted = !muted; store.set('muted', muted); refreshSound();
    if (!muted) sfx.hint();
  });
  document.addEventListener('visibilitychange', function () {
    if (document.hidden && playing && !done && !paused) pauseGame();
  });
  window.addEventListener('resize', resize);
  window.addEventListener('pewplay-theme', draw);

  // ---- main loop ----
  var last = 0;
  function frame(ts) {
    requestAnimationFrame(frame);
    var dt = Math.min(0.05, last ? (ts - last) / 1000 : 0.016);
    last = ts;
    if (playing && !paused) {
      if (anim) {
        anim.t += dt * (reduced ? 40 : 11);
        if (anim.t >= 1) { anim = null; if (solved() && !done) win(); }
      } else if (!done) {
        if (queued) { var q = queued; queued = null; step(q[0], q[1]); }
        else if (path.length) { var s = path.shift(); step(s[0], s[1]); }
        else if (held) { repT -= dt; if (repT <= 0) { repT = 0.1; step(held[0], held[1]); } }
      }
      particles = particles.filter(function (pt) {
        pt.t += dt; pt.x += pt.vx * dt; pt.y += pt.vy * dt; pt.vy += 620 * dt;
        return pt.t < pt.life;
      });
      draw();
    }
  }
  refreshSound();
  refreshStart();
  load(Math.min(LEVELS.length - 1, store.get('cur', 0)));
  resize();
  requestAnimationFrame(frame);

  // small hook for the headless checks (state only, no cheats in the UI)
  window.__boxPusher = {
    state: function () {
      return {
        idx: idx, mode: mode, moves: moves, pushes: pushes, done: done, paused: paused,
        player: player, boxes: Array.from(boxes), onTarget: onTarget(),
        hintsLeft: hintsLeft, undosLeft: undosLeft, dead: Array.from(deadSet),
        endless: endless, roomNo: roomNo, endlessScore: endlessScore, par: curPar,
        rows: curRows, solution: curSolution,
        hint: hintMark ? { walk: hintMark.walk.length, push: hintMark.push } : null
      };
    },
    solveHint: solveHint,
    load: load,
    generateRoom: generateRoom,
    startEndless: startEndless
  };
})();
