// Every order once: a ring of bells, the orders of four as the corners of a solid, and 360 leads on their circles.
import { $, audio, clamp, ease, hint, mix, past, seg, sound, still, used } from "./engine.js";

const NIGHT = "#1C1712";
const INK = "#F1E7D2";
const BRASS = "#E3A53F";
const RED = "#FF5D3A";
const BLUE = "#8FC3CB";
const DIM = "#7C705C";
const FELL = "Fell, serif";

// ── Rows ─────────────────────────────────────────────────────────────────────────────────────
/** The next row, when the bells at the named places stay and the others change in pairs. */
const change = (row, stay) => {
  const r = [...row];
  for (let i = 0; i < r.length - 1; i++) {
    if (stay.includes(i + 1)) continue;
    [r[i], r[i + 1]] = [r[i + 1], r[i]];
    i++;
  }
  return r;
};
const HUNT = [[3], [1], [7], [1], [7], [1], [7], [1], [7], [1], [7], [1]];
const END = { P: [[7], [1]], B: [[3], [1]], S: [[3], [1, 2, 3]] };
/** The calls of one full peal, found by the search and joined by two singles. */
const PEAL =
  "PBBPPPPBBPPPBPPPPBBPBBPPBPPBBPPPPBBPPBBPPPPBPBPPPPBPPPPBPBPBBPPPPBBPBPPPBPPBPBBPPPBPBPPBPPPPBPPPPBPPPBPPBPPPPBBPPPBBPPBBPPPBPPBPBBPPPBPPPPBPBBPBPBBPPPBPPPBPPBPBBPPPPBBPBBPBPBPBBPPPPBPPPPBPBPBBPBPBPPPBPPBBPPBBPPPPBPBPBPPPPBPBBPPBBPBBPBPPPPBPPPBPPPPBBPPPPBBPPPPBPBPPPPBPPPPBPPPBPPBPPPPBPPBPPBPPPPBPPPPBPPPPBPBBPPPPBPPPPBBPPPBPBBPPBPPPPBBPBPPPPBPPBPPBBPPBBPPPSBBS";
const ROUNDS = [1, 2, 3, 4, 5, 6, 7];
const peal = () => {
  const rows = [ROUNDS];
  for (const c of PEAL) for (const s of [...HUNT, ...END[c]]) rows.push(change(rows.at(-1), s));
  return rows;
};
const LEAD = [...HUNT, ...END.P].reduce((l, s) => [...l, change(l.at(-1), s)], [ROUNDS]);
const inversions = (row) => {
  const l = [];
  for (let i = 0; i < row.length; i++) for (let j = i + 1; j < row.length; j++) if (row[i] > row[j]) l.push([i, j]);
  return l;
};
const orders = (n) => (n ? orders(n - 1).flatMap((r) => [...Array(n).keys()].map((k) => [...r.slice(0, n - 1 - k), n, ...r.slice(n - 1 - k)])) : [[]]);

// ── The 360 leads: how a plain lead and a bob carry one beginning to the next ────────────────
const leads = () => {
  const ends = ["P", "B"].map((c) => [...HUNT, ...END[c]].reduce(change, ROUNDS));
  const all = [ROUNDS];
  const name = new Map([[ROUNDS.join(""), 0]]);
  const to = [[], []];
  for (let i = 0; i < all.length; i++)
    ends.forEach((e, k) => {
      const h = e.map((b) => all[i][b - 1]);
      const s = h.join("");
      if (!name.has(s)) name.set(s, all.push(h) - 1);
      to[k][i] = name.get(s);
    });
  const back = [];
  to[1].forEach((h, g) => (back[h] = g));
  const room = Array(360).fill(-1);
  let n = 0;
  for (let i = 0; i < 360; i++) {
    if (room[i] >= 0) continue;
    for (let g = i; room[g] < 0; g = back[to[0][g]]) room[g] = n;
    n++;
  }
  return { to, room, name };
};
/** The choice that leaves one circle of 357 and one of 3, from which PEAL is made: only here do two singles join them as told. */
const BEST = [..."010010100011101110000000000001001010000000011000000001001011110101011110"].map(Number);
/** The row at which the small circle begins, so that backwards it follows on the first single. */
const SMALL = "1235476";

const circles = (next) => {
  const seen = new Uint8Array(next.length);
  const out = [];
  for (let i = 0; i < next.length; i++) {
    if (seen[i]) continue;
    const c = [];
    for (let g = i; !seen[g]; g = next[g]) {
      seen[g] = 1;
      c.push(g);
    }
    out.push(c);
  }
  return out;
};
/** A place for every point, circle by circle; a small circle may lie within a large one. Fits a disc of radius 1. */
const settle = (rings, old) => {
  // Beside a very large circle a small one is drawn larger than it is.
  const least = Math.max(0.75, (0.07 * Math.max(...rings.map((c) => c.length))) / (2 * Math.PI));
  const list = rings.map((c) => ({ c, r: c.length === 1 ? 0.35 : Math.max(least, c.length / (2 * Math.PI)) })).sort((a, b) => b.r - a.r);
  const m = 0.95;
  const done = [];
  for (const q of list) {
    let d = 0;
    let a = 0;
    for (;;) {
      q.x = d * Math.cos(a);
      q.y = d * Math.sin(a);
      if (done.every((o) => {
        const e = Math.hypot(o.x - q.x, o.y - q.y);
        return e >= o.r + q.r + m || e <= Math.abs(o.r - q.r) - m;
      })) break;
      a += 0.7 / Math.max(0.7, d);
      if (a > 2 * Math.PI) {
        a = 0;
        d += 0.7;
      }
    }
    done.push(q);
  }
  const R = Math.max(...done.map((q) => Math.hypot(q.x, q.y) + q.r)) + 0.5;
  const at = [];
  for (const q of done) {
    // The circle is turned so that its points have the shortest way from where they were.
    let [s, t] = [0, 0];
    if (old) q.c.forEach((g, k) => {
      const w = Math.atan2(old[g][1] - q.y / R, old[g][0] - q.x / R) - (k * 2 * Math.PI) / q.c.length;
      s += Math.sin(w);
      t += Math.cos(w);
    });
    const w0 = old ? Math.atan2(s, t) : -Math.PI / 2;
    q.c.forEach((g, k) => {
      const w = w0 + (k * 2 * Math.PI) / q.c.length;
      at[g] = q.c.length === 1 ? [q.x / R, q.y / R] : [(q.x + q.r * Math.cos(w)) / R, (q.y + q.r * Math.sin(w)) / R];
    });
  }
  return { at, unit: 1 / R };
};

// ── The solid of 24 orders ───────────────────────────────────────────────────────────────────
const FOUR = orders(4).map((r) => r.join(""));
/** A corner has for its coordinates the places of the four bells; seen from (1, 1, 1, 1) that is a solid in space. */
const corner = (s) => {
  const p = [1, 2, 3, 4].map((b) => s.indexOf(b) - 1.5);
  return [(p[0] - p[1]) / Math.SQRT2, (p[0] + p[1] - 2 * p[2]) / Math.sqrt(6), (p[0] + p[1] + p[2] - 3 * p[3]) / Math.sqrt(12)];
};
const swap = (s, k) => s.slice(0, k) + s[k + 1] + s[k] + s.slice(k + 2);
const weave = (n) => {
  if (n === 1) return ["1"];
  const old = weave(n - 1);
  return old.flatMap((r, i) => {
    const l = [...Array(n).keys()].map((k) => r.slice(0, n - 1 - k) + n + r.slice(n - 1 - k));
    return i % 2 ? l.reverse() : l;
  });
};
const WALK = [...weave(4), "1234"];
const ROOMS = ["1234", "1324", "1342"].reduce((l, s) => {
  if (l.some((r) => r.includes(s))) return l;
  const r = [s];
  for (let i = 0; i < 8; i++) r.push(i % 2 ? swap(r[i], 1) : swap(swap(r[i], 0), 2));
  return [...l, r];
}, []);
for (const s of FOUR)
  if (!ROOMS.some((r) => r.includes(s))) {
    const r = [s];
    for (let i = 0; i < 8; i++) r.push(i % 2 ? swap(r[i], 1) : swap(swap(r[i], 0), 2));
    ROOMS.push(r);
  }

// ── Sound: seven bells, each with the partials of a bell ─────────────────────────────────────
const SCALE = [11, 9, 7, 5, 4, 2, 0];
let struck = null;
const cast = (c) =>
  (struck ??= SCALE.map((semi) => {
    const f = 392 * 2 ** (semi / 12);
    const sr = c.sampleRate;
    const L = 2.4;
    const b = c.createBuffer(1, sr * L, sr);
    const d = b.getChannelData(0);
    for (const [k, v, fall] of [[0.5, 0.3, 1.1], [1, 0.42, 1.9], [1.2, 0.36, 2.3], [1.5, 0.12, 3.4], [2, 0.5, 3.1], [2.52, 0.12, 5], [3, 0.18, 5.4], [4.1, 0.1, 8]])
      for (let i = 0; i < d.length; i++) d[i] += v * Math.sin((2 * Math.PI * f * k * i) / sr) * Math.exp((-i / sr) * fall);
    for (let i = 0; i < d.length; i++) d[i] *= Math.min(1, i / 60) * Math.min(1, (d.length - i) / 2000);
    return b;
  }));
let out = null;

export default {
  setup() {
    const o = this;
    const cv = o.cv;
    o.rows = peal();
    o.leads = leads();
    Object.assign(o, { yaw: 0.5, tilt: 0.35, trail: ["1234"], five: [2, 4, 1, 5, 3], loud: false, n: 13, place: -1, beat: 0, hit: Array(8).fill(-9), hearing: false });
    o.twelve = { next: [3, 4, 8, 7, 9, 5, 2, 10, 6, 1, 11, 0], pick: -1 };
    o.calls = Array(72).fill(0);
    const wheel = () => {
      o.next = o.leads.room.map((q, g) => o.leads.to[o.calls[q]][g]);
      o.rings = circles(o.next);
      Object.assign(o, settle(o.rings, o.pos));
      o.pos ??= o.at.map((q) => [...q]);
    };
    o.wheel = wheel;
    wheel();
    const small = () => {
      const t = o.twelve;
      t.rings = circles(t.next);
      Object.assign(t, settle(t.rings, t.pos));
      t.pos ??= t.at.map((q) => [...q]);
    };
    small();

    const hush = () => {
      o.loud = false;
      o.hearing = false;
      out?.gain.setTargetAtTime(0, audio().currentTime, 0.15);
    };
    sound.stop = () => out && hush();
    const ring = (from) => {
      const c = audio();
      out ??= (() => {
        const v = c.createGain();
        v.connect(c.destination);
        return v;
      })();
      out.gain.cancelScheduledValues(c.currentTime);
      out.gain.setValueAtTime(0.3, c.currentTime);
      cast(c);
      Object.assign(o, { loud: true, n: from, place: -1, beat: 0 });
    };
    const walk = (k) => () => {
      if (o.trail.closed) o.trail = ["1234"];
      const s = swap(o.trail.at(-1), k);
      if (s === "1234" && o.trail.length === 24) {
        o.trail.push(s);
        o.trail.closed = true;
      } else if (o.trail.includes(s)) o.twice = { s, t: performance.now() };
      else o.trail.push(s);
      used.walk = 1;
    };
    const act = {
      ring: () => ring(0),
      hush,
      x1: walk(0),
      x2: walk(1),
      x3: walk(2),
      again: () => (o.trail = ["1234"]),
      allp: () => set(Array(72).fill(0)),
      allb: () => set(Array(72).fill(1)),
      flip: () => turn(Math.floor(Math.random() * 72)),
      seek: () => (o.seeking = { t: 0, since: 0, tries: 0 }),
      ringend: () => {
        if (o.hearing) return hush();
        ring(5040 - 42);
        o.hearing = true;
      },
    };
    const set = (calls) => {
      o.seeking = null;
      o.calls = calls;
      wheel();
    };
    const turn = (q) => {
      o.seeking = null;
      o.calls[q] ^= 1;
      o.last = { q, t: performance.now() };
      wheel();
    };
    o.set = set;
    for (const [k, f] of Object.entries(act)) $(`[data-do=${k}]`, o.el).onclick = f;

    const at = (e) => {
      const b = cv.getBoundingClientRect();
      return [e.clientX - b.left, e.clientY - b.top];
    };
    const near = (q, places, d) => {
      let best = -1;
      places?.forEach((p, i) => {
        const e = Math.hypot(p[0] - q[0], p[1] - q[1]);
        if (e < d) [best, d] = [i, e];
      });
      return best;
    };
    let held = null;
    cv.onpointerdown = (e) => {
      const k = Math.round(o.p);
      const q = at(e);
      if (k === 1 || (k === 4 && o.solidOn > 0.5)) {
        held = { q, yaw: o.yaw, tilt: o.tilt };
        o.turned = 1;
        used.solid = 1;
        cv.setPointerCapture(e.pointerId);
        e.preventDefault();
      } else if (k === 2) {
        const i = near(q, o.gaps, 60);
        if (i < 0) return;
        [o.five[i], o.five[i + 1]] = [o.five[i + 1], o.five[i]];
        used.pair = 1;
      } else if (k === 3) {
        const t = o.twelve;
        const i = near(q, t.px, 34);
        if (i < 0 || i === t.pick) {
          t.pick = -1;
          return;
        }
        if (t.pick < 0) {
          t.pick = i;
          return;
        }
        [t.next[i], t.next[t.pick]] = [t.next[t.pick], t.next[i]];
        t.pick = -1;
        used.twelve = 1;
        small();
      } else if (k >= 5 && !o.hearing) {
        const i = near(q, o.px, 26);
        if (i < 0) return;
        used.wheel = 1;
        turn(o.leads.room[i]);
      }
    };
    cv.onpointermove = (e) => {
      const q = at(e);
      const k = Math.round(o.p);
      if (held) {
        o.yaw = held.yaw + (q[0] - held.q[0]) * 0.008;
        o.tilt = clamp(held.tilt + (q[1] - held.q[1]) * 0.006, -1.3, 1.3);
        return;
      }
      o.over = k >= 5 && e.pointerType === "mouse" ? near(q, o.px, 26) : -1;
      cv.style.cursor = k === 1 || (k === 4 && o.solidOn > 0.5) ? "grab" : (k === 2 && near(q, o.gaps, 60) >= 0) || (k === 3 && near(q, o.twelve.px, 34) >= 0) || o.over >= 0 ? "pointer" : "";
    };
    cv.onpointerleave = () => (o.over = -1);
    cv.onpointerup = cv.onpointercancel = () => (held = null);
  },

  say(g, text, x, y, size, colour, align = "center", style = "normal") {
    g.font = `${style} ${size}px ${FELL}`;
    g.textAlign = align;
    g.fillStyle = colour;
    g.fillText(text, x, y);
  },

  /** A bell, hanging from (x, y), swung by an angle. */
  bell(g, x, y, s, angle, colour) {
    g.save();
    g.translate(x, y);
    g.rotate(angle);
    g.fillStyle = colour;
    g.beginPath();
    g.moveTo(-s * 0.16, 0);
    g.lineTo(s * 0.16, 0);
    g.bezierCurveTo(s * 0.42, s * 0.12, s * 0.3, s * 0.72, s * 0.6, s * 0.98);
    g.quadraticCurveTo(0, s * 1.1, -s * 0.6, s * 0.98);
    g.bezierCurveTo(-s * 0.3, s * 0.72, -s * 0.42, s * 0.12, -s * 0.16, 0);
    g.fill();
    g.beginPath();
    g.arc(angle * -s * 0.5, s * 1.08, s * 0.13, 0, 7);
    g.fill();
    g.restore();
  },

  /** The ringing goes by the clock, with a rest of one beat after every second row. */
  tick(now) {
    if (still && !this.loud) return Object.assign(this, { n: 9, place: 6 });
    const pace = 0.215;
    if (!this.beat || now - this.beat > 1.5) this.beat = now + 0.1;
    while (now >= this.beat) {
      this.place++;
      if (this.place > 6) {
        this.place = 0;
        this.n++;
        if (this.n >= 5040) {
          // Home: the last row is rounds again.
          if (this.hearing && this.n === 5040) this.home = now;
          this.n = this.hearing ? 5040 : 0;
          if (this.hearing && this.done) {
            this.done = false;
            sound.stop();
            return;
          }
          if (this.hearing) this.done = true;
        }
      }
      const b = this.rows[this.n][this.place];
      this.hit[b] = this.beat;
      if (this.loud) {
        const c = audio();
        const s = c.createBufferSource();
        s.buffer = cast(c)[b - 1];
        s.connect(out);
        s.start();
      }
      this.beat += pace * (this.place === 6 && this.n % 2 ? 2 : 1);
    }
  },
  ringing(g, al, now) {
    const { r, narrow } = this;
    this.tick(now);
    const w = Math.min(r.w, narrow ? 330 : 470);
    const c = w / 7;
    const x = (i) => r.x + (r.w - w) / 2 + (i + 0.5) * c;
    const top = r.y + (narrow ? 4 : 0);
    for (let b = 1; b <= 7; b++) {
      const dt = now - this.hit[b];
      const s = c * (0.42 + 0.03 * b);
      const sway = dt < 6 && !still ? 0.4 * Math.exp(-dt * 1.1) * Math.cos(dt * 4.4) * (b % 2 ? 1 : -1) : 0;
      g.globalAlpha = al;
      this.bell(g, x(b - 1), top, s, sway, dt < 0.16 ? "#FFE3A1" : b === 1 ? RED : BRASS);
    }
    const y0 = top + c * 1.25 + (narrow ? 14 : 34);
    const bottom = r.y + r.h - (narrow ? 14 : 24);
    const step = narrow ? 21 : 33;
    const room = Math.floor((bottom - y0) / step);
    const f = narrow ? 17 : 25;
    this.slide = still || !(Math.abs((this.slide ?? this.n) - this.n) < 3) ? this.n : mix(this.slide, this.n, 0.12);
    const first = Math.max(this.hearing ? 5040 - 42 : 0, this.slide - room + 1);
    const y = (n) => y0 + (n - first + 0.6) * step;
    g.save();
    g.beginPath();
    g.rect(r.x - 20, y0 - 4, r.w + 40, bottom - y0 + 12);
    g.clip();
    const from = Math.max(0, Math.floor(first));
    for (const b of [2, 1]) {
      g.globalAlpha = al * 0.9;
      g.strokeStyle = b === 1 ? RED : BLUE;
      g.lineWidth = narrow ? 2 : 3;
      g.lineJoin = "round";
      g.beginPath();
      for (let n = from; n <= this.n; n++) {
        const i = this.rows[n].indexOf(b);
        if (n === this.n && i > this.place) break;
        g[n === from ? "moveTo" : "lineTo"](x(i), y(n) - f * 0.32);
      }
      g.stroke();
    }
    for (let n = from; n <= this.n; n++)
      this.rows[n].forEach((b, i) => {
        if (n === this.n && i > this.place) return;
        g.globalAlpha = al * clamp((n - first + 1) / 2, 0, 1);
        if (b < 3) {
          g.fillStyle = NIGHT;
          g.beginPath();
          g.arc(x(i), y(n) - f * 0.32, f * 0.52, 0, 7);
          g.fill();
        }
        this.say(g, b, x(i), y(n), f, b === 1 ? RED : b === 2 ? BLUE : INK);
      });
    g.restore();
    g.globalAlpha = al;
    this.say(g, this.n >= 5040 ? "Home, after 5040 rows" : `Row ${this.n + 1} of 5040`, r.x + r.w / 2, r.y + r.h + (narrow ? 8 : 6), narrow ? 15 : 19, DIM, "center", "italic");
    window.__row = this.n;
  },

  solid(g, al, mode) {
    const { r, narrow } = this;
    const [cx, cy] = [r.x + r.w / 2, r.y + r.h * 0.47];
    const s = Math.min(r.w, r.h * 0.9) / (narrow ? 4.9 : 4.7);
    const yaw = this.yaw + (this.turned || still ? 0 : 0.35 * Math.sin(performance.now() / 5200));
    const [a, b, c, d] = [Math.cos(yaw), Math.sin(yaw), Math.cos(this.tilt), Math.sin(this.tilt)];
    const at = {};
    for (const q of FOUR) {
      const [x, y, z] = corner(q);
      const [u, v] = [x * a - y * b, x * b + y * a];
      at[q] = [cx + u * s, cy - (z * c - v * d) * s, v * c + z * d];
    }
    const near = (q) => clamp((2.3 - at[q][2]) / 4.6);
    const line = (p, q, colour, w, alpha) => {
      g.globalAlpha = alpha;
      g.strokeStyle = colour;
      g.lineWidth = w;
      g.beginPath();
      g.moveTo(at[p][0], at[p][1]);
      g.lineTo(at[q][0], at[q][1]);
      g.stroke();
    };
    g.lineCap = "round";
    for (const p of FOUR)
      for (const k of [0, 1, 2]) {
        const q = swap(p, k);
        if (p < q) line(p, q, DIM, narrow ? 1 : 1.4, al * (0.3 + 0.5 * near(p)));
      }
    const seen = new Map();
    const path = (l, upto, colour, w) => {
      l.slice(1).forEach((q, i) => {
        const u = clamp(upto - i);
        if (!u) return;
        const [p, e] = [at[l[i]], at[q]];
        g.globalAlpha = al;
        g.strokeStyle = colour;
        g.lineWidth = w;
        g.beginPath();
        g.moveTo(p[0], p[1]);
        g.lineTo(mix(p[0], e[0], u), mix(p[1], e[1], u));
        g.stroke();
      });
      l.forEach((q, i) => upto >= i && seen.set(q, colour));
    };
    let text;
    if (mode === "rooms") {
      const x = clamp((past(this, "hunt") - 40) / 330) * 24;
      ROOMS.forEach((l, k) => path(l, clamp(x - 8 * k, 0, 8), [BRASS, BLUE, RED][k], narrow ? 3.5 : 5));
      if (!x) seen.clear();
      text = x < 8 ? "Both pairs, the middle two, both pairs, ..." : `${Math.floor(x / 8)} ${x < 16 ? "room" : "rooms"} of eight`;
    } else {
      const x = this.p >= 1 ? clamp((past(this, "weave") - 60) / 420) * 24 : 0;
      const mine = this.trail;
      if (x > 0) {
        path(WALK, x, BRASS, narrow ? 3.5 : 5);
        text = x < 24 ? `The new bell is 4: ${WALK[Math.floor(x)]}` : "All 24, and home";
      } else {
        path(mine, 99, RED, narrow ? 3.5 : 5);
        text = mine.closed ? "All 24, and home" : `${mine.at(-1)}: ${mine.length} of 24`;
        const t = this.twice;
        if (t && performance.now() - t.t < 1800) {
          text = t.s === "1234" ? `Home too early, with ${mine.length} of 24` : `${t.s} has been rung already`;
          line(mine.at(-1), t.s, INK, 2, al);
        }
      }
    }
    const f = narrow ? 12.5 : 17;
    for (const q of [...FOUR].sort((p, e) => at[e][2] - at[p][2])) {
      const [x, y] = at[q];
      const here = mode !== "rooms" && q === (text.startsWith("The new") ? WALK[Math.floor(clamp((past(this, "weave") - 60) / 420) * 24)] : this.trail.at(-1));
      g.globalAlpha = al;
      g.font = `${f}px ${FELL}`;
      const w = f * 2.5;
      g.fillStyle = seen.get(q) ?? "#33291E";
      g.beginPath();
      g.roundRect(x - w / 2, y - f * 0.68, w, f * 1.36, f * 0.68);
      g.fill();
      if (here) {
        g.strokeStyle = INK;
        g.lineWidth = 2;
        g.stroke();
      }
      this.say(g, q, x, y + f * 0.33, f, seen.has(q) ? NIGHT : mix(0, 1, near(q)) > 0.5 ? INK : "#B9AB92");
    }
    g.globalAlpha = al;
    this.say(g, text, cx, r.y + r.h + (narrow ? 6 : 0), narrow ? 17 : 23, INK);
    hint(g, "solid", "Turn it", cx, r.y + (narrow ? -6 : -4), al, INK, `italic ${narrow ? 15 : 18}px ${FELL}`);
    window.__trail = this.trail.length;
  },

  pairs(g, al) {
    const { r, narrow, five } = this;
    const c = Math.min(r.w / 5, 100);
    const cx = r.x + r.w / 2;
    const y = r.y + r.h * (narrow ? 0.5 : 0.42);
    const x = (i) => cx + (i - 2) * c;
    this.gaps = [0, 1, 2, 3].map((i) => [x(i + 0.5), y]);
    // The bells glide to their new places.
    this.glide ??= five.map((b) => five.indexOf(b));
    const own = [1, 2, 3, 4, 5].map((b) => {
      const to = five.indexOf(b);
      const from = this.glided?.[b - 1] ?? to;
      return still ? to : mix(from, to, 0.18);
    });
    this.glided = own;
    const odd = inversions(five);
    g.lineCap = "round";
    for (const [i, j] of odd) {
      const [p, q] = [x(own[five[i] - 1]), x(own[five[j] - 1])];
      g.globalAlpha = al * 0.9;
      g.strokeStyle = RED;
      g.lineWidth = narrow ? 2 : 3;
      g.beginPath();
      g.ellipse((p + q) / 2, y - c * 0.36, Math.abs(q - p) / 2, Math.min(Math.abs(q - p) * 0.42, r.h * 0.34), 0, Math.PI, 2 * Math.PI);
      g.stroke();
    }
    five.forEach((b) => {
      g.globalAlpha = al;
      g.fillStyle = BRASS;
      g.beginPath();
      g.arc(x(own[b - 1]), y, c * 0.31, 0, 7);
      g.fill();
      this.say(g, b, x(own[b - 1]), y + c * 0.12, c * 0.38, NIGHT);
    });
    g.globalAlpha = al;
    const n = odd.length;
    this.say(g, `${n} ${n === 1 ? "pair" : "pairs"}: ${n % 2 ? "odd" : "even"}`, cx, y + c * 0.78, narrow ? 19 : 27, INK);
    hint(g, "pair", "Press between two neighbours", cx, r.y + (narrow ? -4 : 0), al, INK, `italic ${narrow ? 15 : 18}px ${FELL}`);
    // All 120 orders, the even ones on the left.
    this.sixty ??= [0, 1].map((k) => orders(5).filter((q) => inversions(q).length % 2 === k).map((q) => q.join("")));
    const s = Math.min(r.w / 22, narrow ? 13 : 21);
    const y1 = y + c * (narrow ? 1.05 : 1.35);
    const me = five.join("");
    this.sixty.forEach((l, k) => {
      const x0 = cx + (k ? s * 0.8 : -10.8 * s);
      l.forEach((q, i) => {
        const here = q === me;
        g.globalAlpha = al * (here ? 1 : 0.8);
        g.fillStyle = here ? RED : k ? "#4A3C2B" : "#8A6A34";
        g.fillRect(x0 + (i % 10) * s, y1 + Math.floor(i / 10) * s, s - 2, s - 2);
      });
      g.globalAlpha = al;
      this.say(g, k ? "60 odd" : "60 even", x0 + 5 * s, y1 + 6 * s + (narrow ? 15 : 24), narrow ? 14 : 18, DIM, "center", "italic");
    });
  },

  /** Points with arrows, on their circles. */
  dots(g, al, t, big) {
    const { r, narrow } = this;
    const R = Math.min(r.w, r.h * (big ? 0.92 : 0.86)) / 2;
    const [cx, cy] = [r.x + r.w / 2, r.y + r.h * 0.46];
    t.size = t.size && !still ? mix(t.size, t.unit, 0.1) : t.unit;
    t.px = t.pos.map((p, i) => {
      const k = still ? 1 : 0.1;
      p[0] = mix(p[0], t.at[i][0], k);
      p[1] = mix(p[1], t.at[i][1], k);
      return [cx + p[0] * R, cy + p[1] * R];
    });
    return { R, cx, cy, u: t.size * R };
  },
  twelveDots(g, al) {
    const { r, narrow, twelve: t } = this;
    const { cx, u } = this.dots(g, al, t, false);
    const s = Math.min(u * 0.4, narrow ? 14 : 22);
    const tint = [BRASS, BLUE, RED, INK, "#B78BD0", "#8FBF7F"];
    const ring = [];
    t.rings.forEach((c, k) => c.forEach((i) => (ring[i] = tint[k % 6])));
    t.next.forEach((j, i) => {
      if (i === j) return;
      const [p, q] = [t.px[i], t.px[j]];
      const d = Math.hypot(q[0] - p[0], q[1] - p[1]) || 1;
      const [e, f] = [(q[0] - p[0]) / d, (q[1] - p[1]) / d];
      const [x, y] = [q[0] - e * (s + 3), q[1] - f * (s + 3)];
      g.globalAlpha = al;
      g.strokeStyle = g.fillStyle = ring[i];
      g.lineWidth = narrow ? 2 : 3;
      g.beginPath();
      g.moveTo(p[0], p[1]);
      g.lineTo(x - e * 5, y - f * 5);
      g.stroke();
      const h = narrow ? 7 : 10;
      g.beginPath();
      g.moveTo(x, y);
      g.lineTo(x - e * h - f * h * 0.6, y - f * h + e * h * 0.6);
      g.lineTo(x - e * h + f * h * 0.6, y - f * h - e * h * 0.6);
      g.fill();
    });
    t.px.forEach(([x, y], i) => {
      g.globalAlpha = al;
      g.fillStyle = ring[i];
      g.beginPath();
      g.arc(x, y, s, 0, 7);
      g.fill();
      if (t.pick === i) {
        g.strokeStyle = INK;
        g.lineWidth = 4;
        g.stroke();
      }
      this.say(g, i + 1, x, y + s * 0.38, s * 1.15, NIGHT);
    });
    const n = t.rings.length;
    g.globalAlpha = al;
    this.say(g, `${n} ${n === 1 ? "circle" : "circles"}: 12 − ${n} = ${12 - n}, ${n % 2 ? "odd" : "even"}`, cx, r.y + r.h + (narrow ? 6 : 0), narrow ? 18 : 25, INK);
    hint(g, "twelve", t.pick < 0 ? "Press two points" : "And another", cx, r.y + (narrow ? -6 : -8), al, INK, `italic ${narrow ? 15 : 18}px ${FELL}`);
    window.__twelve = n;
  },

  lead(g, al) {
    const { r, narrow } = this;
    const f = narrow ? 17 : 26;
    const step = Math.min((r.h - 10) / 15, narrow ? 21 : 40);
    const c = Math.min(r.w / 9, 48);
    const x = (i) => r.x + r.w / 2 + (i - 3.6) * c;
    const y = (n) => r.y + (n + 0.8) * step;
    const upto = clamp((past(this, "lead") - 30) / 330) * 14;
    g.strokeStyle = RED;
    g.lineWidth = narrow ? 2.5 : 4;
    g.lineJoin = "round";
    g.globalAlpha = al;
    g.beginPath();
    LEAD.forEach((q, n) => n <= upto && g[n ? "lineTo" : "moveTo"](x(q.indexOf(1)), y(n) - f * 0.32));
    g.stroke();
    LEAD.forEach((q, n) => {
      if (n > upto) return;
      g.globalAlpha = al * (n === 14 ? 0.45 : 1);
      q.forEach((b, i) => {
        if (b === 1) {
          g.fillStyle = NIGHT;
          g.beginPath();
          g.arc(x(i), y(n) - f * 0.32, f * 0.5, 0, 7);
          g.fill();
        }
        this.say(g, b, x(i), y(n), f, b === 1 ? RED : INK);
      });
      this.say(g, n === 14 ? "next lead" : n % 2 ? "odd" : "even", x(6.8), y(n) - 1, f * 0.72, n % 2 ? BLUE : BRASS, "left", "italic");
    });
  },

  seek(now) {
    const s = this.seeking;
    if (!s || now - s.t < 0.09) return;
    s.t = now;
    s.begun ??= now;
    const measure = (calls) => {
      const c = circles(this.leads.room.map((q, g) => this.leads.to[calls[q]][g]));
      return [c.length, Math.max(...c.map((q) => q.length))];
    };
    let [n, m] = measure(this.calls);
    for (let i = 0; i < 150; i++) {
      const q = Math.floor(Math.random() * 72);
      this.calls[q] ^= 1;
      const [n2, m2] = measure(this.calls);
      // Now and then a step back is taken, so that the search does not stay where it cannot go on.
      if (n2 < n || (n2 === n && m2 >= m) || (n2 <= 4 && m < 357 && Math.random() < 0.02)) {
        const better = n2 !== n || m2 > m;
        [n, m] = [n2, m2];
        if (better) {
          this.last = { q, t: performance.now() };
          break;
        }
      } else this.calls[q] ^= 1;
    }
    // A search that has gone on for long is given the best choice that an earlier one has found.
    if (now - s.begun > 40 && m < 357) this.calls = [...BEST];
    this.wheel();
    if (this.rings.length === 2 && this.rings.some((c) => c.length === 357)) this.seeking = null;
  },
  leadsDots(g, al, now) {
    const { r, narrow, calls, leads: L } = this;
    this.seek(now);
    const { cx, u } = this.dots(g, al, this, true);
    const s = clamp(u * 0.22, 1.5, narrow ? 3.4 : 5);
    const whole = this.p >= 7 && calls.join() === BEST.join();
    const open = whole && past(this, "single") > 40 ? this.closing() : [];
    for (const bob of [0, 1]) {
      g.globalAlpha = al * 0.85;
      g.strokeStyle = bob ? RED : BRASS;
      g.lineWidth = narrow ? 1.1 : 1.6;
      g.beginPath();
      this.next.forEach((h, i) => {
        if (calls[L.room[i]] !== bob || open.includes(i)) return;
        g.moveTo(...this.px[i]);
        g.lineTo(...this.px[h]);
      });
      g.stroke();
    }
    g.globalAlpha = al;
    for (const bob of [0, 1]) {
      g.fillStyle = bob ? RED : BRASS;
      g.beginPath();
      this.px.forEach(([x, y], i) => {
        if (calls[L.room[i]] !== bob) return;
        g.moveTo(x + s, y);
        g.arc(x, y, s, 0, 7);
      });
      g.fill();
    }
    const lately = this.last && performance.now() - this.last.t < 1500 ? this.last.q : -1;
    const show = this.over >= 0 ? L.room[this.over] : lately >= 0 ? lately : this.p < 5.5 && this.p >= 5 && past(this, "rooms") > 0 && past(this, "rooms") < 420 ? 17 : -1;
    if (show >= 0) {
      g.strokeStyle = BLUE;
      g.lineWidth = narrow ? 2 : 3;
      this.px.forEach(([x, y], i) => {
        if (L.room[i] !== show) return;
        g.beginPath();
        g.arc(x, y, s + (narrow ? 4 : 6), 0, 7);
        g.stroke();
      });
    }
    const n = this.rings.length;
    const m = Math.max(...this.rings.map((c) => c.length));
    if (whole) this.joined(g, al, now, s);
    const joined = whole && past(this, "single") > 60;
    this.say(g, joined ? "5040 rows, each once" : `${n} circles, an even number`, cx, r.y + r.h + (narrow ? 2 : -4), narrow ? 18 : 25, INK);
    this.say(g, joined ? "Two singles take the place of the two links home" : n > 60 ? "gold: plain, red: bob" : `The largest has ${m} of the 360 leads`, cx, r.y + r.h + (narrow ? 19 : 22), narrow ? 14 : 18, DIM, "center", "italic");
    hint(g, "wheel", "Press a point: its room of five changes", cx, r.y + (narrow ? -10 : -10), al, INK, `italic ${narrow ? 15 : 18}px ${FELL}`);
    window.__circles = this.rings.map((c) => c.length).sort((a, b) => b - a).slice(0, 4);
  },
  /** The leads whose link home is replaced by a single: the last of the large circle, and the last of the small one. */
  closing() {
    const [big, little] = [...this.rings].sort((p, q) => q.length - p.length);
    const k = little.indexOf(this.leads.name.get(SMALL));
    return [big.at(-1), little.at(k - 1)];
  },
  /** The way of the full peal: round the large circle, a single, the small one backwards, a single. */
  joined(g, al, now, s) {
    const a = al * seg(past(this, "single"), 40, 160);
    if (a <= 0) return;
    const [big, little] = [...this.rings].sort((p, q) => q.length - p.length);
    const k = little.indexOf(this.leads.name.get(SMALL));
    const way = [...big, ...[...little.slice(k), ...little.slice(0, k)].reverse()].map((i) => this.px[i]);
    g.globalAlpha = a;
    g.strokeStyle = BLUE;
    g.lineWidth = this.narrow ? 2.5 : 4;
    g.beginPath();
    g.moveTo(...way[356]);
    g.lineTo(...way[357]);
    g.moveTo(...way[359]);
    g.lineTo(...way[0]);
    g.stroke();
    if (still) return;
    const x = (now * 24) % 360;
    const [p, q] = [way[Math.floor(x)], way[(Math.floor(x) + 1) % 360]];
    g.fillStyle = "#fff";
    g.beginPath();
    g.arc(mix(p[0], q[0], x % 1), mix(p[1], q[1], x % 1), s + (this.narrow ? 4 : 6), 0, 7);
    g.fill();
  },

  draw(p, now) {
    const g = this.cv.getContext("2d");
    const { w, h, d } = this;
    g.setTransform(d, 0, 0, d, 0, 0);
    g.globalAlpha = 1;
    g.fillStyle = NIGHT;
    g.fillRect(0, 0, w, h);
    if (this.loud && !this.hearing && p > 1) sound.stop();
    if (this.hearing && p < 6.6) sound.stop();
    const near = (k) => (p === k ? 1 : ease(clamp(1.35 - 2.7 * Math.abs(p - k))));
    if (near(0) > 0) this.ringing(g, near(0), now);
    if (near(1) > 0) this.solid(g, near(1), "walk");
    if (near(2) > 0) this.pairs(g, near(2));
    if (near(3) > 0) this.twelveDots(g, near(3));
    // In the section on rooms the solid gives way to the rows of a lead.
    const turn = p < 4 ? 0 : p > 4 ? 1 : seg(past(this, "lead"), -90, 10);
    this.solidOn = near(4) * (1 - seg(turn, 0, 0.5));
    if (this.solidOn > 0) this.solid(g, this.solidOn, "rooms");
    if (near(4) * seg(turn, 0.5, 1) > 0) this.lead(g, near(4) * seg(turn, 0.5, 1));
    // The search begins by itself when the text has come to its end, and later its result stands.
    if (p === 6 && past(this, "even") > 40 && !this.seeking && this.rings.length > 4 && !this.sought) {
      this.sought = 1;
      this.seeking = { t: 0 };
    }
    if (p === 7 && past(this, "near") > 0 && !this.ended) {
      this.ended = 1;
      if (this.calls.join() !== BEST.join()) this.set([...BEST]);
    }
    const ring = this.hearing ? 1 : 0;
    this.shown = mix(this.shown ?? 0, ring, still ? 1 : 0.12);
    const wheel = p >= 5 ? 1 : near(5);
    if (wheel > 0 && this.shown < 0.98) this.leadsDots(g, wheel * (1 - this.shown), now);
    if (this.shown > 0.02 && p > 6) this.ringing(g, this.shown, now);
    g.globalAlpha = 1;
  },
};
