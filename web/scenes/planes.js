// Elimination and rank, printed in three inks: where three planes meet, the paper is black.
import { $, clamp, ease, hint, mix, past, seg, still, used } from "./engine.js";

const INK = "#1a1a1a";
const PAPER = "#F5F1E6";
const C = "#00A9E8";
const M = "#F0128A";
const Y = "#FFDC00";
const INKS = [C, M, Y];
const GREY = "#8d887b";

const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const add = (a, b, t) => a.map((x, i) => x + t * b[i]);
const POINT = [1, 2, 3];

/** The three equations, and the steps of the elimination: to a row, add so many times another. */
const FIRST = [[1, 1, 1, 6], [1, 2, -1, 2], [2, -1, 1, 3]];
const STEPS = [[1, 0, -1], [2, 0, -2], [2, 1, 3], [1, 2, -2 / 7], [0, 2, 1 / 7], [0, 1, -1]];
const after = (stage) => {
  const R = FIRST.map((r) => [...r]);
  STEPS.forEach(([i, j, m], k) => {
    const t = seg(stage - k, 0.3, 0.7);
    if (t > 0) R[i] = add(R[i], R[j], m * ease(t));
  });
  return R;
};
/** The first equations after the moves of a reader; x counts the moves, the last one may be on its way. */
const played = (trail, x) => {
  const R = [...FIRST];
  trail.forEach(({ i, j, m }, k) => {
    const t = clamp(x - k);
    if (t > 0) R[i] = add(R[i], R[j], m * ease(t));
  });
  return R;
};
/** The equations at whole stages, and how clearly they may be read in between, where they are on their way. */
const read = (stage) => {
  const near = Math.round(stage);
  return [after(near).map((q) => says(q, near < 4)), Math.max(0, 1 - Math.abs(stage - near) / 0.3)];
};
const TENT = [FIRST[0], FIRST[1], [2, 3, 0, 9]];
/** A point within the tent. Each two of its planes meet along (-3, 2, 1), and one must look along that to see through. */
const INSIDE = [1.12, 2.1, 3.1];
const ALONG = [Math.atan2(-3, 2) + 0.035, Math.atan(1 / Math.sqrt(13)) + 0.03];

const NAMES = ["x", "y", "z"];
const num = (v) => (Math.abs(v - Math.round(v)) < 0.05 ? String(Math.abs(Math.round(v))) : Math.abs(v).toFixed(1));
/** An equation in words; the last floor is divided by its number. */
const says = (row, whole) => {
  let r = row;
  const left = r.slice(0, 3).filter((v) => Math.abs(v) > 0.02);
  if (!whole && left.length === 1 && Math.abs(left[0] - Math.round(left[0])) < 0.02) r = r.map((v) => v / left[0]);
  let s = "";
  r.slice(0, 3).forEach((v, i) => {
    if (Math.abs(v) < 0.02) return;
    s += (s ? (v < 0 ? " − " : " + ") : v < 0 ? "−" : "") + (num(v) === "1" ? "" : num(v)) + NAMES[i];
  });
  return `${s || "0"} = ${r[3] < -0.02 ? "−" : ""}${num(r[3])}`;
};

/** The part of a plane that lies in the box of half width L about the point. */
const inBox = (row, L, centre) => {
  const n = row.slice(0, 3);
  const d = row[3] - dot(n, centre);
  const P = [];
  for (let a = 0; a < 3; a++) {
    const [b, c] = [(a + 1) % 3, (a + 2) % 3];
    for (const s of [-L, L])
      for (const u of [-L, L]) {
        if (Math.abs(n[a]) < 1e-9) continue;
        const v = (d - n[b] * s - n[c] * u) / n[a];
        if (Math.abs(v) > L + 1e-9) continue;
        const p = [0, 0, 0];
        p[a] = v;
        p[b] = s;
        p[c] = u;
        P.push(p);
      }
  }
  if (P.length < 3) return [];
  const m = [0, 1, 2].map((i) => P.reduce((s, p) => s + p[i], 0) / P.length);
  const e = cross(n, Math.abs(n[0]) < Math.abs(n[1]) ? [1, 0, 0] : [0, 1, 0]);
  const f = cross(n, e);
  const [le, lf] = [Math.hypot(...e), Math.hypot(...f)];
  const ang = (p) => Math.atan2(dot(add(p, m, -1), f) / lf, dot(add(p, m, -1), e) / le);
  return P.sort((p, q) => ang(p) - ang(q));
};
/** The line of two planes within the same box, as its two ends. */
const meet = (r, s, L, centre) => {
  const [n, m] = [r.slice(0, 3), s.slice(0, 3)];
  const u = cross(n, m);
  const uu = dot(u, u);
  if (uu < 1e-9) return null;
  const [d, e] = [r[3] - dot(n, centre), s[3] - dot(m, centre)];
  const p = add(cross(m, u).map((v) => (v * d) / uu), cross(u, n), e / uu);
  let [a, b] = [-1e9, 1e9];
  for (let i = 0; i < 3; i++) {
    if (Math.abs(u[i]) < 1e-9) {
      if (Math.abs(p[i]) > L) return null;
      continue;
    }
    const q = [(-L - p[i]) / u[i], (L - p[i]) / u[i]].sort((x, y) => x - y);
    a = Math.max(a, q[0]);
    b = Math.min(b, q[1]);
  }
  return a < b ? [add(p, u, a), add(p, u, b)] : null;
};

// ── The lamps: 25 numbers, 0 or 1, as the bits of one ────────────────────────────────────────
const bit = (i) => 2 ** i;
const reach = [...Array(25).keys()].map((i) => {
  const [r, c] = [Math.floor(i / 5), i % 5];
  let m = 0;
  for (const [a, b] of [[r, c], [r - 1, c], [r + 1, c], [r, c - 1], [r, c + 1]]) if (a >= 0 && a < 5 && b >= 0 && b < 5) m += bit(a * 5 + b);
  return m;
});
const board = (s) => [...s.replace(/ /g, "")].reduce((m, ch, i) => m + (ch === "1" ? bit(i) : 0), 0);
const QUIET = [board("10101 10101 00000 10101 10101"), board("11011 00000 11011 00000 11011")];
const ones = (m) => {
  let n = 0;
  for (let x = m; x; x &= x - 1) n++;
  return n;
};
/** The smallest set of lamps to press, or null. */
const solve = (lit) => {
  const rows = reach.map((m, i) => [m, bit(i)]);
  const own = [];
  let k = 0;
  for (let c = 0; c < 25; c++) {
    const i = rows.findIndex((r, j) => j >= k && r[0] & bit(c));
    if (i < 0) continue;
    [rows[k], rows[i]] = [rows[i], rows[k]];
    rows.forEach((r, j) => {
      if (j !== k && r[0] & bit(c)) rows[j] = [r[0] ^ rows[k][0], r[1] ^ rows[k][1]];
    });
    own.push(c);
    k++;
  }
  let x = 0;
  for (let j = 0; j < 25; j++) {
    const odd = ones(rows[j][1] & lit) % 2;
    if (odd && j >= k) return null;
    if (odd) x ^= bit(own[j]);
  }
  return [0, QUIET[0], QUIET[1], QUIET[0] ^ QUIET[1]].map((q) => x ^ q).sort((a, b) => ones(a) - ones(b))[0];
};
const pressed = (set) => reach.reduce((m, r, i) => (set & bit(i) ? m ^ r : m), 0);

// ── The race: two eliminations of one table, modulo 5 ────────────────────────────────────────
const TABLE = [[1, 2, 0, 2, 1, 2], [2, 4, 1, 0, 0, 4], [0, 0, 1, 1, 3, 0], [3, 1, 2, 3, 1, 3]];
const pick = (l) => l[Math.floor(Math.random() * l.length)];
const inverse = [0, 1, 3, 2, 4];
const moves = (T) => {
  let A = T.map((r) => [...r]);
  const seen = [A];
  const told = [""];
  const go = (what, f) => {
    told.push(what);
    A = A.map((r) => [...r]);
    f(A);
    seen.push(A);
  };
  const plus = (i, j, m) => go(`row ${i + 1} + ${m === 1 ? "" : `${m} × `}row ${j + 1}`, (B) => B[j].forEach((v, c) => (B[i][c] = (B[i][c] + m * v) % 5)));
  // Two moves without a purpose, so that the two players part at once.
  for (let k = 0; k < 2; k++) {
    const i = Math.floor(Math.random() * 4);
    plus(i, (i + 1 + Math.floor(Math.random() * 3)) % 4, 1 + Math.floor(Math.random() * 4));
  }
  let r = 0;
  for (let c = 0; c < 6 && r < 4; c++) {
    const can = [0, 1, 2, 3].filter((i) => i >= r && A[i][c]);
    if (!can.length) continue;
    const i = pick(can);
    if (i !== r) {
      const k = r;
      go(`rows ${k + 1} and ${i + 1} change places`, (B) => ([B[i], B[k]] = [B[k], B[i]]));
    }
    if (A[r][c] !== 1) {
      const [k, m] = [r, inverse[A[r][c]]];
      go(`${m} × row ${k + 1}`, (B) => (B[k] = B[k].map((v) => (v * m) % 5)));
    }
    for (const j of [0, 1, 2, 3].sort(() => Math.random() - 0.5)) if (j !== r && A[j][c]) plus(j, r, 5 - A[j][c]);
    r++;
  }
  return Object.assign(seen, { told });
};

// ── The stamps: pictures of 0 and 1 ──────────────────────────────────────────────────────────
const S = 12;
const PICTURES = [
  "000000000000 001110011100 011111111110 111111111111 111111111111 111111111111 011111111110 001111111100 000111111000 000011110000 000001100000 000000000000",
  "000001100000 000011110000 000111111000 001111111100 011111111110 111111111111 011111111110 011001110010 011001110010 011111110010 011111110010 011111110010",
  "111000111000 111000111000 111000111000 000111000111 000111000111 000111000111 111000111000 111000111000 111000111000 000111000111 000111000111 000111000111",
  "000000000000 011000000110 011100001110 011111111110 011111111110 010011110010 011111111110 001110011100 000111111000 000011110000 000000000000 000000000000",
].map((p) => p.split(" ").map((r) => [...r].map(Number)));
/** Takes stamps away, each through an inked place chosen by chance, until nothing is left. */
const stamps = (P) => {
  const A = P.map((r) => [...r]);
  const out = [];
  for (;;) {
    const on = A.flatMap((r, i) => r.flatMap((v, j) => (v ? [[i, j]] : [])));
    if (!on.length) return out;
    const [i, j] = pick(on);
    const [rows, cols] = [A.map((r) => r[j]), [...A[i]]];
    out.push([rows, cols]);
    A.forEach((r, a) => r.forEach((_, b) => (r[b] ^= rows[a] & cols[b])));
  }
};

// ── The sixteen tables, and their families ───────────────────────────────────────────────────
const SIXTEEN = [...Array(16).keys()].map((k) => {
  const [a, b, c, d] = [k & 1, (k >> 1) & 1, (k >> 2) & 1, (k >> 3) & 1];
  const rank = a | b | c | d ? ((a & d) ^ (b & c) ? 2 : 1) : 0;
  const row = rank === 1 ? (a | b ? `${a}${b}` : `${c}${d}`) : "";
  return { v: [a, b, c, d], five: rank === 0 ? 0 : rank === 2 ? 4 : ["10", "01", "11"].indexOf(row) + 1, three: rank };
});

export default {
  setup() {
    const o = this;
    const cv = o.cv;
    Object.assign(o, { yaw: 0.62, pitch: 0.42, turned: 0, own: FIRST, trail: [], swing: null, lit: pressed(board("00000 01000 00000 00010 00100")), show: false, picture: PICTURES[0].map((r) => [...r]), print: -99, race: null, size: 0 });
    o.cut = stamps(o.picture);
    const act = {
      swing: () => {
        if (o.swing || o.back) return;
        o.part = 0;
        // The first time it is the move of which the text speaks.
        if (o.own === FIRST) {
          o.swing = { i: 1, j: 0, m: -1, t: performance.now() };
          return;
        }
        for (;;) {
          const i = Math.floor(Math.random() * 3);
          const j = (i + 1 + Math.floor(Math.random() * 2)) % 3;
          const m = pick([-2, -1, 1, 2]);
          const to = add(o.own[i], o.own[j], m);
          if (Math.max(...to.slice(0, 3).map(Math.abs)) > 5) continue;
          o.swing = { i, j, m, t: performance.now() };
          return;
        }
      },
      home: () => {
        if (o.back) return;
        const from = o.trail.length + (o.swing ? o.part : 0);
        if (o.swing) Object.assign(o, { trail: [...o.trail, o.swing], swing: null });
        o.back = { from, yaw: o.yaw, pitch: o.pitch, t: performance.now() };
      },
      lampnew: () => {
        o.lit = Math.random() < 0.6 ? pressed(Math.floor(Math.random() * 2 ** 25)) : Math.floor(Math.random() * 2 ** 25);
        o.show = false;
      },
      lampall: () => {
        o.lit = 2 ** 25 - 1;
        o.show = false;
      },
      lamphint: () => (o.show = true),
      race: () =>
        (o.race = {
          again: true,
          // The fourth column is always twice the first plus the third.
          T: [...Array(4)].map(() => {
            const q = [...Array(6)].map(() => (Math.random() < 0.25 ? 0 : Math.floor(Math.random() * 5)));
            q[3] = (2 * q[0] + q[2]) % 5;
            return q;
          }),
        }),
      draws: () => {
        o.which = ((o.which ?? 0) + 1) % PICTURES.length;
        o.picture = PICTURES[o.which].map((r) => [...r]);
        o.cut = stamps(o.picture);
        o.print = -99;
      },
      drawc: () => {
        o.picture = o.picture.map((r) => r.map(() => 0));
        o.cut = [];
        o.print = -99;
      },
      drawp: () => {
        o.cut = stamps(o.picture);
        o.print = performance.now() / 1000;
      },
    };
    for (const [k, f] of Object.entries(act)) $(`[data-do=${k}]`, o.el).onclick = f;
    const at = (e) => {
      const b = cv.getBoundingClientRect();
      return [e.clientX - b.left, e.clientY - b.top];
    };
    let held = null;
    const cell = ([x, y], g, n) => {
      if (!g) return null;
      const [c, r] = [Math.floor((x - g.x) / g.s), Math.floor((y - g.y) / g.s)];
      return c >= 0 && c < n && r >= 0 && r < n ? [r, c] : null;
    };
    cv.onpointerdown = (e) => {
      const k = Math.round(o.p);
      const q = at(e);
      if (k <= 2 || k === 6) {
        held = { q, yaw: o.yaw, pitch: o.pitch };
        used.turn = 1;
        o.turned = 1;
      } else if (k === 3) {
        const c = cell(q, o.lamps, 5);
        if (c) {
          o.lit ^= reach[c[0] * 5 + c[1]];
          used.lamp = 1;
        }
        return;
      } else if (k === 5) {
        const c = cell(q, o.paper, S);
        if (!c) return;
        used.ink = 1;
        o.print = -99;
        held = { ink: 1 - o.picture[c[0]][c[1]] };
        o.picture[c[0]][c[1]] = held.ink;
        o.cut = stamps(o.picture);
      } else return;
      cv.setPointerCapture(e.pointerId);
      e.preventDefault();
    };
    cv.onpointermove = (e) => {
      const q = at(e);
      const k = Math.round(o.p);
      cv.style.cursor = held?.q ? "grabbing" : k <= 2 || k === 6 ? "grab" : k === 3 && cell(q, o.lamps, 5) ? "pointer" : k === 5 && cell(q, o.paper, S) ? "crosshair" : "";
      if (!held) return;
      if (held.q) {
        o.yaw = held.yaw + (q[0] - held.q[0]) * 0.008;
        o.pitch = clamp(held.pitch + (q[1] - held.q[1]) * 0.006, -1.3, 1.3);
        return;
      }
      const c = cell(q, o.paper, S);
      if (c && o.picture[c[0]][c[1]] !== held.ink) {
        o.picture[c[0]][c[1]] = held.ink;
        o.cut = stamps(o.picture);
      }
    };
    cv.onpointerup = cv.onpointercancel = () => (held = null);
  },

  font(size, weight = 400, style = "normal") {
    return `${style} ${weight} ${size}px Jost`;
  },

  /** From space to the picture. */
  view(yaw, pitch, cx, cy, s) {
    const [a, b, c, d] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
    return ([x, y, z]) => {
      const u = x * a - y * b;
      const v = x * b + y * a;
      return [cx + u * s, cy - (z * c - v * d) * s];
    };
  },

  planes(g, al, rows, L, centre, yaw, pitch, point, words, clear, hinge) {
    const { r, narrow } = this;
    const cx = r.x + r.w / 2;
    const cy = r.y + r.h * (narrow ? 0.44 : 0.43);
    const s = Math.min(r.w, r.h * (narrow ? 0.8 : 0.86)) / 2 / 1.62 / L;
    const at = this.view(yaw, pitch, cx, cy, s);
    const line = (a, b, w, c) => {
      g.strokeStyle = c;
      g.lineWidth = w;
      g.beginPath();
      g.moveTo(...at(a));
      g.lineTo(...at(b));
      g.stroke();
    };
    g.globalAlpha = al * 0.28;
    for (let a = 0; a < 3; a++)
      for (const u of [-L, L])
        for (const v of [-L, L]) {
          const p = [0, 0, 0];
          p[(a + 1) % 3] = u;
          p[(a + 2) % 3] = v;
          line(Object.assign([...p], { [a]: -L }), Object.assign([...p], { [a]: L }), 1, INK);
        }
    g.globalCompositeOperation = "multiply";
    g.globalAlpha = al * 0.9;
    rows.forEach((row, i) => {
      const P = inBox(row, L, centre);
      if (!P.length) return;
      g.fillStyle = INKS[i];
      g.beginPath();
      P.forEach((p, k) => g[k ? "lineTo" : "moveTo"](...at(p)));
      g.fill();
    });
    g.globalCompositeOperation = "source-over";
    g.globalAlpha = al;
    g.lineCap = "round";
    for (const [i, j] of [[0, 1], [0, 2], [1, 2]]) {
      const m = meet(rows[i], rows[j], L, centre);
      if (m) line(m[0], m[1], (narrow ? 1.4 : 2) * (i + j === 1 ? 1 + 1.6 * hinge : 1), i + j === 1 && hinge > 0.5 ? PAPER : INK);
    }
    if (point > 0) {
      const [x, y] = at(add(POINT, centre, -1));
      g.globalAlpha = al * point;
      g.fillStyle = PAPER;
      g.beginPath();
      g.arc(x, y, narrow ? 8 : 12, 0, 7);
      g.fill();
      g.fillStyle = INK;
      g.beginPath();
      g.arc(x, y, narrow ? 6 : 9, 0, 7);
      g.fill();
    }
    // The equations, each beside its ink.
    const f = narrow ? 15 : 21;
    g.font = this.font(f, 500);
    g.textAlign = "left";
    const w = Math.min(r.w / 3, f * 11);
    words.forEach((row, i) => {
      const x = narrow ? r.x + (i * r.w) / 3 : cx - w * 1.5 + i * w;
      const y = r.y + r.h - (narrow ? 2 : 4);
      g.globalAlpha = al * clear;
      g.fillStyle = INKS[i];
      g.fillRect(x, y - f * 0.72, f * 0.72, f * 0.72);
      g.fillStyle = INK;
      g.fillText(row, x + f * 1.05, y, w - f * 1.4);
    });
    hint(g, "turn", "Turn the space", cx, r.y + (narrow ? -4 : -6), al, INK, this.font(narrow ? 14 : 17, 400, "italic"));
  },

  board(g, al) {
    const { r, narrow, lit } = this;
    const N = Math.min(r.w * (narrow ? 0.62 : 0.8), r.h * (narrow ? 0.86 : 0.68));
    const s = N / 5;
    const x0 = narrow ? r.x : r.x + (r.w - N) / 2;
    const y0 = r.y + (narrow ? 14 : 0);
    this.lamps = { x: x0, y: y0, s };
    const answer = this.show ? solve(lit) : 0;
    for (let i = 0; i < 25; i++) {
      const [x, y] = [x0 + ((i % 5) + 0.5) * s, y0 + (Math.floor(i / 5) + 0.5) * s];
      const on = lit & bit(i);
      g.globalAlpha = al;
      g.beginPath();
      g.arc(x, y, s * 0.4, 0, 7);
      g.fillStyle = on ? Y : "#E4DFD0";
      g.fill();
      g.lineWidth = narrow ? 1.4 : 2;
      g.strokeStyle = on ? INK : "#B9B3A2";
      g.stroke();
      if (this.show && answer !== null && answer & bit(i)) {
        g.strokeStyle = M;
        g.lineWidth = narrow ? 3.5 : 6;
        g.beginPath();
        g.arc(x, y, s * 0.2, 0, 7);
        g.stroke();
      }
    }
    g.globalAlpha = al;
    g.fillStyle = INK;
    // The two quiet sets, and in how many lamps the lit ones meet them.
    const seen = this.show && answer === null ? 1 : this.p >= 3 ? (this.p > 3 ? 1 : seg(past(this, "quiet"), -160, -60)) : 0;
    const q = narrow ? r.w * 0.052 : (r.h * 0.2) / 5;
    QUIET.forEach((m, k) => {
      const x = narrow ? x0 + N + r.w * 0.09 : r.x + r.w * (k ? 0.58 : 0.1);
      const y = narrow ? y0 + k * (q * 5 + 34) : y0 + N + r.h * 0.09;
      g.globalAlpha = al * seen;
      for (let i = 0; i < 25; i++) {
        const [a, b] = [x + (i % 5) * q, y + Math.floor(i / 5) * q];
        g.fillStyle = m & bit(i) ? (k ? M : C) : "#E4DFD0";
        g.fillRect(a, b, q - 1.5, q - 1.5);
        if (m & bit(i) & lit) {
          g.fillStyle = INK;
          g.beginPath();
          g.arc(a + q / 2 - 0.75, b + q / 2 - 0.75, q * 0.22, 0, 7);
          g.fill();
        }
      }
      const n = ones(m & lit);
      g.fillStyle = INK;
      g.font = this.font(narrow ? 13 : 17, 500);
      g.textAlign = "left";
      g.fillText(`${n} lit, ${n % 2 ? "odd" : "even"}`, narrow ? x : x + q * 5 + 12, narrow ? y + q * 5 + 14 : y + q * 2.9);
    });
    g.globalAlpha = al;
    g.fillStyle = INK;
    g.textAlign = narrow ? "left" : "center";
    g.font = this.font(narrow ? 14 : 18, 500);
    const text = !lit ? "All out." : this.show ? (answer === null ? "No presses put these out: see blue and pink." : `Press the ${ones(answer) === 1 ? "one marked lamp" : `${ones(answer)} marked lamps`}, in any order.`) : "";
    if (text) g.fillText(text, narrow ? x0 : r.x + r.w / 2, y0 + N + (narrow ? 14 : r.h * 0.045));
    else hint(g, "lamp", "Press a lamp", narrow ? x0 + N / 2 : r.x + r.w / 2, y0 + N + (narrow ? 14 : r.h * 0.045), al, INK, this.font(narrow ? 14 : 17, 400, "italic"));
    window.__lamps = { lit, quiet: QUIET.map((m) => ones(m & lit) % 2), answer: solve(lit) };
  },

  numbers(g, al, A, x, y, s, end) {
    const lead = A.map((r) => r.findIndex((v) => v));
    A.forEach((row, i) =>
      row.forEach((v, j) => {
        g.globalAlpha = al;
        g.fillStyle = [`#E9E4D5`, INK, C, M, Y][v];
        g.fillRect(x + j * s + 1, y + i * s + 1, s - 2, s - 2);
        g.fillStyle = v === 0 ? "#A9A391" : v === 4 || v === 2 ? INK : "#fff";
        g.font = this.font(s * 0.46, 500);
        g.textAlign = "center";
        g.fillText(v, x + (j + 0.5) * s, y + (i + 0.66) * s);
        if (end && lead[i] === j) {
          g.strokeStyle = M;
          g.lineWidth = 3;
          g.strokeRect(x + j * s + 1, y + i * s + 1, s - 2, s - 2);
        }
      }),
    );
  },
  roads(g, al, now) {
    const { r, narrow } = this;
    const R = (this.race ??= { T: TABLE });
    if (!R.a) Object.assign(R, { a: moves(R.T), b: moves(R.T), t: now + 0.6 });
    const s = Math.min((r.w - 26) / 12, (r.h * (narrow ? 0.38 : 0.36)) / 4);
    const cx = r.x + r.w / 2;
    // The players move by the clock, but whoever has read on to the claim sees the end.
    const most = Math.max(R.a.length, R.b.length);
    const read = R.again || this.p !== 4 ? 0 : seg(past(this, "end"), -60, 160) * most;
    const k = still ? 999 : Math.floor(Math.max(0, (now - R.t) / 0.7, read));
    const [y1, y2] = [r.y + (narrow ? 14 : r.h * 0.05), r.y + r.h * (narrow ? 0.55 : 0.52)];
    this.numbers(g, al, R.T, cx - 3 * s, y1, s, false);
    g.strokeStyle = GREY;
    g.lineWidth = 1.5;
    [[R.a, r.x], [R.b, r.x + r.w - 6 * s]].forEach(([l, x], side) => {
      const i = Math.min(k, l.length - 1);
      const end = i === l.length - 1;
      g.globalAlpha = al * 0.8;
      g.strokeStyle = GREY;
      g.beginPath();
      g.moveTo(cx + (side ? 2 : -2) * s, y1 + 4 * s + 6);
      g.quadraticCurveTo(cx + (side ? 2.4 : -2.4) * s, (y1 + 4 * s + y2) / 2, x + 3 * s, y2 - 7);
      g.stroke();
      this.numbers(g, al, l[i], x, y2, s, end);
      g.globalAlpha = al;
      g.fillStyle = INK;
      g.font = this.font(narrow ? 13 : 17, 400);
      g.textAlign = "center";
      g.fillText(end ? `Done after ${l.length - 1} moves` : i ? `${i}: ${l.told[i]}` : "", x + 3 * s, y2 + 4 * s + (narrow ? 16 : 26));
    });
    const done = k >= Math.max(R.a.length, R.b.length) - 1;
    if (done) {
      g.font = this.font(narrow ? 20 : 34, 500);
      g.fillText("=", cx, y2 + 2 * s + (narrow ? 7 : 12));
    }
    g.fillStyle = GREY;
    g.font = this.font(narrow ? 12 : 15, 400);
    g.textAlign = "center";
    g.fillText("Numbers modulo 5, so that they stay small", cx, y2 + 4 * s + (narrow ? 32 : 58));
    window.__race = JSON.stringify(R.a.at(-1)) === JSON.stringify(R.b.at(-1));
  },

  stamping(g, al, now) {
    const { r, narrow, cut } = this;
    const N = Math.min(r.w * (narrow ? 0.62 : 0.86), r.h * (narrow ? 0.94 : 0.72));
    const s = N / S;
    const x0 = narrow ? r.x : r.x + (r.w - N) / 2;
    const y0 = r.y + (narrow ? 20 : 0);
    this.paper = { x: x0, y: y0, s };
    const D = 0.85;
    // The time of a frame can lie a little before the press.
    const t = Math.max(0, now - this.print) / D;
    const busy = !still && t < cut.length + 0.6;
    const done = busy ? Math.min(cut.length, Math.floor(t)) : cut.length;
    // As one reads, the stamps are taken away one by one; later each of them shrinks to one place of the diagonal.
    const x = this.p >= 5 && this.p < 6 && !busy ? past(this, "peel") : 0;
    const off = clamp((x - 40) / 300) * (1 - seg(x, 480, 560)) * cut.length;
    const less = Math.floor(off + 1e-6);
    const end = this.p > 5.5 ? 1 : this.p >= 5 ? ease(clamp((past(this, "normal") - 120) / 240)) : 0;
    const sum = (l) => this.picture.map((row, i) => row.map((_, j) => l.reduce((v, [a, b]) => v ^ (a[i] & b[j]), 0)));
    const A = busy ? sum(cut.slice(0, done)) : less ? sum(cut.slice(less)) : this.picture;
    g.globalAlpha = al;
    g.fillStyle = "#FFFDF6";
    g.fillRect(x0 - 4, y0 - 4, N + 8, N + 8);
    A.forEach((row, i) =>
      row.forEach((v, j) => {
        g.fillStyle = "#EEE9DB";
        g.globalAlpha = al;
        g.fillRect(x0 + j * s + 0.75, y0 + i * s + 0.75, s - 1.5, s - 1.5);
        g.fillStyle = INK;
        g.globalAlpha = v ? al * (1 - seg(end, 0, 0.15)) : 0;
        g.fillRect(x0 + j * s + 0.75, y0 + i * s + 0.75, s - 1.5, s - 1.5);
      }),
    );
    if (end > 0 && !busy) {
      g.globalCompositeOperation = "multiply";
      cut.forEach(([a, b], n) => {
        g.fillStyle = INKS[n % 3];
        g.globalAlpha = al * seg(end, 0, 0.15) * (end < 1 ? 0.55 + 0.45 * end : 1);
        const on = [a, b].map((q) => q.flatMap((v, i) => (v ? [i] : [])));
        for (const i of end < 1 ? on[0] : [n]) for (const j of end < 1 ? on[1] : [n]) g.fillRect(x0 + mix(j, n, end) * s + 0.75, y0 + mix(i, n, end) * s + 0.75, s - 1.5, s - 1.5);
      });
      g.globalCompositeOperation = "source-over";
    }
    if (!busy && off > 0 && less < cut.length) {
      // The place that was chosen, with its row and its column.
      const [a, b] = cut[less];
      const u = off - less;
      g.fillStyle = INKS[less % 3];
      g.globalAlpha = al * Math.min(1, 4 * u);
      a.forEach((p, i) => p && b.forEach((q, j) => q && g.fillRect(x0 + j * s + 0.75, y0 + i * s + 0.75, s - 1.5, s - 1.5)));
    }
    if (busy && done < cut.length) {
      const [a, b] = cut[done];
      const u = t - done;
      g.globalAlpha = al * 0.85 * seg(u, 0, 0.35);
      g.fillStyle = INKS[done % 3];
      a.forEach((p, i) => p && b.forEach((q, j) => q && g.fillRect(x0 + j * s + 0.75, y0 + i * s + 0.75, s - 1.5, s - 1.5)));
    }
    // The stamps, small.
    const n = cut.length;
    const w = narrow ? Math.min(r.w * 0.15, (r.h * 0.8) / Math.max(4, Math.ceil(n / 2)) - 5) : Math.min(r.w * 0.082, (r.w - 6 * n) / Math.max(n, 1), r.h * 0.13);
    const c = w / S;
    cut.forEach(([a, b], k) => {
      const x = narrow ? x0 + N + r.w * 0.05 + (k % 2) * (w + 6) : r.x + r.w / 2 + (k - (n - 1) / 2) * (w + 6) - w / 2;
      const y = narrow ? y0 + 22 + Math.floor(k / 2) * (w + 6) : y0 + N + r.h * 0.105;
      g.globalAlpha = al * ((busy && k > done) || (off > 0 && k >= off) ? 0.25 : 1);
      g.fillStyle = "#EAE5D6";
      g.fillRect(x, y, w, w);
      g.fillStyle = INKS[k % 3];
      a.forEach((p, i) => p && b.forEach((q, j) => q && g.fillRect(x + j * c, y + i * c, c + 0.3, c + 0.3)));
    });
    g.globalAlpha = al;
    g.fillStyle = INK;
    g.font = this.font(narrow ? 15 : 20, 500);
    g.textAlign = narrow ? "left" : "center";
    g.fillText(n === 1 ? "1 stamp" : `${n || "No"} stamps`, narrow ? x0 + N + r.w * 0.05 : r.x + r.w / 2, narrow ? y0 + 10 : y0 + N + r.h * 0.07);
    if (narrow) hint(g, "ink", "Draw here", x0 + N / 2, y0 - 9, al, INK, this.font(14, 400, "italic"));
    else hint(g, "ink", "Draw here", r.x + r.w / 2, r.y - 14, al, INK, this.font(17, 400, "italic"));
    window.__rank = n;
  },

  block(g, al, stage, yaw, pitch) {
    const { r, narrow } = this;
    const V = after(stage).map((q) => q.slice(0, 3));
    const cx = r.x + r.w / 2;
    const cy = r.y + r.h * (narrow ? 0.4 : 0.43);
    const all = [...Array(8).keys()].map((k) => V.reduce((p, v, i) => add(p, v, (k >> i) & 1 ? 0.5 : -0.5), [0, 0, 0]));
    const flat = this.view(yaw, pitch, 0, 0, 1);
    const far = Math.max(...all.map((p) => Math.max(Math.abs(flat(p)[0]) / (r.w * 0.44), Math.abs(flat(p)[1]) / (r.h * 0.38))));
    this.size = this.size ? mix(this.size, 1 / far, still ? 1 : 0.08) : 1 / far;
    const at = this.view(yaw, pitch, cx, cy, this.size);
    g.lineJoin = "round";
    [[1, 2], [0, 2], [0, 1]].forEach(([i, j], k) => {
      for (const t of [-0.5, 0.5]) {
        const o = V[k].map((v) => v * t);
        const P = [[-0.5, -0.5], [0.5, -0.5], [0.5, 0.5], [-0.5, 0.5]].map(([a, b]) => at(add(add(o, V[i], a), V[j], b)));
        g.beginPath();
        P.forEach((p, q) => g[q ? "lineTo" : "moveTo"](...p));
        g.closePath();
        g.globalCompositeOperation = "multiply";
        g.globalAlpha = al * 0.55;
        g.fillStyle = INKS[k];
        g.fill();
        g.globalCompositeOperation = "source-over";
        g.globalAlpha = al * 0.8;
        g.strokeStyle = INK;
        g.lineWidth = narrow ? 1.1 : 1.6;
        g.stroke();
      }
    });
    const f = narrow ? 15 : 21;
    g.globalAlpha = al;
    g.fillStyle = INK;
    g.textAlign = "center";
    g.font = this.font(f, 500);
    const row = (v) => `(${v.map((x) => (x < -0.02 ? "−" : "") + num(x)).join(", ")})`;
    // On the way the numbers are rounded.
    const exact = V.flat().every((x) => Math.abs(x - Math.round(x)) < 1e-6);
    g.fillText((exact ? "" : "≈ ") + V.map(row).join("   "), cx, r.y + r.h - (narrow ? 20 : 34), r.w);
    const det = dot(V[0], cross(V[1], V[2]));
    const size = Math.abs(det).toFixed(2).replace(/\.?0+$/, "");
    g.fillText(`Volume ${size}, determinant −${size}`, cx, r.y + r.h + (narrow ? 0 : -2));
    hint(g, "turn", "Turn the block", cx, r.y + (narrow ? -4 : -6), al, INK, this.font(narrow ? 14 : 17, 400, "italic"));
    window.__volume = det;
  },

  families(g, al) {
    const { r, narrow } = this;
    const x = this.p >= 7 ? past(this, "sixteen") : -1;
    const [u, v] = [seg(x, 60, 200), seg(x, 330, 470)];
    const c = Math.min(r.w / 11, r.h / 10.5);
    const place = (key, groups) => {
      const size = groups.map((k) => SIXTEEN.filter((q) => q[key] === k).length);
      const H = size.map((n) => Math.ceil(n / 3));
      const total = H.reduce((a, b) => a + b, 0) * c * 1.12 + (groups.length - 1) * c * 0.75;
      return SIXTEEN.map((q, i) => {
        const k = q[key];
        const n = SIXTEEN.slice(0, i).filter((z) => z[key] === k).length;
        const row = H.slice(0, k).reduce((a, b) => a + b, 0) * c * 1.12 + k * c * 0.75 + Math.floor(n / 3) * c * 1.12;
        const wide = Math.min(3, size[k] - Math.floor(n / 3) * 3);
        return [r.x + r.w / 2 + ((n % 3) - (wide - 1) / 2) * c * 1.35, r.y + (r.h - total) / 2 + row + c / 2];
      });
    };
    const grid = SIXTEEN.map((_, i) => [r.x + r.w / 2 + ((i % 4) - 1.5) * c * 1.7, r.y + r.h / 2 + (Math.floor(i / 4) - 1.5) * c * 1.7]);
    const five = place("five", [0, 1, 2, 3, 4]);
    const three = place("three", [0, 1, 2]);
    SIXTEEN.forEach((q, i) => {
      const at = (k) => mix(mix(grid[i][k], five[i][k], u), three[i][k], v);
      const s = c * 0.46;
      q.v.forEach((bitOn, j) => {
        g.globalAlpha = al;
        g.fillStyle = bitOn ? [INK, C, M][q.three] : "#E2DCCB";
        g.fillRect(at(0) + ((j % 2) - 1) * s, at(1) + (Math.floor(j / 2) - 1) * s, s - 1.5, s - 1.5);
      });
    });
    g.globalAlpha = al;
    g.fillStyle = INK;
    g.font = this.font(narrow ? 14 : 19, 500);
    g.textAlign = "center";
    g.fillText(v > 0.5 ? "Rows and columns move: 3 families" : u > 0.5 ? "Rows move: 5 families" : "16 tables", r.x + r.w / 2, r.y + (narrow ? 4 : -12));
  },

  draw(p, now) {
    const g = this.cv.getContext("2d");
    const { w, h, d } = this;
    g.setTransform(d, 0, 0, d, 0, 0);
    g.globalAlpha = 1;
    g.fillStyle = PAPER;
    g.fillRect(0, 0, w, h);
    this.cv.style.touchAction = Math.round(p) === 5 ? "none" : "";
    // What a reader has done with the planes, and the way back.
    const ms = performance.now();
    let trail = this.trail;
    let x = trail.length;
    if (this.swing) {
      const u = still ? 1 : clamp((ms - this.swing.t) / 1500);
      this.gone = clamp(5 * u);
      trail = [...trail, this.swing];
      this.part = clamp((u - 0.2) / 0.8);
      x += this.part;
      if (u === 1) Object.assign(this, { trail, own: played(trail, trail.length), swing: null });
    }
    // On the way back the moves are undone one after another, the last one first. So the common point never moves.
    if (this.back) {
      const u = still ? 1 : clamp((ms - this.back.t) / Math.min(2600, 500 + 400 * x));
      x = this.back.from * (1 - u);
      this.yaw = mix(this.back.yaw, 0.62, ease(u));
      this.pitch = mix(this.back.pitch, 0.42, ease(u));
      if (u === 1) Object.assign(this, { trail: [], own: FIRST, back: null });
    }
    if (!this.turned && !still) this.yaw = 0.62 + 0.28 * Math.sin(now * 0.22);
    if (p < 2.6) {
      const go = (id) => clamp((past(this, id) - 10) / 150);
      const len = p < 1 ? 0 : p > 1 ? 6 : 2 * go("steps") + go("floor") + 3 * go("walls");
      const k = seg(p, 0.2, 0.8);
      const tent = seg(p, 1.25, 1.95);
      const base = p < 1 ? played(trail, x * (1 - k)) : after(len);
      const rows = base.map((q, i) => q.map((v, c) => mix(v, TENT[i][c], seg(tent, 0.25, 0.75))));
      // Before the steps begin, the first plane swings about its line with the second, as the page moves.
      const at = p === 1 ? past(this, "steps") : 0;
      const hinge = p === 1 ? seg(at, -470, -390) * (1 - seg(at, -90, -10)) : 0;
      const t = hinge * 1.4 * Math.sin(((at + 470) / 460) * 2 * Math.PI);
      if (hinge > 0) rows[0] = add(FIRST[0], FIRST[1], t);
      // Look along the tent, so that one sees through it.
      let [words, clear] = read(p < 1 ? 0 : len);
      if (p < 0.8 && trail.length) [words, clear] = [this.own.map((q) => says(q)), this.back || k > 0 ? 0 : this.swing ? 1 - this.gone : 1];
      if (hinge > 0) words = ["E₁ + tE₂ = 0", ...words.slice(1)];
      if (tent > 0) [words, clear] = [tent < 0.5 ? words : TENT.map((q) => says(q)), clamp(4 * Math.abs(tent - 0.5) - 1)];
      // The tent is first seen from the side, and then along its lines.
      const side = this.p >= 2 && this.p < 3 ? 1 - ease(clamp((past(this, "tent") + 40) / 260)) : p < 2 ? 1 : 0;
      this.planes(g, 1 - seg(p, 2.15, 2.5), rows, mix(2.2, 0.55, tent), POINT.map((v, i) => mix(v, INSIDE[i], tent)), mix(this.yaw, (this.yaw - 0.62) * (this.turned ? 1 : 0.12) + ALONG[0] + 0.5 * side, tent), mix(this.pitch, this.pitch - 0.42 + ALONG[1] + 0.12 * side, tent), 1 - seg(tent, 0, 0.25), words, clear, hinge);
      window.__planes = words;
    }
    const near = (k) => (p === k ? 1 : ease(clamp(1.35 - 2.7 * Math.abs(p - k))));
    if (near(3) > 0) this.board(g, near(3));
    if (near(4) > 0) this.roads(g, near(4), now);
    else if (this.race?.a) this.race = { T: this.race.T };
    if (near(5) > 0) this.stamping(g, near(5), now);
    if (near(6) > 0) this.block(g, near(6), p < 6 ? 0 : p > 6 ? 6 : clamp((past(this, "slide") - 130) / 360) * 6, this.yaw, this.pitch);
    if (near(7) > 0) this.families(g, near(7));
    g.globalAlpha = 1;
  },
};
