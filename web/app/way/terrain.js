import { Land } from "./land.js";
// The library as a country of mountains with a grove on it. The land is computed from the prerequisites (land.js): what
// stands higher rests on more. On it a tree is a chapter, a bough a reading, a leaf a definition or a theorem; shrubs are
// what no reading tells yet. One comes nearer by steps, and each step has one picture and one kind of name. Only what has
// its name in the picture can be chosen.
const TAU = Math.PI * 2;
// The landscape turns at most half a radian to either side. Five intervals
// on each side keep the labels close to the projection of their hill.
const MAX_YAW = 0.5;
const STEPS = 5;
const clampTo = (v, a, b) => Math.min(b, Math.max(a, v));
const smooth = (t) => {
  t = clampTo(t, 0, 1);
  return t * t * (3 - 2 * t);
};
const mixed = (a, b, t) => a + (b - a) * t;
const tint = (a, b, t) => a.map((v, i) => v + (b[i] - v) * t);
const rgb = (c, o = 1) => `rgb(${c.map(Math.round).join(" ")}${o < 1 ? ` / ${o}` : ""})`;
const plain = (h) => {
  const d = document.createElement("div");
  d.innerHTML = h;
  d.querySelectorAll("annotation").forEach((x) => x.remove());
  return d.textContent.replace(/\s+/g, " ").trim();
};
/** A stem that starts in a direction (0 is up) and bends: the point and the direction after a share of its length. */
const stem = (x, y, a, L, k) => (t) => {
  const b = a + k * t;
  return Math.abs(k) < 1e-3
    ? [x + Math.sin(a) * L * t, y + Math.cos(a) * L * t, a]
    : [x + ((Math.cos(a) - Math.cos(b)) * L) / k, y + ((Math.sin(b) - Math.sin(a)) * L) / k, b];
};

export function plant(D) {
  const R = D.readings,
    PLACE = [
      ["linear", [62, 112, 70]],
      ["groups", [44, 92, 62]],
      ["logic", [122, 128, 52]],
      ["combinatorics", [140, 128, 46]],
      ["geometry", [54, 116, 104]],
      ["rings", [84, 120, 54]],
      ["categories", [104, 122, 78]],
      ["probability", [58, 106, 116]],
      ["numbers", [110, 122, 42]],
      ["topology", [46, 104, 98]],
      ["analysis", [36, 88, 88]],
      ["algebra", [90, 116, 66]],
      ["fields", [74, 110, 48]],
      ["physics", [66, 112, 122]],
    ];
  const high = [],
    height = (i) => (high[i] ??= R[i].n.length ? 1 + Math.max(...R[i].n.map(height)) : 0);
  R.forEach((_, i) => height(i));
  const shown = R.map(() => []),
    fam = D.families.map(() => []);
  D.entries.forEach((e, i) => {
    // Techniques belong to the reference, not to any one subject.
    const t = D.families[e[7]][1];
    if (t !== null && t >= 0) (e[4] ? shown[e[5][0]] : fam[e[7]]).push(i);
  });
  const byName = (a, b) => D.entries[a][1].localeCompare(D.entries[b][1]);
  const where = new Map(),
    trees = [];
  for (const { id } of D.subjects) if (!PLACE.some(([key]) => key === id)) PLACE.push([id, [77, 112, 92]]);
  for (const [id, green] of PLACE.filter(([id]) => D.subjects.some((x) => x.id === id))) {
    const s = D.subjects.findIndex((x) => x.id === id),
      boughs = [];
    // The crown: chapters from the lowest to the topmost, on the two sides in turn.
    const qs = [...new Set(R.flatMap((r) => (r.t === s && s >= 0 ? [r.q] : [])))]
      .map((q) => {
        const l = R.flatMap((r, i) => (r.q === q && r.t === s ? [i] : [])).sort((x, y) => high[x] - high[y] || x - y);
        return { q, l, h: l.reduce((t, i) => t + high[i], 0) / l.length };
      })
      .sort((x, y) => x.h - y.h);
    qs.forEach(({ q, l }) =>
      boughs.push({ q, text: D.inquiries[q].name, twigs: l.map((i) => ({ reading: i, text: R[i].p, leaves: shown[i] })) }),
    );
    // The shrubs: what no reading tells yet, one for each field of the subject, with a frond for a theme.
    const cut = (f, most) => {
      const n = Math.ceil(f.leaves.length / most);
      return Array.from({ length: n }, (_, k) => {
        const l = f.leaves.slice(Math.round((k * f.leaves.length) / n), Math.round(((k + 1) * f.leaves.length) / n));
        return { text: n === 1 ? f.text : `${f.text}, ${k + 1}`, leaves: l };
      });
    };
    const fields = D.themes
      .filter((x) => x[0] === s)
      .map(([, h, l]) => {
        const own = l.filter((f) => fam[f].length),
          n = own.reduce((a, f) => a + fam[f].length, 0),
          most = clampTo(Math.ceil(n / Math.max(4, 17 - own.length)), 13, 18);
        return { text: h, twigs: own.flatMap((f) => cut({ text: D.families[f][0], leaves: fam[f].sort(byName) }, most)) };
      });
    const ferns = fields.filter((f) => f.twigs.length);
    // Every chapter is a tree with its foot on the land, and every shrub grows near the chapters that its entries rest on.
    [...boughs, ...ferns].forEach((b, i) => {
      const fern = b.q === undefined,
        on = new Map();
      if (fern)
        b.twigs.forEach((w) =>
          w.leaves.forEach((e) => D.entries[e][5].forEach((r) => on.set(R[r].q, (on.get(R[r].q) ?? 0) + 1 / D.entries[e][5].length))),
        );
      const top = [...on].sort((x, y) => y[1] - x[1]).slice(0, 3);
      Object.assign(b, {
        fern,
        on: new Map(top),
        a: 0,
        from: 0,
        long: 1,
        bend: (((i * 0.618) % 1) - 0.5) * 0.3,
        turn: 0,
        shade: ((i * 0.382) % 1) - 0.5,
        size: fern ? 0.5 : 0.8 + 0.09 * Math.min(6, b.twigs.length),
      });
    });
    const t = { s, id, text: D.subjects[s].title, boughs: [...ferns, ...boughs], green, at: [0, 0] };
    if (!t.boughs.length) continue;
    const k = trees.push(t) - 1;
    t.boughs.forEach((b, j) =>
      b.twigs.forEach((w, i) => {
        w.reading !== undefined && where.set(`r${w.reading}`, [k, j, i]);
        w.leaves.forEach((e, l) => where.set(`e${e}`, [k, j, i, l]));
      }),
    );
  }
  // What each subject rests on, by the readings that need one of another.
  trees.forEach((t) => {
    const m = new Map();
    R.forEach((r) => r.t === t.s && r.n.forEach((j) => R[j].t !== t.s && m.set(R[j].t, (m.get(R[j].t) ?? 0) + 1)));
    const most = Math.max(...m.values());
    t.on = [...m].filter(([, n]) => n > 1 && n >= most * 0.4).map(([s, n]) => [trees.findIndex((x) => x.s === s), n]);
  });
  const list = trees.flatMap((t, k) =>
    t.boughs.map((b, j) => ({
      b,
      k,
      j,
      s: t.s,
      q: b.q,
      part: b.q === undefined ? undefined : D.inquiries[b.q].b,
      on: b.on,
      r: b.fern ? 0.55 : 1,
    })),
  );
  return { trees, where, list, lands: {} };
}

/** Lines around the coast, each further out: where the sea grows deep. */
function shoals(L) {
  const pad = 46,
    gx = L.gx + 2 * pad,
    gy = L.gy + 2 * pad,
    d = new Float32Array(gx * gy).fill(1e3);
  for (let r = 0; r < L.gy; r++) for (let c = 0; c < L.gx; c++) if (L.Z[r * L.gx + c] > 0.03) d[(r + pad) * gx + c + pad] = 0;
  const pass = (from, to, by) => {
    for (let i = from; i !== to; i += by)
      for (const [n, w] of [[-by, 1], [-by * gx, 1], [-by * (gx + 1), 1.414], [-by * (gx - 1), 1.414]]) {
        const v = d[i + n] + w;
        if (v < d[i]) d[i] = v;
      }
  };
  pass(gx + 1, gx * gy, 1);
  pass(gx * gy - gx - 2, 0, -1);
  let z = d.map((v) => -v);
  for (let t = 0; t < 16; t++) {
    const n = z.slice();
    for (let i = gx + 1; i < gx * gy - gx - 1; i++) n[i] = (z[i] * 4 + (z[i - 1] + z[i + 1] + z[i - gx] + z[i + gx]) * 2 + z[i - gx - 1] + z[i - gx + 1] + z[i + gx - 1] + z[i + gx + 1]) / 16;
    z = n;
  }
  return [-23, -15, -8.5, -3.6].map((v) => Land.rings(z, gx, gy, v).map((l) => l.map(([u, w]) => [L.x0 + (u - pad) * L.step, L.y0 + (w - pad) * L.step])));
}

/** What a search met. Not gold, which means that something is done. */
const FOUND = [198, 66, 72];
export class Terrain {
  static style = {
    ground: [226, 236, 212],
    line: [168, 190, 146],
    air: [250, 252, 247],
    ink: "#1b2c21",
    soft: "#50675a",
    bark: [92, 84, 58],
    halo: "#f6faef",
    // From the shore over meadows and high pasture to bare rock and snow.
    land: [
      [0, [244, 236, 204]],
      [0.05, [224, 230, 178]],
      [0.16, [190, 212, 142]],
      [0.32, [158, 190, 116]],
      [0.46, [178, 186, 112]],
      [0.58, [214, 190, 128]],
      [0.72, [221, 178, 140]],
      [0.86, [232, 208, 190]],
      [1.02, [253, 250, 244]],
    ],
  };
  /** The light of four hours. wash is laid over the finished picture like a glass, names and lamps are not under it. */
  static hours = {
    morning: { sky: [253, 243, 226], far: [226, 236, 224], sea: [150, 201, 200], shoal: [214, 235, 217], wash: [255, 246, 232], ink: [24, 46, 36], halo: "#fbf9ec", shade: 0.17, cloud: [255, 252, 245] },
    day: { sky: [246, 250, 243], far: [214, 234, 226], sea: [134, 192, 189], shoal: [212, 236, 215], wash: null, ink: [16, 34, 26], halo: "#f8fbf0", shade: 0.17, cloud: [255, 255, 252] },
    evening: { sky: [255, 226, 196], far: [250, 214, 196], sea: [186, 200, 226], shoal: [246, 232, 214], wash: [255, 218, 196], ink: [58, 30, 40], halo: "#fff1e0", shade: 0.24, cloud: [255, 232, 214] },
    night: { sky: [20, 38, 58], far: [30, 58, 78], sea: [150, 190, 204], shoal: [190, 220, 222], wash: [92, 126, 160], ink: [250, 243, 218], halo: "rgb(14 34 48 / .78)", shade: 0.3, cloud: [92, 122, 152], lamps: true },
  };
  constructor(canvas, D, F, hooks) {
    Object.assign(this, {
      canvas,
      D,
      F,
      hooks,
      top: canvas.getContext("2d"),
      sheet: document.createElement("canvas"),
      hour: hooks.hour ?? "day",
      laid: 0,
      hands: new Map(),
      // Empty until the first drawing: a pointer can be on the land before that.
      named: [],
      spots: [],
      frame: 0,
      over: null,
      lit: null,
      rise: 1,
      yaw: Terrain.last?.yaw ?? 0,
      path: Terrain.last?.path ?? [],
      deep: Terrain.last?.path.length ?? 0,
      turn: 0,
    });
    // The land is one picture and what is laid on it another. Clouds drift between the two.
    this.sheet.className = "ground";
    this.sheet.setAttribute("aria-hidden", "true");
    canvas.after(this.sheet);
    this.cx = this.sheet.getContext("2d");
    this.still = matchMedia("(prefers-reduced-motion: reduce)").matches;
    this.gone = new AbortController();
    // It also reports once at the start, when nothing has changed yet.
    this.see = new ResizeObserver(() => (canvas.clientWidth !== this.w || canvas.clientHeight !== this.h) && this.size());
    this.see.observe(canvas);
    if (document.fonts.status !== "loaded") document.fonts.ready.then(() => {
      if (!this.gone.signal.aborted) {
        this.nameLayout = null;
        this.stir();
      }
    });
    // The land rises once in a visit. After that the reader has come for something else.
    let risen = !!Terrain.last || this.still;
    try {
      risen ||= !!sessionStorage.getItem("arche-risen");
      sessionStorage.setItem("arche-risen", "1");
    } catch {}
    if (!risen) {
      this.rise = 0;
      this.run("rise", 1, 1500);
    }
    this.listen(this.gone.signal);
    this.size(true);
  }
  destroy() {
    this.gone.abort();
    this.see.disconnect();
    clearTimeout(this.fine);
    cancelAnimationFrame(this.frame);
    cancelAnimationFrame(this.laid);
    clearTimeout(this.rest);
    this.sheet.remove();
    Terrain.last = { yaw: this.yaw, path: this.path.slice(0, Math.round(this.deep)) };
  }
  /** The land for the shape of the window, wide or tall, and how large it is in it. */
  arrange() {
    const { w: W, h: H, F, D } = this,
      slim = W < 560,
      inn = (this.inn = this.hooks.room?.(W, H) ?? { l: 0, r: 0, t: 0, b: 0 }),
      wide = slim ? 0.62 : (W - inn.l - inn.r) / (H - inn.t - inn.b) < 1.45 ? 1.2 : 1.75;
    const L = (this.L = F.lands[wide] ??= Land.restore(D.lands[wide]));
    this.tilt = 0.6;
    this.lift = slim ? 0.6 : 0.52;
    if (!L.sheets) {
      L.sheets = [];
      const step = 0.052;
      for (let i = 0; i < 21; i++) {
        const z = 0.03 + i * step,
          r = L.rings(z);
        // While the land moves, every second point of a shore is enough.
        if (r.length) L.sheets.push({ z, r, step, rough: r.map((l) => (l.length > 16 ? l.filter((_, i) => i % 2) : l)) });
      }
      L.shoals = shoals(L);
    }
    F.list.forEach((x, i) => {
      x.at = L.at[i];
      x.b.at = L.at[i];
      x.b.z = L.height(...L.at[i]);
      x.b.S = L.reach * (slim ? 0.82 : 0.86) * x.b.size;
    });
    F.trees.forEach((t) => {
      const l = t.boughs.some((b) => !b.fern) ? t.boughs.filter((b) => !b.fern) : t.boughs;
      t.at = [0, 1].map((k) => l.reduce((a, b) => a + b.at[k], 0) / l.length);
    });
    this.unit = 1;
    this.stamps = null;
    this.nameLayout = null;
    let x0 = 9,
      x1 = -9,
      y0 = 9,
      y1 = -9;
    F.list.forEach(({ b }) => {
      const [x, y] = this.ground(...b.at, b.z, 1, 0);
      x0 = Math.min(x0, x);
      x1 = Math.max(x1, x);
      y0 = Math.min(y0, y - b.S);
      y1 = Math.max(y1, y);
    });
    L.sheets[0].r.flat().forEach(([x, y]) => {
      const g = this.ground(x, y, L.sheets[0].z, 1, 0);
      x0 = Math.min(x0, g[0]);
      x1 = Math.max(x1, g[0]);
      y1 = Math.max(y1, g[1]);
    });
    const low = slim ? 62 : 70,
      u = Math.min((W - inn.l - inn.r - (slim ? 18 : 40)) / (x1 - x0), (H - inn.t - inn.b - low - 14) / (y1 - y0));
    this.unit = u;
    this.base = { x: ((x0 + x1) / 2) * u - (inn.l - inn.r) / 2, y: ((y0 + y1) / 2) * u + (low - 14 - inn.t + inn.b) / 2 };
  }
  /** At first the drawing waits for the next frame, so that what is shown on the land is drawn with it. */
  size(first) {
    const d = Math.min(2, devicePixelRatio || 1),
      c = this.canvas;
    this.w = c.clientWidth;
    this.h = c.clientHeight;
    for (const x of [c, this.sheet]) {
      x.width = this.w * d;
      x.height = this.h * d;
      x.getContext("2d").setTransform(d, 0, 0, d, 0, 0);
    }
    this.dense = this.grain = d;
    cancelAnimationFrame(this.frame);
    this.frame = 0;
    if (this.w) this.arrange();
    first ? this.stir() : this.draw();
  }
  /** On a device that cannot keep up, the land is drawn with fewer points while it moves. The names stay sharp. */
  pace() {
    const now = performance.now();
    if (this.quick && this.moving && now - this.moving < 400) {
      this.slow = mixed(this.slow ?? 16, now - this.moving, 0.3);
      if (this.slow > 30) this.weak = true;
    }
    // A large window has more points than anybody sees while the land turns.
    const most = Math.sqrt(2.6e6 / (this.w * this.h));
    this.moving = this.quick ? now : 0;
    const d = this.quick ? Math.min(this.dense, most) * (this.weak ? 0.7 : 1) : this.dense;
    if (this.grain === d) return;
    this.grain = d;
    this.sheet.width = this.w * d;
    this.sheet.height = this.h * d;
    this.cx.setTransform(d, 0, 0, d, 0, 0);
  }
  stir() {
    if (this.gone.signal.aborted) return;
    this.frame ||= requestAnimationFrame(() => this.draw());
  }
  run(what, to, long = 750) {
    if (this.still) {
      this[what] = to;
      return this.stir();
    }
    (this.going ??= {})[what] = { from: this[what], to, since: performance.now(), long };
    this.stir();
  }
  get level() {
    return Math.round(this.deep);
  }
  /** goals: [{ want, ink }], found: names of entries and readings that a search met. */
  show({ goals = [], found = null, had = null, next = [], order = [] } = {}) {
    const lit = new Map(),
      leaves = new Map(),
      put = (m, k, c) => m.set(k, [...(m.get(k) ?? []), c]);
    goals.forEach((g) => g.want.forEach((i) => put(lit, `r${i}`, g.ink)));
    found?.forEach((k) => {
      const w = this.F.where.get(k);
      if (!w) return;
      if (k[0] === "e") put(leaves, k, FOUND);
      const t = this.F.trees[w[0]].boughs[w[1]].twigs[w[2]];
      t.mark = `${w[0]}/${w[1]}/${w[2]}`;
      if (!lit.has(t.mark)) lit.set(t.mark, [FOUND]);
    });
    Object.assign(this, { lit: goals.length || found?.length > 1 ? lit : null, leaves, had, next: new Map(next.map((n) => [n.i, n.ink])) });
    // Every way between two chapters of the journeys once, however many of them it serves.
    const ways = new Map();
    goals.forEach((g) => Land.trail(this.D, g.want).forEach(([to, from]) => ways.set(`${from}-${to}`, { from, to })));
    this.ways = [...ways.values()];
    // From where the reader is, the next two stretches: always on to the chapter that comes first in their order.
    const rank = new Map();
    order.forEach((q) => rank.has(q) || rank.set(q, rank.size));
    this.ahead = [];
    for (let q = next.length ? this.D.readings[next[0].i]?.q : undefined; q !== undefined && this.ahead.length < 2; ) {
      const to = this.ways.filter((w) => w.from === q && rank.has(w.to)).sort((a, b) => rank.get(a.to) - rank.get(b.to))[0];
      if (to) this.ahead.push(to);
      q = to?.to;
    }
    // A subject that is a goal of its own has the colour of that goal beside its name.
    this.marks = goals.length > 1 ? new Map(goals.filter((g) => g.subject !== undefined).map((g) => [g.subject, g.ink])) : new Map();
    this.nameLayout = null;
    this.stamps = null;
    this.stir();
  }
  face(a, long = 900) {
    this.run("yaw", a, long);
  }
  /** Goes to a place: a tree, a bough on it, a sprig on that. */
  go(path, long) {
    const same = path.every((v, i) => this.path[i] === v);
    if (!same && path.length <= this.deep) {
      this.path = path;
      this.deep = Math.max(0, path.length - 0.6);
    } else if (!same || path.length > this.path.length) this.path = path;
    this.turn = 0;
    this.over = null;
    if (this.level === 0 && path.length) this.face(0, 700);
    this.run("deep", path.length, long ?? 620 + 180 * Math.abs(path.length - this.deep));
  }
  home() {
    this.go([]);
  }
  step(by) {
    if (by < 0) return this.go(this.path.slice(0, Math.max(0, this.level - 1)));
    const o = this.over ?? this.middle();
    if (o && this.level < 3) this.go(o.slice(0, this.level + 1));
  }
  middle() {
    const l = this.spots?.filter((s) => s.path.length === this.level + 1);
    return l?.sort((a, b) => Math.hypot(a.x - this.w / 2, a.y - this.h / 2) - Math.hypot(b.x - this.w / 2, b.y - this.h / 2))[0]?.path;
  }
  beside(by) {
    const p = this.path.slice(0, this.level);
    if (!p.length) return this.run("yaw", clampTo(this.yaw + by * 0.2, -MAX_YAW, MAX_YAW), 350);
    const [t, b] = p,
      n = p.length === 1 ? this.F.trees.length : p.length === 2 ? this.F.trees[t].boughs.length : this.F.trees[t].boughs[b].twigs.length;
    p[p.length - 1] = (p.at(-1) + by + n) % n;
    this.path = p;
    this.deep = p.length - 0.35;
    this.run("deep", p.length, 420);
  }

  // ── Where things are ───────────────────────────────────────────────────
  /** A place on the land, seen slantwise from the front. */
  ground(x, y, z = this.L.height(x, y), up = clampTo(this.rise * 1.7, 0, 1), yaw = this.yaw) {
    const c = Math.cos(yaw),
      s = Math.sin(yaw),
      u = this.unit;
    return [(x * c - y * s) * u, -((x * s + y * c) * this.tilt + z * this.lift * up) * u];
  }
  bough(b) {
    return stem(0, 0, 0, 1, b.bend);
  }
  /** Folded, a bough is a narrow frond. When one comes to it, it opens so that every sprig has its place. */
  sprig(b, i, open) {
    const n = b.twigs.length,
      last = i === n - 1,
      u = n === 1 ? 1 : i / (n - 1),
      side = last ? 0 : i % 2 ? 1 : -1,
      t = last ? 0.97 : mixed(b.fern ? 0.04 : 0.34, b.fern ? 0.7 : 0.88, n < 3 ? 0.5 : i / (n - 2 || 1)),
      near = Math.min(0.5, 2.1 / (n + 2));
    const long = b.long * mixed(b.fern ? 0.62 * (1 - 0.3 * u) : 0.44 * (1 - 0.32 * u), last ? 0.24 : 0.17 + 0.42 * near, open);
    return { t, a: side * mixed(b.fern ? 1.05 : 0.8, 1.02 - 0.3 * u, open), long, bend: -side * mixed(0.25, 0.55, open) };
  }
  leaf(n, i, open) {
    const last = i === n - 1,
      side = last ? 0 : i % 2 ? 1 : -1,
      t = last ? 0.9 : n < 3 ? 0.42 : mixed(0.14, 0.82, i / (n - 2 || 1));
    return {
      t,
      a: side * mixed(0.72, 0.95, open),
      long: Math.min(mixed(0.42, 0.34, open), mixed(2.4, 2.1, open) / (n + 2)) * (last ? 1.15 : 1),
    };
  }
  /** The picture for a place: what stands in the middle, how large, and how far the page is turned so that it stands upright. */
  frameOf(path) {
    if (!path.length) return { ...this.base, k: 1, roll: 0 };
    const t = this.F.trees[path[0]],
      u = this.unit,
      H = this.h,
      pts = [];
    let roll = 0;
    if (path.length === 1)
      t.boughs.forEach((b) => {
        const [x, y] = this.ground(...b.at, b.z, 1),
          S = b.S * u;
        pts.push([x - S * 0.4, y], [x + S * 0.4, y], [x, y - S * 1.1]);
      });
    else {
      const b = t.boughs[path[1]],
        [gx, gy] = this.ground(...b.at, b.z, 1),
        S = b.S * u,
        put = (p) => pts.push([gx + p[0] * S, gy - p[1] * S]),
        at = this.bough(b);
      if (path.length === 2) {
        put(at(0));
        put(at(1));
        b.twigs.forEach((_, i) => {
          const g = this.sprig(b, i, 1),
            p = at(g.t),
            q = stem(p[0], p[1], p[2] + g.a, g.long, g.bend);
          put(q(0.6));
          put(q(1.08));
        });
      } else {
        const g = this.sprig(b, path[2], 1),
          p = at(g.t),
          q = stem(p[0], p[1], p[2] + g.a, g.long, g.bend),
          a = q(0),
          e = q(1),
          n = Math.max(1, b.twigs[path[2]].leaves.length);
        roll = -Math.atan2(e[0] - a[0], e[1] - a[1]);
        put(a);
        for (let l = 0; l < n; l++) {
          const c = this.leaf(n, l, 1),
            m = q(c.t),
            d = m[2] + c.a;
          put([m[0] + Math.sin(d) * c.long * g.long, m[1] + Math.cos(d) * c.long * g.long]);
        }
      }
    }
    const c = Math.cos(roll),
      s = Math.sin(roll),
      X = pts.map(([x, y]) => x * c - y * s),
      Y = pts.map(([x, y]) => x * s + y * c),
      [x0, x1, y0, y1] = [Math.min(...X), Math.max(...X), Math.min(...Y), Math.max(...Y)],
      mx = (x0 + x1) / 2,
      my = (y0 + y1) / 2 + 0;
    // Room is left at the sides for the names, and below for where one is.
    const k = Math.min((H - (this.w < 520 ? 100 : 110)) / (y1 - y0), (this.w * (this.w < 520 ? 0.36 : 0.45)) / (x1 - x0)),
      off = 22 / k;
    return { x: mx * c + (my + off) * s, y: -mx * s + (my + off) * c, k, roll };
  }
  view() {
    const lo = Math.floor(this.deep),
      hi = Math.min(this.path.length, Math.ceil(this.deep)),
      a = this.frameOf(this.path.slice(0, lo));
    if (hi <= lo) return a;
    const b = this.frameOf(this.path.slice(0, hi)),
      t = smooth(this.deep - lo),
      k = a.k * (b.k / a.k) ** t,
      m = Math.abs(b.k - a.k) < 1e-6 ? t : (1 / a.k - 1 / k) / (1 / a.k - 1 / b.k);
    return { x: mixed(a.x, b.x, m), y: mixed(a.y, b.y, m), k, roll: mixed(a.roll, b.roll, t) };
  }

  // ── Drawing ────────────────────────────────────────────────────────────
  draw() {
    this.frame = 0;
    if (!this.w || !this.h) return;
    for (const [k, g] of Object.entries(this.going ?? {})) {
      const t = clampTo((performance.now() - g.since) / g.long, 0, 1);
      this[k] = mixed(g.from, g.to, k === "deep" ? t * t * (3 - 2 * t) : 1 - (1 - t) ** 3);
      if (t < 1) this.stir();
      else delete this.going[k];
    }
    this.quick = !!(this.hands.size || Object.keys(this.going ?? {}).length);
    this.pace();
    clearTimeout(this.fine);
    if (this.quick) this.fine = setTimeout(() => this.stir(), 160);
    const { cx, F, w: W, h: H } = this,
      st = Terrain.style;
    const v = this.view(),
      c = Math.cos(v.roll),
      s = Math.sin(v.roll);
    this.to = (x, y) => {
      const X = (x - v.x) * v.k,
        Y = (y - v.y) * v.k;
      return [W / 2 + X * c - Y * s, H / 2 + X * s + Y * c];
    };
    this.roll = v.roll;
    this.k = v.k;
    this.spots = [];
    cx.clearRect(0, 0, W, H);
    this.lamps = [];
    this.flag = null;
    this.water(1 - smooth(clampTo(this.deep - 1, 0, 1) * 1.5));
    const [t0, b0, w0] = this.path,
      d1 = clampTo(this.deep - 1, 0, 1);
    this.land(1 - smooth(d1 * 1.5));
    if (this.deep < 1.6) this.trails(1 - smooth(d1 * 1.7));
    // While the land only turns, its trees stay as they are and are laid on it like cut paper.
    const still = this.quick && !this.deep && this.rise >= 1;
    const order = F.list.map((x) => ({ ...x, g: this.ground(...x.b.at, x.b.z) })).sort((a, b) => a.g[1] - b.g[1]);
    for (const { b, k, j, g } of order) {
      const mine = k === t0,
        own = mine && j === b0;
      const o = own
        ? 1
        : (1 - smooth(d1 * 1.6)) *
          (mine || this.deep < 0.01 ? 1 : mixed(1, 0.13, smooth(this.deep)));
      if (o > 0.01) (still ? this.stamp : this.tree).call(this, F.trees[k], b, k, j, g, o, own, w0);
    }
    this.light();
    // Measure the caption after the breadcrumb has its new contents.
    this.hooks.moved?.(this.path.slice(0, this.level), this.flagAt());
    this.lay();
  }
  setHour(h) {
    if (h === this.hour) return;
    this.hour = h;
    this.stamps = null;
    this.stir();
  }
  /** Points at something. The land stays as it is drawn: only what is laid on it changes. */
  point(p) {
    this.over = p;
    if (!this.frame) this.laid ||= requestAnimationFrame(() => this.gone.signal.aborted || this.lay());
  }
  /** What is laid on the land: the names, and the ways to what is pointed at. */
  lay() {
    this.laid = 0;
    this.cx = this.top;
    this.cx.clearRect(0, 0, this.w, this.h);
    this.words();
    this.cx = this.sheet.getContext("2d");
  }
  /** Where the pennant stands, on the tree of the next reading, or nothing if it is not in sight. */
  flagAt() {
    return this.flag && this.deep < 0.3 && this.rise >= 1 ? { x: this.flag[0], y: this.flag[1], size: clampTo(this.unit * 0.085, 24, 44) } : null;
  }
  /** A tree drawn once for as long as the land only turns. */
  stamp(t, b, k, j, g, o, own, w0) {
    const S = b.S * this.unit,
      d = this.grain,
      [x, y] = this.to(...g),
      key = `${k}/${j}`,
      box = [S * 0.8, S * 1.3, S * 1.9, S * 1.75];
    let c = (this.stamps ??= new Map()).get(key);
    if (!c || c.grain !== d) {
      c = document.createElement("canvas");
      c.grain = d;
      c.width = Math.ceil(box[2] * d);
      c.height = Math.ceil(box[3] * d);
      const [cx, to, lamps, flag] = [this.cx, this.to, this.lamps, this.flag];
      this.cx = c.getContext("2d");
      this.cx.setTransform(d, 0, 0, d, 0, 0);
      this.to = (X, Y) => [X - g[0] + box[0], Y - g[1] + box[1]];
      this.lamps = [];
      this.flag = null;
      const spots = this.spots;
      this.spots = [];
      this.tree(t, b, k, j, g, 1, own, w0);
      c.spots = this.spots.map((s) => ({ ...s, x: s.x - box[0], y: s.y - box[1], foot: [s.foot[0] - box[0], s.foot[1] - box[1]] }));
      this.spots = spots;
      c.lamps = this.lamps.map(([X, Y, R]) => [X - box[0], Y - box[1], R]);
      c.flag = this.flag && [this.flag[0] - box[0], this.flag[1] - box[1]];
      [this.cx, this.to, this.lamps, this.flag] = [cx, to, lamps, flag];
      this.stamps.set(key, c);
    }
    this.cx.globalAlpha = o;
    this.cx.drawImage(c, x - box[0], y - box[1], c.width / d, c.height / d);
    this.cx.globalAlpha = 1;
    c.lamps.forEach(([X, Y, R]) => this.lamps.push([X + x, Y + y, R]));
    c.spots.forEach((s) => this.spots.push({ ...s, x: s.x + x, y: s.y + y, foot: [s.foot[0] + x, s.foot[1] + y] }));
    if (c.flag) this.flag = [c.flag[0] + x, c.flag[1] + y];
  }
  light() {
    const { cx, w: W, h: H } = this,
      h = Terrain.hours[this.hour];
    if (h.wash) {
      cx.globalCompositeOperation = "multiply";
      cx.fillStyle = rgb(h.wash);
      cx.fillRect(0, 0, W, H);
      cx.globalCompositeOperation = "source-over";
    }
    if (!h.lamps) return;
    // The ways that were walked shine too, and the one ahead.
    const o = 1 - smooth(clampTo(this.deep - 1, 0, 1) * 1.7);
    if (o > 0.02) {
      const pair = ({ from, to }) => [this.chapter(from), this.chapter(to)];
      cx.lineCap = cx.lineJoin = "round";
      cx.globalAlpha = o * 0.9;
      cx.strokeStyle = "#ffb657";
      cx.lineWidth = 2.2;
      cx.stroke(this.net([...(this.ways ?? []).filter((w) => this.walked?.(w.from) && this.walked?.(w.to)), ...(this.ahead ?? [])].map(pair)));
      cx.globalAlpha = 1;
    }
    // At night what has been read is lit.
    cx.globalCompositeOperation = "lighter";
    for (const [x, y, r] of this.lamps) {
      const g = cx.createRadialGradient(x, y, 0, x, y, r * 3.4);
      g.addColorStop(0, "rgb(255 190 90 / .5)");
      g.addColorStop(1, "rgb(255 170 60 / 0)");
      cx.fillStyle = g;
      cx.fillRect(x - r * 4, y - r * 4, r * 8, r * 8);
    }
    cx.globalCompositeOperation = "source-over";
    cx.fillStyle = "#ffe9a8";
    for (const [x, y, r] of this.lamps) (cx.beginPath(), cx.arc(x, y, Math.max(1.3, r * 0.3), 0, TAU), cx.fill());
  }
  /** The sea that the country lies in: far off it is mist, near the shore it grows light. */
  water(o) {
    const { cx, w: W, h: H, L, inn } = this,
      h = Terrain.hours[this.hour],
      un = (c) => (h.lamps ? c : c);
    const g = cx.createLinearGradient(0, 0, 0, H),
      e = clampTo((inn.t + 40) / H, 0.06, 0.4);
    // the wash comes later, so the sky is given as it would be without it
    const raw = (c) => (h.wash ? c.map((v, i) => Math.min(255, (v * 255) / h.wash[i])) : c);
    g.addColorStop(0, rgb(raw(h.sky)));
    g.addColorStop(e, rgb(raw(h.far)));
    g.addColorStop(Math.min(1, e + 0.3), rgb(tint(raw(h.far), un(h.sea), 0.62)));
    g.addColorStop(1, rgb(tint(raw(h.far), un(h.sea), 0.92)));
    cx.fillStyle = g;
    cx.fillRect(0, 0, W, H);
    if (o < 1) {
      cx.globalAlpha = 1 - o;
      const near = cx.createLinearGradient(0, 0, 0, H);
      near.addColorStop(0, "rgb(240 247 236)");
      near.addColorStop(1, "rgb(222 234 204)");
      cx.fillStyle = h.lamps ? "rgb(206 220 214)" : near;
      cx.fillRect(0, 0, W, H);
      cx.globalAlpha = 1;
    }
    if (o <= 0.01) return;
    const rise = clampTo(this.rise * 2, 0, 1);
    L.shoals.forEach((r, i, l) => {
      const P = this.outline(r, 0);
      cx.globalAlpha = o * 0.42 * rise;
      cx.fillStyle = rgb(tint(h.sea, h.shoal, (i + 1) / l.length));
      cx.fill(P, "evenodd");
      cx.globalAlpha = o * 0.5 * rise;
      cx.strokeStyle = "#ffffff";
      cx.lineWidth = i === l.length - 1 ? 1.3 : 0.7;
      cx.stroke(P);
    });
    cx.globalAlpha = 1;
  }
  outline(rings, z, dx = 0, dy = 0) {
    const P = new Path2D();
    for (const l of rings) {
      // through the middles of the segments, so that the paper has no corners
      const p = l.map(([x, y]) => {
        const g = this.ground(x, y, z);
        return this.to(g[0] + dx, g[1] + dy);
      });
      const n = p.length,
        m = (a, b) => [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
      const s = m(p[n - 1], p[0]);
      P.moveTo(s[0], s[1]);
      for (let i = 0; i < n; i++) {
        const e = m(p[i], p[(i + 1) % n]);
        P.quadraticCurveTo(p[i][0], p[i][1], e[0], e[1]);
      }
      P.closePath();
    }
    return P;
  }
  /** The land, cut from paper: a sheet for every step of height, in a low sun from the left. */
  land(o) {
    if (o <= 0.01) return;
    const { cx, L, k: K, w: W } = this,
      st = Terrain.style,
      h = Terrain.hours[this.hour],
      up = clampTo(this.rise * 1.7, 0, 1),
      quick = this.quick,
      thick = L.sheets[0].step * this.lift * this.unit * K * up,
      colour = (z) => {
        const l = st.land,
          i = Math.max(
            1,
            l.findIndex((x) => x[0] >= z),
          ),
          [a, A] = l[i - 1],
          [b, B] = l[i];
        return tint(A, B, clampTo((z - a) / (b - a), 0, 1));
      };
    const fade = 0.34 * smooth(this.deep);
    cx.globalAlpha = o;
    cx.lineJoin = "round";
    // the light falls across the whole country, not across each sheet
    const left = this.to(...this.ground(L.x0, 0, 0, 1))[0],
      right = this.to(...this.ground(L.x0 + L.gx * L.step, 0, 0, 1))[0];
    L.sheets.forEach(({ z, r, rough }, i) => {
      const c = tint(colour(z), st.air, fade),
        P = this.outline(quick ? rough : r, z);
      // its shadow on what lies lower
      cx.fillStyle = `rgb(38 62 58 / ${i ? h.shade * 0.62 : h.shade * 0.5})`;
      for (const f of quick ? [2] : i ? [2.6, 1.5] : [3.4, 2]) {
        cx.save();
        cx.translate(thick * f * 0.95, thick * (f * 0.42 + 0.9));
        cx.fill(P, "evenodd");
        cx.restore();
      }
      const wall = tint(c, z < 0.5 ? [84, 104, 58] : [138, 84, 62], 0.42);
      cx.fillStyle = rgb(wall);
      for (let d = thick; d > 0; d -= quick ? thick : Math.max(2, thick / 2)) {
        cx.save();
        cx.translate(0, d);
        cx.fill(P, "evenodd");
        cx.restore();
      }
      const g = cx.createLinearGradient(left, 0, right, 0);
      g.addColorStop(0, rgb(tint(c, [255, 252, 226], 0.34)));
      g.addColorStop(0.55, rgb(c));
      g.addColorStop(1, rgb(tint(c, [70, 112, 108], 0.2)));
      cx.fillStyle = g;
      cx.fill(P, "evenodd");
      cx.strokeStyle = rgb(tint(c, [255, 255, 242], 0.72));
      cx.lineWidth = clampTo(thick * 0.16, 0.8, 2.4);
      cx.stroke(P);
    });
    cx.globalAlpha = 1;
  }
  /** A way over the land from one chapter to one that rests on it. */
  way(a, b, shift = 0) {
    const [ax, ay] = a.at,
      [bx, by] = b.at,
      dx = bx - ax,
      dy = by - ay,
      l = Math.hypot(dx, dy) || 1,
      bow = Math.min(0.05, l * 0.12),
      out = [];
    for (let i = 0; i <= 18; i++) {
      const u = i / 18,
        e = Math.sin(u * Math.PI) * bow,
        x = ax + dx * u - (dy / l) * e,
        y = ay + dy * u + (dx / l) * e,
        g = this.ground(x, y),
        p = this.to(g[0], g[1]);
      out.push([p[0] + shift * 0.8, p[1] + shift * 0.6]);
    }
    return out;
  }
  stroke(l, colour, w, o = 1, dash = []) {
    const { cx } = this;
    cx.globalAlpha = o;
    cx.strokeStyle = colour;
    cx.lineWidth = w;
    cx.lineCap = cx.lineJoin = "round";
    cx.setLineDash(dash);
    cx.beginPath();
    l.forEach((p, i) => (i ? cx.lineTo(p[0], p[1]) : cx.moveTo(p[0], p[1])));
    cx.stroke();
    cx.setLineDash([]);
    cx.globalAlpha = 1;
  }
  chapter(q) {
    return (this.F.chapter ??= new Map(this.F.list.flatMap((x) => (x.q === undefined ? [] : [[x.q, x.b]])))).get(q);
  }
  /** Many ways as one line, so that where they cross nothing adds up. */
  net(ways) {
    const P = new Path2D();
    for (const [a, b] of ways) if (a && b) this.way(a, b).forEach((p, i) => (i ? P.lineTo(p[0], p[1]) : P.moveTo(p[0], p[1])));
    return P;
  }
  /** What rests on what, as footpaths. They are quiet, and the same for one journey or for ten: those between chapters of
   * the journeys are a little clearer, those already walked are gold, and the next two stretches ahead of the reader stand out. */
  trails(o) {
    const { cx } = this,
      wide = clampTo(this.unit * this.L.reach * 0.02, 1, 2) * (1 + 0.5 * smooth(this.deep)),
      own = new Set(this.ways?.map((w) => `${w.from}-${w.to}`)),
      pair = ({ from, to }) => [this.chapter(from), this.chapter(to)],
      list = this.F.list,
      // Several journeys together touch most of the land. Then their ways are only a hint, and the land stays the land.
      many = own.size > this.L.ridges.length * 0.25,
      [mine, rest] = [[], []];
    this.L.ridges.forEach(({ a, b }) => (own.has(`${list[b].q}-${list[a].q}`) ? mine : rest).push([list[b].b, list[a].b]));
    const line = (P, colour, w, alpha) => {
      cx.globalAlpha = o * alpha;
      cx.strokeStyle = colour;
      cx.lineWidth = w;
      cx.stroke(P);
    };
    cx.lineCap = cx.lineJoin = "round";
    line(this.net(rest), "#fffbe6", wide, own.size ? 0.22 : 0.6);
    if (!own.size) return void (cx.globalAlpha = 1);
    line(this.net(mine), "#fffbe6", wide * (many ? 1 : 1.3), many ? 0.42 : 0.85);
    const walked = this.net((this.ways ?? []).filter((w) => this.walked?.(w.from) && this.walked?.(w.to)).map(pair));
    line(walked, "#fffdf2", wide * 3, 0.9);
    line(walked, "#dd8420", wide * 1.7, 1);
    const ahead = this.net(this.ahead.map(pair));
    line(ahead, "#2c4030", wide * 5.6, 0.16);
    line(ahead, "#fffdf2", wide * 4.4, 1);
    line(ahead, "#c4570f", wide * 2.2, 1);
    cx.globalAlpha = 1;
  }
  blade(x, y, a, L, wide, left, right, o, outline) {
    const { cx } = this,
      dx = Math.sin(a),
      dy = -Math.cos(a),
      nx = -dy * wide * L,
      ny = dx * wide * L,
      ex = x + dx * L,
      ey = y + dy * L,
      mx = x + dx * L * 0.42,
      my = y + dy * L * 0.42;
    cx.globalAlpha = o;
    if (L < 3.4) {
      cx.fillStyle = left;
      cx.beginPath();
      cx.moveTo(x, y);
      cx.lineTo(mx + nx * 0.6, my + ny * 0.6);
      cx.lineTo(ex, ey);
      cx.lineTo(mx - nx * 0.6, my - ny * 0.6);
      cx.fill();
      return;
    }
    const half = (s, f) => {
      cx.fillStyle = f;
      cx.beginPath();
      cx.moveTo(x, y);
      cx.bezierCurveTo(
        x + dx * L * 0.16 + s * nx * 0.95,
        y + dy * L * 0.16 + s * ny * 0.95,
        x + dx * L * 0.62 + s * nx * 1.05,
        y + dy * L * 0.62 + s * ny * 1.05,
        ex,
        ey,
      );
      cx.closePath();
      cx.fill();
    };
    half(-1, left);
    half(1, right);
    if (L > 34) {
      const f = smooth((L - 34) / 50),
        p = (u, s, r) => [x + dx * L * u + s * nx * r, y + dy * L * u + s * ny * r];
      cx.globalAlpha = o * f * 0.55;
      cx.strokeStyle = outline ?? "#fbfdf4";
      cx.lineWidth = Math.max(0.7, L * 0.006);
      cx.lineCap = "round";
      cx.beginPath();
      for (const s of [-1, 1])
        for (let i = 1; i < 7; i++) {
          const u = 0.08 + i * 0.105,
            r = 0.62 * Math.sin(Math.PI * Math.min(1, u + 0.13)) ** 0.9,
            q = p(u, 0, 0),
            e = p(u + 0.15, s, r),
            m = p(u + 0.05, s, r * 0.55);
          cx.moveTo(...q);
          cx.quadraticCurveTo(...m, ...e);
        }
      cx.stroke();
      cx.globalAlpha = o * f;
      cx.lineWidth = Math.max(1, L * 0.012);
      cx.beginPath();
      cx.moveTo(x, y);
      cx.lineTo(...p(0.9, 0, 0));
      cx.stroke();
    }
    cx.globalAlpha = 1;
  }
  line(f, w0, w1, colour, o, to = 1, n = 10) {
    const { cx } = this,
      a = [],
      b = [];
    w0 = Math.max(0.5, w0);
    w1 = Math.max(0.4, w1);
    if (o <= 0.01) return;
    for (let i = 0; i <= n; i++) {
      const p = f((i / n) * to),
        q = f(Math.min(1, ((i + 0.5) / n) * to)),
        z = f(Math.max(0, ((i - 0.5) / n) * to)),
        dx = q[0] - z[0],
        dy = q[1] - z[1],
        l = Math.hypot(dx, dy) || 1,
        w = mixed(w0, w1, i / n) / 2;
      a.push([p[0] - (dy / l) * w, p[1] + (dx / l) * w]);
      b.push([p[0] + (dy / l) * w, p[1] - (dx / l) * w]);
    }
    cx.globalAlpha = o;
    cx.fillStyle = colour;
    cx.beginPath();
    [...a, ...b.reverse()].forEach((p, i) => (i ? cx.lineTo(p[0], p[1]) : cx.moveTo(p[0], p[1])));
    cx.closePath();
    cx.fill();
    cx.globalAlpha = 1;
  }
  tree(t, b, k, j, [gx, gy], o, own, w0) {
    const { cx } = this,
      st = Terrain.style,
      grown = this.rise >= 1 ? 1 : smooth(this.rise * 2.4 - 1 - 0.4 * (b.at[1] / this.L.deep + 0.5));
    if (!grown) return;
    const S = b.S * this.unit * grown,
      px = S * this.k,
      d1 = clampTo(this.deep - 1, 0, 1),
      d2 = clampTo(this.deep - 2, 0, 1),
      at = (x, y) => this.to(gx + x * S, gy - y * S),
      foot = at(0, 0);
    if (foot[0] < -px || foot[0] > this.w + px || foot[1] < -10 || foot[1] > this.h + px * 1.3) return;
    const open = own ? smooth(d1) : 0,
      axis = this.bough(b),
      P = (u) => {
        const p = axis(u);
        return at(p[0], p[1]);
      },
      bark = rgb(tint(t.green, st.bark, 0.6));
    if (d1 < 1) {
      const dusk = Terrain.hours[this.hour].shade * o * (1 - d1);
      this.blade(foot[0], foot[1], 1.86, px * (b.fern ? 0.62 : 0.86), 0.15, "#1f3a34", "#1f3a34", dusk);
    }
    const wood = o * (own ? 1 - smooth(d2 * 1.6) : 1);
    this.line(P, px * mixed(b.fern ? 0.02 : 0.05, 0.012, open), px * 0.005, bark, wood, 0.98);
    const dark = tint(t.green, [18, 46, 38], 0.12 + 0.12 * b.shade),
      base = b.fern ? tint(dark, [206, 220, 176], 0.36) : dark,
      hi = tint(base, [214, 226, 150], b.fern ? 0.2 : 0.3 + 0.1 * b.shade);
    b.twigs.forEach((w, i) => {
      const mine = own && i === w0,
        g = this.sprig(b, i, open),
        q = axis(g.t),
        so = o * (own && !mine ? 1 - smooth(d2 * 1.6) : 1);
      if (so <= 0.01) return;
      const tw = stem(q[0], q[1], q[2] + g.a, g.long, g.bend),
        T = (u) => {
          const p = tw(u);
          return at(p[0], p[1]);
        },
        a = T(0),
        e = T(1),
        len = Math.hypot(e[0] - a[0], e[1] - a[1]);
      if (
        Math.max(a[0], e[0]) < -80 ||
        Math.min(a[0], e[0]) > this.w + 80 ||
        Math.max(a[1], e[1]) < -80 ||
        Math.min(a[1], e[1]) > this.h + 80
      )
        return;
      const inks = this.lit?.get(`r${w.reading}`) ?? this.lit?.get(`${k}/${j}/${i}`),
        had = w.reading !== undefined && this.had?.(w.reading),
        next = this.next?.get(w.reading),
        off = this.lit && !inks;
      if (had) this.lamps.push([e[0], e[1], Math.max(3, len * 0.3)]);
      const found = inks && this.lit.get(`${k}/${j}/${i}`);
      const turned = had && (!this.lit || inks) ? [[236, 164, 62], [210, 122, 30]] : found ? [inks[0], tint(inks[0], [60, 40, 20], 0.16)] : null;
      let L = turned ? turned[0] : off ? tint(hi, [208, 222, 176], 0.5) : inks ? tint(hi, [60, 130, 70], 0.25) : hi,
        D2 = turned ? turned[1] : off ? tint(base, [188, 208, 160], 0.5) : inks ? tint(base, [16, 74, 48], 0.35) : base;
      const oo = so;
      const leafy = smooth((len - 16) / 9),
        an = Math.atan2(e[0] - a[0], a[1] - e[1]);
      if (leafy < 1) this.blade(a[0], a[1], an, Math.max(len * 1.12, inks ? 9 : 0), b.fern ? 0.2 : 0.3, rgb(L), rgb(D2), oo * (1 - leafy));
      if (leafy > 0) {
        const wide = mine ? smooth(d2) : 0;
        this.line(T, Math.max(0.6, len * 0.016), Math.max(0.5, len * 0.007), rgb(tint(D2, st.bark, 0.35)), oo * leafy, 0.93, 6);
        const m = Math.max(1, w.leaves.length);
        for (let l = 0; l < m; l++) {
          const c = this.leaf(m, l, wide),
            r = tw(c.t),
            p = at(r[0], r[1]),
            an2 = r[2] + c.a + this.roll,
            ll = c.long * len,
            entry = w.leaves[l],
            isDef = entry !== undefined && this.D.entries[entry][2] === "definition",
            x = entry !== undefined && this.leaves?.get(`e${entry}`);
          const [A, B] = x
            ? [
                tint(FOUND, [255, 236, 214], 0.36),
                FOUND,
              ]
            : isDef && ll > 7
              ? [tint(L, [250, 250, 232], 0.66), tint(D2, [250, 250, 232], 0.56)]
              : [L, D2];
          this.blade(p[0], p[1], an2, ll, 0.27, rgb(A), rgb(B), oo * leafy, isDef ? rgb(D2) : undefined);
          if (mine && this.level === 3)
            this.spots.push({
              path: [k, j, i, l],
              x: p[0] + Math.sin(an2) * ll * 0.55,
              y: p[1] - Math.cos(an2) * ll * 0.55,
              tip: [p[0] + Math.sin(an2) * ll, p[1] - Math.cos(an2) * ll],
              r: Math.max(12, ll * 0.42),
            });
        }
      }
      if (next && this.deep < 0.6) this.flag = [foot[0], foot[1] - px * 0.02];
      if (next && this.deep >= 0.6) {
        cx.globalAlpha = so;
        cx.fillStyle = rgb(next);
        cx.strokeStyle = "#fff";
        cx.lineWidth = 2;
        const R0 = Math.max(5.5, len * 0.07);
        cx.beginPath();
        cx.arc(e[0], e[1], R0, 0, TAU);
        cx.fill();
        cx.stroke();
        cx.globalAlpha = 1;
      }
      if (own && this.level === 2) this.spots.push({ path: [k, j, i], x: (a[0] + e[0]) / 2, y: (a[1] + e[1]) / 2, tip: e, r: len * 0.42 });
    });
    if (this.level === 1 && k === this.path[0]) {
      const p = P(b.fern ? 0.6 : 0.72);
      this.spots.push({ path: [k, j], x: p[0], y: p[1], tip: p, r: Math.max(12, px * 0.4), fern: b.fern });
    }
    if (this.level === 0) this.spots.push({ path: [k], x: P(0.55)[0], y: P(0.55)[1], foot, r: Math.max(15, px * 0.62), px });
  }

  // ── Names ──────────────────────────────────────────────────────────────
  /** Lay out the names once for this canvas. A name keeps its offset from
   * its own hill as the land turns. Near the edges, make room for neighbours
   * at a few angles, then interpolate both the type and its click target. */
  namePositions(size, bottom) {
    const { cx, F, w: W, h: H, base } = this;
    const project = (at, yaw, z) => {
      const [x, y] = this.ground(...at, z, 1, yaw);
      return [W / 2 + x - base.x, H / 2 + y - base.y];
    };
    const labels = F.trees.map((t, k) => ({
      t, k, w: cx.measureText(t.text).width / 2, home: project(t.at, 0), at: [],
    }));
    const feet = F.list.map(({ b, k }) => {
      const [x, y] = project(b.at, 0, b.z);
      const h = b.S * this.unit;
      return { x, y: y - 0.55 * h, r: h * 0.34, k };
    });
    const row = size * 1.15 + 4;
    const bound = (a, x, y) => [clampTo(x, a.w + 6 + this.inn.l * 0.9, W - a.w - 6), clampTo(y, size + this.inn.t, bottom)];
    const placed = [];
    // Put the widest names down first and prefer clear ground to foliage.
    for (const a of [...labels].sort((a, b) => b.w - a.w)) {
      const [x, y] = a.home;
      let best = Infinity;
      for (let r = 0; r <= 6; r++) {
        for (let i = 0; i < (r ? 16 : 1); i++) {
          const angle = TAU * i / 16;
          const p = bound(a, x + Math.cos(angle) * r * size, y + Math.sin(angle) * r * size * 0.75);
          let cost = Math.hypot(p[0] - x, (p[1] - y) * 1.2);
          if (cost >= best) continue;
          for (const b of placed) if (Math.abs(b.at[STEPS][0] - p[0]) < a.w + b.w + 7 && Math.abs(b.at[STEPS][1] - p[1]) < row) cost += 900;
          for (const f of feet) if (Math.abs(f.x - p[0]) < a.w + f.r && Math.abs(f.y - p[1]) < size / 2 + f.r) cost += f.k === a.k ? 10 : 24;
          if (cost < best) ((best = cost), (a.at[STEPS] = p));
        }
      }
      placed.push(a);
    }
    for (const sign of [-1, 1]) for (let step = 1; step <= STEPS; step++) {
      const i = STEPS + sign * step, prev = i - sign;
      const gaps = [];
      for (const a of labels) {
        const [x, y] = project(a.t.at, sign * step * MAX_YAW / STEPS);
        a.at[i] = bound(a, x + a.at[STEPS][0] - a.home[0], y + a.at[STEPS][1] - a.home[1]);
        // Keep each pair separated on the same axis at both ends of this
        // interval. That also keeps them clear at every intermediate angle.
        for (const b of labels.slice(0, a.k)) {
          const width = a.w + b.w + 7;
          const dx = a.at[prev][0] - b.at[prev][0], dy = a.at[prev][1] - b.at[prev][1];
          const axis = Math.abs(dx) - width > Math.abs(dy) - row ? 0 : 1;
          const [lo, hi] = a.at[prev][axis] < b.at[prev][axis] ? [a, b] : [b, a];
          gaps.push({ lo, hi, axis, gap: axis ? row : width });
        }
      }
      for (let pass = 0; pass < 40; pass++) {
        let clear = true;
        for (const { lo, hi, axis, gap } of gaps) {
          const lack = gap - (hi.at[i][axis] - lo.at[i][axis]);
          if (lack < 0.05) continue;
          clear = false;
          lo.at[i][axis] = Math.max(axis ? size : lo.w + 6, lo.at[i][axis] - lack / 2);
          hi.at[i][axis] = Math.min(axis ? bottom : W - hi.w - 6, hi.at[i][axis] + lack / 2);
        }
        if (clear) break;
      }
    }
    return { labels, bottom };
  }

  words() {
    const { cx, D, F, w: W, h: H, level } = this,
      st = Terrain.style,
      phone = W < 520,
      face = getComputedStyle(this.canvas).fontFamily,
      still = 1 - Math.min(1, Math.abs(this.deep - level) * 5),
      taken = this.hooks.keep?.() ?? [];
    this.named = [];
    if (still <= 0) return;
    cx.lineJoin = "round";
    cx.globalAlpha = still;
    const hr = Terrain.hours[this.hour],
      night = !!hr.lamps;
    const put = (l, x, y, size, ink, side, halo = 5, round = st.halo) =>
      l.forEach((t, i) => {
        cx.textAlign = side;
        const Y = y + (i - (l.length - 1) / 2) * size * 1.13 + size * 0.32;
        if (halo) {
          cx.lineWidth = halo;
          cx.strokeStyle = round;
          cx.strokeText(t, x, Y);
        }
        cx.fillStyle = ink;
        cx.fillText(t, x, Y);
      });
    const wrap = (text, most, lines) => {
      const l = [""];
      for (const w of text.split(" ")) {
        const m = l.at(-1) ? `${l.at(-1)} ${w}` : w;
        if (l.at(-1) && cx.measureText(m).width > most) l.push(w);
        else l[l.length - 1] = m;
      }
      if (l.length > lines) {
        l.length = lines;
        let z = l[lines - 1];
        while (z && cx.measureText(`${z}…`).width > most) z = z.slice(0, -1);
        l[lines - 1] = `${z.replace(/[\s,]+$/, "")}…`;
      }
      return l;
    };
    if (level === 0) {
      const size = phone ? 15 : H < 400 ? 17 : 20,
        on = this.over && new Set(F.trees[this.over[0]].on.map(([j]) => j)),
        bottom = Math.min(H, ...taken.map((r) => r[1])) - size;
      cx.font = `italic ${size}px ${face}`;
      if (this.nameLayout?.bottom !== bottom) this.nameLayout = this.namePositions(size, bottom);
      const pos = STEPS * (1 + clampTo(this.yaw / MAX_YAW, -1, 1));
      const i = Math.min(STEPS * 2 - 1, Math.floor(pos));
      // Whoever points at a subject sees what it rests on: a thread from each of those names to this one.
      const place = ({ at }) => [0, 1].map((d) => mixed(at[i][d], at[i + 1][d], pos - i)),
        to = on && this.nameLayout.labels.find((l) => l.k === this.over[0]);
      if (to) {
        const [x1, y1] = place(to),
          P = new Path2D();
        for (const l of this.nameLayout.labels) {
          if (!on.has(l.k) || l === to) continue;
          const [x0, y0] = place(l);
          P.moveTo(x0, y0);
          P.quadraticCurveTo((x0 + x1) / 2, Math.min(y0, y1) - Math.hypot(x1 - x0, y1 - y0) * 0.22, x1, y1);
        }
        cx.lineCap = "round";
        for (const [colour, w] of [[hr.halo, 5], [night ? "#ffc56b" : "#8a4f0c", 1.7]]) {
          cx.strokeStyle = colour;
          cx.lineWidth = w;
          cx.stroke(P);
        }
      }
      for (const { t, k, at, w } of this.nameLayout.labels) {
        const X = mixed(at[i][0], at[i + 1][0], pos - i),
          Y = mixed(at[i][1], at[i + 1][1], pos - i),
          hot = this.over?.[0] === k,
          up = on?.has(k);
        this.named.push([[X - w, Y - size * 0.55, X + w, Y + size * 0.55], [k]]);
        cx.globalAlpha = still * (this.over && !hot && !up ? 0.5 : 1) * smooth(this.rise * 3 - 2);
        put([t.text], X, Y, size, up ? (night ? "#ffc56b" : "#8a4f0c") : rgb(night ? hr.ink : tint(t.green, hr.ink, 0.72)), "center", 5.5, hr.halo);
        const mark = this.marks?.get(F.trees[k].s);
        if (!mark) continue;
        cx.beginPath();
        cx.arc(X - w - size * 0.36, Y + size * 0.02, size * 0.27, 0, TAU);
        cx.fillStyle = rgb(mark);
        cx.lineWidth = 4;
        cx.strokeStyle = hr.halo;
        cx.stroke();
        cx.fill();
      }
      cx.globalAlpha = 1;
      return;
    }
    // Two columns, each name beside what it names, a fine line between them.
    const t = F.trees[this.path[0]],
      b = level > 1 && t.boughs[this.path[1]],
      w = level > 2 && b.twigs[this.path[2]];
    const items =
      level === 1
        ? t.boughs.map((x, j) => ({ path: [this.path[0], j], text: x.text, pale: x.fern, big: !x.fern }))
        : level === 2
          ? b.twigs.map((x, i) => ({ path: [...this.path.slice(0, 2), i], text: x.text, reading: x.reading }))
          : w.leaves.map((e, l) => ({ path: [...this.path.slice(0, 3), l], text: D.entries[e][1], def: D.entries[e][2] === "definition" }));
    const reach = level === 1 ? [0, 0] : null,
      same = (a, c) => a.length === c.length && a.every((v, i) => v === c[i]);
    items.forEach((x) => {
      x.tip = this.spots.findLast((s) => s.tip && same(s.path, x.path))?.tip;
    });
    const all = items.filter((x) => x.tip),
      xs = this.spots.flatMap((s) =>
        s.path.length === level + 1 ? (level === 1 ? [s.x - s.r * 0.75, s.x + s.r * 0.75] : [s.tip?.[0] ?? s.x]) : [],
      ),
      lo = Math.min(...xs),
      hi = Math.max(...xs),
      col = phone ? W * 0.31 : Math.min(250, W * 0.27);
    // Each side gets those nearest to it, and neither many more than the other.
    const right = [],
      left = [];
    [...all].sort((p, q) => p.tip[0] - q.tip[0]).forEach((x, i) => (i < all.length / 2 ? left : right).push(x));
    for (const [side, l] of [
      [-1, left],
      [1, right],
    ]) {
      const edge = side < 0 ? Math.max(col + 6, Math.min(lo - 18, W / 2 - 20)) : Math.min(W - col - 6, Math.max(hi + 18, W / 2 + 20)),
        X = phone ? (side < 0 ? col : W - col) : clampTo(edge, 60, W - 60);
      l.sort((p, q) => p.tip[1] - q.tip[1]);
      const room = H - 74,
        dense = l.length * 40 > room,
        size = Math.min(phone ? 13 : level === 1 ? 18 : 17, Math.max(10.5, room / l.length / 1.2));
      l.forEach((x) => {
        let z = x.pale ? size - (dense && size < 13 ? 0 : 2) : size;
        const fit = (side < 0 ? X : W - X) - 14,
          set = () => (cx.font = `${x.big || (level === 3 && x.def) ? "italic " : ""}${z}px ${face}`);
        set();
        while (z > 8 && x.text.split(" ").some((q) => cx.measureText(q).width > fit)) ((z -= 0.5), set());
        x.size = z;
        x.font = cx.font;
        x.lines = wrap(x.text, (side < 0 ? X : W - X) - 10, dense ? 1 : phone ? 3 : 2);
        x.hh = x.lines.length * z * 1.13 + (dense ? 4 : 9);
        x.y = x.tip[1];
      });
      const sum = l.reduce((a, x) => a + x.hh, 0),
        squeeze = Math.min(1, room / sum);
      for (let r = 0; r < 80; r++) {
        for (let i = 1; i < l.length; i++) {
          const lack = ((l[i].hh + l[i - 1].hh) / 2) * squeeze - (l[i].y - l[i - 1].y);
          if (lack > 0) ((l[i].y += lack / 2), (l[i - 1].y -= lack / 2));
        }
        l.forEach((x) => (x.y = clampTo(x.y, 12 + x.hh / 2, H - 62 - x.hh / 2)));
      }
      l.forEach((x) => {
        const hot = this.over && same(this.over, x.path),
          o = still * (this.over && !hot ? 0.45 : 1),
          wd = Math.max(
            ...x.lines.map((z) => {
              cx.font = x.font;
              return cx.measureText(z).width;
            }),
          );
        cx.globalAlpha = o * (hot ? 1 : 0.55);
        cx.strokeStyle = hot ? "#c8742a" : "#8fa37e";
        cx.lineWidth = hot ? 1.6 : 0.9;
        cx.beginPath();
        cx.moveTo(X - side * -5, x.y);
        cx.bezierCurveTo(X - side * 26, x.y, x.tip[0] + side * 26, x.tip[1], x.tip[0] + side * 3, x.tip[1]);
        cx.stroke();
        cx.globalAlpha = o;
        cx.font = x.font;
        put(x.lines, X + side * 10, x.y, x.size, night ? (x.pale ? "#b9cbd0" : rgb(hr.ink)) : x.pale ? st.soft : st.ink, side < 0 ? "right" : "left", 5, hr.halo);
        this.named.push([
          side < 0 ? [X - 10 - wd, x.y - x.hh / 2, X - 6, x.y + x.hh / 2] : [X + 6, x.y - x.hh / 2, X + 10 + wd, x.y + x.hh / 2],
          x.path,
        ]);
      });
    }
    cx.globalAlpha = 1;
  }

  // ── Hands ──────────────────────────────────────────────────────────────
  pick(x, y) {
    if (Math.abs(this.deep - this.level) > 0.1) return null;
    const n = this.named.findLast(([r]) => x > r[0] - 6 && x < r[2] + 6 && y > r[1] - 3 && y < r[3] + 3);
    if (n) return n[1];
    let best = null,
      least = 1;
    for (const s of this.spots) {
      const d = Math.hypot(s.x - x, s.y - y) / s.r;
      if (d < least) ((least = d), (best = s.path));
    }
    return best;
  }
  /** A finger is less exact than a pointer: what is nearest counts, if it is near. */
  close(x, y) {
    const d = ([r]) => Math.hypot(Math.max(r[0] - x, 0, x - r[2]), Math.max(r[1] - y, 0, y - r[3])),
      l = [...this.named].sort((a, b) => d(a) - d(b))[0];
    return l && d(l) < 34 ? l[1] : null;
  }
  click(x, y, finger) {
    const p = this.pick(x, y) ?? (finger ? this.close(x, y) : null);
    if (!p) return;
    if (p.length <= 3) return this.go(p);
    this.hooks.pick(`entry-${this.F.trees[p[0]].boughs[p[1]].twigs[p[2]].leaves[p[3]]}`);
  }
  /** Coming nearer by hand follows the hand, and settles at the nearest picture when the hand rests. */
  near(by, x, y) {
    // One picture for one movement of the hand, and what is left of the movement does not run on into the page.
    const now = performance.now();
    if (!this.gate || now - this.gate.at > 240) this.gate = { from: this.level, at: now };
    this.gate.at = now;
    if (by < 0 && this.deep <= 0) return this.gate.from > 0;
    if (by > 0 ? this.deep >= this.gate.from + 1 : this.deep <= this.gate.from - 1) return true;
    if (by > 0 && this.deep >= this.path.length - 1e-6 && this.deep < 3) {
      const p = this.pick(x, y) ?? this.middle();
      if (!p || p.length > 3) return true;
      this.path = p;
      if (p.length === 1) this.face(0, 500);
      this.over = null;
    }
    if (by < 0 && this.deep <= 0) return false;
    delete this.going?.deep;
    this.turn *= 0.8;
    const cap = by > 0 ? Math.min(this.path.length, this.gate.from + 1) : Math.max(0, this.gate.from - 1);
    this.deep = by > 0 ? Math.min(cap, this.deep + by) : Math.max(cap, this.deep + by);
    clearTimeout(this.rest);
    this.toward = by;
    this.rest = setTimeout(() => {
      const f = this.deep % 1,
        to =
          this.toward > 0
            ? f > 0.22
              ? Math.ceil(this.deep)
              : Math.floor(this.deep)
            : f < 0.78
              ? Math.floor(this.deep)
              : Math.ceil(this.deep);
      this.path = this.path.slice(0, Math.max(to, Math.ceil(this.deep)));
      this.run("deep", to, 420);
      setTimeout(() => {
        if (this.level === to) ((this.path = this.path.slice(0, to)), this.stir());
      }, 460);
    }, 130);
    this.stir();
    return true;
  }
  listen(signal) {
    const { canvas, hands } = this,
      o = { signal },
      local = (e) => {
        const b = canvas.getBoundingClientRect();
        return { x: e.clientX - b.left, y: e.clientY - b.top };
      };
    let moved = 0;
    canvas.addEventListener(
      "pointerdown",
      (e) => {
        canvas.setPointerCapture(e.pointerId);
        if (!hands.size) moved = 0;
        this.hooks.hover?.(null, e);
        hands.set(e.pointerId, local(e));
        delete this.going?.yaw;
      },
      o,
    );
    canvas.addEventListener(
      "pointermove",
      (e) => {
        const now = local(e),
          was = hands.get(e.pointerId);
        if (!was) {
          if (e.pointerType !== "mouse") return;
          const p = this.pick(now.x, now.y);
          canvas.style.cursor = p ? "pointer" : this.level < 2 ? "grab" : "default";
          if (String(p) !== String(this.over)) {
            this.point(p);
            // The painted names have to fit in their columns. A long name
            // that has been cut short is still available in full on hover.
            const tree = p && this.F.trees[p[0]];
            const bough = tree?.boughs[p[1]];
            const twig = bough?.twigs[p[2]];
            const title = p?.length === 4 ? this.D.entries[twig.leaves[p[3]]][1] : (twig ?? bough ?? tree)?.text;
            this.hooks.hover?.(title, e);
          }
          return;
        }
        const dx = now.x - was.x;
        moved += Math.abs(dx) + Math.abs(now.y - was.y);
        if (hands.size === 2) {
          const b = [...hands].find(([id]) => id !== e.pointerId)[1],
            gap = (a) => Math.hypot(a.x - b.x, a.y - b.y) || 1;
          this.near(Math.log2(gap(now) / gap(was)) * 0.8, (now.x + b.x) / 2, (now.y + b.y) / 2);
          moved += 9;
        } else if (moved > 4) {
          if (this.level === 0) this.yaw = clampTo(this.yaw + dx * 0.0024, -MAX_YAW, MAX_YAW);
          this.over = null;
          this.stir();
        }
        hands.set(e.pointerId, now);
      },
      o,
    );
    const up = (e) => {
      if (!hands.delete(e.pointerId) || hands.size) return;
      if (this.turn) this.run("turn", 0, 700);
      if (e.type === "pointerup" && moved < 7) {
        const p = local(e);
        this.click(p.x, p.y, e.pointerType !== "mouse");
      }
    };
    canvas.addEventListener("pointerup", up, o);
    canvas.addEventListener("pointercancel", up, o);
    canvas.addEventListener(
      "pointerleave",
      () => {
        this.hooks.hover?.(null);
        if (this.over) this.point(null);
      },
      o,
    );
    canvas.addEventListener(
      "wheel",
      (e) => {
        const p = local(e),
          d = clampTo(-e.deltaY * (e.deltaMode ? 16 : 1), -120, 120) * (e.ctrlKey ? 0.012 : 0.0028);
        // The land fills the window, so the wheel first belongs to the page: it comes nearer only from the page's top.
        const now = performance.now();
        if (d > 0 && !e.ctrlKey && this.deep <= 0 && (scrollY > 4 || now - (this.passed ?? -1e4) < 350)) return void (this.passed = now);
        if (this.near(d, p.x, p.y)) e.preventDefault();
      },
      { signal, passive: false },
    );
    canvas.addEventListener(
      "keydown",
      (e) => {
        if (e.metaKey || e.ctrlKey || e.altKey) return;
        const l = [...this.named].sort((a, b) => (this.level ? a[0][1] - b[0][1] : a[0][0] - b[0][0])),
          i = l.findIndex(([, p]) => String(p) === String(this.over));
        if (e.key === "ArrowDown" || e.key === "ArrowUp") {
          if (l.length) this.point(l[(i + (e.key === "ArrowDown" ? 1 : i < 0 ? 0 : -1) + l.length) % l.length][1]);
        } else if (e.key === "ArrowLeft" || e.key === "ArrowRight") this.beside(e.key === "ArrowRight" ? 1 : -1);
        else if (e.key === "Enter" || e.key === "+" || e.key === "=") {
          const p = this.over ?? this.middle();
          if (p) p.length <= 3 ? this.go(p) : this.hooks.pick(`entry-${this.F.trees[p[0]].boughs[p[1]].twigs[p[2]].leaves[p[3]]}`);
        } else if (e.key === "-" || (e.key === "Escape" && this.level)) this.step(-1);
        else if (e.key === "0") this.home();
        else return;
        e.preventDefault();
        e.stopPropagation();
      },
      o,
    );
  }
}
