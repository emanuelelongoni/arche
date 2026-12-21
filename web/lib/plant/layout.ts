// Where everything stands. A pure function of the data and of the shape of the screen: no measuring,
// no iteration to convergence, no clock. Units are pixels at level 1, the scale at which one
// canopy fills the screen. y grows downward, as on the screen, so the plant grows toward minus y.
import { chance, clamp, fromUp, lerp, onCubic, tangent, TAU, type Cubic, type P } from "./geometry";

export type Role = "spine" | "tangent" | "connection";

export interface AtomIn {
  id: string;
  kind: string;
  /** Title as HTML. */
  title: string;
  /** Title as plain text, to be read aloud. */
  name: string;
  /** Positions, in this development's list, of the atoms it needs. */
  needs: number[];
}
export interface MemberIn {
  handle: string;
  question: string;
  role: Role;
  dev: string | null;
  atoms: AtomIn[];
}
export interface InquiryIn {
  name: string;
  title: string;
  question: string;
  members: MemberIn[];
  edges: { from: string; to: string; optional: boolean }[];
}
export interface PlantIn {
  inquiries: InquiryIn[];
  between: { from: string; to: string }[];
}

export interface Pose extends P {
  /** From straight up, clockwise. */
  a: number;
  /** Length in units. */
  s: number;
}
export interface Leaf {
  id: string;
  kind: string;
  title: string;
  name: string;
  dev: number;
  /** As foliage (level 2), on the frond (level 1), unfolded (level 0). */
  far: Pose;
  mid: Pose;
  near: Pose;
  /** Where on the midrib it is attached, for a leaf that needs no other leaf here. */
  at: number;
  /** Leaves it needs, by index in the scene; the first carries its stalk. */
  needs: number[];
  /** How late it sets off, 0 to 1. */
  delay: number;
  /** A number in [0, 1) of its own, for tone and wind. */
  own: number;
}
export interface Box {
  x0: number;
  y0: number;
  x1: number;
  y1: number;
}
export interface Dev {
  handle: string;
  question: string;
  role: Role;
  dev: string | null;
  inquiry: number;
  at: P;
  side: 1 | -1;
  /** The midrib folded as a frond and unfolded as a stem. */
  frond: Cubic;
  stem: Cubic;
  /** The ground it covers when unfolded. */
  region: Box;
  outline: P[];
  leaves: [number, number];
}
export interface Stem {
  path: Cubic;
  from: number;
  to: number;
  role: Role;
  optional: boolean;
  w0: number;
  w1: number;
}
export interface Canopy {
  name: string;
  title: string;
  question: string;
  centre: P;
  box: Box;
  outline: P[];
  devs: number[];
}
export interface Scene {
  tall: boolean;
  box: Box;
  ground: number;
  canopies: Canopy[];
  devs: Dev[];
  leaves: Leaf[];
  stems: Stem[];
  trunks: { path: Cubic; from: number; to: number; w0: number; w1: number }[];
}

// The five inquiries are placed by hand, each above what it takes from; everything inside them is
// computed. An inquiry not named here goes on top of the rest.
const PLACES: Record<"wide" | "tall", Record<string, P>> = {
  wide: {
    "uniform-fibres": { x: 0, y: 0 },
    quotients: { x: 1330, y: -560 },
    "orbit-sums": { x: -1340, y: -700 },
    "coset-actions": { x: -20, y: -1180 },
    complements: { x: 1360, y: -1560 },
  },
  tall: {
    "uniform-fibres": { x: 0, y: 0 },
    quotients: { x: 330, y: -900 },
    "orbit-sums": { x: -330, y: -1010 },
    "coset-actions": { x: -300, y: -1960 },
    complements: { x: 330, y: -1880 },
  },
};

const FOOT = { wide: { w: 236, up: 112, down: 46 }, tall: { w: 226, up: 84, down: 58 } };

export function layoutPlant(data: PlantIn, tall: boolean): Scene {
  const mode = tall ? "tall" : "wide";
  const scene: Scene = { tall, box: { x0: 0, y0: 0, x1: 0, y1: 0 }, ground: 0, canopies: [], devs: [], leaves: [], stems: [], trunks: [] };

  data.inquiries.forEach((q, qi) => {
    const first = scene.devs.length;
    const spots = tall ? climb(q) : spread(q);
    // Centre the canopy on its place.
    const xs = spots.flatMap((s) => [s.x, s.x + s.side * FOOT[mode].w]);
    const ys = spots.map((s) => s.y);
    const mx = (Math.min(...xs) + Math.max(...xs)) / 2;
    const my = (Math.min(...ys) + Math.max(...ys)) / 2 - 30;
    const place = PLACES[mode][q.name] ?? { x: 0, y: -1000 * (qi + 1) };
    q.members.forEach((m, i) => {
      const s = spots[i];
      scene.devs.push(unfold(m, qi, { x: s.x - mx + place.x, y: s.y - my + place.y }, s.side, mode, scene));
    });
    const mine = q.members.map((_, i) => first + i);
    scene.canopies.push(canopyOf(q, mine, scene, mode));
    scatter(q, scene.canopies[qi], scene);
    const index = new Map(q.members.map((m, i) => [m.handle, first + i]));
    for (const e of q.edges) {
      const a = scene.devs[index.get(e.from)!];
      const b = scene.devs[index.get(e.to)!];
      const role = b.role === "spine" && a.role === "spine" ? "spine" : b.role === "spine" ? a.role : b.role;
      const depth = clamp((a.at.y - scene.canopies[qi].box.y0) / (scene.canopies[qi].box.y1 - scene.canopies[qi].box.y0));
      const w = role === "spine" ? lerp(3.4, 8.5, depth) : 2.6;
      scene.stems.push({
        path: rise(a.at, b.at, `${q.name}/${e.from}/${e.to}`),
        from: index.get(e.from)!,
        to: index.get(e.to)!,
        role: e.optional ? "tangent" : role,
        optional: e.optional,
        w0: e.optional ? 1.2 : w,
        w1: e.optional ? 1.2 : w * 0.55,
      });
    }
  });

  const at = new Map(data.inquiries.map((q, i) => [q.name, i]));
  const root = (i: number) => scene.devs[lowest(scene.canopies[i].devs, scene)].at;
  const crown = (i: number) => scene.devs[highest(scene.canopies[i].devs, scene)].at;
  const pairs = new Map<string, number>();
  for (const b of data.between) pairs.set(`${b.from} ${b.to}`, (pairs.get(`${b.from} ${b.to}`) ?? 0) + 1);
  for (const [key, n] of pairs) {
    const [f, t] = key.split(" ").map((k) => at.get(k));
    if (f === undefined || t === undefined) continue;
    const a = lerpP(crown(f), root(f), 0.45);
    const b = root(t);
    if (b.y > a.y + 200) continue;
    scene.trunks.push({ path: rise(a, b, key, 0.55), from: f, to: t, w0: 13 + 5 * n, w1: 6 + 2 * n });
  }

  const boxes = scene.canopies.map((c) => c.box);
  const box = boxes.reduce((a, b) => ({ x0: Math.min(a.x0, b.x0), y0: Math.min(a.y0, b.y0), x1: Math.max(a.x1, b.x1), y1: Math.max(a.y1, b.y1) }));
  scene.ground = box.y1 + (tall ? 110 : 130);
  scene.box = { ...box, y1: scene.ground + (tall ? 60 : 70) };
  return scene;
}

const lerpP = (a: P, b: P, t: number): P => ({ x: lerp(a.x, b.x, t), y: lerp(a.y, b.y, t) });
const lowest = (d: number[], s: Scene) => d.reduce((a, b) => (s.devs[b].at.y > s.devs[a].at.y ? b : a));
const highest = (d: number[], s: Scene) => d.filter((i) => s.devs[i].role === "spine").reduce((a, b) => (s.devs[b].at.y < s.devs[a].at.y ? b : a));

/** A stem: leaves a point upward, arrives at another from below, and never bends twice alike. */
function rise(a: P, b: P, name: string, pull = 0.5): Cubic {
  const r = chance(name);
  const h = Math.max(60, a.y - b.y);
  const lean = (r() - 0.5) * 0.3 * h;
  return [a, { x: a.x + lean, y: a.y - h * (pull + r() * 0.12) }, { x: b.x + (r() - 0.5) * 0.24 * h, y: b.y + h * (pull * 0.8 + r() * 0.14) }, b];
}

// ── Level 1: the developments of one inquiry ─────────────────────────────────────────────────

interface Spot extends P {
  side: 1 | -1;
}

/** Longest way up from the root to each development, counting only what is needed. */
function ranks(q: InquiryIn): Map<string, number> {
  const rank = new Map<string, number>();
  const visit = (h: string, seen: string[]): number => {
    const known = rank.get(h);
    if (known !== undefined) return known;
    if (seen.includes(h)) return 0;
    const r = Math.max(-1, ...q.edges.filter((e) => e.to === h && !e.optional).map((e) => visit(e.from, [...seen, h]))) + 1;
    rank.set(h, r);
    return r;
  };
  for (const m of q.members) visit(m.handle, []);
  return rank;
}

/** A wide screen: one row to a rank, the spine up the middle, the rest to the sides. */
function spread(q: InquiryIn): Spot[] {
  const r = chance(q.name);
  const rank = ranks(q);
  const lean = r() < 0.5 ? -1 : 1;
  const spots = new Map<string, Spot>();
  const load = { "-1": 0, "1": 0 };
  const top = Math.max(...rank.values());
  for (let k = 0; k <= top; k++) {
    const row = q.members.filter((m) => rank.get(m.handle) === k);
    const spine = row.filter((m) => m.role === "spine");
    const rest = row.filter((m) => m.role !== "spine");
    const y = -k * 172;
    const edge = { "-1": 0, "1": 0 };
    spine.forEach((m, i) => {
      const side = (spine.length === 1 ? ((k % 2 ? -lean : lean) as 1 | -1) : i % 2 ? 1 : -1) as 1 | -1;
      const x = spine.length === 1 ? side * -26 + (r() - 0.5) * 40 : side * (54 + 30 * r());
      spots.set(m.handle, { x, y: y + (r() - 0.5) * 34 + (spine.length > 1 ? i * -26 : 0), side });
      edge[side] = Math.max(edge[side], Math.abs(x) + 250);
    });
    for (const m of rest) {
      const parent = q.edges.filter((e) => e.to === m.handle && !e.optional).map((e) => spots.get(e.from)).filter((p) => p !== undefined).at(-1);
      const pull = parent && Math.abs(parent.x) > 180 ? Math.sign(parent.x) * 320 : 0;
      const cost = (s: 1 | -1) => edge[s] + load[s] * 90 - s * pull;
      const side = (cost(1) <= cost(-1) ? 1 : -1) as 1 | -1;
      const x = side * (Math.max(edge[side], 96) + 34 + r() * 26);
      spots.set(m.handle, { x, y: y + 20 - r() * 56, side });
      edge[side] = Math.abs(x) + 250;
      load[side]++;
    }
  }
  return q.members.map((m) => spots.get(m.handle)!);
}

/** A tall screen: one stem, with the developments climbing it on alternate sides. */
function climb(q: InquiryIn): Spot[] {
  const r = chance(q.name);
  const rank = ranks(q);
  const order = q.members.map((m, i) => ({ m, i })).sort((a, b) => rank.get(a.m.handle)! - rank.get(b.m.handle)! || a.i - b.i);
  const lean = r() < 0.5 ? 0 : 1;
  const spots: Spot[] = [];
  order.forEach(({ i }, k) => {
    const side = ((k + lean) % 2 ? 1 : -1) as 1 | -1;
    spots[i] = { x: side * (14 + r() * 16), y: -k * 77, side };
  });
  return spots;
}

// ── Level 0: the atoms of one development ────────────────────────────────────────────────────

function unfold(m: MemberIn, inquiry: number, at: P, side: 1 | -1, mode: "wide" | "tall", scene: Scene): Dev {
  const r = chance(m.handle + (m.dev ?? ""));
  const foot = FOOT[mode];
  const n = m.atoms.length;
  const region: Box = { x0: Math.min(at.x + side * 8, at.x + side * foot.w), x1: Math.max(at.x + side * 8, at.x + side * foot.w), y0: at.y - foot.up, y1: at.y + foot.down - 8 };
  const cx = (region.x0 + region.x1) / 2;

  const L = n ? (mode === "tall" ? 0.74 : 1) * (40 + Math.sqrt(n) * 9.5) : 34;
  const lean = side * (0.86 + (r() - 0.5) * 0.36);
  const dir = (a: number, l: number): P => ({ x: at.x + Math.sin(a) * l, y: at.y - Math.cos(a) * l });
  // The frond sets off upward with the stem, leans out, and droops a little at the tip.
  const frond: Cubic = [at, dir(lean * 0.45, L * 0.36), dir(lean * 0.86, L * 0.72), dir(lean * 1.12, L)];
  const stem: Cubic = [
    at,
    { x: lerp(at.x, cx, 0.62), y: at.y + foot.down * 0.5 },
    { x: cx + side * (r() - 0.5) * 50, y: lerp(region.y1, region.y0, 0.42) },
    { x: cx + (r() - 0.5) * 44, y: region.y0 + 9 },
  ];

  const base = scene.leaves.length;
  const rows = rowsOf(m.atoms, mode === "tall" ? 5 : n > 38 ? 6 : n > 18 ? 5 : 4);
  const near: Pose[] = [];
  const h = region.y1 - region.y0;
  rows.forEach((row, k) => {
    const v = rows.length === 1 ? 0.5 : k / (rows.length - 1);
    const y = lerp(region.y1 - h * 0.1, region.y0 + h * 0.1, v);
    const pitch = (h * 0.8) / Math.max(1, rows.length - 1);
    const w = (region.x1 - region.x0) * (0.86 - 0.16 * Math.abs(v - 0.45) * 2);
    // Each leaf goes as near as it can to the leaves it needs; the others fill the outer places.
    const want = row.map((i) => {
      const ps = m.atoms[i].needs.filter((j) => near[j]).map((j) => near[j].x);
      return ps.length ? ps.reduce((a, b) => a + b, 0) / ps.length : cx + (chance(m.atoms[i].id)() - 0.5) * w;
    });
    const order = row.map((_, j) => j).sort((a, b) => want[a] - want[b] || a - b);
    order.forEach((j, slot) => {
      const own = chance(m.atoms[row[j]].id + "near");
      const u = row.length === 1 ? 0.5 + ((k % 2) - 0.5) * 0.3 : slot / (row.length - 1);
      const shift = ((k % 2) - 0.5) * (row.length > 3 ? 0.07 : 0.2);
      const x = cx + (clamp(u + shift * (row.length > 1 ? 1 - Math.abs(u - 0.5) : 1), 0, 1) - 0.5) * w;
      near[row[j]] = {
        x: x + (own() - 0.5) * 5,
        y: y + (slot % 2 ? 1 : -1) * pitch * 0.13 + (own() - 0.5) * pitch * 0.12,
        a: clamp((x - cx) / (w / 2), -1, 1) * 0.62 + (own() - 0.5) * 0.5,
        s: clamp(pitch * 0.5, 4.6, 7.2),
      };
    });
  });

  // On the frond the leaves keep the order they will have when unfolded, from the foot to the tip.
  const climbing = rows.flat();
  const place = new Map(climbing.map((i, k) => [i, k]));
  m.atoms.forEach((a, i) => {
    const own = chance(a.id + "mid");
    const k = place.get(i)!;
    const t = n === 1 ? 1 : 0.2 + 0.8 * (k / (n - 1));
    const p = onCubic(frond, t);
    const up = fromUp(tangent(frond, t));
    const s = k === n - 1 ? 0 : k % 2 ? 1 : -1;
    const open = lerp(1.12, 0.34, t ** 1.6);
    const size = clamp((L / Math.sqrt(n)) * 1.5, 15, 25) * (mode === "tall" ? 0.86 : 1) * Math.sin(Math.PI * lerp(0.24, 0.84, t)) ** 0.8;
    const y = near[i].y;
    scene.leaves.push({
      id: a.id,
      kind: a.kind,
      title: a.title,
      name: a.name,
      dev: scene.devs.length,
      far: { x: 0, y: 0, a: 0, s: 0 },
      mid: { x: p.x, y: p.y, a: up + s * (open + (own() - 0.5) * 0.16), s: size * (0.9 + own() * 0.2) },
      near: near[i],
      at: clamp((region.y1 - y) / h - 0.1, 0.06, 0.97),
      needs: [...a.needs].sort((x, y2) => near[y2].y * -1 + near[x].y || x - y2).map((j) => base + j),
      delay: t,
      own: own(),
    });
  });

  return {
    handle: m.handle,
    question: m.question,
    role: m.role,
    dev: m.dev,
    inquiry,
    at,
    side,
    frond,
    stem,
    region,
    outline: blob([region], `${m.handle} region`, { x: cx, y: (region.y0 + region.y1) / 2 }, -3, 0.05),
    leaves: [base, base + n],
  };
}

/**
 * Rows from the bottom up, at most `room` in each: a leaf stands in a higher row than every leaf it
 * needs, and otherwise as early as reading order brings it.
 */
function rowsOf(atoms: AtomIn[], room: number): number[][] {
  const row = new Map<number, number>();
  const rows: number[][] = [];
  const left = new Set(atoms.keys());
  while (left.size) {
    const k = rows.length;
    const ready = [...left].filter((i) => atoms[i].needs.every((j) => !left.has(j) && row.get(j) !== k));
    // A circle of needs cannot be drawn upward; break it at the first in reading order.
    const take = (ready.length ? ready : [...left]).slice(0, k === 0 ? Math.max(2, room - 2) : room);
    rows.push(take);
    for (const i of take) {
      row.set(i, k);
      left.delete(i);
    }
  }
  return rows;
}

// ── Level 2: outlines and foliage ────────────────────────────────────────────────────────────

/** An uneven closed curve round some boxes: how far they reach in each direction, softened, and roughened by the name. */
function blob(boxes: Box[], name: string, c: P, margin: number, rough: number): P[] {
  const N = 96;
  const pts = boxes.flatMap((b) => [0, 0.5, 1].flatMap((u) => [0, 0.5, 1].map((v) => ({ x: lerp(b.x0, b.x1, u) - c.x, y: lerp(b.y0, b.y1, v) - c.y }))));
  let radius = Array.from({ length: N }, (_, i) => {
    const d = { x: Math.sin((i / N) * TAU), y: -Math.cos((i / N) * TAU) };
    let far = 20;
    for (const p of pts) {
      const along = p.x * d.x + p.y * d.y;
      const off = Math.abs(p.x * d.y - p.y * d.x);
      if (along > 0) far = Math.max(far, along - off * 0.55);
    }
    return far + margin;
  });
  for (let pass = 0; pass < 7; pass++) radius = radius.map((r, i) => (radius[(i + N - 1) % N] + 2 * r + radius[(i + 1) % N]) / 4);
  const own = chance(name);
  const waves = [2, 3, 5, 7].map((f) => ({ f, a: (rough * (0.6 + own() * 0.8)) / Math.sqrt(f - 1), p: own() * TAU }));
  return radius.map((r, i) => {
    const t = (i / N) * TAU;
    const k = r * (1 + waves.reduce((s, w) => s + w.a * Math.sin(w.f * t + w.p), 0));
    return { x: c.x + Math.sin(t) * k, y: c.y - Math.cos(t) * k };
  });
}

function canopyOf(q: InquiryIn, devs: number[], scene: Scene, mode: "wide" | "tall"): Canopy {
  const boxes = devs.map((i) => scene.devs[i].region);
  const mean = { x: (Math.min(...boxes.map((b) => b.x0)) + Math.max(...boxes.map((b) => b.x1))) / 2, y: (Math.min(...boxes.map((b) => b.y0)) + Math.max(...boxes.map((b) => b.y1))) / 2 };
  const outline = blob(boxes, q.name, mean, mode === "tall" ? 26 : 44, 0.032);
  const xs = outline.map((p) => p.x);
  const ys = outline.map((p) => p.y);
  return { name: q.name, title: q.title, question: q.question, centre: mean, box: { x0: Math.min(...xs), x1: Math.max(...xs), y0: Math.min(...ys), y1: Math.max(...ys) }, outline, devs };
}

/** Foliage: as many places as leaves, spread through the canopy, thicker at the edge, clear in the middle. */
function scatter(q: InquiryIn, c: Canopy, scene: Scene) {
  const r = chance(q.name + " foliage");
  const leaves = c.devs.flatMap((d) => Array.from({ length: scene.devs[d].leaves[1] - scene.devs[d].leaves[0] }, (_, i) => scene.devs[d].leaves[0] + i));
  const N = c.outline.length;
  const places: P[] = [];
  const inner = scene.tall ? 0.5 : 0.56;
  for (let i = 0; i < leaves.length; i++) {
    let best: P | null = null;
    let score = -1;
    for (let k = 0; k < 14; k++) {
      const o = c.outline[Math.floor(r() * N)];
      const t = lerp(inner, 1.02, r() ** 0.62);
      const p = { x: lerp(c.centre.x, o.x, t), y: lerp(c.centre.y, o.y, t) };
      let d = Infinity;
      for (const e of places) d = Math.min(d, (e.x - p.x) ** 2 + (e.y - p.y) ** 2);
      const s = d * (0.35 + t * t);
      if (s > score) {
        score = s;
        best = p;
      }
    }
    places.push(best!);
  }
  // Each leaf takes the free place nearest its development, the developments choosing in turn.
  const free = new Set(places.keys());
  const queues = c.devs.map((d) => ({ d, k: scene.devs[d].leaves[0] })).filter(({ d }) => scene.devs[d].dev);
  while (free.size && queues.length) {
    for (const u of [...queues]) {
      const dev = scene.devs[u.d];
      if (u.k >= dev.leaves[1]) {
        queues.splice(queues.indexOf(u), 1);
        continue;
      }
      const leaf = scene.leaves[u.k++];
      const from = { x: (dev.region.x0 + dev.region.x1) / 2, y: (dev.region.y0 + dev.region.y1) / 2 };
      let pick = -1;
      let near = Infinity;
      for (const i of free) {
        const d = (places[i].x - from.x) ** 2 + (places[i].y - from.y) ** 2;
        if (d < near) {
          near = d;
          pick = i;
        }
      }
      free.delete(pick);
      const p = places[pick];
      const out = Math.atan2(p.x - c.centre.x, -(p.y - c.centre.y));
      leaf.far = { ...p, a: out * 0.72 + (r() - 0.5) * 1.3, s: (scene.tall ? 62 : 58) * (0.72 + r() * 0.62) };
    }
  }
}
