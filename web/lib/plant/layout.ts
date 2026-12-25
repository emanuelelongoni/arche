// Where everything stands. A pure function of the data and of the shape of the screen: no measuring,
// no iteration to convergence, no clock. Units are pixels at level 1, the scale at which one
// canopy fills the screen. y grows downward, as on the screen, so the plant grows toward minus y.
import { chance, clamp, fromUp, lerp, onCubic, tangent, TAU, type Cubic, type P } from "./geometry";
import type { Role } from "../plan";
import { growShrub, type Shrub } from "./shrub";

export type { Role } from "../plan";

export interface AtomIn {
  id: string;
  kind: string;
  /** Title as HTML. */
  title: string;
  /** Title as plain text, to be read aloud. */
  name: string;
  /** Positions, in this development's list, of the atoms it needs. */
  needs: number[];
  /** The one it belongs to, as a proof to its statement, if that is recorded. */
  on: number | null;
}
export interface MemberIn {
  handle: string;
  question: string;
  role: Role;
  /** Its page, if it is written or gathered. */
  dev: string | null;
  gathered: boolean;
  /** Only their ids, unless one can go into a reading. */
  atoms: AtomIn[] | number;
}
export interface InquiryIn {
  tree: string;
  /** Where its canopy stands in its tree, if that is laid down. */
  place: { wide: [number, number]; tall: [number, number] } | null;
  name: string;
  title: string;
  question: string;
  members: MemberIn[];
  edges: { from: string; to: string; optional: boolean }[];
}
export interface TreeIn {
  name: string;
  title: string;
  /** The page of its part of the plan. */
  chapters: { href: string; label: string } | null;
}
export interface PlantIn {
  trees: TreeIn[];
  /** Those of one tree stand together. */
  inquiries: InquiryIn[];
  between: { from: string; needs: string; to: string; for: string }[];
  /** Roots from one tree to another, with the reason as HTML and as plain text. */
  across: { from: string; to: string; kind: "need" | "comparison"; reason: string; spoken: string }[];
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
  /** The twig that holds it when unfolded, and the side of it on which its words stand. */
  twig: Cubic;
  side: 1 | -1;
  /** Leaves it needs, by index in the scene. */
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
  gathered: boolean;
  inquiry: number;
  at: P;
  side: 1 | -1;
  /** The midrib folded as a frond and unfolded as a stem. */
  frond: Cubic;
  stem: Cubic;
  boughs: Cubic[];
  sprigs: Cubic[];
  /** The ground it covers as a frond, and the sheet it opens into. */
  foot: Box;
  region: Box;
  /** Pixels to a unit for which the sheet was laid out, and the widest label, in pixels. */
  scale: number;
  room: number;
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
export interface Tree {
  name: string;
  title: string;
  chapters: TreeIn["chapters"];
  /** From its crown to a little below its foot. */
  box: Box;
  /** Where its trunk meets the ground, and where the trunk ends in its lowest development. */
  base: P;
  fork: P;
  canopies: number[];
}
/** A strand below the ground from one tree to another: down from the first trunk, and up to the second. */
export interface Root {
  paths: [Cubic, Cubic];
  /** Its lowest point, half way. */
  mid: P;
  /** Canopies. */
  from: number;
  to: number;
  kind: "need" | "comparison";
  reason: string;
  spoken: string;
}
export interface Canopy {
  tree: number;
  name: string;
  title: string;
  question: string;
  centre: P;
  box: Box;
  outline: P[];
  devs: number[];
}
/** The screen, as far as it matters here: a phone held upright or not, and the size in pixels. */
export interface Screen {
  tall: boolean;
  w: number;
  h: number;
}
export interface Scene {
  tall: boolean;
  box: Box;
  ground: number;
  trees: Tree[];
  roots: Root[];
  canopies: Canopy[];
  devs: Dev[];
  leaves: Leaf[];
  stems: Stem[];
  /** What one inquiry takes from another. A slight one is taken by a side branch only. */
  trunks: { path: Cubic; from: number; to: number; w0: number; w1: number; slight: boolean }[];
}

/**
 * Whether one can go into a reading and see what it is built from. Not now: a reading is the smallest
 * thing of the tree and opens as a page. The opened form is kept for when there are levels above the
 * inquiries, and everything moves one step in.
 * While it is off, the atoms come without their words and needs, and their shrubs are not laid out.
 */
export const INTO_READINGS: boolean = false;
/** Left below an opened sheet for the title of the development. */
export const SKIRT = 19;
const FOOT = { wide: { w: 246, up: 112, down: 46 }, tall: { w: 226, up: 84, down: 58 } };

/** Between two crowns, and how deep the soil is drawn, in units. */
const GAP = { wide: 300, tall: 130 };
/** The least a tree takes up, so that the names under two small ones keep apart. */
const GIRTH = { wide: 2100, tall: 1700 };
const SOIL = { wide: 860, tall: 1500 };

export function layoutPlant(data: PlantIn, screen: Screen): Scene {
  const { tall } = screen;
  const mode = tall ? "tall" : "wide";
  const scene: Scene = { tall, box: { x0: 0, y0: 0, x1: 0, y1: 0 }, ground: 0, trees: [], roots: [], canopies: [], devs: [], leaves: [], stems: [], trunks: [] };

  // Each tree is laid out about its own origin and then carried to its place on the common ground.
  let edge = 0;
  let foot = 0;
  data.trees.forEach((t, ti) => {
    const first = { canopies: scene.canopies.length, devs: scene.devs.length, leaves: scene.leaves.length, stems: scene.stems.length };
    const mine = data.inquiries.filter((q) => q.tree === t.name);
    const places = placesOf(mine, data, mode);
    for (const q of mine) plantCanopy(q, places.get(q.name)!, ti, screen, scene);
    const canopies = mine.map((_, i) => first.canopies + i);
    const own = around(canopies.map((i) => scene.canopies[i].box));
    const slack = Math.max(0, GIRTH[mode] - (own.x1 - own.x0)) / 2;
    own.x0 -= slack;
    own.x1 += slack;
    if (ti === 0) {
      edge = own.x0;
      foot = own.y1;
    }
    carry([scene.canopies.slice(first.canopies), scene.devs.slice(first.devs), scene.leaves.slice(first.leaves), scene.stems.slice(first.stems)], edge - own.x0, foot - own.y1);
    const box = { x0: edge, x1: edge + own.x1 - own.x0, y0: foot - (own.y1 - own.y0), y1: foot };
    edge = box.x1 + GAP[mode];
    scene.trees.push({ ...t, box, base: { x: 0, y: 0 }, fork: { x: 0, y: 0 }, canopies });
  });
  scene.trunks = trunksOf(data, scene);

  scene.ground = foot + (tall ? 110 : 150);
  for (const t of scene.trees) {
    t.box = { ...t.box, y0: t.box.y0 - 50, y1: scene.ground + (tall ? 60 : 70) };
    t.fork = scene.devs[lowest(t.canopies.flatMap((c) => scene.canopies[c].devs), scene)].at;
    t.base = { x: t.fork.x - 26, y: scene.ground };
  }
  scene.box = { ...around(scene.trees.map((t) => t.box)), y1: scene.ground + SOIL[mode] };
  scene.roots = rootsOf(data, scene, mode);
  return scene;
}

/** Where the canopies of a tree stand: as laid down, or in tiers, each above what it takes from. */
function placesOf(mine: InquiryIn[], data: PlantIn, mode: "wide" | "tall"): Map<string, P> {
  const known = new Set(mine.map((q) => q.name));
  const under = new Map<string, Set<string>>();
  for (const b of data.between) if (known.has(b.from)) under.set(b.to, (under.get(b.to) ?? new Set()).add(b.from));
  // Each is ranked once. Two inquiries may each take something from the other: the second time round adds nothing.
  const ranked = new Map<string, number>();
  const rank = (name: string): number => {
    const r = ranked.get(name);
    if (r !== undefined) return r;
    ranked.set(name, 0);
    const own = Math.max(0, ...[...(under.get(name) ?? [])].map((f) => rank(f) + 1));
    ranked.set(name, own);
    return own;
  };
  const order = [...mine].sort((a, b) => rank(a.name) - rank(b.name));
  const out = new Map<string, P>();
  order.forEach((q, i) => {
    const laid = q.place?.[mode];
    if (laid) return void out.set(q.name, { x: laid[0], y: laid[1] });
    if (mode === "tall") return void out.set(q.name, { x: i === 0 ? 0 : i % 2 ? 330 : -330, y: -Math.ceil(i / 2) * 960 });
    const tier = order.filter((o) => rank(o.name) === rank(q.name));
    const k = tier.indexOf(q);
    out.set(q.name, { x: (k - (tier.length - 1) / 2) * 1310, y: -rank(q.name) * 860 - (k % 2) * 150 });
  });
  return out;
}

const around = (boxes: Box[]): Box => boxes.reduce((a, b) => ({ x0: Math.min(a.x0, b.x0), y0: Math.min(a.y0, b.y0), x1: Math.max(a.x1, b.x1), y1: Math.max(a.y1, b.y1) }));

/** Moves every point and box in a piece of the scene. Points are shared between things, and each is moved once. */
function carry(what: unknown, dx: number, dy: number, done = new Set<object>()) {
  if (typeof what !== "object" || what === null || done.has(what)) return;
  done.add(what);
  const o = what as Record<string, unknown>;
  for (const k of ["x", "x0", "x1"]) if (typeof o[k] === "number") o[k] += dx;
  for (const k of ["y", "y0", "y1"]) if (typeof o[k] === "number") o[k] += dy;
  for (const v of Object.values(o)) carry(v, dx, dy, done);
}

/** One inquiry with everything in it. */
function plantCanopy(q: InquiryIn, place: P, tree: number, screen: Screen, scene: Scene) {
  const { tall } = screen;
  const mode = tall ? "tall" : "wide";
  const qi = scene.canopies.length;
  const first = scene.devs.length;
  const spots = tall ? climb(q) : spread(q);
  // Centre the canopy on its place.
  const xs = spots.flatMap((s) => [s.x, s.x + s.side * FOOT[mode].w]);
  const ys = spots.map((s) => s.y);
  const mx = (Math.min(...xs) + Math.max(...xs)) / 2;
  const my = (Math.min(...ys) + Math.max(...ys)) / 2 - 30;
  q.members.forEach((m, i) => {
    const s = spots[i];
    scene.devs.push(unfold(m, qi, { x: s.x - mx + place.x, y: s.y - my + place.y }, s.side, screen, scene));
  });
  scene.canopies.push(canopyOf(q, q.members.map((_, i) => first + i), tree, scene, mode));
  scatter(q, scene.canopies[qi], scene);
  const index = new Map(q.members.map((m, i) => [m.handle, first + i]));
  for (const e of q.edges) {
    const a = scene.devs[index.get(e.from)!];
    const b = scene.devs[index.get(e.to)!];
    const role = b.role === "spine" && a.role === "spine" ? "spine" : b.role === "spine" ? a.role : b.role;
    const depth = clamp((a.at.y - scene.canopies[qi].box.y0) / (scene.canopies[qi].box.y1 - scene.canopies[qi].box.y0));
    const w = role === "spine" ? lerp(3.4, 8.5, depth) : 2.6;
    scene.stems.push({
      path: rise(a, b, `${q.name}/${e.from}/${e.to}`),
      from: index.get(e.from)!,
      to: index.get(e.to)!,
      role: e.optional ? "tangent" : role,
      optional: e.optional,
      w0: e.optional ? 1.2 : w,
      w1: e.optional ? 1.2 : w * 0.55,
    });
  }
}

/** Strands from trunk to trunk. Those between the same two trees lie one below the other, the needs on top. */
function rootsOf(data: PlantIn, scene: Scene, mode: "wide" | "tall"): Root[] {
  const at = new Map(scene.canopies.map((c, i) => [c.name, i]));
  const between = new Map<string, number>();
  const step = mode === "tall" ? 150 : 124;
  return [...data.across]
    .sort((a, b) => Number(b.kind === "need") - Number(a.kind === "need"))
    .flatMap((l) => {
      const from = at.get(l.from);
      const to = at.get(l.to);
      if (from === undefined || to === undefined) return [];
      const a = scene.trees[scene.canopies[from].tree].base;
      const b = scene.trees[scene.canopies[to].tree].base;
      const pair = [scene.canopies[from].tree, scene.canopies[to].tree].sort().join();
      const n = between.get(pair) ?? 0;
      between.set(pair, n + 1);
      const r = chance(`${l.from} root ${l.to}`);
      const deep = 190 + n * step;
      const span = b.x - a.x;
      const mid = { x: (a.x + b.x) / 2 + (r() - 0.5) * span * 0.05, y: scene.ground + deep };
      // It keeps near the surface as far as the name under the trunk reaches, and lies level at its lowest.
      const half = (end: P, out: number): Cubic => [
        { x: end.x + out * 8, y: end.y + 6 },
        { x: end.x + out * Math.abs(span) * 0.17, y: end.y + 16 + n * 9 + r() * 14 },
        { x: mid.x - out * Math.abs(span) * (0.24 + r() * 0.03), y: mid.y },
        mid,
      ];
      const way = Math.sign(span) || 1;
      return [{ paths: [half(a, way), half(b, -way)] as [Cubic, Cubic], mid, from, to, kind: l.kind, reason: l.reason, spoken: l.spoken }];
    });
}

const lowest = (d: number[], s: Scene) => d.reduce((a, b) => (s.devs[b].at.y > s.devs[a].at.y ? b : a));

/**
 * A stem: leaves one development upward, away from its frond, and arrives at another from below in
 * the direction in which that one's frond goes on, so that branch and frond are one line. That is
 * also the side on which the words do not stand.
 */
function rise(a: Dev, b: Dev, name: string): Cubic {
  const r = chance(name);
  const h = Math.max(60, a.at.y - b.at.y);
  const reach = Math.min(h * (0.4 + r() * 0.1), 130 + 60 * r());
  const out = h * (0.4 + r() * 0.12);
  return [
    a.at,
    { x: a.at.x - a.side * h * (0.02 + r() * 0.12), y: a.at.y - out },
    { x: b.at.x - b.side * reach * 0.34, y: b.at.y + reach },
    b.at,
  ];
}

/** A bough: leaves a development of one inquiry outward, bends, and climbs to the root of another. */
function bough(a: P, b: P, name: string, slight: boolean): Cubic {
  const r = chance(name);
  const dx = b.x - a.x;
  const h = Math.max(120, a.y - b.y);
  // A slight one hangs like a vine before it climbs.
  if (slight) return [a, { x: a.x + dx * 0.3, y: a.y + 70 + r() * 90 }, { x: b.x - dx * 0.12, y: b.y + 210 + h * 0.3 }, b];
  return [a, { x: a.x + dx * (0.34 + r() * 0.1), y: a.y - h * (0.3 + r() * 0.1) }, { x: b.x - dx * (0.02 + r() * 0.05), y: b.y + h * (0.56 + r() * 0.1) }, b];
}

function trunksOf(data: PlantIn, scene: Scene): Scene["trunks"] {
  const at = new Map(data.inquiries.map((q, i) => [q.name, i]));
  const find = (i: number, handle: string) => scene.canopies[i].devs.map((d) => scene.devs[d]).find((d) => d.handle === handle);
  const links = new Map<string, { from: number; to: number; start: Dev; n: number; slight: boolean }>();
  for (const b of data.between) {
    const from = at.get(b.from);
    const to = at.get(b.to);
    if (from === undefined || to === undefined) continue;
    const start = find(from, b.needs);
    const end = find(to, b.for);
    if (!start || !end) continue;
    const slight = end.role !== "spine";
    const known = links.get(`${from} ${to}`);
    if (!known) links.set(`${from} ${to}`, { from, to, start, n: 1, slight });
    else {
      known.n++;
      if (known.slight && !slight) Object.assign(known, { slight, start });
    }
  }
  const all = [...links.values()];
  // Readings never need each other in a circle, but two inquiries may each take something from the other.
  const reaches = (a: number, b: number, skip: object, seen = new Set<number>()): boolean =>
    !seen.has(a) && !!seen.add(a) && all.some((l) => l !== skip && !l.slight && l.from === a && (l.to === b || reaches(l.to, b, skip, seen)));
  return all.flatMap((l) => {
    const root = scene.devs[lowest(scene.canopies[l.to].devs, scene)].at;
    const path = bough(l.start.at, root, `${l.from}>${l.to}`, l.slight);
    // A bough that only repeats what others already say, and would run behind a third canopy to say it, is left out.
    const behind = scene.canopies.some((c, i) => i !== l.from && i !== l.to && [0.3, 0.45, 0.6, 0.75].some((t) => inside(onCubic(path, t), c.box)));
    if (behind && reaches(l.from, l.to, l)) return [];
    return [{ path, from: l.from, to: l.to, slight: l.slight, w0: l.slight ? 5 : 15 + 5 * l.n, w1: l.slight ? 2.4 : 9 }];
  });
}
const inside = (p: P, b: Box) => p.x > b.x0 && p.x < b.x1 && p.y > b.y0 && p.y < b.y1;

// ── Level 1: the developments of one inquiry ─────────────────────────────────────────────────

interface Spot extends P {
  side: 1 | -1;
}

/** Longest way up from the root to each development, counting what is needed, and on the spine also what the map only advises. */
function ranks(q: InquiryIn): Map<string, number> {
  const spine = new Set(q.members.filter((m) => m.role === "spine").map((m) => m.handle));
  const rank = new Map<string, number>();
  const visit = (h: string, seen: string[]): number => {
    const known = rank.get(h);
    if (known !== undefined) return known;
    if (seen.includes(h)) return 0;
    const r = Math.max(-1, ...q.edges.filter((e) => e.to === h && (!e.optional || (spine.has(e.from) && spine.has(e.to)))).map((e) => visit(e.from, [...seen, h]))) + 1;
    rank.set(h, r);
    return r;
  };
  for (const m of q.members) visit(m.handle, []);
  return rank;
}

/**
 * A wide screen: the spine climbs the middle, winding a little, and each development leans to the
 * outer side of its bend. The others find the nearest free ground beside what they grow from.
 */
function spread(q: InquiryIn): Spot[] {
  const r = chance(q.name);
  const rank = ranks(q);
  const foot = FOOT.wide;
  const lean = r() < 0.5 ? -1 : 1;
  const spots = new Map<string, Spot>();
  const taken: Box[] = [];
  const boxOf = (s: Spot): Box => ({ x0: Math.min(s.x, s.x + s.side * foot.w), x1: Math.max(s.x, s.x + s.side * foot.w), y0: s.y - foot.up, y1: s.y + foot.down });
  const clash = (b: Box) => taken.reduce((n, t) => n + Math.max(0, Math.min(b.x1, t.x1) - Math.max(b.x0, t.x0)) * Math.max(0, Math.min(b.y1, t.y1) - Math.max(b.y0, t.y0)), 0);
  const put = (h: string, s: Spot) => {
    spots.set(h, s);
    taken.push(boxOf(s));
  };
  const top = Math.max(...rank.values());
  let floor = 0;
  let turnOf = lean;
  for (let k = 0; k <= top; k++) {
    const spine = q.members.filter((m) => m.role === "spine" && rank.get(m.handle) === k);
    let highest = floor;
    spine.forEach((m, i) => {
      const side = (spine.length === 1 ? turnOf : i % 2 ? 1 : -1) as 1 | -1;
      const x = side * (spine.length === 1 ? 34 + r() * 16 : 62 + r() * 20);
      let y = floor - (k ? 122 : 0) - (spine.length > 1 ? i * 34 : 0) - r() * 12;
      while (clash(boxOf({ x, y, side })) > 0) y -= 6;
      put(m.handle, { x, y, side });
      highest = Math.min(highest, y);
    });
    if (spine.length) turnOf = spine.length === 1 ? -turnOf : r() < 0.5 ? -1 : 1;
    floor = highest;
  }
  for (const m of [...q.members].sort((a, b) => rank.get(a.handle)! - rank.get(b.handle)!)) {
    if (m.role === "spine") continue;
    const parent = q.edges.filter((e) => e.to === m.handle && !e.optional).flatMap((e) => spots.get(e.from) ?? []).reduce<P>((a, b) => (b.y <= a.y ? b : a), { x: 0, y: 0 });
    let best: Spot | null = null;
    let cost = Infinity;
    const load = { "-1": taken.filter((b) => b.x1 <= 40).length, "1": taken.filter((b) => b.x0 >= -40).length };
    for (const side of [1, -1] as const) {
      for (let dx = 60; dx <= 640; dx += 29) {
        for (let up = 74; up <= 300; up += 23) {
          const x = side * dx;
          const s = { x, y: parent.y - up, side };
          const c = clash(boxOf(s)) * 4 + Math.abs(x - parent.x) * 1.25 + Math.abs(up - 120) * 1.5 + load[side] * 46 + (s.y < floor - 40 ? 160 : 0);
          if (c < cost) {
            cost = c;
            best = s;
          }
        }
      }
    }
    put(m.handle, { ...best!, x: best!.x + best!.side * r() * 14, y: best!.y - r() * 10 });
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

function unfold(m: MemberIn, inquiry: number, at: P, side: 1 | -1, screen: Screen, scene: Scene): Dev {
  const atoms = typeof m.atoms === "number" ? Array.from({ length: m.atoms }, (_, i): AtomIn => ({ id: `${m.handle}.${i}`, kind: "", title: "", name: "", needs: [], on: null })) : m.atoms;
  const mode = screen.tall ? "tall" : "wide";
  const r = chance(m.handle + (m.dev ?? ""));
  const size = FOOT[mode];
  const n = atoms.length;
  const foot: Box = { x0: Math.min(at.x + side * 8, at.x + side * size.w), x1: Math.max(at.x + side * 8, at.x + side * size.w), y0: at.y - size.up, y1: at.y + size.down - 8 };

  const L = n ? (mode === "tall" ? 0.72 : 1) * (52 + Math.sqrt(n) * 14.5) : 40;
  const lean = side * ((n ? 0.98 : 0.74) + (r() - 0.5) * 0.24);
  const dir = (a: number, l: number): P => ({ x: at.x + Math.sin(a) * l, y: at.y - Math.cos(a) * l });
  // The frond sets off upward with the stem, leans out, and droops a little at the tip.
  const frond: Cubic = [at, dir(lean * 0.3, L * 0.34), dir(lean * 0.78, L * 0.72), dir(lean * 1.14, L)];

  // On a phone the sheet is as wide as the screen, and the more it holds the narrower it is here, so
  // that going to it goes nearer and it stands taller than the screen.
  const high = foot.y1 - foot.y0;
  const scale = screen.tall ? clamp((n * 32 + 70) / high, (screen.h - 170) / high, 11) : Math.min((screen.w - 52) / (foot.x1 - foot.x0), (screen.h - 92) / (high + SKIRT));
  const wide = screen.tall ? (screen.w - 10) / scale : foot.x1 - foot.x0;
  const region: Box = screen.tall ? { ...foot, x0: side > 0 ? foot.x0 : foot.x1 - wide, x1: side > 0 ? foot.x0 + wide : foot.x1 } : foot;
  const cx = (region.x0 + region.x1) / 2;
  const shrub = INTO_READINGS ? growShrub(atoms, m.handle, wide * scale, high * scale, screen.tall) : bare(n);
  const set = (p: P): P => ({ x: cx + p.x / scale, y: region.y1 - p.y / scale });
  const lay = (c: Cubic) => c.map(set) as Cubic;

  const base = scene.leaves.length;
  // On the frond the leaves keep the order they will have when unfolded, from the foot to the tip.
  const climbing = rowsOf(atoms, mode === "tall" ? 5 : n > 38 ? 6 : n > 18 ? 5 : 4).flat();
  const place = new Map(climbing.map((i, k) => [i, k]));
  atoms.forEach((a, i) => {
    const own = chance(a.id + "mid");
    const k = place.get(i)!;
    const near = shrub.leaves[i];
    // Leaflets stand in pairs, not quite opposite, and the last one ends the frond.
    const t = n === 1 || k === n - 1 ? 1 : 0.2 + 0.76 * (((k >> 1) * 2 + (k % 2) * 0.35) / (n - 1));
    const p = onCubic(frond, t);
    const up = fromUp(tangent(frond, t));
    const s = k === n - 1 ? 0 : k % 2 ? 1 : -1;
    const open = lerp(1.2, 0.5, t ** 1.8);
    const size = clamp((L / n) * 7.4, 21, 31) * (mode === "tall" ? 0.8 : 1) * Math.sin(Math.PI * lerp(0.2, 0.88, t)) ** 0.85;
    scene.leaves.push({
      id: a.id,
      kind: a.kind,
      title: a.title,
      name: a.name,
      dev: scene.devs.length,
      far: { x: 0, y: 0, a: 0, s: 0 },
      mid: { x: p.x, y: p.y, a: up + s * (open + (own() - 0.5) * 0.16), s: size * (0.9 + own() * 0.2) },
      near: { ...set(near), a: near.a, s: near.s / scale },
      twig: lay(near.twig),
      side: near.side,
      needs: a.needs.map((j) => base + j),
      delay: t,
      own: own(),
    });
  });

  return {
    handle: m.handle,
    question: m.question,
    role: m.role,
    dev: m.dev,
    gathered: m.gathered,
    inquiry,
    at,
    side,
    frond,
    stem: lay(shrub.stem),
    boughs: shrub.boughs.map(lay),
    sprigs: shrub.sprigs.map(lay),
    foot,
    region,
    scale,
    room: shrub.room,
    outline: sheet(region, `${m.handle} region`),
    leaves: [base, base + n],
  };
}

/** Nothing where a shrub would be. */
const bare = (n: number): Shrub => {
  const o = { x: 0, y: 0 };
  const none: Cubic = [o, o, o, o];
  return { stem: none, boughs: [], sprigs: [], leaves: Array.from({ length: n }, () => ({ ...o, a: 0, s: 1, side: 1, twig: none })), room: 0 };
};

/** The outline of an opened sheet: a rounded oblong, a little uneven, that keeps its corners for the words. */
function sheet(b: Box, name: string): P[] {
  const own = chance(name);
  const [p, q] = [own() * TAU, own() * TAU];
  const N = 120;
  return Array.from({ length: N }, (_, i) => {
    const t = (i / N) * TAU;
    const [c, s] = [Math.cos(t), Math.sin(t)];
    const k = 1.015 + 0.012 * Math.sin(3 * t + p) + 0.009 * Math.sin(5 * t + q);
    const round = (v: number) => Math.sign(v) * Math.abs(v) ** 0.3;
    return { x: (b.x0 + b.x1) / 2 + (round(s) * k * (b.x1 - b.x0)) / 2, y: (b.y0 + b.y1) / 2 - (round(c) * k * (b.y1 - b.y0)) / 2 };
  });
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

function canopyOf(q: InquiryIn, devs: number[], tree: number, scene: Scene, mode: "wide" | "tall"): Canopy {
  const boxes = devs.map((i) => scene.devs[i].foot);
  const mean = { x: (Math.min(...boxes.map((b) => b.x0)) + Math.max(...boxes.map((b) => b.x1))) / 2, y: (Math.min(...boxes.map((b) => b.y0)) + Math.max(...boxes.map((b) => b.y1))) / 2 };
  const outline = blob(boxes, q.name, mean, mode === "tall" ? 26 : 44, 0.05);
  const xs = outline.map((p) => p.x);
  const ys = outline.map((p) => p.y);
  let area = 0;
  const c = { x: 0, y: 0 };
  outline.forEach((p, i) => {
    const o = outline[(i + 1) % outline.length];
    const cross = p.x * o.y - o.x * p.y;
    area += cross;
    c.x += (p.x + o.x) * cross;
    c.y += (p.y + o.y) * cross;
  });
  const centre = { x: c.x / (3 * area), y: c.y / (3 * area) };
  return { tree, name: q.name, title: q.title, question: q.question, centre, box: { x0: Math.min(...xs), x1: Math.max(...xs), y0: Math.min(...ys), y1: Math.max(...ys) }, outline, devs };
}

/** Foliage: as many places as leaves, spread through the canopy, thicker at the edge, clear in the middle. */
function scatter(q: InquiryIn, c: Canopy, scene: Scene) {
  const r = chance(q.name + " foliage");
  const leaves = c.devs.flatMap((d) => Array.from({ length: scene.devs[d].leaves[1] - scene.devs[d].leaves[0] }, (_, i) => scene.devs[d].leaves[0] + i));
  const N = c.outline.length;
  const places: P[] = [];
  // The clearing holds the title and the question.
  const clear = scene.tall ? { x: 270, y: 260 } : { x: 420, y: 178 };
  for (let i = 0; i < leaves.length; i++) {
    let best: P | null = null;
    let score = -1;
    let tried = 0;
    for (let k = 0; k < 41; k++) {
      const o = c.outline[Math.floor(r() * N)];
      const t = lerp(0.2, 1.02, r() ** 0.55);
      const p = { x: lerp(c.centre.x, o.x, t), y: lerp(c.centre.y, o.y, t) };
      const middle = Math.hypot((p.x - c.centre.x) / clear.x, (p.y - 12 - c.centre.y) / clear.y);
      if ((middle < 1 && k < 40) || (++tried > 9 && best)) continue;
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
      const from = { x: (dev.foot.x0 + dev.foot.x1) / 2, y: (dev.foot.y0 + dev.foot.y1) / 2 };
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
      leaf.far = { ...p, a: out * 0.72 + (r() - 0.5) * 1.3, s: (scene.tall ? 62 : 58) * (0.6 + r() ** 1.5 * 0.95) };
    }
  }
}
