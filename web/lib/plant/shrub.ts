// Level 0: the atoms of one development, standing as a shrub. One stem rises from the middle of the
// foot, on a wide sheet with a bough to either side, and the atoms stand along these in tiers, each
// above what it needs. What belongs to an atom (its proofs, examples, false claims, problems) grows
// on that atom's own sprig. Words stand on the outer side of their leaf, stems and twigs only on the
// inner side, so that no line has to cross a word.
//
// Worked out in the pixels of the opened sheet, since what needs room is words. y is measured upward
// from the foot here, and turned over at the end.
import { chance, clamp, lerp, onCubic, type Cubic, type P } from "./geometry";
import type { AtomIn } from "./layout";

export interface Stand {
  /** Foot of the leaf, its angle from upright, its length. */
  x: number;
  y: number;
  a: number;
  s: number;
  side: 1 | -1;
  twig: Cubic;
}
export interface Shrub {
  stem: Cubic;
  /** The two boughs, each in two lengths: out from the stem, and up. */
  boughs: Cubic[];
  sprigs: Cubic[];
  leaves: Stand[];
  /** Widest a label may be. */
  room: number;
}

const CORE = new Set(["statement", "definition", "technique", "comparison", "object", "construction", "explanation"]);
const LINE = 17;
/** From the axis to where the words begin. */
const REACH = 60;

/** Lines a title takes, by a rough breadth of its letters. The label itself is cut at five. */
function linesOf(name: string, room: number): number {
  let lines = 1;
  let at = 0;
  for (const w of name.split(/\s+/)) {
    const b = w.length * 6.7 + 3.5;
    if (at && at + b > room) {
      lines++;
      at = 0;
    }
    at += b;
  }
  return Math.min(lines, 5);
}

interface Sprig {
  core: number;
  /** From the foot up. The first is the core, or what the core's other sprig left over. */
  items: number[];
  needs: number[];
  /** Cores that a later item needs. */
  wants: { core: number; item: number }[];
  rest: boolean;
}

/** What each atom hangs on, or itself. */
export function hosts(atoms: AtomIn[]): number[] {
  const core = (i: number) => CORE.has(atoms[i].kind);
  const host = atoms.map((a, i) => {
    if (core(i)) return i;
    if (a.on !== null && a.on !== i) return a.on;
    const on = a.needs.filter(core);
    return on.length ? Math.max(...on) : i;
  });
  // Follow a witness to its claim's statement; a circle ends where it began.
  return host.map((_, i) => {
    let j = i;
    for (let n = 0; n < 5 && host[j] !== j; n++) j = host[j];
    return j;
  });
}

function sprigsOf(atoms: AtomIn[], most: number): Sprig[] {
  const host = hosts(atoms);
  const sprigs: Sprig[] = [];
  atoms.forEach((_, core) => {
    if (host[core] !== core) return;
    const rank = (i: number) => ({ proof: 0, solution: 1, example: 1, "refuted-claim": 2, problem: 3 })[atoms[i].kind] ?? 2;
    const mine = atoms.flatMap((_, i) => (i !== core && host[i] === core && atoms[i].kind !== "witness" ? [i] : [])).sort((a, b) => rank(a) - rank(b) || a - b);
    // A false claim and its witness are one thing and are not parted.
    const wits = atoms.flatMap((a, i) => (i !== core && host[i] === core && a.kind === "witness" ? [i] : []));
    const parts = [[core, ...wits.filter((w) => atoms[w].on === core)], ...mine.map((i) => [i, ...wits.filter((w) => atoms[w].on === i)])];
    const placed = new Set(parts.flat());
    for (const w of wits) if (!placed.has(w)) parts.push([w]);
    const own = atoms[core].needs.map((j) => host[j]).filter((j) => j !== core);
    let sprig: Sprig | null = null;
    for (const part of parts) {
      if (!sprig || sprig.items.length + part.length > most) sprigs.push((sprig = { core, items: [], wants: [], needs: sprigs.some((s) => s.core === core) ? [core] : own, rest: sprigs.some((s) => s.core === core) }));
      sprig.items.push(...part);
    }
  });
  // What hangs on an atom may need another atom too. That one comes first, unless it is itself waiting.
  const waits = (a: number, b: number, seen = new Set<number>()): boolean =>
    a === b || (!seen.has(a) && !!seen.add(a) && sprigs.some((s) => s.core === a && [...s.needs, ...s.wants.map((w) => w.core)].some((j) => waits(j, b, seen))));
  for (const s of sprigs) {
    s.items.forEach((k, n) => {
      if (k === s.core) return;
      for (const j of atoms[k].needs) if (host[j] !== s.core && !waits(host[j], s.core)) s.wants.push({ core: host[j], item: n });
    });
  }
  return sprigs;
}

/** Height at which a curve that climbs all the way reaches y, as the curve's own parameter. */
function reach(c: Cubic, y: number): number {
  let a = 0;
  let b = 1;
  for (let n = 0; n < 22; n++) {
    const m = (a + b) / 2;
    if (onCubic(c, m).y < y) a = m;
    else b = m;
  }
  return (a + b) / 2;
}

export function growShrub(atoms: AtomIn[], name: string, W: number, H: number, single: boolean): Shrub {
  // When there is no room for every title, what hangs on an atom gives way before the atom does.
  let best = grow(atoms, name, W, H, single, 1);
  for (const share of [0.9, 0.8, 0.7, 0.6, 0.45]) if (best.press < 0.93) best = grow(atoms, name, W, H, single, share);
  return best.shrub;
}

function grow(atoms: AtomIn[], name: string, W: number, H: number, single: boolean, share: number): { shrub: Shrub; press: number } {
  const r = chance(name + " shrub");
  const third = single ? 0 : W / 3;
  const col = single ? W / 2 : W / 6;
  const room = Math.min(158, col - REACH - 5);
  const axes = single ? [0] : [0, -third, third];
  // Room for the boughs below the words: they pass under the first tier.
  const start = (x: number, axis: number, side: number) => (single ? 58 : axis === 0 ? 96 : (x < 0 ? -1 : 1) === side ? 142 : 166);
  const columns = axes.flatMap((x, axis) => ([1, -1] as const).map((side) => ({ x, axis, side, h: start(x, axis, side) })));

  const sprigs = sprigsOf(atoms, single ? 7 : 6);
  const tall = atoms.map((a) => Math.max(CORE.has(a.kind) ? 42 : 34, linesOf(a.name, room) * LINE) * (CORE.has(a.kind) ? 1 : share) + 8);
  const at = new Map<number, { col: (typeof columns)[number]; y: number[]; foot: number }>();
  const centre = new Map<number, number>();

  // The longest climb still to come above a sprig: those with most above them go first.
  const above = new Map<number, number>();
  const climb = (core: number, seen: number[]): number => {
    if (seen.includes(core)) return 0;
    let v = above.get(core);
    if (v === undefined) {
      v = 1 + Math.max(0, ...sprigs.filter((s) => s.needs.includes(core)).map((s) => (s.core === core ? 0 : climb(s.core, [...seen, core]))));
      if (!seen.length) above.set(core, v);
    }
    return v;
  };
  const left = new Set(sprigs.keys());
  while (left.size) {
    const ready = [...left].filter((i) => sprigs[i].needs.every((j) => centre.has(j)) && sprigs[i].wants.every((w) => centre.has(w.core)));
    const from = ready.length ? ready : [...left];
    from.sort((a, b) => climb(sprigs[b].core, []) - climb(sprigs[a].core, []) || Number(sprigs[b].rest) - Number(sprigs[a].rest) || sprigs[b].items.length - sprigs[a].items.length || a - b);
    const i = from[0];
    const s = sprigs[i];
    const upTo = (n: number) => s.items.slice(0, n).reduce((h, k) => h + tall[k], 0) + tall[s.items[n]] / 2;
    const floor = Math.max(0, ...s.needs.map((j) => (centre.get(j) ?? 0) + (s.rest ? 8 : 26) - upTo(0)), ...s.wants.map((w) => (centre.get(w.core) ?? 0) + 20 - upTo(w.item)));
    let best = columns[0];
    let cost = Infinity;
    for (const c of columns) {
      const kin = s.needs.map((j) => [...at.entries()].find(([k]) => sprigs[k].core === j && !sprigs[k].rest)?.[1].col);
      const v = Math.max(c.h, floor) - (kin.some((k) => k?.axis === c.axis) ? (s.rest ? 400 : 34) : 0) + (c.axis ? 6 : 0) + r() * 6;
      if (v < cost) {
        cost = v;
        best = c;
      }
    }
    const foot = Math.max(best.h, floor);
    let y = foot;
    const ys = s.items.map((k) => {
      const c = y + tall[k] / 2;
      y += tall[k];
      return c;
    });
    best.h = y + 17;
    at.set(i, { col: best, y: ys, foot });
    if (!s.rest) centre.set(s.core, ys[0]);
    left.delete(i);
  }

  // Draw it out to the height of the sheet, or press it in.
  const top = Math.max(...columns.map((c) => c.h)) - 17;
  const low = single ? 58 : 96;
  const f = Math.min((H - 30 - low) / (top - low), 2);
  // What belongs together stays together: the drawing out is mostly between sprigs.
  // An axis with less on it is drawn out further, as long as nothing sinks below what it needs.
  const inner = f > 1 ? 1 + (f - 1) * 0.55 : f;
  const pull = axes.map(() => f);
  const height = (p: { col: (typeof columns)[number]; foot: number }, y: number) => {
    const v = pull[p.col.axis];
    return low + (p.foot - low) * v + (y - p.foot) * Math.min(v, inner);
  };
  const where = () => {
    const y: number[] = [];
    for (const [i, p] of at) sprigs[i].items.forEach((k, n) => (y[k] = height(p, p.y[n])));
    return y;
  };
  const sound = () => {
    const y = where();
    return atoms.reduce((n, a, i) => n + a.needs.filter((j) => y[j] > y[i]).length, 0);
  };
  const faults = sound();
  axes.forEach((_, axis) => {
    const most = H * (axis ? 0.86 : 0.93) - 34;
    for (let v = Math.max(3.4, f); v > f; v -= 0.06) {
      pull[axis] = v;
      const crest = Math.max(0, ...[...at.values()].filter((p) => p.col.axis === axis).map((p) => height(p, p.y.at(-1)!)));
      if (crest <= most && sound() <= faults) return;
    }
    pull[axis] = f;
  });
  const size = clamp(f * 1.05, 0.72, 1.08);

  const wander = () => (r() < 0.5 ? -1 : 1) * (8 + r() * 16);
  const crown = (axis: number) => {
    const ends = [...at.values()].filter((p) => p.col.axis === axis).map((p) => height(p, p.foot));
    return ends.length ? Math.max(...ends) - 8 : 0;
  };
  const sway = wander();
  const stem: Cubic = [{ x: 0, y: 0 }, { x: sway, y: crown(0) * 0.35 }, { x: -sway * 1.2, y: crown(0) * 0.7 }, { x: sway * 0.5, y: Math.max(crown(0), 120) }];
  const boughs: Cubic[] = [];
  const line = axes.map((x, axis) => {
    if (axis === 0) return stem;
    const y = 172;
    const lean = wander();
    const from = onCubic(stem, reach(stem, 14 + 15 * axis));
    const up = Math.max(crown(axis), y + 60);
    const end = { x: x + lean * 0.5, y: up };
    const out: Cubic = [from, { x: x * 0.36, y: from.y + 34 }, { x: x * 0.98, y: 62 + 8 * axis }, { x, y }];
    const rise: Cubic = [{ x, y }, { x, y: lerp(y, up, 0.3) }, { x: x - lean, y: lerp(y, up, 0.7) }, end];
    if (crown(axis)) boughs.push(out, rise);
    return rise;
  });

  const leaves: Stand[] = [];
  const paths: Shrub["sprigs"] = [];
  for (const [i, held] of [...at.entries()].sort((a, b) => a[0] - b[0])) {
    const { col: c, y, foot } = held;
    const s = sprigs[i];
    const axis = line[c.axis];
    const base = Math.max(height(held, foot) - 9, axis[0].y + 2);
    const x0 = (v: number) => onCubic(axis, clamp(reach(axis, v), 0, 1)).x;
    const start = { x: x0(base), y: base };
    const out = (v: number) => x0(v) + c.side * 12;
    // The sprig ends at the last leaf that is not a witness; a witness grows from the tip of its claim.
    const lone = (n: number) => n > 0 && atoms[s.items[n]].kind === "witness" && atoms[s.items[n]].on === s.items[n - 1];
    const last = s.items.reduce((m, _, n) => (lone(n) ? m : n), 0);
    const feet = s.items.map((k, n) => {
      const long = (CORE.has(atoms[k].kind) ? 35 : 27) * size;
      const at = height(held, y[n]) - long * 0.45;
      return { size: long, y: at, x: x0(at) + c.side * (n === last ? 18 : 22) };
    });
    const tip = feet[last];
    const path: Cubic =
      last === 0
        ? [start, { x: start.x + c.side * 4, y: lerp(start.y, tip.y, 0.5) }, { x: tip.x - c.side * 5, y: lerp(start.y, tip.y, 0.7) }, tip]
        : [start, { x: out(start.y) + c.side * 2, y: start.y + 12 }, { x: out(tip.y), y: lerp(start.y, tip.y, 0.6) }, tip];
    paths.push(path);
    const turns = s.items.map((k) => c.side * (0.5 + chance(atoms[k].id + "near")() * 0.3));
    s.items.forEach((k, n) => {
      const p = feet[n];
      const t = n === last ? 0.98 : clamp(reach(path, p.y - 9), 0.04, 0.95);
      const q: P = lone(n) ? { x: feet[n - 1].x + Math.sin(turns[n - 1]) * feet[n - 1].size * 0.9, y: feet[n - 1].y + Math.cos(turns[n - 1]) * feet[n - 1].size * 0.9 } : onCubic(path, t);
      const foot = n === last ? tip : p;
      leaves[k] = {
        x: foot.x,
        y: foot.y,
        a: turns[n],
        s: p.size,
        side: c.side,
        twig: [q, { x: q.x, y: lerp(q.y, foot.y, 0.4) }, { x: lerp(q.x, foot.x, 0.5), y: lerp(q.y, foot.y, 0.85) }, foot],
      };
    });
  }
  return { shrub: { stem, boughs, sprigs: paths, leaves, room }, press: f };
}
