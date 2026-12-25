// Where everything stands in the crown: one plant seen from above. No imports from the server: the same code
// lays the crown out when the site is built and again in the browser, when a reader puts another inquiry in the middle.
import { chance, clamp, TAU } from "./geometry";

export interface Unit {
  /** Index of its subject and of its treatise. */
  subject: number;
  treatise: number;
  /** How many readings it holds. */
  size: number;
  /** How much stands beneath it: the readings that one of its own rests on, directly or not, on average. */
  height: number;
}
export interface Tie {
  from: number;
  to: number;
  /** `need`: `to` cannot be read without `from`. Otherwise a comparison, which nobody has to follow. */
  need: boolean;
  weight: number;
}
/** Room kept free for a name, in the units of the crown. */
export interface Clearing {
  wide: number;
  high: number;
}
export interface Crown {
  /** Places in a disc of radius 1. */
  x: number[];
  y: number[];
  /** What each one grows from; -1 is the middle. */
  parent: number[];
  /** Middle of the name of each subject. A subject with nothing in it has none. */
  names: ({ x: number; y: number } | null)[];
}

/** How far each is from one of them, along ties in either direction; needs are shorter ways than comparisons. */
function away(n: number, ties: Tie[], root: number): { far: number[]; from: number[] } {
  const near: [number, number][][] = Array.from({ length: n }, () => []);
  for (const t of ties) {
    const step = (t.need ? 1 : 1.35) + 0.5 / (1 + t.weight);
    near[t.from].push([t.to, step]);
    near[t.to].push([t.from, step]);
  }
  const far = new Array<number>(n).fill(Infinity);
  const from = new Array<number>(n).fill(-1);
  const left = new Set(far.keys());
  far[root] = 0;
  while (left.size) {
    let i = -1;
    for (const j of left) if (i < 0 || far[j] < far[i]) i = j;
    left.delete(i);
    if (far[i] === Infinity) break;
    for (const [j, step] of near[i])
      if (far[i] + step < far[j]) {
        far[j] = far[i] + step;
        from[j] = i;
      }
  }
  return { far, from };
}

/** A circular order of the subjects in which those that share many ties are neighbours. */
function circle(count: number, units: Unit[], ties: Tie[]): number[] {
  const bond = Array.from({ length: count }, () => new Float64Array(count));
  const size = new Float64Array(count);
  for (const u of units) size[u.subject] += u.size;
  for (const t of ties) {
    const a = units[t.from].subject;
    const b = units[t.to].subject;
    if (a !== b) bond[a][b] = bond[b][a] += 1 / Math.sqrt(size[a] * size[b]);
  }
  const cost = (o: number[]) => {
    let sum = 0;
    for (let i = 0; i < count; i++) for (let j = i + 1; j < count; j++) sum += bond[o[i]][o[j]] * Math.min(j - i, count - j + i);
    return sum;
  };
  const order = Array.from({ length: count }, (_, i) => i);
  let best = cost(order);
  // Take one out and put it elsewhere, for as long as that helps.
  for (let again = true, rounds = 0; again && rounds < 30; rounds++) {
    again = false;
    for (let i = 0; i < count; i++)
      for (let j = 0; j < count; j++) {
        const next = [...order];
        next.splice(j, 0, ...next.splice(i, 1));
        const c = cost(next);
        if (c < best - 1e-9) {
          best = c;
          order.splice(0, count, ...next);
          again = true;
        }
      }
  }
  return order;
}

export interface Ask {
  units: Unit[];
  ties: Tie[];
  subjects: number;
  clearings: Clearing[];
  /** What stands in the middle, with where everything stood before; without it, the beginnings of everything do. */
  around?: { root: number; was: Crown };
}

export function layCrown({ units, ties, subjects, clearings, around }: Ask): Crown {
  const n = units.length;
  const chances = chance("crown");
  const area = units.map((u) => 1.1 + u.size * 0.55);
  const roomy = clearings.reduce((s, c) => s + c.wide * c.high * 1.15, 0);
  const total = area.reduce((s, a) => s + a, 0);
  // The disc has area pi: what the names leave is shared out by size.
  const radius = area.map((a) => Math.sqrt((a / total) * ((Math.PI - roomy) * 1.02) / Math.PI));

  // How far out: by rank, so that the disc fills evenly. What is nearer the middle rests on less.
  let height: number[];
  let parent: number[] | null = null;
  if (around) {
    const { far, from } = away(n, ties, around.root);
    height = far.map((f) => (f === Infinity ? 1e6 : f));
    parent = from;
  } else height = units.map((u) => u.height);
  const outward = [...height.keys()].sort((a, b) => height[a] - height[b] || units[a].subject - units[b].subject || a - b);
  const aim = new Array<number>(n);
  // The very middle is kept for the mark, or for what stands there.
  let sum = total * 0.004;
  for (const i of outward) {
    aim[i] = 0.97 * Math.sqrt((sum + area[i] / 2) / (total * 1.004));
    sum += area[i];
  }
  if (around) aim[around.root] = 0;

  // Which way: a sector for each subject to begin with, and in it one for each treatise.
  const angle = new Array<number>(n);
  if (around) {
    const { was, root } = around;
    for (let i = 0; i < n; i++) angle[i] = Math.atan2(was.y[i] - was.y[root], was.x[i] - was.x[root]);
    // One from the edge has everything on one side of it, so the ways are also shared out evenly.
    [...angle.keys()].sort((a, b) => angle[a] - angle[b]).forEach((i, at) => (angle[i] += (((at + 0.5) / n) * TAU - TAU / 2 - angle[i]) * 0.65));
  } else {
    const share = new Float64Array(subjects);
    units.forEach((u, i) => (share[u.subject] += area[i]));
    let at = -TAU / 4;
    for (const s of circle(subjects, units, ties)) {
      const own = units.flatMap((u, i) => (u.subject === s ? [i] : [])).sort((a, b) => units[a].treatise - units[b].treatise || height[a] - height[b]);
      let within = 0;
      for (const i of own) {
        angle[i] = at + ((within + area[i] / 2) / total) * TAU;
        within += area[i];
      }
      at += (share[s] / total) * TAU;
    }
  }
  const x = Float64Array.from(aim, (r, i) => r * Math.cos(angle[i]) + (chances() - 0.5) * 0.01);
  const y = Float64Array.from(aim, (r, i) => r * Math.sin(angle[i]) + (chances() - 0.5) * 0.01);

  // The names stand among their own.
  const members = Array.from({ length: subjects }, (_, s) => units.flatMap((u, i) => (u.subject === s ? [i] : [])));
  const names = members.map((m) => {
    if (!m.length) return null;
    const cx = m.reduce((s, i) => s + x[i], 0) / m.length;
    const cy = m.reduce((s, i) => s + y[i], 0) / m.length;
    return { x: cx, y: cy };
  });
  const groups = [...Map.groupBy(units.keys(), (i) => units[i].treatise).values()];

  const ROUNDS = 180;
  // At the end nothing pulls any more, and each only finds its room.
  const LAST = 30;
  for (let round = 0; round < ROUNDS + LAST; round++) {
    const heat = Math.max(0, 1 - round / ROUNDS);
    // Along the ties, and toward its own.
    for (const t of ties) {
      const a = units[t.from];
      const b = units[t.to];
      const pull = (a.treatise === b.treatise ? 0.02 : a.subject === b.subject ? 0.008 : 0.0025) * (t.need ? 1 : 0.5) * heat;
      const dx = (x[t.to] - x[t.from]) * pull;
      const dy = (y[t.to] - y[t.from]) * pull;
      x[t.from] += dx;
      y[t.from] += dy;
      x[t.to] -= dx;
      y[t.to] -= dy;
    }
    const gather = (own: number[], by: number) => {
      let cx = 0;
      let cy = 0;
      for (const i of own) (cx += x[i]), (cy += y[i]);
      cx /= own.length;
      cy /= own.length;
      for (const i of own) (x[i] += (cx - x[i]) * by), (y[i] += (cy - y[i]) * by);
      return [cx, cy];
    };
    for (const g of groups) gather(g, 0.06 * heat);
    members.forEach((m, s) => {
      if (!m.length) return;
      const [cx, cy] = gather(m, 0.03 * heat);
      const at = names[s]!;
      at.x += (cx - at.x) * (heat ? 0.12 : 0);
      at.y += (cy - at.y) * (heat ? 0.12 : 0);
    });
    // Back to its distance from the middle.
    for (let i = 0; i < n; i++) {
      const r = Math.hypot(x[i], y[i]) || 1e-6;
      const f = 1 + ((aim[i] - r) / r) * (heat ? 0.3 : 0.03);
      x[i] *= f;
      y[i] *= f;
    }
    // Room for each, and for the names.
    for (let again = 0; again < 2; again++) {
      for (let i = 0; i < n; i++)
        for (let j = i + 1; j < n; j++) {
          const dx = x[j] - x[i];
          const room = radius[i] + radius[j];
          if (dx > room || dx < -room) continue;
          const dy = y[j] - y[i];
          const d2 = dx * dx + dy * dy;
          if (d2 >= room * room) continue;
          const d = Math.sqrt(d2) || 1e-6;
          const push = ((room - d) / d) * 0.36;
          x[i] -= dx * push;
          y[i] -= dy * push;
          x[j] += dx * push;
          y[j] += dy * push;
        }
      names.forEach((at, s) => {
        if (!at) return;
        const { wide, high } = clearings[s];
        for (let i = 0; i < n; i++) {
          const a = wide / 2 + radius[i] * 0.75;
          const b = high / 2 + radius[i] * 0.75;
          const u = (x[i] - at.x) / a;
          const v = (y[i] - at.y) / b;
          // Between an ellipse and a box, as words are.
          if (u > 1 || u < -1 || v > 1 || v < -1) continue;
          const q = Math.sqrt(Math.sqrt(u * u * u * u + v * v * v * v));
          if (q >= 1) continue;
          const out = Math.min(1 / Math.max(q, 0.05) - 1, 0.6) * (heat ? 0.5 : 0.9);
          x[i] += (x[i] - at.x) * out;
          y[i] += (y[i] - at.y) * out;
        }
        names.forEach((to, z) => {
          if (!to || z <= s) return;
          const ox = (wide + clearings[z].wide) / 2 - Math.abs(to.x - at.x);
          const oy = (high + clearings[z].high) / 2 + 0.035 - Math.abs(to.y - at.y);
          if (ox <= 0 || oy <= 0) return;
          const side = to.y >= at.y ? 1 : -1;
          at.y -= (side * oy) / 2;
          to.y += (side * oy) / 2;
        });
      });
    }
    names.forEach((at, s) => {
      if (!at || !heat) return;
      // A name stays within the crown and off its very middle.
      const r = Math.hypot(at.x, at.y) || 1e-6;
      const most = 0.98 - clearings[s].wide * 0.36 * Math.abs(at.x / r) - clearings[s].high * 0.4;
      const f = clamp(r, 0.2, most) / r;
      at.x *= f;
      at.y *= f;
    });
    if (around) (x[around.root] = 0), (y[around.root] = 0);
  }
  // What was pushed over the edge is drawn in again; the rest stays.
  const most = x.reduce((far, _, i) => Math.max(far, Math.hypot(x[i], y[i])), 0.96);
  for (let i = 0; i < n; i++) {
    const r = Math.hypot(x[i], y[i]);
    if (r <= 0.78) continue;
    const f = (0.78 + ((r - 0.78) * 0.19) / (most - 0.78)) / r;
    x[i] *= f;
    y[i] *= f;
  }
  return { x: [...x], y: [...y], parent: parent ?? grow(units, ties, x, y, height), names };
}

/**
 * What each one grows from: something it needs that stands lower and nearer the middle, by how much it leans on it
 * and how short the way is. One of which the plan knows no need is held by a neighbour of its own subject.
 */
function grow(units: Unit[], ties: Tie[], x: Float64Array, y: Float64Array, height: number[]): number[] {
  const best = new Array<number>(units.length).fill(-1);
  const most = new Float64Array(units.length);
  const out = (i: number) => Math.hypot(x[i], y[i]);
  const offer = (i: number, j: number, lean: number) => {
    if (height[j] > height[i] || out(j) >= out(i) - 0.012) return;
    const way = Math.hypot(x[i] - x[j], y[i] - y[j]);
    // How far it would have to go round: a branch leads outward.
    const turn = (x[i] - x[j]) * x[i] + (y[i] - y[j]) * y[i];
    const worth = (lean * (0.35 + Math.max(0, turn / (way * out(i) || 1)))) / (0.04 + way * way);
    if (worth > most[i]) (most[i] = worth), (best[i] = j);
  };
  for (const t of ties) if (t.need) offer(t.to, t.from, Math.sqrt(t.weight));
  units.forEach((u, i) => {
    if (best[i] < 0) units.forEach((v, j) => v.subject === u.subject && j !== i && offer(i, j, v.treatise === u.treatise ? 1 : 0.5));
  });
  return best;
}
