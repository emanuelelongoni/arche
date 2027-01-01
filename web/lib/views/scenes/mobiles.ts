// What is a case of what: mobiles. A general statement carries the cases that hang below it.
import { pieces, type Order } from "../order";
import { clamp, path, TAU, type Point, type Scene } from "../space";
import type { OrderIn } from "../types";

/** So many hang in a hall. */
const HALL = 34;
const PAINT = ["#d3281c", "#161616", "#f2b90f", "#1d58a8", "#e8703a"];
const WIRE = "#161616";

/** The pieces for a hall: of one subject or of all, the largest first, and the one with `wanted` in the middle. */
export function hall(data: OrderIn, order: Order, subject: number | null, wanted: number | null): number[][] {
  const all = pieces(data.items.length, data.ties);
  const own = subject === null ? all : all.filter((p) => p.some((i) => !order.up[i].length && data.items[i].subject === subject));
  const some = own.slice(0, HALL);
  const with_ = wanted === null ? undefined : all.find((p) => p.includes(wanted));
  return with_ && !some.includes(with_) ? [with_, ...some.slice(0, HALL - 1)] : some;
}

export function mobiles(data: OrderIn, order: Order, hanging: number[][]): Scene {
  const items = hanging.flat();
  const local = new Map(items.map((item, i) => [item, i]));
  const places = new Array<Point>(items.length);
  const piece = new Array<number>(items.length);
  const main: [number, number][] = [];
  const hooks: number[] = [];
  const standing: [x: number, z: number, room: number][] = [];

  hanging.forEach((own, c) => {
    // Each hangs from the lowest of the statements it is a case of. The other ties are drawn dashed.
    const holder = new Map(own.map((i) => [i, order.up[i].map(([j]) => j).sort((a, b) => order.height[a] - order.height[b])[0] ?? -1]));
    // In a circle nobody would hang from the ceiling.
    for (const i of own) {
      const seen = new Set([i]);
      for (let j = holder.get(i)!; j >= 0; j = holder.get(j)!) {
        if (seen.has(j)) {
          holder.set(i, -1);
          break;
        }
        seen.add(j);
      }
    }
    const cases = Map.groupBy(own, (i) => holder.get(i)!);
    const roots = cases.get(-1)!;
    const room = 0.1 + 0.028 * own.length;
    // Outward along a spiral to the first free place.
    let [x, z] = [0, 0];
    for (let q = 0; q < 5000; q++) {
      const r = 0.067 * Math.sqrt(q);
      x = r * Math.cos(q * 0.61) * 1.25;
      z = r * Math.sin(q * 0.61) * 0.95;
      if (standing.every(([a, b, s]) => Math.hypot(a - x, b - z) > (s + room) * 0.78)) break;
    }
    standing.push([x, z, room]);
    const hang = (item: number, at: Point, wide: number, turn: number) => {
      const i = local.get(item)!;
      places[i] = at;
      piece[i] = c;
      const below = cases.get(item) ?? [];
      below.forEach((j, m) => {
        const a = turn + (m / below.length) * TAU;
        const r = wide * (below.length === 1 ? 0.25 : 0.62 + 0.3 * (m % 2));
        main.push([i, local.get(j)!]);
        hang(j, [at[0] + r * Math.cos(a), at[1] - 0.13 - 0.06 * ((m * 0.618) % 1) - (m % 3) * 0.022, at[2] + r * Math.sin(a)], wide * 0.5, a + 0.9);
      });
    };
    roots.forEach((item, m) => {
      const a = m * 2.4 + c;
      const r = roots.length > 1 ? room * 0.55 * Math.sqrt((m + 0.4) / roots.length) : 0;
      hang(item, [x + r * Math.cos(a), 0.55 - 0.05 * (m % 3), z + r * Math.sin(a)], room * (roots.length > 2 ? 0.42 : 0.72), a);
      hooks.push(local.get(item)!);
    });
  });
  const held = new Set(main.map(([a, b]) => `${a} ${b}`));
  const dashed = data.ties.flatMap(([a, b]): [number, number][] => {
    const [i, j] = [local.get(a), local.get(b)];
    return i !== undefined && j !== undefined && !held.has(`${i} ${j}`) ? [[i, j]] : [];
  });
  const members = hanging.map((_, c) => new Set(piece.flatMap((p, i) => (p === c ? [i] : []))));

  return {
    items,
    places,
    names: [],
    few: 22,
    camera: { yaw: 0.3, pitch: 0.24, zoom: 0.86, x: 0, y: 0.27, z: 0 },
    weight: (i) => (order.up[items[i]].length ? 0 : 5) + order.down[items[i]].length,
    with: (i) => members[piece[i]],
    toward(i) {
      const own = [...members[piece[i]]].map((j) => places[j]);
      const [x, y, z] = [0, 1, 2].map((k) => own.reduce((s, p) => s + p[k], 0) / own.length);
      const wide = Math.max(0.09, ...own.map((p) => Math.hypot(p[0] - x, p[2] - z)));
      return { x, y, z, zoom: clamp(0.62 / wide, 1.5, 5) };
    },
    paint(pen, lit) {
      const { cx } = pen;
      places.forEach((p, i) => (pen.at[i] = pen.to(p)));
      const shows = (a: number, b: number) => !lit || (lit.has(a) && lit.has(b));
      /** An arm that leaves the upper one sideways and ends straight above the lower one. */
      const arm = (a: number, b: number, width: number) => {
        const [p, q] = [places[a], places[b]];
        const bend = pen.to([p[0] * 0.25 + q[0] * 0.75, p[1] - 0.012, p[2] * 0.25 + q[2] * 0.75]);
        const end = pen.to([q[0], p[1] - 0.05, q[2]]);
        cx.lineWidth = width;
        cx.beginPath();
        cx.moveTo(pen.at[a][0], pen.at[a][1]);
        cx.quadraticCurveTo(bend[0], bend[1], end[0], end[1]);
        cx.lineTo(pen.at[b][0], pen.at[b][1]);
        cx.stroke();
      };
      cx.strokeStyle = WIRE;
      cx.lineWidth = 0.7;
      for (const i of hooks) {
        cx.globalAlpha = shows(i, i) ? 0.5 : 0.08;
        path(cx, [pen.at[i], pen.to([places[i][0], 1.7, places[i][2]])]);
        cx.stroke();
      }
      for (const [a, b] of main) (cx.globalAlpha = shows(a, b) ? 0.9 : 0.1), arm(a, b, 1.1);
      cx.setLineDash([3, 4]);
      for (const [a, b] of dashed) (cx.globalAlpha = shows(a, b) ? 0.5 : 0.06), arm(a, b, 0.8);
      cx.setLineDash([]);
      for (const i of [...places.keys()].sort((a, b) => pen.at[a][3] - pen.at[b][3])) {
        const [x, y, near] = pen.at[i];
        const s = (7 + 3.2 * Math.min(4, order.down[items[i]].length)) * near * clamp(pen.unit / 390, 0.36, 1.5);
        cx.globalAlpha = shows(i, i) ? 1 : 0.1;
        cx.fillStyle = PAINT[Math.min(PAINT.length - 1, order.depth[items[i]])];
        cx.save();
        cx.translate(x, y);
        cx.rotate(((i * 0.618) % 1) * 1.2 - 0.6);
        cx.beginPath();
        cx.moveTo(0, -s * 0.5);
        cx.bezierCurveTo(s * 1.5, -s * 0.9, s * 1.7, s * 0.7, 0, s * 0.8);
        cx.bezierCurveTo(-s * 1.1, s * 0.6, -s * 1.2, -s * 0.3, 0, -s * 0.5);
        cx.fill();
        cx.restore();
        if (i === pen.chosen) {
          cx.lineWidth = 1.5;
          cx.beginPath();
          cx.arc(x, y, s * 1.8, 0, TAU);
          cx.stroke();
        }
      }
    },
  };
}
