// What rests on what, as a mountain of paper: each sheet is one step higher in the order.
import type { Order } from "../order";
import { mix, path, sectors, TAU, turnTo, type Pen, type Point, type Rgb, type Scene } from "../space";
import type { OrderIn } from "../types";

/** The subjects round the mountain, so that those that lean on each other are neighbours. One not named here comes last. */
const ROUND = ["logic", "categories", "algebra", "groups", "rings", "fields", "numbers", "linear", "geometry", "topology", "analysis", "probability", "dynamics", "physics", "computation", "combinatorics"];
const LIFT = 0.052;
const FOOT: Rgb = [226, 237, 206];
const WOOD: Rgb = [186, 208, 156];
const SUMMIT: Rgb = [246, 243, 226];
const WARM: Rgb = [116, 128, 32];
const COOL: Rgb = [24, 104, 100];

export function mountain(data: OrderIn, order: Order): Scene {
  const { items, subjects } = data;
  const top = Math.max(1, ...order.height);
  const round = subjects.map((_, i) => i).sort((a, b) => (ROUND.indexOf(subjects[a].id) + 99) % 99 - ((ROUND.indexOf(subjects[b].id) + 99) % 99));
  const sector = new Map<number, [number, number]>();
  sectors(round.map((s) => items.filter((r) => r.subject === s).length), 0.72, 0.03).forEach((x, i) => sector.set(round[i], x));
  const edge = (h: number, a: number) => (1.12 - 0.93 * (h / top) ** 0.82) * (1 + 0.05 * Math.sin(3 * a + 1 + h * 0.05) + 0.035 * Math.sin(5 * a + 2) + 0.02 * Math.sin(9 * a));
  const on = (r: number, h: number, a: number): Point => [r * Math.cos(a), h * LIFT, r * Math.sin(a)];

  const angle = new Array<number>(items.length).fill(0);
  const places = new Array<Point>(items.length);
  const step: number[][] = Array.from({ length: top + 1 }, () => []);
  for (let h = 0; h <= top; h++)
    for (const s of round) {
      const [from, to] = sector.get(s)!;
      // Above what it needs in its own subject, as far as there is room.
      const wish = (i: number) => {
        const own = order.down[i].filter(([j]) => items[j].subject === s);
        return own.length ? own.reduce((sum, [j]) => sum + angle[j], 0) / own.length : (from + to) / 2;
      };
      const own = items.flatMap((r, i) => (r.subject === s && order.height[i] === h ? [i] : [])).sort((a, b) => wish(a) - wish(b));
      own.forEach((i, k) => {
        angle[i] = from + ((k + 0.5) / own.length) * (to - from);
        places[i] = on(edge(h, angle[i]) * (k % 2 && own.length > 6 ? 0.955 : 0.985), h, angle[i]);
        step[h].push(i);
      });
    }
  const green = new Map(round.map((s, i) => [s, mix(WARM, COOL, i / round.length)]));

  const leaf = (pen: Pen, i: number, lit: Set<number> | null) => {
    const { cx } = pen;
    const p = (pen.at[i] = pen.to(places[i]));
    const shown = !lit || lit.has(i);
    const s = (pen.small ? 3.6 : 5) * Math.sqrt(p[2]) * (lit && shown ? 1.25 : 1);
    cx.globalAlpha = shown ? 1 : 0.28;
    cx.fillStyle = !lit || !shown ? green.get(items[i].subject)! : i === pen.chosen || pen.strong.has(i) ? "#a4600a" : "#d1941f";
    cx.beginPath();
    cx.ellipse(p[0], p[1], s, s * 0.62, -0.7, 0, TAU);
    cx.fill();
    cx.globalAlpha = 1;
  };

  return {
    items: items.map((_, i) => i),
    places,
    camera: { yaw: 0.5, pitch: 0.72, zoom: 0.83, x: 0, y: 0.24, z: 0 },
    few: 8,
    names: round.flatMap((s) => {
      const [from, to] = sector.get(s)!;
      const a = (from + to) / 2;
      return to > from ? [{ text: subjects[s].title, at: on(edge(0, a) + 0.13, 0, a), front: true }] : [];
    }),
    weight: (i) => order.height[i],
    toward: (i, now) => ({ yaw: turnTo(Math.atan2(places[i][0], places[i][2]), now.yaw) }),
    paint(pen, lit) {
      const { cx } = pen;
      for (let h = 0; h <= top; h++) {
        path(cx, Array.from({ length: 90 }, (_, q) => pen.to(on(edge(h, (q / 90) * TAU) * 1.03, h, (q / 90) * TAU))), true);
        const t = h / top;
        cx.fillStyle = t < 0.6 ? mix(FOOT, WOOD, t / 0.6) : mix(WOOD, SUMMIT, (t - 0.6) / 0.4);
        cx.shadowColor = "#2c4a2a40";
        cx.shadowBlur = 7;
        cx.shadowOffsetY = 3;
        cx.fill();
        cx.shadowColor = "transparent";
        cx.strokeStyle = "#5f7d4d66";
        cx.lineWidth = 0.8;
        cx.stroke();
        for (const i of step[h]) leaf(pen, i, lit);
      }
      if (!lit) return;
      // What is shown lies on top, even where the mountain would hide it.
      cx.strokeStyle = "#b3770fcc";
      cx.lineWidth = 1.5;
      for (const [a, b] of data.ties) if (lit.has(a) && lit.has(b)) path(cx, [pen.at[a], pen.at[b]]), cx.stroke();
      for (const i of lit) leaf(pen, i, lit);
    },
  };
}
