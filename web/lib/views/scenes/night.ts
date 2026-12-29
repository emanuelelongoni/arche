// What throws light on what: a town at night. Each statement stands with its family, and what helps to see others hangs above it as a lamp.
import type { Order } from "../order";
import { path, sectors, TAU, turnTo, type Point, type Scene } from "../space";
import type { OrderIn } from "../types";

const ROUND = ["grp", "ring", "lin", "nt", "comb", "top", "set", "ana", "phys", "geo", "mod", "fld", "prob", "logic", "cat", "alg", "techniques"];
/** Two irrational steps: whatever number of families a subject has, they fill its part of the town evenly. */
const OUT = 0.7549;
const ALONG = 0.5698;

function glow(colour: string): HTMLCanvasElement {
  const c = document.createElement("canvas");
  c.width = c.height = 64;
  const x = c.getContext("2d")!;
  const r = x.createRadialGradient(32, 32, 0, 32, 32, 32);
  r.addColorStop(0, "#fffbe9");
  r.addColorStop(0.16, colour);
  r.addColorStop(0.3, `${colour}55`);
  r.addColorStop(1, `${colour}00`);
  x.fillStyle = r;
  x.fillRect(0, 0, 64, 64);
  return c;
}

export function night(data: OrderIn, order: Order): Scene {
  const { items, subjects, ties } = data;
  const round = subjects.map((_, i) => i).sort((a, b) => ((ROUND.indexOf(subjects[a].id) + 99) % 99) - ((ROUND.indexOf(subjects[b].id) + 99) % 99));
  const bySubject = Map.groupBy(items.keys(), (i) => items[i].subject);
  const places = new Array<Point>(items.length);
  const names: Scene["names"] = [];
  sectors(round.map((s) => bySubject.get(s)?.length ?? 0), 0.62, 0.02).forEach(([from, to], n) => {
    const own = bySubject.get(round[n]) ?? [];
    if (!own.length) return;
    const families = [...Map.groupBy(own, (i) => items[i].note).values()].sort((a, b) => b.length - a.length);
    families.forEach((family, k) => {
      const r = Math.sqrt(0.05 + 0.95 * ((k * OUT + 0.35) % 1));
      const a = from + (to - from) * (0.06 + 0.88 * ((k * ALONG + 0.5) % 1));
      family.sort((i, j) => order.height[j] - order.height[i]);
      family.forEach((i, m) => {
        const d = 0.0105 * Math.sqrt(m + 0.3);
        const g = m * 2.39996;
        places[i] = [r * Math.cos(a) + d * Math.cos(g), 0.02 + order.height[i] * 0.105, r * Math.sin(a) + d * Math.sin(g)];
      });
    });
    names.push({ text: subjects[round[n]].title, at: [1.12 * Math.cos((from + to) / 2), 0, 1.12 * Math.sin((from + to) / 2)] });
  });
  let lamp: HTMLCanvasElement | undefined;
  let window: HTMLCanvasElement | undefined;

  return {
    items: items.map((_, i) => i),
    places,
    names,
    few: 9,
    camera: { yaw: 0.5, pitch: 0.62, zoom: 0.98, x: 0, y: 0.06, z: 0 },
    weight: (i) => order.down[i].length,
    toward: (i, now) => ({ yaw: turnTo(Math.atan2(places[i][0], places[i][2]), now.yaw) }),
    paint(pen, lit) {
      const { cx } = pen;
      lamp ??= glow("#ffcf73");
      window ??= glow("#8fd0c4");
      for (const r of [1.05, 0.78, 0.5, 0.22]) {
        path(cx, Array.from({ length: 80 }, (_, q) => pen.to([r * Math.cos((q / 80) * TAU), 0, r * Math.sin((q / 80) * TAU)])), true);
        if (r > 1) (cx.fillStyle = "#132e34"), cx.fill();
        cx.strokeStyle = "#7fb0a824";
        cx.lineWidth = 1;
        cx.stroke();
      }
      places.forEach((p, i) => (pen.at[i] = pen.to(p)));
      cx.globalCompositeOperation = "lighter";
      cx.globalAlpha = lit ? 0.25 : 1;
      cx.strokeStyle = "#ffd99a21";
      cx.beginPath();
      for (const [a, b] of ties) cx.moveTo(pen.at[a][0], pen.at[a][1]), cx.lineTo(pen.at[b][0], pen.at[b][1]);
      cx.stroke();
      cx.globalAlpha = 1;
      if (lit)
        for (const [a, b] of ties) {
          if (!lit.has(a) || !lit.has(b)) continue;
          const [p, q] = [pen.at[a], pen.at[b]];
          const ray = cx.createLinearGradient(p[0], p[1], q[0], q[1]);
          ray.addColorStop(0, "#ffd27aee");
          ray.addColorStop(1, "#ffd27a30");
          cx.strokeStyle = ray;
          cx.lineWidth = 1.6;
          path(cx, [p, q]);
          cx.stroke();
        }
      cx.globalCompositeOperation = "source-over";
      for (const i of [...places.keys()].sort((a, b) => pen.at[a][3] - pen.at[b][3])) {
        const p = pen.at[i];
        const helps = order.down[i].length;
        const shown = !lit || lit.has(i);
        const s = (helps ? 2.5 + 3.6 * Math.sqrt(helps) : 3) * Math.sqrt(p[2]) * (pen.small ? 0.75 : 1) * (lit && shown ? 1.5 : 1);
        cx.globalAlpha = shown ? (helps > 2 || lit ? 1 : 0.75) : 0.1;
        if (helps) {
          // The thread it hangs by, down to its place in the town.
          const g = pen.to([places[i][0], 0, places[i][2]]);
          const before = cx.globalAlpha;
          cx.globalAlpha = before * 0.13;
          cx.strokeStyle = "#ffe2ad";
          cx.lineWidth = 0.6;
          path(cx, [p, g]);
          cx.stroke();
          cx.globalAlpha = before;
        }
        cx.drawImage(helps ? lamp : window, p[0] - s, p[1] - s, 2 * s, 2 * s);
      }
    },
  };
}
