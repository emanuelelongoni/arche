// What is made of what: a house of glass with a storey for each level.
import type { Order } from "../order";
import { clamp, path, TAU, turnTo, type Point, type Scene } from "../space";
import { FLOORS, type OrderIn } from "../types";

const ALONG = ["logic", "categories", "algebra", "groups", "rings", "fields", "numbers", "linear", "geometry", "topology", "analysis", "physics", "dynamics", "probability", "computation", "combinatorics"];
const PAINT = ["#b3261e", "#c4531b", "#2f6b4f", "#2b2411", "#6d5a26", "#8b7638"];
const SIZE = [15, 13, 13, 9, 4.6, 3];
/** How far apart things on a storey stand at least. */
const APART = [0.3, 0.3, 0.5, 0.2, 0.062];
const LONG = 1.1;
const ROW = 15;
const height = (floor: number) => (5 - floor) * 0.27;

export function storeys(data: OrderIn, order: Order): Scene {
  const { items, subjects, ties } = data;
  const places = new Array<Point>(items.length);
  const on = FLOORS.map((_, f) => items.flatMap((t, i) => (t.floor === f ? [i] : [])));

  // The readings stand in rows, subject beside subject; everything above them stands over what it is made of.
  const used = subjects.map((_, s) => s).filter((s) => on[5].some((i) => items[i].subject === s));
  used.sort((a, b) => ((ALONG.indexOf(subjects[a].id) + 99) % 99) - ((ALONG.indexOf(subjects[b].id) + 99) % 99));
  const mine = used.map((s) => on[5].filter((i) => items[i].subject === s));
  const share = mine.map((own) => Math.ceil(own.length / ROW) + 0.8);
  const unit = (2 * LONG) / share.reduce((a, b) => a + b, 0);
  const middle = new Map<number, number>();
  const names: Scene["names"] = [];
  let left = -LONG;
  used.forEach((s, n) => {
    mine[n].forEach((i, m) => (places[i] = [left + (Math.floor(m / ROW) + 0.9) * unit, 0, -0.47 + (m % ROW) * 0.067]));
    middle.set(s, left + (share[n] * unit) / 2);
    names.push({ text: subjects[s].title, at: [middle.get(s)!, 0, n % 2 ? 0.74 : 0.61] });
    left += share[n] * unit;
  });
  for (const f of [4, 3, 2, 1, 0]) {
    const at = on[f].map((i): [number, number] => {
      const below = order.down[i].map(([j]) => places[j]).filter(Boolean);
      const mean = (k: 0 | 2) => (below.length ? below.reduce((s, p) => s + p[k], 0) / below.length : 0);
      return [f === 4 ? mean(0) : (middle.get(items[i].subject) ?? mean(0)), mean(2)];
    });
    for (let round = 0; round < 90; round++)
      for (let a = 0; a < at.length; a++)
        for (let b = a + 1; b < at.length; b++) {
          const dx = at[b][0] - at[a][0] || 0.01;
          const dz = at[b][1] - at[a][1] || (a % 2 ? 0.01 : -0.01);
          const d = Math.hypot(dx, dz);
          if (d >= APART[f]) continue;
          const push = ((APART[f] - d) / d) * 0.5;
          at[a][0] -= dx * push;
          at[a][1] -= dz * push;
          at[b][0] += dx * push;
          at[b][1] += dz * push;
        }
    on[f].forEach((i, m) => (places[i] = [clamp(at[m][0], -LONG + 0.04, LONG - 0.04), height(f), clamp(at[m][1], -0.46, 0.46)]));
  }
  const between = FLOORS.map((_, f) => ties.filter(([a]) => items[a].floor === f - 1));

  return {
    items: items.map((_, i) => i),
    places,
    names,
    few: 14,
    camera: { yaw: -0.42, pitch: 0.42, zoom: 0.8, x: 0, y: 0.6, z: 0 },
    weight: (i) => 20 - items[i].floor! * 4 - (items[i].floor === 4 ? 9 : 0),
    toward: (_, now) => ({ yaw: turnTo(-0.42, now.yaw) }),
    paint(pen, lit) {
      const { cx } = pen;
      places.forEach((p, i) => (pen.at[i] = pen.to(p)));
      const tags: [string, number, number][] = [];
      for (let f = 5; f >= 0; f--) {
        const y = height(f);
        const corners = ([[-1.16, y, -0.56], [1.16, y, -0.56], [1.16, y, 0.56], [-1.16, y, 0.56]] as Point[]).map(pen.to);
        path(cx, corners, true);
        cx.fillStyle = "#fffaeb8c";
        cx.fill();
        cx.strokeStyle = "#7d632566";
        cx.lineWidth = 1;
        cx.stroke();
        for (const [a, b] of between[f]) {
          const shown = lit && lit.has(a) && lit.has(b);
          cx.globalAlpha = shown ? 0.9 : lit ? 0.03 : 0.22;
          cx.strokeStyle = shown ? "#1d5c8f" : "#7d6325";
          cx.lineWidth = shown ? 1.4 : 0.7;
          path(cx, [pen.at[a], pen.at[b]]);
          cx.stroke();
        }
        for (const i of on[f]) {
          const p = pen.at[i];
          const shown = !lit || lit.has(i);
          const s = SIZE[f] * p[2] * (pen.small ? 0.6 : 1);
          cx.globalAlpha = shown ? 1 : 0.18;
          cx.fillStyle = lit && shown ? "#1d5c8f" : PAINT[f];
          cx.beginPath();
          cx.ellipse(p[0], p[1], s, s * 0.62, 0, 0, TAU);
          cx.fill();
        }
        cx.globalAlpha = 1;
        const corner = corners.reduce((a, b) => (b[0] < a[0] ? b : a));
        tags.push([FLOORS[f], corner[0], corner[1]]);
      }
      cx.fillStyle = "#2b2411";
      cx.font = `italic ${pen.small ? 15 : 20}px ${getComputedStyle(cx.canvas).fontFamily}`;
      for (const [text, x, y] of tags) {
        const left = Math.max(8, x - 4);
        cx.fillText(text, left, y - 8);
        pen.taken.push([left, y - 26, left + cx.measureText(text).width, y - 4]);
      }
    },
  };
}
