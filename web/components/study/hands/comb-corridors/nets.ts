/** Nets in which three roads meet in every town, and the walk through doors from one round trip to another. */

export type Net = { roads: [string, string][]; at: Record<string, [number, number]>; from: string; first: string };
export type Room = string[];

const round = (v: number) => Math.round(v * 10) / 10;
/** A point at the distance r from the middle, a turn of `a` thirds after the top. */
const polar = (r: number, a: number): [number, number] => [round(r * Math.sin((a * 2 * Math.PI) / 3)), round(-r * Math.cos((a * 2 * Math.PI) / 3))];

/** The net with n pieces, one inside the other, around the town k. It has 6n + 4 towns. */
export function nested(n: number): Net {
  const roads: Net["roads"] = [["u", "w"], ["u", "z"], ["w", "z"]];
  const at: Net["at"] = { k: [0, 0] };
  let ports = ["u", "w", "z"];
  const far = (ring: number) => 235 * (1 - ring / (2 * n + 1));
  ports.forEach((p, i) => (at[p] = polar(235, i)));
  for (let m = 1; m <= n; m++) {
    const [A, B, C, D, E, F] = [..."ABCDEF"].map((x) => x + m);
    [A, B, C].forEach((p, i) => (at[p] = polar(far(2 * m - 1), i)));
    [D, E, F].forEach((p, i) => (at[p] = polar(far(2 * m), i)));
    roads.push([ports[0], A], [ports[1], B], [ports[2], C], [A, B], [A, D], [B, E], [C, D], [C, F], [E, F]);
    ports = [D, E, F];
  }
  ports.forEach((p) => roads.push([p, "k"]));
  return { roads, at, from: "u", first: n ? "A1" : "k" };
}

/** The corners and edges of a cube, seen from above. */
export const cube: Net = {
  roads: Array.from({ length: 4 }, (_, i) => i).flatMap((i): [string, string][] => [
    [`o${i}`, `o${(i + 1) % 4}`],
    [`i${i}`, `i${(i + 1) % 4}`],
    [`o${i}`, `i${i}`],
  ]),
  at: Object.fromEntries(
    [0, 1, 2, 3].flatMap((i) => {
      const [x, y] = [[-1, -1], [1, -1], [1, 1], [-1, 1]][i];
      return [
        [`o${i}`, [150 * x, 150 * y - 60]],
        [`i${i}`, [66 * x, 66 * y - 60]],
      ];
    }),
  ),
  from: "o0",
  first: "o1",
};

export function neighbours(net: Net): Record<string, string[]> {
  const out: Record<string, string[]> = {};
  for (const [a, b] of net.roads) {
    (out[a] ??= []).push(b);
    (out[b] ??= []).push(a);
  }
  return out;
}

/** A first round trip over the road from `from` to `first`, written without its last road. */
export function trip(net: Net): Room {
  const next = neighbours(net);
  const size = Object.keys(next).length;
  const go = (path: Room): Room | null => {
    const end = path[path.length - 1];
    if (path.length === size) return next[end].includes(net.from) ? path : null;
    for (const x of next[end]) {
      const found = path.includes(x) ? null : go([...path, x]);
      if (found) return found;
    }
    return null;
  };
  return go([net.from, net.first])!;
}

/** A way of the reader's own after the town t is chosen: one town longer if a road leads on to t, cut off at t if t lies on the way. */
export function stepTo(next: Record<string, string[]>, path: Room, t: string): Room {
  const i = path.indexOf(t);
  if (i > 0) return path.slice(0, i < 2 ? 2 : i + 1);
  return i < 0 && next[path[path.length - 1]].includes(t) ? [...path, t] : path;
}

/** The towns to which a door leads: the neighbours of the end, without the first town and the one before the end. */
export const doors = (next: Record<string, string[]>, room: Room) => next[room[room.length - 1]].filter((x) => x !== room[0] && x !== room[room.length - 2]);

/** The room behind the door to x: everything after x is turned around. */
export const through = (room: Room, x: string): Room => {
  const i = room.indexOf(x);
  return [...room.slice(0, i + 1), ...room.slice(i + 1).reverse()];
};

/** The same round trip the other way round, from the same town. Another road comes first. */
export const turned = ([first, ...rest]: Room): Room => [first, ...rest.reverse()];

/** All rooms from a round trip to the other end of its corridor. */
export function corridor(net: Net, start: Room = trip(net)): Room[] {
  const next = neighbours(net);
  const rooms = [start];
  let back = "";
  for (;;) {
    const room = rooms[rooms.length - 1];
    const on = doors(next, room).find((x) => x !== back);
    if (!on) return rooms;
    const then = through(room, on);
    // The door that leads back goes to the same town `on`, now from the new end.
    back = on;
    rooms.push(then);
  }
}

/** How deep a town lies: 0 for the three outer ones, m for the m-th piece, n + 1 for the middle. */
export const depth = (town: string, n: number) => (town === "k" ? n + 1 : Number(town.slice(1)) || 0);

/** The visits of the end of the path to the innermost piece, each with its first and its last room. */
export function visits(depths: number[], n: number): [number, number][] {
  const out: [number, number][] = [];
  depths.forEach((d, i) => {
    if (d < n) return;
    if (i && depths[i - 1] >= n) out[out.length - 1][1] = i;
    else out.push([i, i]);
  });
  return out;
}
