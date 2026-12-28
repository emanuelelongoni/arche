// The mathematics of the pieces, without any drawing.

/** How far the layer at the height z, from 0 to 1, is pushed aside. */
export const push = (kind, z) => (kind === "askew" ? z : Math.sin(2 * Math.PI * z) / 2 + z / 4);

export const curves = {
  square: { f: (x) => x * x, all: 1 / 3 },
  root: { f: Math.sqrt, all: 2 / 3 },
  circle: { f: (x) => 1 - Math.sqrt(1 - x * x), all: 1 - Math.PI / 4 },
};
/** The lower and the upper steps for a function that rises from 0 to 1, with n equal pieces. */
export function steps(f, n) {
  let s = 0;
  for (let i = 1; i < n; i++) s += f(i / n);
  return [(s + f(0)) / n, (s + f(1)) / n];
}

/** Bodies of the height 2, from z = -1 to 1: the radius outside, the radius of the hole, and the exact volume. */
const PI = Math.PI;
export const bodies = {
  ball: { name: "Ball", out: (z) => Math.sqrt(Math.max(0, 1 - z * z)), hole: () => 0, all: (4 / 3) * PI },
  cone: { name: "Cone", out: (z) => (1 - z) / 2, hole: () => 0, all: (2 / 3) * PI },
  ring: { name: "Drilled ball", out: (z) => Math.sqrt(1.44 + 1 - z * z), hole: () => 1.2, all: (4 / 3) * PI },
  barrel: { name: "Barrel", out: (z) => 1.1 - 0.4 * z * z, hole: () => 0, all: PI * (2 * 1.21 - (2 * 0.88) / 3 + (2 * 0.16) / 5) },
  vase: { name: "Vase", out: (z) => 0.75 + 0.35 * Math.sin(PI * z), hole: () => 0, all: PI * (2 * 0.75 ** 2 + 0.35 ** 2) },
};
export const cut = (b, z) => PI * (b.out(z) ** 2 - b.hole(z) ** 2);
export const three = (b) => (2 / 6) * (cut(b, -1) + 4 * cut(b, 0) + cut(b, 1));

/** Curves with their tangents: the place, the direction in which the segment points (an angle), and its length, for t from 0 to 1. */
export const sweeps = {
  ring: { at: (t) => [1.1 * Math.cos(2 * PI * t), 1.1 * Math.sin(2 * PI * t)], angle: (t) => 2 * PI * t + PI / 2, long: () => 1.1, all: PI * 1.21 },
  dog: {
    // the angle a between lead and road falls from a right angle towards 0; the road is the horizontal axis
    at: (t) => ((a) => [-Math.log(Math.tan(a / 2)) - Math.cos(a), Math.sin(a)])((PI / 2) * (1 - 0.985 * t)),
    angle: (t) => -(PI / 2) * (1 - 0.985 * t),
    long: () => 1,
    all: PI / 4,
  },
  arch: {
    // the wheel has the radius 1 and has turned by u = 2πt; the segment goes from the point of the rim to the top of the wheel
    at: (t) => ((u) => [u - Math.sin(u), 1 - Math.cos(u)])(2 * PI * t),
    angle: (t) => PI / 2 - PI * t,
    long: (t) => 2 * Math.cos(PI * t),
    all: PI,
  },
};
export const tip = ({ at, angle, long }, t) => ((p, a, l) => [p[0] + l * Math.cos(a), p[1] + l * Math.sin(a)])(at(t), angle(t), long(t));

/** Numbers from 0 to 1 that look random and are the same for the same seed. */
export const random = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
/** Wires of the length π times the distance 1 of the lines, around the origin. */
const POINTS = 120;
export const wires = {
  needle: [[-PI / 2, 0], [PI / 2, 0]],
  corner: [[0, PI / 2], [0, 0], [PI / 2, 0]].map(([x, y]) => [x - 0.4, y - 0.4]),
  zigzag: Array.from({ length: 7 }, (_, i) => [(i - 3) * (PI / 6) * Math.cos(1), (i % 2 ? 0.5 : -0.5) * (PI / 6) * Math.sin(1)]),
  circle: Array.from({ length: POINTS + 1 }, (_, i) => [Math.cos((2 * PI * i) / POINTS) / 2, Math.sin((2 * PI * i) / POINTS) / 2]),
};
export const place = (wire, turn, x, y) => wire.map(([p, q]) => [x + p * Math.cos(turn) - q * Math.sin(turn), y + p * Math.sin(turn) + q * Math.cos(turn)]);
/** How often a wire crosses the lines y = 0, 1, 2, … and -1, -2, … */
export const crossings = (points) => points.slice(1).reduce((n, p, i) => n + Math.abs(Math.floor(p[1]) - Math.floor(points[i][1])), 0);
export const crossed = (kind, turn, y) => (kind === "circle" ? 2 : crossings(place(wires[kind], turn, 0, y)));

/** The area of the lantern with m points on each circle and n rings, on a cylinder with the radius 1 and the height 1. */
export const lantern = (m, n) => 2 * m * Math.sin(PI / m) * Math.hypot(1, n * (1 - Math.cos(PI / m)));
/** The corners of the lantern: ring k from 0 to n, point i. */
export const knot = (m, n, k, i) => ((a) => [Math.cos(a), Math.sin(a), k / n])((2 * PI * (i + (k % 2) / 2)) / m);

/** A cube with the side 1 around the origin, turned by the angle a and then tilted by b, seen from above: the three faces that the sun sees, and the size of each shadow. */
export function cube(a, b) {
  const see = ([x, y, z]) => {
    const p = x * Math.cos(a) - y * Math.sin(a), q = x * Math.sin(a) + y * Math.cos(a);
    return [p, q * Math.cos(b) - z * Math.sin(b), q * Math.sin(b) + z * Math.cos(b)];
  };
  const axes = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].map(see);
  return axes.map((n, i) => {
    const s = n[2] < 0 ? -1 : 1, [u, v] = [axes[(i + 1) % 3], axes[(i + 2) % 3]];
    return { size: Math.abs(n[2]), corners: [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([p, q]) => [0, 1].map((k) => (s * n[k] + p * u[k] + q * v[k]) / 2)) };
  });
}
