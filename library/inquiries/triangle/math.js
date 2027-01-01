// The mathematics of the pieces. Points are pairs, shapes are triples of angles in degrees.
export const add = ([a, b], [c, d]) => [a + c, b + d];
export const sub = ([a, b], [c, d]) => [a - c, b - d];
export const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
export const by = (k, [a, b]) => [k * a, k * b];
export const conj = ([a, b]) => [a, -b];
export const len = ([a, b]) => Math.hypot(a, b);
export const dir = (t) => [Math.cos(t), Math.sin(t)];
export const dot = ([a, b], [c, d]) => a * c + b * d;
export const area = ([a, b], [c, d]) => a * d - b * c;
export const range = (n) => Array.from({ length: n }, (_, i) => i);
export const RAD = Math.PI / 180, OMEGA = dir((2 * Math.PI) / 3);
export const over = (z, w) => by(1 / dot(w, w), mul(z, conj(w)));
export const say = (x, d = 0) => {
  const s = d ? x.toFixed(d).replace(/\.?0+$/, "") : x.toFixed(d);
  return (s === "-0" ? "0" : s).replace("-", "−");
};

/* The map: an equilateral triangle, on which the angles are the distances from the sides. A is above. */
export const CORNERS = [[0, 1], [-Math.sqrt(3) / 2, -0.5], [Math.sqrt(3) / 2, -0.5]];
export const place = (s) => s.reduce((p, x, k) => add(p, by(x / 180, CORNERS[k])), [0, 0]);
export const angles = (p) => CORNERS.map((c) => 60 + 120 * dot(p, c));
/** The nearest shape with whole angles of at least `min` degrees. */
export const whole = (s, min = 1) => {
  const t = s.map((x) => Math.max(min, Math.round(x)));
  for (let d = 180 - t[0] - t[1] - t[2]; d; d = 180 - t[0] - t[1] - t[2]) {
    // One degree more or less, where it costs least.
    const e = Math.sign(d), cost = t.map((x, i) => (x + e < min ? Infinity : 2 * e * (x - s[i])));
    t[cost.indexOf(Math.min(...cost))] += e;
  }
  return t;
};
/** The letter of a shape, and "" for a right angle. With e, also for an angle that is too close to 90 to be drawn. */
export const letter = (s, e = 0) => (s.some((x) => Math.abs(x - 90) <= e) ? "" : "OABC"[1 + s.findIndex((x) => x > 90)]);
export const kind = (s) => { const l = letter(s); return l === "" ? "right" : l === "O" ? "acute" : `obtuse at $${l}$`; };
export const tell = (s, d = 0) => `$${s.map((x) => `${say(x, d)}^\\circ`).join(",\\ ")}$`;

/** So many decimals that no angle looks like 0, 90 or 180 that is not. With 14 decimals every number next to 90 differs from it. */
export const fine = (s, d) => { while (d < 14 && s.some((x) => [0, 90, 180].some((b) => x !== b && Number(x.toFixed(d)) === b))) d++; return d; };
/** The word before angles that are rounded. Beyond nine decimals the calculation itself is not exact. */
export const about = (s, d) => (d > 9 || s.some((x) => Math.abs(Number(x.toFixed(d)) - x) > 1e-9) ? "about " : "");
/** Angles with at least d decimals, and with "about" if they are rounded. */
export const told = (s, d = 0) => about(s, fine(s, d)) + tell(s, fine(s, d));
/** A difference of angles, rounded to two places that say something. Only the number 0 is called 0. */
export const apart = (x) => (x === 0 ? "$0^\\circ$" : x < 1e-9 ? "less than $0.000000001^\\circ$" : `about $${say(x, x >= 0.1 ? 2 : Math.ceil(-Math.log10(x)) + 1)}^\\circ$`);
/** Why the drawing of the feet stops at a shape with an angle within e of 90. */
export const stop = (s, e) => {
  if (s.includes(90)) return "It has a right angle. Two of the feet fall together, and there is no next triangle.";
  const k = s.findIndex((x) => Math.abs(x - 90) <= e);
  return `The angle at $${"ABC"[k]}$ is just ${s[k] < 90 ? "under" : "over"} $90^\\circ$, and so the drawing stops here.`;
};

/* The steps on the angles. */
export const arcs = (s) => s.map((x) => 90 - x / 2);
export const feet = (s) => { const k = s.findIndex((x) => x > 90); return k < 0 ? s.map((x) => 180 - 2 * x) : s.map((x, i) => (i === k ? 2 * x - 180 : 2 * x)); };
/** The step back with a letter. */
export const back = (l, s) => (l === "O" ? arcs(s) : s.map((x, i) => (i === "ABC".indexOf(l) ? 90 + x / 2 : x / 2)));
export const wordOf = (s, n) => { let w = ""; for (let i = 0; i < n; i++) { const l = letter(s); if (!l) break; w += l; s = feet(s); } return w; };
/** The corners of the part of the map in which all words begin with w, and the shape in its middle. */
export const part = (w) => [[180, 0, 0], [0, 180, 0], [0, 0, 180]].map((s) => [...w].reduceRight((t, l) => back(l, t), s));
export const middle = (w) => [...w].reduceRight((t, l) => back(l, t), [60, 60, 60]);
/** For a word w that is not empty: nearly the point that the closed way back along w leaves where it is. If this point lies at the edge of the map, no triangle belongs to it. */
export const returning = (w) => range(60).reduce((s) => [...w].reduceRight((t, l) => back(l, t), s), [60, 60, 60]);

/* A triangle of this shape in the unit circle, counterclockwise, with A above. */
export const inCircle = ([, b, c]) => [dir(Math.PI / 2), dir(Math.PI / 2 + 2 * c * RAD), dir(Math.PI / 2 - 2 * b * RAD)];
export const shapeOf = (t) => t.map((p, i) => { const u = sub(t[(i + 1) % 3], p), v = sub(t[(i + 2) % 3], p); return Math.atan2(Math.abs(area(u, v)), dot(u, v)) / RAD; });
const foot = (p, a, b) => { const u = sub(b, a); return add(a, by(dot(sub(p, a), u) / dot(u, u), u)); };
export const feetOf = ([a, b, c]) => [foot(a, b, c), foot(b, c, a), foot(c, a, b)];
/** The middles of the arcs, for corners at the angles t (radians), counterclockwise. */
export const middles = (t) => t.map((_, i) => { const p = t[(i + 1) % 3], q = t[(i + 2) % 3], g = (((q - p) % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI); return p + g / 2; });

/* The two parts. The centroid is at 0. */
const W2 = conj(OMEGA);
export const parts = ([a, b, c]) => ({ P: by(1 / 3, add(a, add(mul(OMEGA, b), mul(W2, c)))), Q: by(1 / 3, add(a, add(mul(W2, b), mul(OMEGA, c)))) });
export const fromParts = (Q, P) => [add(Q, P), add(mul(OMEGA, Q), mul(W2, P)), add(mul(W2, Q), mul(OMEGA, P))];
/** The triangle for the number q, with a fixed sum of the squares of its sides. */
export const fromNumber = (q) => { const k = 1 / Math.sqrt(1 + dot(q, q)); return fromParts([0, k], by(k, mul([0, 1], q))); };
export const cut = (t, tri) => tri.map((p, i) => add(by(1 - t, p), by(t, tri[(i + 1) % 3])));
export const lambda = (t) => add([1 - t, 0], by(t, OMEGA));
export const turn = (t) => over(conj(lambda(t)), lambda(t));

/* The skaters: κ for the loop |q| = ρ after q has gone on by χ. */
export const cat = (rho, chi) => (-rho * rho * chi) / (1 + rho * rho);
