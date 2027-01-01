// The mathematics behind the pieces, without a page, so that check.mjs can test it.
// A shuffle is a list p: what lies in place i goes to place p[i].
export const still = (n) => Array.from({ length: n }, (_, i) => i);
/** First q, then p. */
export const after = (p, q) => q.map((i) => p[i]);
export const back = (p) => p.reduce((r, j, i) => ((r[j] = i), r), []);
/** First a, then b, then a back, then b back. */
export const four = (a, b) => after(back(b), after(back(a), after(b, a)));
export const ring = (n, list) => {
  const p = still(n);
  list.forEach((x, i) => (p[x] = list[(i + 1) % list.length]));
  return p;
};
export const moved = (p) => p.flatMap((j, i) => (i === j ? [] : [i]));
/** The rings of a shuffle, those of length 1 left out unless asked for. */
export const rings = (p, all = false) => {
  const been = new Set(), out = [];
  for (let i = 0; i < p.length; i++) {
    if (been.has(i)) continue;
    const r = [];
    for (let j = i; !been.has(j); j = p[j]) been.add(j), r.push(j);
    if (all || r.length > 1) out.push(r);
  }
  return out;
};
export const odd = (p) => (p.length - rings(p, true).length) % 2 === 1;
export const same = (p, q) => p.every((x, i) => x === q[i]);
export const shape = (p) => rings(p).map((r) => r.length).sort((a, b) => b - a);

/** Two rings of m and n beads that cross once (place 0) or, if `gap` is given, also at the places `gap` steps on along both. */
export function crossing(m, n, gap = 0) {
  const A = Array.from({ length: m }, (_, i) => i), B = [0];
  let next = m;
  for (let i = 1; i < n; i++) B.push(gap && i === gap ? A[gap] : next++);
  return { size: next, A, B, a: ring(next, A), b: ring(next, B) };
}

/** Perfect riffles of an even number of cards. The outer one keeps the top card and the bottom card. */
export const outer = (n) => Array.from({ length: n }, (_, i) => (i === n - 1 ? i : (2 * i) % (n - 1)));
export const inner = (n) => Array.from({ length: n }, (_, i) => (2 * i + 1) % (n + 1));
export const onward = (n) => ring(n, still(n));
export const pairs = (n) => Array.from({ length: n }, (_, i) => i ^ 1);
export function any(n, random = Math.random) {
  const p = still(n);
  for (let i = n - 1; i > 0; i--) {
    const j = Math.floor(random() * (i + 1));
    [p[i], p[j]] = [p[j], p[i]];
  }
  return p;
}
export const anyEven = (n, random) => {
  const p = any(n, random);
  return odd(p) ? after(ring(n, [0, 1]), p) : p;
};

/** Every even arrangement is two rings through everything: a ring c such that c after p is a ring again. Follows the proof in the text. */
export function fullRing(p) {
  const n = p.length, go = (q, on) => {
    const long = rings(q).find((r) => r.length > 2);
    if (long) {
      const [x, y, z] = long, s = ring(n, [x, y, z]);
      return after(go(after(back(s), q), on.filter((i) => i !== x && i !== y)), s);
    }
    const two = rings(q);
    if (!two.length) return ring(n, on);
    const [[a, b], [c, d]] = two, s = after(ring(n, [a, b]), ring(n, [c, d]));
    return after(go(after(s, q), on.filter((i) => ![b, c, d].includes(i))), ring(n, [a, c, b, d]));
  };
  return go(p, still(n));
}

/** The number of arrangements that some shuffles make together (Schreier and Sims, for a few things). */
export function count(gens) {
  const n = gens[0].length;
  let order = 1n;
  const level = Array.from({ length: n }, () => ({ gens: [], reach: new Map() }));
  const sift = (p, k = 0) => {
    for (let i = k; i < n; i++) {
      const to = p[i], r = level[i].reach;
      if (to === i) continue;
      if (!r.has(to)) return [p, i];
      p = after(back(r.get(to)), p);
    }
    return [p, n];
  };
  const extend = (k) => {
    const L = level[k];
    L.reach = new Map([[k, still(n)]]);
    const list = [k];
    for (const x of list) for (const g of L.gens) if (!L.reach.has(g[x])) L.reach.set(g[x], after(g, L.reach.get(x))), list.push(g[x]);
  };
  const add = (g, k) => {
    const [r, at] = sift(g, k);
    if (at === n) return;
    for (let i = k; i <= at; i++) level[i].gens.push(r), extend(i);
    for (let i = at; i >= k; i--) {
      const L = level[i];
      for (const x of [...L.reach.keys()]) for (const s of [...L.gens]) add(after(back(L.reach.get(s[x])), after(s, L.reach.get(x))), i + 1);
    }
  };
  for (const g of gens) add(g, 0);
  // close: until no product of a representative and a generator is new
  for (let again = true; again; ) {
    again = false;
    for (let i = 0; i < n; i++)
      for (const x of [...level[i].reach.keys()])
        for (const s of [...level[i].gens]) {
          const h = after(back(level[i].reach.get(s[x])), after(s, level[i].reach.get(x))), [r, at] = sift(h, i + 1);
          if (at < n) add(r, i + 1), (again = true);
        }
  }
  for (const L of level) order *= BigInt(Math.max(1, L.reach.size));
  return order;
}
export const factorial = (n) => (n < 2 ? 1n : BigInt(n) * factorial(n - 1));

// ---- Turns of a ball, as matrices.
export const times = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0)));
export const flip = (A) => A[0].map((_, j) => A.map((r) => r[j]));
export function turn([x, y, z], deg) {
  const t = (deg * Math.PI) / 180, c = Math.cos(t), s = Math.sin(t), d = 1 - c;
  return [
    [c + x * x * d, x * y * d - z * s, x * z * d + y * s],
    [y * x * d + z * s, c + y * y * d, y * z * d - x * s],
    [z * x * d - y * s, z * y * d + x * s, c + z * z * d],
  ];
}
export const fourTurns = (A, B) => times(flip(B), times(flip(A), times(B, A)));
/** How far a turn moves the points of a ball of radius 1 at most, by its angle. */
export const angle = (A) => {
  const off = Math.hypot(A[2][1] - A[1][2], A[0][2] - A[2][0], A[1][0] - A[0][1]) / 2, c = (A[0][0] + A[1][1] + A[2][2] - 1) / 2;
  return (Math.atan2(off, c) * 180) / Math.PI;
};
export const axis = (A) => {
  let v = [A[2][1] - A[1][2], A[0][2] - A[2][0], A[1][0] - A[0][1]], l = Math.hypot(...v);
  // For a half turn about u the matrix A + 1 is 2uu^T, so each column that is not 0 lies on the axis.
  if (l < 1e-9 && A[0][0] + A[1][1] + A[2][2] < 0) {
    const k = [0, 1, 2].reduce((m, i) => (A[i][i] > A[m][m] ? i : m), 0);
    v = [0, 1, 2].map((i) => A[i][k] + (i === k ? 1 : 0));
    l = Math.hypot(...v);
  }
  return l < 1e-9 ? null : v.map((x) => x / l);
};
export const size = (deg) => 2 * Math.sin((deg * Math.PI) / 360);
/** g stays; h is replaced again and again by what remains of the four moves of g and h. */
export function shrink(alpha, beta, between, steps = 6) {
  // The steps at which nothing is left for a reason, and not only as far as the computer can calculate: equal axes, a half turn at
  // a right angle, and for a half turn g the doubling of the angle, if the axes are at a right angle or h is a half turn too.
  const zero = (k) => k > 0 && (between === 0 || (between === 90 && beta === 180 && k > 1) || (alpha === 180 && ((between === 90 && (2 ** k * beta) % 360 === 0) || (beta === 180 && (2 ** (k + 1) * between) % 360 === 0))));
  const t = (between * Math.PI) / 180, g = turn([0, 0, 1], alpha), out = [];
  let h = turn([Math.sin(t), 0, Math.cos(t)], beta);
  for (let k = 0; k <= steps; k++) out.push({ angle: zero(k) ? 0 : angle(h), axis: zero(k) ? null : axis(h), nothing: zero(k) }), (h = fourTurns(g, h));
  return out;
}

export const many = (n, one, more = `${one}s`) => `${n} ${n === 1 ? one : more}`;
const words = ["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"];
export const word = (n) => words[n] ?? String(n);

/** The uses of the machine of which x is made: each is [on or back, the renumbering]. The first is done first. */
export const useAgain = (uses, h) => [...uses, ...uses.toReversed().map(([on, k]) => [!on, after(k, h)])];
const names = (p) => rings(p).map((r) => `(${r.map((i) => i + 1).join(" ")})`).join("");
/** `uses` is the list, or only the number, as a BigInt, if there are more than four. */
export const sayUses = (uses) => (typeof uses === "bigint" ? `${uses} uses, half of them on and half back.` : uses.map(([on, k]) => `${on ? "on" : "back"}${names(k) ? ` under ${names(k)}` : ""}`).join(", then ").replace(/^./, (c) => c.toUpperCase()) + ".");

/** Whether the picture shows the axis of a turn that is left. Below a millionth of a degree it is not drawn. */
export const drawn = (r) => !!r.axis && r.angle > 1e-6;
/** What the ball says about axes that are missing in the picture. */
export const sayMissing = (list) => (list.slice(1).some((r) => !r.nothing && !drawn(r)) ? " For turns by a millionth of a degree or less no axis is drawn. Whether such a turn is exactly nothing, the picture does not say." : "");
/** What the ball says. `list` comes from shrink. */
export function sayBall(list) {
  const end = list.at(-1).angle, k = list.length - 1, after = `After ${many(k, "time").replace(/^\d+/, word(k))}`;
  if (list.some((r) => r.nothing)) return "Now nothing is left.";
  if (end < 0.1) return `${after} less than 0.1° is left.`;
  return `${after} about ${showAngle(end, false, places(list))} are left.${alike(list, places(list)) ? " Some of these angles differ by less than the numbers show." : ""}`;
}
/** An angle that the reader has set: a rounded value is marked as such. */
export const showInput = (d) => (d > 0 && d < 0.1 ? "less than 0.1°" : `${+d.toFixed(2) === d ? "" : "about "}${+d.toFixed(2)}°`);
export const showAngle = (d, nothing, digits = 1) => (nothing ? "0°" : d < 0.1 ? "< 0.1°" : `${d.toFixed(digits)}°`);
/** Whether two angles in a row are different but would be shown alike. A difference of 1e-9 or less is taken for an error of the calculation. */
const alike = (list, digits) => list.some((r, k) => k && r.angle >= 0.1 && Math.abs(r.angle - list[k - 1].angle) > 1e-9 && r.angle.toFixed(digits) === list[k - 1].angle.toFixed(digits));
/** How many digits after the point the angles of this list need, so that one sees them change: at most four. */
export const places = (list) => [1, 2, 3].find((d) => !alike(list, d)) ?? 4;

/** What the machine says about what is left. */
export function sayLeft(p, uses) {
  const k = moved(p).length, s = shape(p).join(" + ");
  if (!k) return `After ${many(uses, "use")} nothing is moved. These names were noticed by nobody. Choose others.`;
  if (k === 3) return `After ${many(uses, "use")} only three things are moved, in a ring. You have it.`;
  return `After ${many(uses, "use")} ${k === p.length ? `all ${k} things` : `${k} of ${p.length} things`} are moved${s.includes("+") ? (s.length < 24 ? `, in rings of ${s}` : "") : ", in one ring"}.`;
}
