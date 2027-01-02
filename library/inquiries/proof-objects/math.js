// The mathematics behind the pieces. Nothing here knows about the page.
export const range = (n) => [...Array(n).keys()];
/** Statements with their choices: for each question the envelopes or labels that are allowed. */
export const statements = {
  a: { says: "$(p \\text{ and } p) \\to p$", ask: [["Hand over", ["the left one", "the right one"]]] },
  b: { says: "$(p \\text{ and } q) \\to (q \\text{ and } p)$", ask: [["On the left place", ["the envelope $q$"]], ["On the right place", ["the envelope $p$"]]] },
  c: { says: "$(p \\text{ and } p) \\to (p \\text{ and } p)$", ask: [["On the left place", ["the left one", "the right one"]], ["On the right place", ["the left one", "the right one"]]] },
  d: { says: "$(p \\text{ or } p) \\to (p \\text{ or } p)$", ask: [["If the label says left, write", ["left", "right"]], ["If the label says right, write", ["left", "right"]]] },
  e: { says: "$p \\to (p \\to (p \\to p))$", ask: [["Hand over", ["the first one", "the second one", "the third one"]]] },
};
export const number = (s) => s.ask.reduce((a, [, o]) => a * o.length, 1);
/** What k words "twice" mean, as LaTeX, and as a number while that is possible. */
export const towers = [null, 2n, 4n, 16n, 65536n, 2n ** 65536n];
// ---- states of knowledge ---- up[w]: the later states, w itself included
export const up = [[0, 1, 2, 3, 4], [1, 3], [2, 4], [3], [4]];
const P = "p", Q = "q", not = (a) => ["if", a, "no"];
export const formulas = {
  a: ["$p$ or not $p$", ["or", P, not(P)]],
  b: ["If not not $p$, then $p$", ["if", not(not(P)), P]],
  c: ["$(p \\to q)$ or $(q \\to p)$", ["or", ["if", P, Q], ["if", Q, P]]],
  d: ["Not $p$ or not not $p$", ["or", not(P), not(not(P))]],
  e: ["Not not ($p$ or not $p$)", not(not(["or", P, not(P)]))],
};
export function known(f, V, w) {
  if (f === "no") return false;
  if (typeof f === "string") return V[f][w];
  const [k, a, b] = f;
  if (k === "or") return known(a, V, w) || known(b, V, w);
  if (k === "and") return known(a, V, w) && known(b, V, w);
  return up[w].every((v) => !known(a, V, v) || known(b, V, v));
}
/** Changes what is known at w, and keeps what is known known. */
export const change = (V, l, w) => ({ ...V, [l]: V[l][w] ? V[l].map((x, v) => x && !up[v].includes(w)) : V[l].map((x, v) => x || up[w].includes(v)) });
// ---- a list and a proof that changes its mind ----
export const lists = [[6, 9, 5, 7, 8, 3, 6, 4, 9, 2, 7, 5, 1, 8], [3, 3, 4, 3, 2, 5, 2, 7, 2, 6, 1, 4, 1, 3], [1, 4, 2, 8, 5, 7, 1, 4, 2, 8, 5, 0, 1, 4]];
// ---- coins ---- a[k] coins on the square k; `self` for the trees with three kinds of knots
export const split = (a, k, self) => (k < 1 || k + 1 >= a.length || !a[k] ? null : a.map((n, i) => n + (Math.abs(i - k) === 1 ? 1 : 0) - (i === k && !self ? 1 : 0)));
export const join = (a, k, self) => (k < 1 || k + 1 >= a.length || !a[k - 1] || !a[k + 1] || (self && !a[k]) ? null : a.map((n, i) => n - (Math.abs(i - k) === 1 ? 1 : 0) + (i === k && !self ? 1 : 0)));
