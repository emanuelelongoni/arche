// The mathematics of the pieces of "In front of everyone".
export const mod = (a, n) => ((a % n) + n) % n;
export const any = (n) => Math.floor(Math.random() * n);
export const mix = (list) => {
  const a = [...list];
  for (let i = a.length - 1; i > 0; i--) {
    const j = any(i + 1);
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
};

// Two sheets. A picture is a list of rows with 1 for dark. A sheet has 1 where the right half is black.
export const wide = 40, high = 28;
const grid = (f) => Array.from({ length: high }, (_, y) => Array.from({ length: wide }, (_, x) => (f(x, y) ? 1 : 0)));
const letters = { N: ["10001", "11001", "11001", "10101", "10011", "10011", "10001"], O: ["01110", "10001", "10001", "10001", "10001", "10001", "01110"] };
export const drawn = {
  heart: grid((x, y) => {
    const u = (x - 19.5) / 10.5, v = (12.5 - y) / 9.5;
    return (u * u + v * v - 1) ** 3 - u * u * v ** 3 < 0;
  }),
  no: grid((x, y) => {
    const i = Math.floor((x - 4) / 3), j = Math.floor((y - 4) / 3);
    return x >= 4 && y >= 4 && j < 7 && i < 11 && i !== 5 && (i < 5 ? letters.N[j][i] : letters.O[j][i - 6]) === "1";
  }),
};
export const mask = () => grid(() => Math.random() < 0.5);
export const cover = (m, pic) => m.map((r, y) => r.map((k, x) => k ^ pic[y][x]));

// Shares: polynomials with k coefficients modulo 11, people at 1 to 5.
export const P = 11;
export const at = (c, x, p = P) => c.reduceRight((s, a) => mod(s * x + a, p), 0);
export function* polynomials(k, p = P) {
  for (let i = 0; i < p ** k; i++) yield Array.from({ length: k }, (_, j) => Math.floor(i / p ** j) % p);
}
/** The polynomials that fit the open shares, sorted by their value at 0. */
export const fits = (k, open) => {
  const by = Array.from({ length: P }, () => []);
  for (const c of polynomials(k)) if (open.every(([x, y]) => at(c, x) === y)) by[c[0]].push(c);
  return by;
};

// Seven cards: the places 0 to 6 of the figure, and its lines. The places are the corners, the middles of the sides, the centre.
export const lines = [[0, 3, 1], [1, 4, 2], [2, 5, 0], [0, 6, 4], [1, 6, 5], [2, 6, 3], [3, 4, 5]];
/** Anna writes her cards on a line and the others on the free places. */
export const place = (hand) => {
  const l = lines[any(7)], mine = mix(hand), rest = mix([1, 2, 3, 4, 5, 6, 7].filter((c) => !hand.includes(c))), on = [];
  for (let i = 0; i < 7; i++) on[i] = l.includes(i) ? mine.pop() : rest.pop();
  return on;
};
export const triples = (on) => lines.map((l) => l.map((i) => on[i]).sort((a, b) => a - b));
export const without = (list, cards) => list.filter((t) => !t.some((c) => cards.includes(c)));

// Powers
export const power = (g, a, n) => {
  let r = 1n, b = BigInt(mod(g, n)), e = BigInt(a), m = BigInt(n);
  for (; e > 0n; e >>= 1n) {
    if (e & 1n) r = (r * b) % m;
    b = (b * b) % m;
  }
  return Number(r % m);
};
export const inverse = (a, n) => {
  for (let i = 1; i < n; i++) if (mod(a * i, n) === 1) return i;
};
export const gcd = (a, b) => (b ? gcd(b, mod(a, b)) : Math.abs(a));

// The net: ten points, fifteen lines, and a colouring with three colours.
export const net = [0, 1, 2, 3, 4].flatMap((i) => [[i, (i + 1) % 5], [i, i + 5], [i + 5, ((i + 2) % 5) + 5]]);
export const coloured = [0, 1, 0, 1, 2, 1, 0, 2, 2, 1];
export const wrong = (c) => net.filter(([a, b]) => c[a] === c[b]).length;
/** The cheat has one line with two equal ends. */
export const cheated = [0, 1, 0, 1, 2, 1, 0, 2, 2, 0];
export const rename = (c) => {
  const to = mix([0, 1, 2]);
  return c.map((x) => to[x]);
};

// Five cards: h a heart, c a club.
export const lay = (left, right) => [...(left ? "ch" : "hc"), "h", ...(right ? "hc" : "ch")];
export const cut = (row, n) => [...row.slice(n), ...row.slice(0, n)];
export const both = (row) => row.some((x, i) => x === "c" && row[(i + 1) % 5] === "c");
