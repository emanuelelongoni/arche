/** Small groups as permutations, their routes down, and the table of two routes. */
export type P = number[];
const key = (p: P) => p.join();
export const mul = (p: P, q: P): P => q.map((x) => p[x]);
export function made(...gens: P[]): Map<string, P> {
  const e = gens[0].map((_, i) => i);
  const out = new Map([[key(e), e]]);
  const wait = [e];
  for (const x of wait)
    for (const g of gens) {
      const y = mul(g, x);
      if (!out.has(key(y))) out.set(key(y), y), wait.push(y);
    }
  return out;
}
type Group = Map<string, P>;
export const meet = (a: Group, b: Group) => [...a.keys()].filter((k) => b.has(k)).length;
export const isNormal = (n: Group, g: Group) => [...n.keys()].every((k) => g.has(k)) && [...g.values()].every((x) => { const y = x.slice(); x.forEach((v, i) => (y[v] = i)); return [...n.values()].every((h) => n.has(key(mul(mul(x, h), y)))); });

/** For two routes: the sizes of the meetings, and of the quotients Q between them. */
export function table(a: Group[], b: Group[]) {
  const d = a.map((g) => b.map((h) => meet(g, h)));
  const q = a.slice(1).map((_, i) => b.slice(1).map((_, j) => (d[i][j] * d[i + 1][j + 1]) / (d[i + 1][j] * d[i][j + 1])));
  return { d, q };
}

const cyc = (n: number, ...cs: number[][]): P => { const p = Array.from({ length: n }, (_, i) => i); cs.forEach((c) => c.forEach((x, i) => (p[x] = c[(i + 1) % c.length]))); return p; };
const pow = (p: P, k: number): P => (k ? mul(p, pow(p, k - 1)) : p.map((_, i) => i));
export type Route = { names: string[]; groups: Group[] };
const route = (...steps: [string, P[]][]): Route => ({ names: steps.map((s) => s[0]), groups: steps.map((s) => made(...s[1])) });

const r = cyc(6, [0, 1, 2, 3, 4, 5]);
const s = cyc(6, [1, 5], [2, 4]);
const e6 = pow(r, 0);
const c = cyc(12, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
const clock = (...sizes: number[]) => route(...sizes.map((n) => [String(n), [pow(c, 12 / n)]] as [string, P[]]));
const S4 = [cyc(4, [0, 1, 2, 3]), cyc(4, [0, 1])];
const A4 = [cyc(4, [0, 1, 2]), cyc(4, [1, 2, 3])];
const [x, y, z] = [cyc(4, [0, 1], [2, 3]), cyc(4, [0, 2], [1, 3]), cyc(4, [0, 3], [1, 2])];
const e4 = [0, 1, 2, 3];
const D6: [string, P[]] = ["D₆", [r, s]];
const one6: [string, P[]] = ["e", [e6]];
const big: [string, P[]][] = [["S₄", S4], ["A₄", A4], ["V", [x, y]]];
const one4: [string, P[]] = ["e", [e4]];

export const GROUPS: { name: string; routes: Route[] }[] = [
  {
    name: "The hexagon",
    routes: [
      route(D6, ["⟨r⟩", [r]], ["⟨r³⟩", [pow(r, 3)]], one6),
      route(D6, ["⟨r², s⟩", [pow(r, 2), s]], ["⟨r²⟩", [pow(r, 2)]], one6),
      route(D6, ["⟨r⟩", [r]], ["⟨r²⟩", [pow(r, 2)]], one6),
      route(D6, ["⟨r², rs⟩", [pow(r, 2), mul(r, s)]], ["⟨r²⟩", [pow(r, 2)]], one6),
    ],
  },
  { name: "The clock", routes: [clock(12, 6, 3, 1), clock(12, 4, 2, 1), clock(12, 6, 2, 1)] },
  { name: "Four things", routes: [route(...big, ["K", [x]], one4), route(...big, ["K′", [y]], one4), route(...big, ["K″", [z]], one4)] },
];
