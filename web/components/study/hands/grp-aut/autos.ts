/** Small groups as tables, and all their symmetries, found by trying the images of a few generators. */
export type Group = { name: string; names: string[]; table: number[][] };

const cyclic = (n: number, name = `C${n}`): Group => ({ name, names: Array.from({ length: n }, (_, i) => String(i)), table: Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i + j) % n)) });

/** All products of the generators, which act on some points. The names belong to the elements in the order in which they are given. */
function named(name: string, elements: [string, number[]][]): Group {
  const keys = elements.map(([, p]) => p.join());
  return { name, names: elements.map((e) => e[0]), table: elements.map(([, p]) => elements.map(([, q]) => keys.indexOf(q.map((x) => p[x]).join()))) };
}
const power = (k: number) => (k === 0 ? "" : k === 1 ? "r" : `r${"⁰¹²³⁴⁵⁶⁷⁸⁹"[k]}`);
const polygon = (n: number, name: string) =>
  named(name, [1, -1].flatMap((e) => Array.from({ length: n }, (_, k) => [(power(k) + (e < 0 ? "s" : "")) || "e", Array.from({ length: n }, (_, x) => (((e * x + k) % n) + n) % n)] as [string, number[]])));
/** Lists of remainders modulo n, added entry by entry. */
function rows(n: number, d: number, name: string, names?: string[]): Group {
  const all = Array.from({ length: n ** d }, (_, i) => Array.from({ length: d }, (_, k) => Math.floor(i / n ** k) % n));
  const at = (l: number[]) => l.reduceRight((s, x) => s * n + x, 0);
  return { name, names: names ?? all.map((l) => l.join("")), table: all.map((a) => all.map((b) => at(a.map((x, i) => (x + b[i]) % n)))) };
}
function quaternions(): Group {
  const units = ["1", "i", "j", "k"];
  const third = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]];
  const minus = [[0, 0, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 0, 1, 1]];
  return { name: "Q", names: [...units, ...units.map((u) => `−${u}`)], table: Array.from({ length: 8 }, (_, a) => Array.from({ length: 8 }, (_, b) => third[a % 4][b % 4] + 4 * ((minus[a % 4][b % 4] + (a >> 2) + (b >> 2)) % 2))) };
}
function evenOfFour(): Group {
  const out: [string, number[]][] = [["e", [0, 1, 2, 3]]];
  for (const [a, b, c, d] of [[0, 1, 2, 3], [0, 2, 1, 3], [0, 3, 1, 2]]) {
    const p = [0, 0, 0, 0];
    (p[a] = b), (p[b] = a), (p[c] = d), (p[d] = c);
    out.push([`(${a + 1}${b + 1})(${c + 1}${d + 1})`, p]);
  }
  for (const [a, b, c] of [[0, 1, 2], [0, 2, 1], [0, 1, 3], [0, 3, 1], [0, 2, 3], [0, 3, 2], [1, 2, 3], [1, 3, 2]]) {
    const p = [0, 1, 2, 3];
    (p[a] = b), (p[b] = c), (p[c] = a);
    out.push([`(${a + 1}${b + 1}${c + 1})`, p]);
  }
  return named("A₄", out);
}

export const C5 = cyclic(5, "C₅");
export const C6 = cyclic(6, "C₆");
export const C8 = cyclic(8, "C₈");
export const V4 = rows(2, 2, "V₄", ["e", "a", "b", "c"]);
export const E8 = rows(2, 3, "C₂×C₂×C₂");
export const E9 = rows(3, 2, "C₃×C₃");
export const S3 = polygon(3, "Triangle");
export const D4 = polygon(4, "Square");
export const D5 = polygon(5, "Pentagon");
export const D6 = polygon(6, "Hexagon");
export const Q8 = quaternions();
export const A4 = evenOfFour();

export const unit = (g: Group) => g.table.findIndex((r, i) => r[i] === i);
export const inverse = (g: Group, x: number) => g.table[x].indexOf(unit(g));
export function order(g: Group, x: number) {
  let n = 1;
  for (let y = x; y !== unit(g); y = g.table[y][x]) n++;
  return n;
}
/** The subgroup that some elements generate, as a sorted list. */
export function generated(g: Group, by: number[]) {
  const out = [unit(g)];
  for (const x of out) for (const y of by) if (!out.includes(g.table[x][y])) out.push(g.table[x][y]);
  return out.sort((a, b) => a - b);
}
const found = new Map<Group, number[][]>();
/** All symmetries, each as the list of images. The identity comes first. */
export function symmetries(g: Group): number[][] {
  const known = found.get(g);
  if (known) return known;
  const n = g.names.length;
  const gens: number[] = [];
  while (generated(g, gens).length < n) {
    const have = generated(g, gens);
    const rest = Array.from({ length: n }, (_, i) => i).filter((x) => !have.includes(x));
    gens.push(rest.reduce((a, b) => (order(g, b) > order(g, a) ? b : a)));
  }
  const out: number[][] = [];
  const extend = (images: number[]) => {
    const f = Array<number>(n).fill(-1);
    f[unit(g)] = unit(g);
    const wait = [unit(g)];
    for (const x of wait)
      for (let i = 0; i < gens.length; i++) {
        const y = g.table[x][gens[i]];
        const z = g.table[f[x]][images[i]];
        if (f[y] < 0) (f[y] = z), wait.push(y);
        else if (f[y] !== z) return;
      }
    if (new Set(f).size === n) out.push(f);
  };
  const choose = (images: number[]) => {
    if (images.length === gens.length) return extend(images);
    for (let x = 0; x < n; x++) if (order(g, x) === order(g, gens[images.length])) choose([...images, x]);
  };
  choose([]);
  out.sort((a, b) => Number(b.every((y, x) => x === y)) - Number(a.every((y, x) => x === y)));
  found.set(g, out);
  return out;
}
export const conjugation = (g: Group, a: number) => g.names.map((_, x) => g.table[g.table[a][x]][inverse(g, a)]);
/** The elements whose conjugation is f. */
export const inside = (g: Group, f: number[]) => g.names.map((_, a) => a).filter((a) => conjugation(g, a).join() === f.join());
export const innerCount = (g: Group) => new Set(g.names.map((_, a) => conjugation(g, a).join())).size;
/** Which elements are alike: the parts into which the symmetries divide the group. */
export function beads(g: Group) {
  const all = symmetries(g);
  const left = new Set(g.names.map((_, x) => x));
  const out: number[][] = [];
  for (const x of left) {
    const part = [...new Set(all.map((f) => f[x]))].sort((a, b) => a - b);
    part.forEach((y) => left.delete(y));
    out.push(part);
  }
  return out.sort((a, b) => a.length - b.length);
}
/** All subgroups, with a name made of generators, small ones first. */
export function subgroups(g: Group): { name: string; of: number[] }[] {
  const out = new Map<string, { name: string; of: number[] }>();
  const add = (by: number[]) => {
    const of = generated(g, by);
    if (!out.has(of.join())) out.set(of.join(), { name: of.length === 1 ? g.names[unit(g)] : of.length === g.names.length ? "all" : `⟨${by.map((x) => g.names[x]).join(", ")}⟩`, of });
  };
  const all = g.names.map((_, x) => x);
  add([unit(g)]);
  for (const x of all) add([x]);
  for (const x of all) for (const y of all) if (y > x) add([x, y]);
  add(all);
  return [...out.values()].sort((a, b) => a.of.length - b.of.length);
}
export const inverted = (g: Group, f: number[]) => f.map((y, x) => y === inverse(g, x));

/** A turn of the cube: the images of i, j, k as signed axes 1, 2, 3. */
export type Turn = [number, number, number];
const act = (t: Turn, a: number) => Math.sign(a) * t[Math.abs(a) - 1];
export const then = (second: Turn, first: Turn): Turn => first.map((a) => act(second, a)) as Turn;
export const ROUND_K: Turn = [2, -1, 3];
export const ROUND_CORNER: Turn = [2, 3, 1];
export const face = (a: number) => (a < 0 ? "−" : "") + "ijk"[Math.abs(a) - 1];
