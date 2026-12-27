// The mathematics of the pieces, without a page. A machine is { n, start, yes, go }: go[letter][note] is the next note.

const range = (n) => Array.from({ length: n }, (_, i) => i);
/** All words over the letters with at most `most` letters, the short ones first. */
export function words(letters, most) {
  const out = [""];
  for (let from = 0, l = 1; l <= most; l++) {
    const to = out.length;
    for (let i = from; i < to; i++) for (const a of letters) out.push(out[i] + a);
    from = to;
  }
  return out;
}
export const value = (w) => (w ? Number.parseInt(w, 2) : 0);
/** The note after a word, from the note q or from the start. */
export const read = (m, w, q = m.start) => [...w].reduce((q, a) => m.go[a][q], q);
export const says = (m, w) => m.yes.includes(read(m, w));

/** Remainders on division by m, the largest digit first. */
export const remainder = (m) => ({ n: m, start: 0, yes: [0], go: { 0: range(m).map((r) => (2 * r) % m), 1: range(m).map((r) => (2 * r + 1) % m) } });
/** Divisible by three, the units first. The note is the sum r of the remainders and the next weight e, kept as 2r + e - 1. */
export const six = { n: 6, start: 0, yes: [0, 1], go: { 0: [1, 0, 3, 2, 5, 4], 1: range(6).map((q) => { const r = q >> 1, e = (q % 2) + 1; return 2 * ((r + e) % 3) + (2 - e); }) } };

/** Two machines side by side. `both` says when a pair is a yes. */
export function beside(a, b, both = (x, y) => x && y) {
  const go = {};
  for (const l in a.go) go[l] = range(a.n * b.n).map((q) => a.go[l][Math.floor(q / b.n)] * b.n + b.go[l][q % b.n]);
  return { n: a.n * b.n, start: a.start * b.n + b.start, yes: range(a.n * b.n).filter((q) => both(a.yes.includes(Math.floor(q / b.n)), b.yes.includes(q % b.n))), go };
}
export const other = (m) => ({ ...m, yes: range(m.n).filter((q) => !m.yes.includes(q)) });

/** Only the notes that can be reached. */
export function reached(m) {
  const at = [m.start];
  for (const q of at) for (const l in m.go) if (!at.includes(m.go[l][q])) at.push(m.go[l][q]);
  const go = {};
  for (const l in m.go) go[l] = at.map((q) => at.indexOf(m.go[l][q]));
  return { n: at.length, start: 0, yes: range(at.length).filter((i) => m.yes.includes(at[i])), go, was: at };
}
/** The groups of notes after each round of sorting, until nothing changes. */
export function rounds(m) {
  const tidy = (keys) => { const seen = [...new Set(keys)]; return keys.map((k) => seen.indexOf(k)); };
  const all = [tidy(range(m.n).map((q) => m.yes.includes(q)))];
  for (;;) {
    const old = all.at(-1), next = tidy(range(m.n).map((q) => [old[q], ...Object.values(m.go).map((g) => old[g[q]])].join()));
    if (Math.max(...next) === Math.max(...old)) return all;
    all.push(next);
  }
}
/** The smallest machine that says the same. */
export function smallest(machine) {
  const m = reached(machine), g = rounds(m).at(-1), n = Math.max(...g) + 1, one = range(n).map((c) => g.indexOf(c)), go = {};
  for (const l in m.go) go[l] = one.map((q) => g[m.go[l][q]]);
  return { n, start: g[m.start], yes: range(n).filter((c) => m.yes.includes(one[c])), go };
}
/** A shortest word that tells two notes apart, or null. */
export function apart(m, p, q) {
  const line = [[p, q, ""]], seen = new Set([`${p},${q}`]);
  for (const [a, b, w] of line) {
    if (m.yes.includes(a) !== m.yes.includes(b)) return w;
    for (const l in m.go) {
      const x = m.go[l][a], y = m.go[l][b];
      if (!seen.has(`${x},${y}`)) seen.add(`${x},${y}`), line.push([x, y, w + l]);
    }
  }
  return null;
}

// ---- machines with luck: go[letter][note] is a list of notes, start is a list ----
/** Is the k-th letter from the end an a? */
export const fromEnd = (k) => ({ n: k + 1, start: [0], yes: [k], go: { a: range(k + 1).map((q) => (q === 0 ? [0, 1] : q < k ? [q + 1] : [])), b: range(k + 1).map((q) => (q === 0 ? [0] : q < k ? [q + 1] : [])) } });
export const step = (m, set, l) => [...new Set(set.flatMap((q) => m.go[l][q]))].sort((a, b) => a - b);
/** All that is possible is remembered: an honest machine. */
export function honest(m) {
  const sets = [[...m.start].sort((a, b) => a - b)], at = { [sets[0]]: 0 }, go = {};
  for (const l in m.go) go[l] = [];
  for (let i = 0; i < sets.length; i++)
    for (const l in m.go) {
      const s = step(m, sets[i], l);
      if (!(s in at)) (at[s] = sets.length), sets.push(s);
      go[l][i] = at[s];
    }
  return { n: sets.length, start: 0, yes: range(sets.length).filter((i) => sets[i].some((q) => m.yes.includes(q))), go, sets };
}
export const lucky = (m) => ({ n: m.n, start: [m.start], yes: m.yes, go: Object.fromEntries(Object.entries(m.go).map(([l, g]) => [l, g.map((q) => [q])])) });
/** All arrows turned round. */
export function turned(m) {
  const go = {};
  for (const l in m.go) go[l] = range(m.n).map((q) => range(m.n).filter((p) => m.go[l][p].includes(q)));
  return { n: m.n, start: [...m.yes], yes: [...m.start], go };
}

// ---- amounts from two coins ----
/** n = ax + by, the units first. The note is the carry, x and y are guessed. */
export function coins(a, b) {
  const n = a + b, go = { 0: [], 1: [] };
  for (const d of [0, 1])
    for (let c = 0; c < n; c++) go[d][c] = [...new Set([0, a, b, a + b].map((s) => s + c).filter((s) => s % 2 === d).map((s) => (s - d) / 2))].sort((x, y) => x - y);
  // yes: a carry from which noughts in front lead to nothing left over
  let yes = [0];
  for (;;) {
    const more = range(n).filter((c) => yes.includes(c) || go[0][c].some((q) => yes.includes(q)));
    if (more.length === yes.length) break;
    yes = more;
  }
  return { n, start: [0], yes, go };
}
/** The digits of n, the units first. */
export const units = (n) => (n ? [...n.toString(2)].reverse().join("") : "");
/** x + y = z, the units first. A letter is a column of three digits. The note is the carry, or 2 when it is lost. */
export const sum = (() => {
  const go = {};
  for (const x of [0, 1]) for (const y of [0, 1]) for (const z of [0, 1]) go[`${x}${y}${z}`] = [0, 1, 2].map((c) => (c < 2 && (x + y + c) % 2 === z ? (x + y + c) >> 1 : 2));
  return { n: 3, start: 0, yes: [0], go };
})();

// ---- what a word does ----
export const map = (m, w) => range(m.n).map((q) => read(m, w, q));
export function maps(m) {
  const id = range(m.n), all = [{ to: id, word: "" }], seen = new Set([id.join()]);
  for (const x of all)
    for (const l in m.go) {
      const to = x.to.map((q) => m.go[l][q]);
      if (!seen.has(to.join())) seen.add(to.join()), all.push({ to, word: x.word + l });
    }
  return all;
}
/** a turns the ring on, b takes the last place to the first. */
export const ring = (n) => ({ n, start: 0, yes: [0], go: { a: range(n).map((q) => (q + 1) % n), b: range(n).map((q) => (q === n - 1 ? 0 : q)) } });
export const pushed = (m, set, l) => [...new Set(set.map((q) => m.go[l][q]))].sort((a, b) => a - b);
/** A shortest word after which only one note is possible, or null. */
export function reset(m) {
  const line = [[range(m.n), ""]], seen = new Set([line[0][0].join()]);
  for (const [s, w] of line) {
    if (s.length === 1) return w;
    for (const l in m.go) {
      const t = pushed(m, s, l);
      if (!seen.has(t.join())) seen.add(t.join()), line.push([t, w + l]);
    }
  }
  return null;
}

// ---- a machine that may walk back: go[letter][note] = [note, -1 or 1] ----
/** The note in which it leaves the word at the right end, or null. It begins on the first letter, or comes back onto the last. */
export function wander(m, w, q = m.start, at = 0) {
  const seen = new Set();
  while (at >= 0 && at < w.length) {
    if (seen.has(`${q},${at}`)) return null;
    seen.add(`${q},${at}`);
    const [r, d] = m.go[w[at]][q];
    (q = r), (at += d);
  }
  return at < 0 ? null : q;
}
export const table = (m, w) => [wander(m, w), ...range(m.n).map((q) => wander(m, w, q, w.length - 1))];

// ---- cutting ----
export const isPrime = (n) => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
export const factor = (n) => { for (let d = 2; d * d <= n; d++) if (n % d === 0) return d; return n; };
export const twoBlocks = (w) => { const m = w.match(/^(a*)(b*)$/); return !!m && m[1].length === m[2].length; };
/** Some c, then a, then b. With exactly one c the last two must be equally many. */
export const third = (w) => { const m = w.match(/^(c*)(a*)(b*)$/); return !!m && (m[1].length !== 1 || m[2].length === m[3].length); };
export const repeat = (w, [i, j], k) => w.slice(0, i) + w.slice(i, j).repeat(k) + w.slice(j);

// ---- leaving out ----
export const inside = (u, w) => { let i = 0; for (const a of w) if (a === u[i]) i++; return i === u.length; };
export const parts = (w) => { const out = new Set([""]); for (const a of w) for (const u of [...out]) out.add(u + a); return out; };
const primeWord = (u) => u !== "" && u[0] !== "0" && isPrime(+u);
export const shorter = (w) => [...parts(w)].filter((u) => u.length < w.length && primeWord(u));
export const minimalPrimes = [2, 3, 5, 7, 11, 19, 41, 61, 89, 409, 449, 499, 881, 991, 6469, 6949, 9001, 9049, 9649, 9949, 60649, 666649, 946669, 60000049, 66000049, 66600049];
/** Primes with which the piece begins. From each of them something can be left out. */
export const starts = [1409, 18691, 46199, 606649, 48991, 109001, 61949, 90469, 14891];
