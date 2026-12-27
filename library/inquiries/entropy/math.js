// The mathematics of the pieces, without a page.
export const lg = Math.log2;
export const sum = (a) => a.reduce((s, x) => s + x, 0);
export const entropy = (p) => sum(p.map((x) => (x > 0 ? x * lg(1 / x) : 0)));
/** The price of believing in q when p is true. */
export const price = (p, q) => sum(p.map((x, i) => (x > 0 ? x * lg(x / q[i]) : 0)));
export const room = (lengths) => sum(lengths.map((l) => 2 ** -l));
export const average = (p, lengths) => sum(p.map((x, i) => x * lengths[i]));

export const sentences = ["THE KEY WAS STILL UNDER THE STONE", "NOBODY KNOWS WHO PLANTED THE TREE", "IT RAINED UNTIL THE LAST DAY"];

/** Words of zeros and ones. Is one the beginning of the other? */
export const near = (v, w) => v.startsWith(w) || w.startsWith(v);
export const clear = (words) => words.every((v, i) => words.every((w, j) => i === j || !near(v, w)));
/** Words of the given lengths, from left to right on the line, the short ones first. */
export function serve(lengths) {
  let at = 0;
  return [...lengths].sort((a, b) => a - b).map((l) => {
    const w = (at * 2 ** l).toString(2).padStart(l, "0");
    at += 2 ** -l;
    return w;
  });
}

export const races = {
  horses: { p: [1 / 2, 1 / 4, 1 / 8, 1 / 16, 1 / 64, 1 / 64, 1 / 64, 1 / 64], say: ["1/2", "1/4", "1/8", "1/16", "1/64", "1/64", "1/64", "1/64"], from: 3 },
  cards: { p: [0.4, 0.3, 0.2, 0.1], say: ["0.4", "0.3", "0.2", "0.1"], from: 2 },
};

/** The least sum of joined weights. */
export function huffman(list) {
  const w = [...list];
  let all = 0;
  while (w.length > 1) {
    w.sort((a, b) => a - b);
    const x = w.shift() + w.shift();
    all += x;
    w.push(x);
  }
  return all;
}

/** The part of the line that belongs to a row of tosses, "h" or "t", and the shortest word whose part lies inside. */
export function part(row, c = 0.9) {
  let a = 0, w = 1;
  for (const x of row) x === "h" ? (w *= c) : ((a += w * c), (w *= 1 - c));
  return [a, w];
}
export function word([a, w]) {
  for (let l = 0; ; l++) {
    const k = Math.ceil((a - w * 1e-6) * 2 ** l);
    if ((k + 1) / 2 ** l <= a + w * (1 + 1e-6)) return l ? k.toString(2).padStart(l, "0") : "";
  }
}

const logs = [0];
export const lfact = (n) => {
  for (let i = logs.length; i <= n; i++) logs.push(logs[i - 1] + lg(i));
  return logs[n];
};
export const lchoose = (n, k) => lfact(n) - lfact(k) - lfact(n - k);
/** n tosses of a coin with heads c, the 2^bits likeliest rows have names (c > 1/2). The chance that the row has one. */
export function named(n, bits, c = 0.9) {
  let used = 0, got = 0;
  for (let k = 0; k <= n; k++) {
    const rows = 2 ** (lchoose(n, k) - bits), take = Math.min(rows, 1 - used);
    got += 2 ** (bits + lg(take) + (n - k) * lg(c) + k * lg(1 - c));
    used += take;
    if (take < rows || used >= 1) break;
  }
  return Math.min(1, got);
}

/** A list that learns: beliefs with memories 0 to 3, each with a quarter of the room, each cutting by Laplace's rule. */
export function learner() {
  const beliefs = [0, 1, 2, 3].map((k) => ({ k, seen: {}, bits: 2 }));
  let past = "";
  const cut = (b) => {
    const [h, t] = b.seen[past.slice(past.length - b.k)] ?? [0, 0];
    return past.length < b.k ? 1 / 2 : (h + 1) / (h + t + 2);
  };
  const rooms = () => beliefs.map((b) => b.bits);
  const bits = () => {
    const l = Math.min(...rooms());
    return l - lg(sum(rooms().map((b) => 2 ** (l - b))));
  };
  return {
    bits,
    heads() {
      const l = Math.min(...rooms()), w = beliefs.map((b) => 2 ** (l - b.bits));
      return sum(beliefs.map((b, i) => w[i] * cut(b))) / sum(w);
    },
    press(x) {
      for (const b of beliefs) {
        const c = cut(b);
        b.bits -= lg(x === "h" ? c : 1 - c);
        if (past.length >= b.k) (b.seen[past.slice(past.length - b.k)] ??= [0, 0])[x === "h" ? 0 : 1]++;
      }
      past += x;
    },
  };
}

export const field = [1 / 2, 1 / 4, 1 / 8, 1 / 8];
export const winner = (p, u = Math.random()) => {
  for (let i = 0; i < p.length - 1; i++) if ((u -= p[i]) < 0) return i;
  return p.length - 1;
};

/** Numbers of the ticked boxes, added without carrying. */
export const add = (ticks) => ticks.reduce((s, on, i) => (on ? s ^ (i + 1) : s), 0);

/** Cells "x,y,z". The three shadows. */
export const shadows = (cells) => [[0, 1], [0, 2], [1, 2]].map((ij) => new Set(cells.map((c) => ij.map((i) => c.split(",")[i]).join())));
