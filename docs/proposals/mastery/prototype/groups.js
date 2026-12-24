// Small permutation groups, computed. An element is the array of images of 0, 1, ...; everything a
// drill calls true is worked out here and not typed in.
const G = (() => {
  const mul = (a, b) => b.map((x) => a[x]); // first b, then a
  const inv = (a) => { const r = []; a.forEach((x, i) => (r[x] = i)); return r; };
  const key = (a) => a.join(",");
  const same = (a, b) => key(a) === key(b);
  const id = (n) => [...Array(n).keys()];
  const has = (S, g) => S.some((s) => same(s, g));
  const sameSet = (A, B) => A.length === B.length && A.every((a) => has(B, a));

  function close(gens, n) {
    const out = [id(n)], seen = new Set([key(id(n))]);
    for (let i = 0; i < out.length; i++)
      for (const s of gens) { const x = mul(s, out[i]); if (!seen.has(key(x))) { seen.add(key(x)); out.push(x); } }
    return out;
  }
  // "(1 2 3)" with points counted from 1.
  function perm(text, n) {
    const p = id(n);
    for (const c of text.match(/\(([^)]*)\)/g) || []) {
      const v = c.slice(1, -1).trim().split(/\s+/).map((x) => x - 1);
      v.forEach((x, i) => (p[x] = v[(i + 1) % v.length]));
    }
    return p;
  }
  function cycles(p) {
    const seen = new Set(), out = [];
    p.forEach((_, i) => {
      if (seen.has(i)) return;
      const c = []; let j = i;
      while (!seen.has(j)) { seen.add(j); c.push(j); j = p[j]; }
      if (c.length > 1) out.push(c);
    });
    return out;
  }
  const tex = (p) => { const c = cycles(p); return c.length ? c.map((x) => "(" + x.map((i) => i + 1).join("\\,") + ")").join("") : "e"; };
  const text = (p) => { const c = cycles(p); return c.length ? c.map((x) => "(" + x.map((i) => i + 1).join(" ") + ")").join("") : "e"; };
  const order = (list) => [...list].sort((a, b) => cycles(a).flat().length - cycles(b).flat().length || (text(a) < text(b) ? -1 : 1));

  const make = (name, tx, n, gens) => ({ name, tex: tx, n, el: order(close(gens.map((g) => perm(g, n)), n)) });
  const groups = {
    S3: make("S3", "S_3", 3, ["(1 2)", "(1 2 3)"]),
    D4: make("D4", "D_4", 4, ["(1 2 3 4)", "(1 3)"]),
    A4: make("A4", "A_4", 4, ["(1 2 3)", "(2 3 4)"]),
    S4: make("S4", "S_4", 4, ["(1 2)", "(1 2 3 4)"]),
  };
  const conj = (g, h) => mul(mul(g, h), inv(g));
  const left = (g, H) => H.map((h) => mul(g, h));
  const right = (H, g) => H.map((h) => mul(h, g));
  const cosets = (Gr, H, side = left) => {
    const out = [];
    for (const g of Gr) if (!out.some((c) => has(c, g))) out.push(side === left ? left(g, H) : right(H, g));
    return out;
  };
  const isNormal = (Gr, H) => Gr.every((g) => H.every((h) => has(H, conj(g, h))));
  const breaks = (Gr, H) => { for (const h of H) for (const g of Gr) if (!has(H, conj(g, h))) return { g, h, c: conj(g, h) }; return null; };
  const classes = (Gr) => { const out = []; for (const h of Gr) if (!out.some((c) => has(c, h))) { const c = []; for (const g of Gr) { const x = conj(g, h); if (!has(c, x)) c.push(x); } out.push(c); } return out; };
  // Every subgroup of these four groups needs at most two generators.
  const cache = {};
  function subgroups(name) {
    if (cache[name]) return cache[name];
    const { el, n } = groups[name], seen = new Map();
    for (const a of el) for (const b of el) { const H = order(close([a, b], n)); seen.set(H.map(key).sort().join("|"), H); }
    return (cache[name] = [...seen.values()].sort((a, b) => a.length - b.length));
  }
  return { mul, inv, id, key, same, has, sameSet, close, perm, cycles, tex, text, order, groups, conj, left, right, cosets, isNormal, breaks, classes, subgroups };
})();
if (typeof module !== "undefined") module.exports = G;
