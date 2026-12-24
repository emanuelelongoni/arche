// Exercises whose numbers change. Every key is computed from the definition, never typed in.
// A family is a function that returns one card. check.py works the same questions out a second time.
const R = String.raw;
const pick = (a) => a[Math.floor(Math.random() * a.length)];
const mix = (a) => { const b = [...a]; for (let i = b.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [b[i], b[j]] = [b[j], b[i]]; } return b; };
const set = (xs) => R`\lbrace ` + xs.join(", ") + R` \rbrace`;
const gset = (xs) => set(G.order(xs).map(G.tex));
const small = (name) => G.subgroups(name).filter((H) => H.length > 1 && H.length < G.groups[name].el.length);
const YES = ["Yes", "No"];

const F = {
  // Which elements are in gH?
  members() {
    const name = pick(["S3", "S3", "D4"]), { el, tex } = G.groups[name];
    const H = pick(small(name).filter((H) => H.length < 4)), g = pick(el.filter((x) => !G.has(H, x))), side = pick(["left", "left", "right"]);
    const C = side === "left" ? G.left(g, H) : G.right(H, g), t = G.tex(g);
    return { form: "choice", many: true, wide: true, data: { name, H, g, side },
      q: R`In $${tex}$${name === "D4" ? ", the symmetries of a square with corners $1,2,3,4$ in order," : ""} let $H = ${gset(H)}$. Mark every element of ${side === "left" ? `$${t}H$` : `$H${t}$`}.`,
      options: el.map((x) => `$${G.tex(x)}$`), key: el.map((x, i) => (G.has(C, x) ? i : -1)).filter((i) => i >= 0),
      why: H.map((h) => side === "left" ? R`$${t}\cdot ${G.tex(h)} = ${G.tex(G.mul(g, h))}$` : R`$${G.tex(h)}\cdot ${t} = ${G.tex(G.mul(h, g))}$`).join(", ") + ". The right-hand factor acts first." };
  },
  // How many cosets, and of what size?
  count() {
    const n = pick([8, 9, 10, 12, 15, 16, 18, 20, 24]), d = pick([...Array(n).keys()].filter((d) => d > 1 && d < n && n % d === 0));
    const H = []; for (let x = 0; x < n; x += d) H.push(x);
    return { form: "num", data: { n, d }, q: R`In $\mathbb{Z}/${n}$ under addition let $H = ${set(H)}$.`,
      rows: [{ label: "Different cosets of $H$", key: d }, { label: "Elements in each", key: n / d }],
      why: R`Adding $${d}$ brings $H$ back to itself, so the cosets are $0+H$ to $${d - 1}+H$. Each is a copy of $H$, which has $${n / d}$ elements.` };
  },
  // Is aH = bH? Nothing is listed; one product decides.
  same() {
    const name = pick(["S3", "D4", "A4"]), { el, tex } = G.groups[name], H = pick(small(name)), yes = Math.random() < 0.5;
    const a = pick(el.slice(1));
    const pool = el.filter((b) => !G.same(a, b) && G.has(H, G.mul(G.inv(a), b)) === yes);
    const b = pick(pool), p = G.mul(G.inv(a), b), other = G.mul(a, G.inv(b));
    return { form: "choice", short: true, data: { name, H, a, b }, q: R`In $${tex}$ let $H = ${gset(H)}$, $a = ${G.tex(a)}$ and $b = ${G.tex(b)}$. Is $aH = bH$?`, options: YES, key: yes ? 0 : 1,
      why: R`$a^{-1}b = ${G.tex(p)}$, which is ${yes ? "" : "not "}in $H$.` + (G.has(H, other) !== yes ? R` The product on the other side, $ab^{-1} = ${G.tex(other)}$, would have told you the opposite. It answers another question, whether $Ha = Hb$.` : "") };
  },
  // gH, Hg, gHg⁻¹ side by side
  apart() {
    for (;;) {
      const name = pick(["S3", "D4", "A4"]), { el, tex } = G.groups[name], H = pick(small(name).filter((H) => H.length < 4)), g = pick(el), t = R`g`;
      const sets = [G.left(g, H), G.right(H, g), H.map((h) => G.conj(g, h))];
      if (sets.some((A, i) => sets.some((B, j) => i < j && G.sameSet(A, B)))) continue;
      const names = ["gH", "Hg", "gHg^{-1}"], want = pick([0, 1, 2]), order = mix([0, 1, 2]);
      return { form: "choice", data: { name, H, g, want }, q: R`In $${tex}$ let $H = ${gset(H)}$ and $g = ${G.tex(g)}$. Which set is $${names[want]}$?`,
        options: order.map((i) => `$${gset(sets[i])}$`), key: order.indexOf(want), notes: order.map((i) => (i === want ? "" : `That is $${names[i]}$.`)),
        why: R`$gH$ and $Hg$ contain $g$; $gHg^{-1}$ contains $e$, because it is a subgroup. In $gH$ the element of $H$ acts first and $g$ afterwards.` };
    }
  },
  // a ~ b when b - a lies in S: which properties hold?
  relation() {
    const n = 6, S = pick([[0, 1], [0, 2], [0, 1, 5], [1, 3, 5], [0, 2, 4], [0, 3], [1, 5], [0, 1, 2, 3], [2, 4], [0, 2, 3, 4], [1, 2], [3]]);
    const rel = (a, b) => S.includes((b - a + n) % n), Z = [...Array(n).keys()];
    const refl = Z.every((a) => rel(a, a)), sym = Z.every((a) => Z.every((b) => !rel(a, b) || rel(b, a)));
    const trans = Z.every((a) => Z.every((b) => Z.every((c) => !(rel(a, b) && rel(b, c)) || rel(a, c))));
    const minus = S.find((s) => !S.includes((n - s) % n)); let sum = null;
    for (const s of S) for (const t of S) if (!sum && !S.includes((s + t) % n)) sum = [s, t];
    return { form: "choice", many: true, data: { S, n }, q: R`In $\mathbb{Z}/6$ let $S = ${set(S)}$, and say that $a \sim b$ when $-a + b \in S$. Which hold?`,
      options: [R`$a \sim a$ for every $a$`, R`if $a \sim b$ then $b \sim a$`, R`if $a \sim b$ and $b \sim c$ then $a \sim c$`, "none of these"],
      key: [refl, sym, trans].some(Boolean) ? [refl, sym, trans].map((x, i) => (x ? i : -1)).filter((i) => i >= 0) : [3],
      why: [refl ? "$0$ is in $S$, so each $a$ is related to itself." : "$0$ is not in $S$, so nothing is related to itself.",
        sym ? "$S$ contains the negative of each of its elements." : `$${minus}$ is in $S$ and $-${minus} = ${n - minus}$ is not: $0 \\sim ${minus}$ but not $${minus} \\sim 0$.`,
        trans ? "$S$ is closed under addition." : `$${sum[0]}$ and $${sum[1]}$ are in $S$ and their sum $${(sum[0] + sum[1]) % n}$ is not.`].join(" ")
        + (refl && sym && trans ? " So $S$ is a subgroup, and the classes are its cosets." : "") };
  },
  // Points of Y that are missed
  missed() {
    const m = pick([2, 3, 4, 5, 6]), im = pick([3, 4, 5, 6, 7]), miss = pick([1, 2, 3, 4]);
    return { form: "num", data: { m, im, miss }, q: R`A map $f : X \to Y$ has $|X| = ${m * im}$ and $|Y| = ${im + miss}$. Every fibre that is not empty has $${m}$ elements.`,
      rows: [{ label: "Points of $Y$ that $f$ does not reach", key: miss }],
      why: R`The image has $${m * im} / ${m} = ${im}$ points, and $${im + miss} - ${im} = ${miss}$ are left over. The rule counts the image; it says nothing about the rest of $Y$.` };
  },
  // Are the fibres all of one size?
  uniform() {
    const n = pick([5, 6, 7, 8, 9, 10, 12]), k = pick([2, 3, 4]);
    const gcd = (a, b) => (b ? gcd(b, a % b) : a), Z = [...Array(n).keys()];
    const [text, dom, f, hom] = pick([
      [R`$x \mapsto x^2$ on $\mathbb{Z}/${n}$`, Z, (x) => (x * x) % n, false],
      [R`$x \mapsto ${k}x$ on $\mathbb{Z}/${n}$`, Z, (x) => (k * x) % n, true],
      [R`$x \mapsto x^2$ on the numbers in $1, \dots, ${n - 1}$ prime to $${n}$, multiplied modulo $${n}$`, Z.filter((x) => x && gcd(x, n) === 1), (x) => (x * x) % n, true]]);
    const fib = {}; dom.forEach((x) => (fib[f(x)] = fib[f(x)] || []).push(x));
    const sizes = Object.values(fib).map((v) => v.length), ok = sizes.every((s) => s === sizes[0]);
    return { form: "choice", short: true, data: { text, n, k, sizes }, q: `Look at the map ${text}. Do all its non-empty fibres have the same size?`, options: YES, key: ok ? 0 : 1,
      why: Object.entries(fib).map(([v, xs]) => R`$${v}$ comes from $${xs.join(", ")}$`).join("; ") + "." + (hom ? " The map is a homomorphism of groups, so its fibres had to be cosets of one subgroup." : ok ? " No theorem promised this; one has to look." : " Being given by a simple formula is no promise of equal fibres.") };
  },
  // Which orders does Lagrange leave?
  squeeze() {
    for (;;) {
      const n = pick([24, 30, 36, 40, 48, 60, 72, 84, 90, 120]), D = [...Array(n + 1).keys()].filter((d) => d && n % d === 0);
      const a = pick(D.filter((d) => d > 1 && d < 13)), b = pick(D.filter((d) => d > 1 && d < 13));
      const left = D.filter((d) => d % a === 0 && d % b === 0);
      if (a >= b || b % a === 0 || left.length > 4 || left.length < 2) continue;
      const opts = [...new Set([...left, a * b, a + b, ...mix(D.filter((d) => d >= b)).slice(0, 3)])].filter((x) => x <= n).sort((x, y) => x - y).slice(0, 8);
      if (!left.every((x) => opts.includes(x))) continue;
      return { form: "choice", many: true, wide: true, data: { n, a, b }, q: R`A group $G$ has $${n}$ elements. A subgroup $H$ contains a subgroup with $${a}$ elements and another with $${b}$. Which values of $|H|$ does Lagrange’s theorem allow?`,
        options: opts.map((x) => `$${x}$`), key: opts.map((x, i) => (left.includes(x) ? i : -1)).filter((i) => i >= 0),
        why: R`Use the theorem three times. In $H$ it says that $${a}$ and $${b}$ divide $|H|$; in $G$ it says that $|H|$ divides $${n}$. This leaves $${left.join(", ")}$. Whether each really occurs depends on $G$, and the theorem does not say.` };
    }
  },
  tower() {
    const a = pick([2, 3, 4, 5, 6]), b = pick([2, 3, 4, 5]);
    return { form: "num", data: { a, b }, q: R`Take $${a * b}\mathbb{Z} \le ${a}\mathbb{Z} \le \mathbb{Z}$, all three infinite.`,
      rows: [{ label: R`Cosets of $${a * b}\mathbb{Z}$ in $${a}\mathbb{Z}$`, key: b }, { label: R`Cosets of $${a * b}\mathbb{Z}$ in $1 + ${a}\mathbb{Z}$`, key: b }],
      why: R`$\mathbb{Z}$ is cut into $${a}$ large pieces and into $${a * b}$ small ones, and every large piece is cut in the same way: $${a * b} / ${a} = ${b}$.` };
  },
  // Coordinates g = t + h with a transversal that is not the usual one
  place() {
    const [T, m] = pick([[[0, 1, -1], 3], [[0, 1, 2, -1], 4], [[5, 1, 3], 3], [[0, 7], 2], [[10, 11, 12, 13, 14], 5]]), g = pick([-11, -8, -7, -5, -4, 8, 11, 13, 16, 17, 22]);
    const mod = (x) => ((x % m) + m) % m, t = T.find((t) => mod(t) === mod(g));
    return { form: "num", data: { T, m, g }, q: R`In $\mathbb{Z}$ take $H = ${m}\mathbb{Z}$, with one element from each coset collected in $T = ${set(T)}$. Write $${g} = t + h$.`,
      rows: [{ label: "$t$", key: t }, { label: "$h$", key: g - t }],
      why: R`$t$ is the element of $T$ in the coset of $${g}$, so it differs from $${g}$ by a multiple of $${m}$: $t = ${t}$. Then $h$ has no freedom left: $h = ${g} - (${t}) = ${g - t}$.` };
  },
};
if (typeof module !== "undefined") module.exports = F;
