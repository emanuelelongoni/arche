// The drill families. A family makes as many exercises as one likes; each comes with its key and its reason.
// An exercise: { q, form, key, why, help } and what its form needs. Text is HTML with $TeX$.
// Forms: number, choice (one), many (several), order (lines), pair (two choices tried on the group), recall (own judgement).
if (typeof require !== "undefined" && typeof G === "undefined") globalThis.G = require("./groups.js");
const DRILLS = (() => {
  let rnd = Math.random;
  const int = (a, b) => a + Math.floor(rnd() * (b - a + 1));
  const pick = (a) => a[int(0, a.length - 1)];
  const mix = (a) => { const r = [...a]; for (let i = r.length - 1; i > 0; i--) { const j = int(0, i); [r[i], r[j]] = [r[j], r[i]]; } return r; };
  const fact = (n) => (n < 2 ? 1 : n * fact(n - 1));
  const choose = (n, k) => fact(n) / fact(k) / fact(n - k);
  const divs = (n) => Array.from({ length: n }, (_, i) => i + 1).filter((d) => n % d === 0);
  const T = (g) => `$${G.tex(g)}$`;
  const set = (S) => `$\\{${S.map(G.tex).join(",\\ ")}\\}$`;
  const yesno = ["Yes", "No"], tf = ["True", "False"];

  // ── The finite orbit–stabiliser formula ─────────────────────────────────
  // Every setting has one orbit, so the number of things named is the size of the orbit.
  const settings = [
    () => { const n = int(4, 8), k = int(2, n - 2); return { g: `$S_{${n}}$ moves the subsets of $\\{1,\\dots,${n}\\}$ with ${k} elements.`, one: "one such subset", N: fact(n), m: choose(n, k), orbit: `Any ${k}-element subset can be carried to any other, so the orbit has $\\binom{${n}}{${k}}=${choose(n, k)}$ points` }; },
    () => { const n = int(4, 7), k = 2; return { g: `$S_{${n}}$ moves the ordered pairs $(i,j)$ of distinct numbers from $1$ to $${n}$.`, one: "one such pair", N: fact(n), m: n * (n - 1), orbit: `Any such pair can be carried to any other, so the orbit has $${n}\\cdot${n - 1}=${n * (n - 1)}$ points` }; },
    () => { const n = int(3, 12); return { g: `The $${2 * n}$ symmetries of a regular polygon with ${n} sides move its corners.`, one: "one corner", N: 2 * n, m: n, orbit: `A rotation carries any corner to any other, so the orbit has $${n}$ points` }; },
    () => { const n = 2 * int(2, 7); return { g: `The $${2 * n}$ symmetries of a regular polygon with ${n} sides move its ${n / 2} longest diagonals.`, one: "one of these diagonals", N: 2 * n, m: n / 2, orbit: `The rotations carry any longest diagonal to any other, so the orbit has $${n / 2}$ points` }; },
    () => { const s = pick([["cube", 24, ["corners", "corner", 8], ["edges", "edge", 12], ["faces", "face", 6], ["long diagonals", "long diagonal", 4]], ["regular tetrahedron", 12, ["corners", "corner", 4], ["edges", "edge", 6]], ["regular dodecahedron", 60, ["corners", "corner", 20], ["edges", "edge", 30], ["faces", "face", 12]]]); const [ps, p, m] = pick(s.slice(2)); return { g: `A ${s[0]} has $${s[1]}$ rotations, and it has ${m} ${ps}. The rotations carry any of the ${ps} to any other.`, one: `one ${p}`, N: s[1], m, orbit: `The orbit is the set of all $${m}$ ${ps}` }; },
    () => { const n = int(4, 7); return { g: `$S_{${n}}$ acts on itself by conjugation, $g\\cdot x=gxg^{-1}$. The $${choose(n, 2)}$ transpositions are one orbit.`, one: "$(1\\,2)$, that is, how many commute with it", N: fact(n), m: choose(n, 2), orbit: `The orbit has $${choose(n, 2)}$ points` }; },
  ];
  const os = {
    recall: { can: "state", name: "From memory", make: () => ({ form: "recall", q: "Write the finite orbit–stabiliser formula, with everything it assumes. On paper or in your head; then look.", key: ["$G$ is a finite group", "it acts on a set $X$, of any size", "$x$ is any point of $X$", "$|G|=|G\\cdot x|\\,|G_x|$"], why: "Let a finite group $G$ act on any set $X$ and let $x\\in X$. Then $|G|=|G\\cdot x|\\,|G_x|$." }) },
    assumes: { can: "state", name: "What it assumes", make: () => {
      const need = ["$G$ is finite", "every element of $G$ has an inverse"], not = ["$X$ is finite", "$X$ is one orbit", "only the identity fixes $x$", "$G$ is abelian", "$X$ has no more points than $G$ has elements"];
      const opts = mix([...need, ...mix(not).slice(0, 3)]);
      return { form: "many", q: "A set $X$ is acted on, and $x$ is one of its points. Which of these does $|G|=|G\\cdot x|\\,|G_x|$ need?", opts, key: opts.flatMap((o, i) => (need.includes(o) ? [i] : [])), why: "The sizes must be numbers, so $G$ is finite. The piles are equal because a move can be undone, so $G$ is a group. The orbit is then finite even when $X$ is not, and nothing is asked about how many orbits there are.", help: "Go through the proof by piles. Which word is used where?" }; } },
    near: { can: "recognise", name: "True or false", make: () => {
      const [q, t, why] = pick([
        ["A finite group acts on an infinite set $X$. The formula $|G|=|G\\cdot x|\\,|G_x|$ still holds for every $x$.", 1, "An orbit has at most $|G|$ points, however large $X$ is."],
        ["A finite group $G$ acts on a finite set $X$. Then $|X|=|G\\cdot x|\\,|G_x|$.", 0, "Let the group with one element act on two points: $2\\neq1\\cdot1$. The formula counts moves, not points."],
        ["A finite group $G$ acts on a finite set $X$. Then $|G|=|X|\\,|G_x|$ for every $x$.", 0, "The group with one element, acting on two points, gives $1\\neq2\\cdot1$. It is true when $X$ is a single orbit."],
        ["$G$ is finite and any point of $X$ can be carried to any other. Then $|G|=|X|\\,|G_x|$.", 1, "Then the orbit of $x$ is the whole of $X$."],
        ["Two points in the same orbit of a finite group have stabilisers of the same size.", 1, "Both sizes are $|G|$ divided by the size of the same orbit."],
        ["Two points in the same orbit have the same stabiliser.", 0, "In $S_3$ the stabiliser of $1$ is $\\{e,(2\\,3)\\}$ and that of $2$ is $\\{e,(1\\,3)\\}$. They are conjugate, not equal."],
        ["In an action of a finite group, all stabilisers have the same size.", 0, "Let $S_3$ move $1,2,3$ and leave a fourth point alone. The stabilisers have sizes $2,2,2$ and $6$."],
        ["In an action of a finite group on a finite set, the size of every orbit divides $|X|$.", 0, "Let $S_3$ move $1,2,3$ and leave a fourth point alone: an orbit of $3$ in a set of $4$. It is $|G|$ that is divided."],
        ["In an action of a finite group, the size of every orbit divides $|G|$.", 1, "It is $|G|$ divided by the size of a stabiliser."],
        ["If $m$ divides $|G|$, then $G$ has an action with an orbit of $m$ points.", 0, "$A_4$ has $12$ elements and no orbit of $2$ points: the stabiliser would be a subgroup of order $6$, and $A_4$ has none."],
        ["The formula holds for a finite set of maps that contains the identity and is closed under composition, whether or not the maps can be undone.", 0, "On three points $p,q,r$ take the identity and the constant maps to $q$ and to $r$. The orbit of $q$ has $2$ points, $2$ of the maps fix $q$, and there are $3$ maps."],
      ]);
      return { form: "choice", q, opts: tf, key: t ? 0 : 1, why, help: "Try it on a very small action first, such as a group with one element, or $S_3$ on four points with the fourth left alone." }; } },
    size: { can: "apply", name: "Count what stays", make: () => {
      const s = pick(settings)(), st = s.N / s.m;
      return { form: "number", q: `${s.g} How many elements of the group fix ${s.one}?`, key: st, why: `${s.orbit}. The group has $${s.N}$ elements, so the stabiliser has $${s.N}/${s.m}=${st}$.`, help: "How many places can it be carried to? Each place takes the same share of the group." }; } },
    possible: { can: "apply", name: "Can it happen?", make: () => {
      const n = pick([12, 15, 18, 20, 21, 24, 28, 30, 35, 36, 40]), yes = rnd() < 0.5;
      const m = yes ? pick(divs(n).filter((d) => d > 1)) : pick(Array.from({ length: n - 2 }, (_, i) => i + 2).filter((d) => n % d));
      const ok = n % m === 0;
      return { form: "choice", q: `Is there a group of order $${n}$ with an action that has an orbit of exactly $${m}$ points?`, opts: yesno, key: ok ? 0 : 1, why: ok ? `$${m}$ divides $${n}$, and that is enough here because we may choose the group: a cyclic group of order $${n}$ turns $${m}$ points in a circle, and $${n / m}$ of its elements fix each of them.` : `The size of an orbit divides the order of the group, and $${m}$ does not divide $${n}$.`, help: "What must be true of the number $|G|/|G\\cdot x|$?" }; } },
    fixed: { can: "apply", name: "Must something stay?", make: () => {
      const n = pick([6, 9, 10, 14, 15, 21, 25, 35]), d = divs(n).filter((x) => x > 1);
      const sums = (t) => { const r = Array(t + 1).fill(null); r[0] = []; for (let i = 1; i <= t; i++) for (const x of d) if (i >= x && r[i - x]) { r[i] = [...r[i - x], x]; break; } return r[t]; };
      const all = Array.from({ length: 22 }, (_, i) => i + 2), want = rnd() < 0.5, fit = all.filter((x) => !!sums(x) !== want), t = pick(fit.length ? fit : all), s = sums(t);
      return { form: "choice", q: `Every action of a group of order $${n}$ on a set of $${t}$ points leaves some point fixed. True?`, opts: tf, key: s ? 1 : 0, why: s ? `Orbits can have $${d.join(",\\ ")}$ points as well as one, and $${t}=${s.join("+")}$. A cyclic group of order $${n}$ can turn ${s.length > 1 ? "circles of these sizes" : "one circle of that size"}, and then nothing stays.` : `An orbit has $1$ point or one of $${d.join(",\\ ")}$. The numbers other than $1$ cannot be added up to $${t}$, so some orbit is a single point.`, help: "The set falls into orbits. Which sizes are allowed, and what do they add up to?" }; } },
    fibre: { can: "apply", name: "Who carries it there?", make: () => {
      const gr = G.groups[pick(["S3", "D4", "A4"])], x = int(0, gr.n - 1), others = G.id(gr.n).filter((i) => i !== x), y = pick(others);
      const key = gr.el.flatMap((g, i) => (g[x] === y ? [i] : [])), stab = gr.el.filter((g) => g[x] === x), h = gr.el[key[0]];
      return { form: "many", wide: 1, q: `These are the elements of $${gr.tex}$, acting on $1,\\dots,${gr.n}$. Mark every one that carries $${x + 1}$ to $${y + 1}$.`, opts: gr.el.map(T), key, why: `${T(h)} is one of them. Every other differs from it by something that fixes $${x + 1}$, so together they are ${T(h)}$\\,G_{${x + 1}}$, with $G_{${x + 1}}=$ ${set(stab)}. That is $${key.length}$ elements, as many as fix $${x + 1}$.`, help: `Find one. Then multiply it, on the right, by the elements that leave $${x + 1}$ where it is.` }; } },
    order: { can: "reconstruct", name: "Put the proof together", make: () => ({ form: "order", q: "Put the lines in an order in which each follows from what stands above it.", lines: "os", key: null, why: "First sort the elements of $G$ by where they send $x$. Then see that every pile is a copy of the stabiliser. Then add. The line that says the piles make up $G$ may stand anywhere between the first and the last.", help: "What must be named before anything can be said about it?" }) },
    where: { can: "explain", name: "Where is it used?", make: () => {
      const [h, key, why] = pick([
        ["$G$ is finite", [4], "Only the last line adds sizes. The piles, and the fact that each is a copy of $G_x$, are there for infinite groups too."],
        ["every element of $G$ has an inverse", [2, 3], "Once to undo $h$, which turns $g\\cdot x=y$ into $h^{-1}g\\in G_x$; and once to cancel $h$, so that different $k$ give different $hk$."],
        ["$X$ is finite", [], "Nowhere. There are as many piles as points in the orbit, and that is at most $|G|$."],
        ["Lagrange's theorem", [], "Nowhere. So Lagrange's theorem may be proved from this formula without going in a circle."],
      ]);
      return { form: "many", lines: "os", none: "No line", q: `Which lines use this: <b>${h}</b>?`, key, why, help: "Cover the statement, and ask of each line whether you could still write it." }; } },
    own: { can: "explain", name: "In your own words", make: () => ({ form: "recall", write: 1, q: "Someone knows what a group is and has just seen the formula. Tell them in three sentences why the group is <i>evenly</i> shared out among the points of the orbit.", key: ["each element goes to one point of the orbit, the one it carries $x$ to", "if one element $h$ reaches a point, the others that reach it are $h$ after something fixing $x$", "that works because $h$ can be undone, so every point gets $|G_x|$ elements"], why: "Sort the group by where $x$ goes. Whoever arrives at $y$ has done “stay at $x$, then one fixed way from $x$ to $y$”. So there are as many ways of arriving at $y$ as there are ways of staying." }) },
  };

  // ── Normal subgroup ─────────────────────────────────────────────────────
  const proper = (n) => G.subgroups(n).filter((H) => H.length > 1 && H.length < G.groups[n].el.length);
  const reason = (gr, H) => {
    const N = gr.el.length, cl = G.classes(gr.el).filter((c) => G.has(H, c[0]));
    return N / H.length === 2 ? `It has half the elements of $${gr.tex}$, and such a subgroup is always normal: on either side, the other coset is everything else.` : `It is made of whole conjugacy classes, of sizes $${cl.map((c) => c.length).join(",\\ ")}$, so no conjugate can leave it.`;
  };
  const nor = {
    recall: { can: "state", name: "From memory", make: () => ({ form: "recall", q: "Say what it means that $H$ is normal in $G$. Then say it in a second way.", key: ["$H$ is a subgroup of $G$", "$ghg^{-1}\\in H$ for every $g$ in $G$ and every $h$ in $H$", "a second form, such as $gH=Hg$ for every $g$ in $G$"], why: "$H$ is normal in $G$ when $ghg^{-1}\\in H$ for all $g\\in G$ and $h\\in H$. Equally: $gH=Hg$ for every $g$; or $H$ is a union of conjugacy classes; or $H$ is the kernel of a homomorphism." }) },
    forms: { can: "state", name: "Does this say the same?", make: () => {
      const [q, t, why] = pick([
        ["$gH=Hg$ for every $g\\in G$", 1, "Multiply by $g^{-1}$ on the right: $gHg^{-1}=H$. The sets agree, though $gh$ and $hg$ need not."],
        ["$gh=hg$ for every $g\\in G$ and $h\\in H$", 0, "This asks for more. $A_3$ is normal in $S_3$, and $(1\\,2)$ does not commute with $(1\\,2\\,3)$."],
        ["$gHg^{-1}\\subseteq H$ for every $g\\in G$", 1, "It is the definition, said of all of $H$ at once. Using it for $g^{-1}$ as well gives equality."],
        ["for every $h\\in H$ there is some $g\\in G$ with $ghg^{-1}\\in H$", 0, "This is true of every subgroup: take $g=e$. The definition says “for every $g$”."],
        ["for all $a,b\\in G$: $ab\\in H$ exactly when $ba\\in H$", 1, "$ba=a^{-1}(ab)a$ is a conjugate of $ab$. And with $a=g$, $b=hg^{-1}$ the condition gives back $ghg^{-1}\\in H$ from $hg^{-1}g=h\\in H$."],
        ["$H$ is a union of conjugacy classes of $G$", 1, "With each element $H$ has all its conjugates, which is the definition."],
        ["$H$ is abelian", 0, "$\\{e,(1\\,2)\\}$ is abelian and is not normal in $S_3$."],
        ["every left coset of $H$ is also a right coset of $H$", 1, "The right coset that $gH$ equals must contain $g$, so it is $Hg$."],
        ["$H$ is the kernel of some homomorphism that starts at $G$", 1, "A kernel is normal; and a normal $H$ is the kernel of $G\\to G/H$."],
        ["$H$ is normal in some normal subgroup of $G$", 0, "In $D_4$, $\\{e,(1\\,3)\\}$ is normal in the four-element group with $(1\\,3)$ and $(2\\,4)$, which is normal in $D_4$. But $(1\\,2\\,3\\,4)$ conjugates $(1\\,3)$ to $(2\\,4)$."],
        ["$gHg^{-1}$ has as many elements as $H$, for every $g\\in G$", 0, "This is true of every subgroup, since conjugation can be undone."],
        ["$gH=Hg$ for at least one $g$ outside $H$", 0, "In $D_4$ the half turn commutes with everything, so $g=(1\\,3)(2\\,4)$ does it for $H=\\{e,(1\\,3)\\}$, which is not normal."],
      ]);
      return { form: "choice", q: `$H$ is a proper subgroup of $G$. Does this say exactly that $H$ is normal?<br><b>${q}</b>`, opts: ["Yes, the same", "No"], key: t ? 0 : 1, why, help: "Test it on $A_3$ in $S_3$, which is normal, and on $\\{e,(1\\,2)\\}$, which is not." }; } },
    is: { can: "recognise", name: "Is it normal?", make: () => {
      const want = rnd() < 0.5, name = pick(["S3", "D4", "D4", "A4", "S4", "S4"]), gr = G.groups[name];
      const some = proper(name).filter((H) => H.length <= 8), H = pick(some.filter((K) => G.isNormal(gr.el, K) === want)), b = G.breaks(gr.el, H);
      return { form: "choice", q: `Is this subgroup normal in $${gr.tex}$?<br>${set(H)}`, opts: yesno, key: b ? 1 : 0, why: b ? `${T(b.g)} carries it outside: ${T(b.g)}$\\,$${T(b.h)}$\\,$${T(b.g)}$^{-1}=$ ${T(b.c)}, which is not in the subgroup.` : reason(gr, H), help: "Conjugating a permutation only renames the points in its cycles. Can you rename your way out of the subgroup, using an element of the group?" }; } },
    near: { can: "recognise", name: "True or false", make: () => {
      const [q, t, why] = pick([
        ["The elements of a normal subgroup commute with everything in the group.", 0, "$A_3$ is normal in $S_3$, and $(1\\,2)$ does not commute with $(1\\,2\\,3)$. Conjugation may move the elements of $H$, but only within $H$."],
        ["The intersection of two normal subgroups is normal.", 1, "A conjugate of an element of both lies in both."],
        ["If $K$ is normal in $H$ and $H$ is normal in $G$, then $K$ is normal in $G$.", 0, "In $D_4$ take $H=\\{e,(1\\,3),(2\\,4),(1\\,3)(2\\,4)\\}$ and $K=\\{e,(1\\,3)\\}$. The quarter turn carries $(1\\,3)$ to $(2\\,4)$."],
        ["If $H\\le K\\le G$ and $H$ is normal in $G$, then $H$ is normal in $K$.", 1, "The condition is asked of fewer elements."],
        ["A subgroup with exactly two left cosets is normal.", 1, "On either side the second coset is everything outside $H$."],
        ["A subgroup with exactly three left cosets is normal.", 0, "$\\{e,(1\\,2)\\}$ in $S_3$."],
        ["If every subgroup of a group is normal, the group is abelian.", 0, "In the quaternion group $\\{\\pm1,\\pm i,\\pm j,\\pm k\\}$ every subgroup is normal, and $ij=-ji$."],
        ["Every subgroup of an abelian group is normal.", 1, "There $ghg^{-1}=h$."],
        ["Any union of conjugacy classes that contains $e$ is a normal subgroup.", 0, "In $S_3$, $e$ and the three transpositions make four elements, and $4$ does not divide $6$. The union must also be a subgroup."],
        ["If $N$ is normal in $G$ and $H$ is a subgroup, then $HN$ is a subgroup.", 1, "Because $hN=Nh$, an $n$ can be moved past an $h$ at the cost of becoming another element of $N$."],
        ["A homomorphism carries a normal subgroup to a normal subgroup of the group it lands in.", 0, "$\\{e,(1\\,2)\\}$ is normal in itself, and its image in $S_3$ is not normal. It is normal in the image of the whole group."],
        ["The preimage of a normal subgroup under a homomorphism is normal.", 1, "$f(ghg^{-1})=f(g)f(h)f(g)^{-1}$ stays in the normal subgroup."],
      ]);
      return { form: "choice", q, opts: tf, key: t ? 0 : 1, why, help: "$S_3$ and $D_4$ settle most claims of this kind." }; } },
    breaks: { can: "apply", name: "Break it", make: () => {
      const name = pick(["S3", "D4", "A4"]), gr = G.groups[name], H = pick(proper(name).filter((K) => !G.isNormal(gr.el, K))), b = G.breaks(gr.el, H);
      return { form: "pair", q: `${set(H)} is not normal in $${gr.tex}$. Show it: choose $h$ in the subgroup and $g$ in the group, so that $ghg^{-1}$ falls outside.`, H, el: gr.el, key: [H.findIndex((x) => G.same(x, b.h)), gr.el.findIndex((x) => G.same(x, b.g))], why: `One pair is enough. For example ${T(b.g)}$\\,$${T(b.h)}$\\,$${T(b.g)}$^{-1}=$ ${T(b.c)}. Conjugating by $g$ writes $g(i)$ in place of $i$ in every cycle.`, help: "$h=e$ never works, and neither does a $g$ from the subgroup. Choose a $g$ that moves a point of $h$ to a point $h$ treats differently." }; } },
    right: { can: "apply", name: "The other side", make: () => {
      const name = pick(["S3", "D4", "D4", "A4"]), gr = G.groups[name], H = pick(proper(name).filter((K) => K.length <= 4)), g = pick(gr.el.filter((x) => !G.has(H, x)));
      const R = G.right(H, g), L = G.left(g, H), eq = G.sameSet(L, R);
      return { form: "many", wide: 1, q: `$H=$ ${set(H)} in $${gr.tex}$, and $g=$ ${T(g)}. The left coset is $gH=$ ${set(L)}. Mark the elements of $Hg$. (In $ab$, $b$ acts first.)`, opts: gr.el.map(T), key: gr.el.flatMap((x, i) => (G.has(R, x) ? [i] : [])), why: `$Hg=$ ${set(R)}. ${eq ? (G.isNormal(gr.el, H) ? "The two sides agree, as they must, because $H$ is normal." : "The two sides agree for this $g$. They do not for every $g$, and $H$ is not normal.") : "The two sides differ, so $H$ is not normal."}`, help: "Multiply each $h$ by $g$, with $g$ acting first. One of the answers is $g$ itself." }; } },
    sizes: { can: "apply", name: "Read it off the classes", make: () => {
      const [tx, c] = pick([["S_3", [1, 2, 3]], ["A_4", [1, 3, 4, 4]], ["S_4", [1, 3, 6, 6, 8]], ["A_5", [1, 12, 12, 15, 20]], ["D_5", [1, 2, 2, 5]], ["D_4", [1, 1, 2, 2, 2]]]);
      const N = c.reduce((a, b) => a + b), sums = new Set(); for (let m = 0; m < 1 << (c.length - 1); m++) sums.add(1 + c.slice(1).reduce((s, x, i) => s + ((m >> i) & 1 ? x : 0), 0));
      const ok = [...sums].filter((s) => N % s === 0), opts = divs(N);
      return { form: "many", wide: 1, q: `The conjugacy classes of $${tx}$ have $${c.join(",\\ ")}$ elements. Which orders does this leave open for a normal subgroup?`, opts: opts.map((o) => `$${o}$`), key: opts.flatMap((o, i) => (ok.includes(o) ? [i] : [])), why: `A normal subgroup is a union of classes, one of them $\\{e\\}$, and its order divides $${N}$. The sums that do both are $${ok.sort((a, b) => a - b).join(",\\ ")}$.${tx === "A_5" ? " So $A_5$ is simple." : ""}`, help: "Start from $1$, add class sizes, and keep the sums that divide the order of the group." }; } },
    order: { can: "reconstruct", name: "Put the proof together", make: () => ({ form: "order", q: "A subgroup $H$ of $G$ with exactly two left cosets is normal. Put the lines in an order in which each follows from what stands above it.", lines: "nor", key: null, why: "Both sides are cut into two pieces, and one piece is $H$ each time. So the other piece is the same set, everything outside $H$. The case $g\\in H$ needs none of this and may stand anywhere before the end.", help: "What do left and right have in common, before any particular $g$ is chosen?" }) },
    still: { can: "explain", name: "What survives?", make: () => ({ form: "many", lines: "nor", none: "No line", q: "Now take $H=\\{e,(1\\,2)\\}$ in $S_3$, which has <b>three</b> left cosets. Which lines are still true?", key: [3], why: "What lies outside $H$ is now two cosets and not one, so knowing it no longer says which coset $gH$ is. That $gH=H=Hg$ for $g$ in $H$ is true of every subgroup.", help: "Read each line as a claim about these six permutations, and check it." }) },
    own: { can: "explain", name: "In your own words", make: () => ({ form: "recall", write: 1, q: "Why does one want $gH=Hg$, when one tries to multiply two cosets? Two or three sentences.", key: ["the product should be $(aH)(bH)=abH$, whichever elements stand for the cosets", "in $a\\,h\\,b\\,h'$ the $h$ stands between $a$ and $b$ and is in the way", "$hb=bh''$ moves it to the right, and this is what $Hb=bH$ allows"], why: "To read $ahbh'$ as an element of $abH$, the $h$ must pass $b$. It need not come out unchanged. It is enough that it comes out as some element of $H$, and that is $Hb=bH$." }) },
  };

  const LINES = {
    os: { text: ["For each $y$ in the orbit, let $T_y=\\{g\\in G: g\\cdot x=y\\}$.", "Each $g$ lies in exactly one of these, $T_{g\\cdot x}$, so the $T_y$ cut $G$ into pieces.", "Choose $h$ with $h\\cdot x=y$. Then $g\\cdot x=y$ exactly when $h^{-1}g$ fixes $x$, so $T_y=hG_x$.", "Multiplying by $h$ matches $G_x$ with $hG_x$, one to one. So $|T_y|=|G_x|$ for every $y$.", "Add up the pieces: $|G|=|G\\cdot x|\\,|G_x|$."], after: [[], [0], [0], [2], [1, 3]] },
    nor: { text: ["$H$ has two left cosets, and so also two right cosets.", "$H$ is one of the left cosets, so the other is everything outside $H$.", "$H$ is one of the right cosets, so the other is everything outside $H$.", "If $g\\in H$, then $gH=H=Hg$.", "If $g\\notin H$, then $gH$ and $Hg$ are both everything outside $H$.", "So $gH=Hg$ for every $g$, and $H$ is normal."], after: [[], [0], [0], [], [1, 2], [3, 4]] },
  };

  // ── Above one page: nothing says which fact is needed ───────────────────
  const FACTS = ["Cosets of one subgroup have equal size", "An orbit times its stabiliser is the group", "The size of a product of two subgroups", "The number of orbits is the average number of fixed points", "What is given does not settle it"];
  const isPrime = (p) => p > 1 && divs(p).length === 2;
  const mixed = [
    () => { const i = int(2, 6), a = int(2, 7), b = int(2, 7); return { q: `Two subgroups have $${i * a}$ and $${i * b}$ elements, and share exactly $${i}$. How many different elements can be written as one from the first times one from the second?`, key: i * a * b, tool: 2, why: `$${i * a}\\cdot${i * b}$ products, and each element comes up $${i}$ times: $${i * a * b}$.` }; },
    () => { const p = pick([3, 5, 7]), k = int(2, 4), v = (k ** p + (p - 1) * k) / p; return { q: `Beads in ${k} colours are strung on a ring, ${p} to a ring. Rings that differ by a turn are the same, and turning over is not allowed. How many are there?`, key: v, tool: 3, why: `The turn by nothing fixes all $${k}^{${p}}$ colourings and each of the other $${p - 1}$ turns fixes only the $${k}$ of one colour. The average is $(${k ** p}+${p - 1}\\cdot${k})/${p}=${v}$.` }; },
    () => { const [s, N, w, m] = pick([["cube", 24, "edge", 12], ["cube", 24, "face", 6], ["cube", 24, "long diagonal", 4], ["regular dodecahedron", 60, "corner", 20], ["regular dodecahedron", 60, "face", 12], ["regular tetrahedron", 12, "edge", 6]]); return { q: `A ${s} has ${m} ${w}s, and turning it can bring any of them to where any other was. It can be put back into its place in ${N} ways. In how many of these is a given ${w} where it was?`, key: N / m, tool: 1, why: `The ${N} turns are shared out evenly among the ${m} places: $${N}/${m}=${N / m}$.` }; },
    () => { const n = int(4, 7), full = rnd() < 0.5; return full ? { q: `How many permutations of $1,\\dots,${n}$ commute with the cycle $(${G.id(n).map((i) => i + 1).join("\\,")})$?`, key: n, tool: 1, why: `To commute with it is to fix it under conjugation. Its conjugates are all $${fact(n - 1)}$ cycles of length $${n}$, so $${fact(n)}/${fact(n - 1)}=${n}$: its own powers and nothing else.` } : { q: `How many permutations of $1,\\dots,${n}$ commute with $(1\\,2)$?`, key: 2 * fact(n - 2), tool: 1, why: `To commute with it is to fix it under conjugation. Its conjugates are the $${choose(n, 2)}$ transpositions, so $${fact(n)}/${choose(n, 2)}=${2 * fact(n - 2)}$.` }; },
    () => { const h = int(3, 9), c = int(3, 12); return { q: `$H$ has $${h}$ elements and lies in a group $G$ with $${h * c}$. As $g$ runs through $G$, how many different sets $gH$ appear?`, key: c, tool: 0, why: `They do not overlap, each has $${h}$ elements, and together they are $G$: $${h * c}/${h}=${c}$.` }; },
    () => ({ q: "A group has $12$ elements. How many of its subgroups have $6$ elements?", key: null, tool: 4, why: "$A_4$ has none, the cyclic group has one, and $S_3\\times C_2$ has three. That $6$ divides $12$ allows such a subgroup and does not promise one." }),
    () => { const n = pick([6, 10, 12]), t = int(5, 9); return { q: `A group of order $${n}$ acts on a set of $${t}$ points. How many orbits are there?`, key: null, tool: 4, why: `If nothing moves there are $${t}$ orbits. If the group swaps two points and leaves the rest there are $${t - 1}$, and a cyclic group of order $${n}$ can do that. One has to know what the elements fix.` }; },
    () => { const k = int(2, 4), v = (k ** 6 + 3 * k ** 4 + 12 * k ** 3 + 8 * k ** 2) / 24; return { q: `The faces of a cube are painted, each in one of ${k} colours. Two cubes are the same if one can be turned to look like the other. How many different cubes are there?`, key: v, tool: 3, why: `Among the $24$ rotations, $1$ fixes $${k}^6$ paintings, $3$ half turns about faces fix $${k}^4$, $6$ quarter turns and $6$ half turns about edges fix $${k}^3$, and $8$ about corners fix $${k}^2$. The average is $${v}$.` }; },
  ];
  // Maps whose fibres are counted here, so the key is a computation.
  const count = (dom, f) => { const m = new Map(); for (const x of dom) { const y = f(x); m.set(y, (m.get(y) || 0) + 1); } return [...m.values()].sort((a, b) => a - b); };
  const prod = (A, B) => A.flatMap((a) => B.map((b) => [a, b]));
  const S3 = G.groups.S3.el, S4 = G.groups.S4.el, A3 = S3.filter((g) => G.cycles(g).every((c) => c.length === 3)), Z = (n) => G.id(n);
  const gcd = (a, b) => (b ? gcd(b, a % b) : a), sign = (g) => G.cycles(g).reduce((s, c) => s * (c.length % 2 ? 1 : -1), 1);
  const col = prod(Z(2), prod(Z(2), prod(Z(2), Z(2)))).map((c) => c.flat(3)), turn = (c, r) => c.map((_, i) => c[(i + r) % 4]);
  const maps = [
    ["a pair of elements of $A_3$, to their product", count(prod(A3, A3), ([a, b]) => G.key(G.mul(a, b))), "$A_3$ acts on the pairs by $(hx,\\,x^{-1}k)$"],
    ["a pair from the subset $\\{e,(1\\,2),(1\\,3)\\}$ of $S_3$, to its product", count(prod(["", "(1 2)", "(1 3)"], ["", "(1 2)", "(1 3)"]), ([a, b]) => G.key(G.mul(G.perm(a, 3), G.perm(b, 3)))), "a subset that is not a subgroup has nothing to move the pairs with"],
    ["a permutation of $1,2,3,4$, to where it sends $1$", count(S4, (g) => g[0]), "the stabiliser of $1$ moves each fibre"],
    ["a permutation of $1,2,3,4$, to its sign", count(S4, sign), "the kernel, $A_4$, moves each fibre"],
    ["an element of $S_3$, to its conjugacy class", count(S3, (g) => S3.map((x) => G.key(G.conj(x, g))).sort()[0]), "classes are orbits, and orbits differ in size"],
    ["a colouring of the corners of a square in two colours, to its class under rotation", count(col, (c) => Z(4).map((r) => turn(c, r).join("")).sort()[0]), "a point here is a whole orbit, and orbits differ in size"],
    ["an invertible number modulo $15$, to its square", count(Z(15).filter((x) => gcd(x, 15) === 1), (x) => (x * x) % 15), "squaring is a homomorphism of the invertible numbers, and its kernel moves each fibre"],
    ["any number modulo $15$, to its square", count(Z(15), (x) => (x * x) % 15), "with $0$, $3$ and $5$ among them the numbers are not a group under multiplication"],
    ["a vector $(x,y,z)$ with entries modulo $2$, to $(x+y,\\,y+z)$", count(prod(Z(2), prod(Z(2), Z(2))), ([x, [y, z]]) => [(x + y) % 2, (y + z) % 2].join("")), "the kernel moves each fibre"],
    ["two numbers modulo $6$, to their product", count(prod(Z(6), Z(6)), ([x, y]) => (x * y) % 6), "this is not a homomorphism from the pairs under addition, and zero is reached far too often"],
    ["two numbers modulo $6$, to their sum", count(prod(Z(6), Z(6)), ([x, y]) => (x + y) % 6), "addition is a homomorphism, and the pairs $(t,-t)$ move each fibre"],
    ["two throws of a die, to the total", count(prod(Z(6), Z(6)), ([x, y]) => x + y + 2), "there is one way to throw two and six ways to throw seven"],
    ["an element of $S_3$, to its square", count(S3, (g) => G.key(G.mul(g, g))), "squaring is not a homomorphism when the group is not abelian"],
  ];
  const above = {
    choose: { can: "select", name: "Which fact does it need?", make: () => { const m = pick(mixed)(); return { form: "tool", ...m, facts: FACTS, help: "Which things are being shared out here, and is the sharing even?" }; } },
    fibres: { can: "connect", name: "Evenly shared or not?", make: () => {
      let s; do s = mix(maps).slice(0, 5); while (![2, 3].includes(s.filter((m) => m[1].every((x) => x === m[1][0])).length));
      const even = (m) => m[1].every((x) => x === m[1][0]);
      return { form: "many", rows: 1, q: "Each line sends some things to others. Mark those where everything that is reached is reached the <b>same number of times</b>.", opts: s.map((m) => m[0]), key: s.flatMap((m, i) => (even(m) ? [i] : [])), why: `<ul>${s.map((m) => `<li><b>${even(m) ? `Even, ${m[1][0]} each` : `Uneven: ${m[1].join(", ")}`}.</b> ${m[0][0].toUpperCase() + m[0].slice(1)}: ${m[2]}.</li>`).join("")}</ul>`, help: "Is there a group that moves the things over one point about, and leaves none out?" }; } },
  };

  function right(d, a) {
    if (d.form === "number") return Number(a) === d.key;
    if (d.form === "choice") return a === d.key;
    if (d.form === "many") return a.length === d.key.length && a.every((x) => d.key.includes(x));
    if (d.form === "order") return a.every((x, i) => LINES[d.lines].after[x].every((y) => a.indexOf(y) < i));
    if (d.form === "pair") return !G.has(d.H, G.conj(d.el[a[1]], d.H[a[0]]));
    if (d.form === "tool") return d.key === null ? a === null : a !== null && Number(a) === d.key;
    return a;
  }
  return { sets: { os, nor, above }, LINES, FACTS, maps, mixed, right, mix, seed: (f) => (rnd = f), isPrime };
})();
if (typeof module !== "undefined") module.exports = DRILLS;
