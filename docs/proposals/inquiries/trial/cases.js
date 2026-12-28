// The table: "How many groups have a given number of elements?" The reader fills in the table of a group, and the page writes down the proof.
import { cases as split, copy, full, renaming, start, step } from "./engine.js";
import { calm, el, foot, inline, ledger, md, say, store, tex } from "./kit.js";

const N = ["e", "a", "b", "c", "d", "f", "g"];
const COL = ["#f3efe6", "#ffb545", "#ff7a59", "#5cc8e8", "#8fd694", "#d6a2e8", "#f7e06a"];
const name = (T) => {
  const n = T.length, order = (x) => { let k = 1, y = x; while (y) { y = T[y][x]; k++; } return k; };
  const top = Math.max(...T.map((_, x) => order(x)));
  if (top === n) return [`C_${n}`, "the turns of a wheel with $" + n + "$ positions"];
  return n === 4 ? ["C_2 \\times C_2", "two switches, each of them on or off"] : ["S_3", "the six ways to exchange three things"];
};
const cloth = (T, s) => `<span class="cloth" style="grid-template-columns:repeat(${T.length},auto);${s ? `--s:${s}px` : ""}">${T.flat().map((v) => `<i style="background:${COL[v]}"></i>`).join("")}</span>`;

export function cases(page) {
  const known = store.get("groups", {});
  const found = ledger("cases", [
    ["four", "How many groups have four elements?", "Two. In one of them some element has a square other than $e$, and in the other one none."],
    ["five", "And five?", "One, the turns of a wheel."],
    ["six", "And six?", "Two, the turns of a wheel and the exchanges of three things. The second is the smallest group in which $xy$ and $yx$ may differ."],
    ["tool", "What does a theorem do for a proof?", "It is work that somebody has done before. Without it the order $6$ takes many cases. With Cauchy's theorem it takes a handful, and with good choices only two, one for each group."],
    ["pq", "Why is there one group of order $15$, and two of order $21$?", "Because $3$ does not divide $5 - 1$, and it does divide $7 - 1$."],
  ]);
  const root = el(`<article class="cs">
    <header class="cs__head"><h1>Fill in the table</h1><div>${md("How many groups have a given number of elements? For small numbers one can find out with a pencil. **Choose an empty place. Whatever follows from your choice is filled in, and the reasons are written down on the right. At the end you have a proof, and it is yours.**")}</div></header>
    <div class="cs__orders" aria-label="Number of elements"></div>
    <div class="cs__work"><div class="cs__left"><div class="cs__table"></div><div class="cs__do" aria-live="polite"></div></div><div class="cs__paper" tabindex="0" aria-label="Your proof"></div></div>
    <section class="cs__wide cs__tool"></section><section class="cs__wide cs__more"></section><section class="cs__wide cs__census"></section></article>`);
  page.append(root);
  const $ = (s) => root.querySelector(s);
  const orders = $(".cs__orders"), table = $(".cs__table"), todo = $(".cs__do"), paper = $(".cs__paper");
  let S, dead = false, turn = 0;

  /** A node of the proof: the table when it begins, what was written, and its cases. */
  const node = (T, up = null, label = "") => ({ T, up, label, lines: [], kids: [], rest: [], end: null });
  function begin(n, tool = false) {
    turn++;
    const T = start(n);
    S = { n, tool, root: null, at: null, groups: [], leaves: 0, last: null, over: false, auto: false };
    const r = node(T);
    if (tool) {
      if (n === 6) {
        T[1][1] = 2; T[1][2] = 0; T[3][3] = 0;
        r.lines.push(["say", "By Cauchy's theorem there is an element of order $3$. Call it $a$, and call its square $b$. So $aa = b$ and $ab = e$."], ["say", "There is also an element of order $2$. It is none of $e$, $a$, $b$. Call it $c$. So $cc = e$."]);
      } else if (n === 4) {
        T[1][1] = 0;
        r.lines.push(["say", "By Cauchy's theorem there is an element of order $2$. Call it $a$. So $aa = e$."]);
      } else {
        for (let i = 1; i < n; i++) for (let j = 1; j < n; j++) if (i === 1 || j === 1) T[i][j] = (i + j) % n;
        r.lines.push(["say", `By Cauchy's theorem there is an element of order $${n}$. Call it $a$, and call its powers $a, ${N.slice(2, n).join(", ")}, e$, one after the other.`]);
      }
    }
    S.root = S.at = r;
    head();
    follow();
  }
  const head = () => {
    orders.innerHTML = `<span>Elements:</span>${[2, 3, 4, 5, 6, 7].map((n) => `<button type="button" data-n="${n}" aria-pressed="${n === S.n}">${n}</button>`).join("")}${S.tool ? '<span class="cs__with">with Cauchy’s theorem</span>' : ""}`;
    orders.querySelectorAll("button").forEach((b) => b.addEventListener("click", () => begin(+b.dataset.n)));
  };
  const p = (i, j) => `${N[i]}${N[j]}`;
  const wait = (ms) => new Promise((r) => setTimeout(r, calm() ? 0 : ms));
  /** Fills in what is forced. Then the reader chooses, or the case is closed. */
  async function follow() {
    const me = turn, at = S.at;
    S.busy = true;
    draw();
    for (let k = 0; ; k++) {
      const s = step(at.T);
      if (!s) break;
      if (s.bad || s.clash) {
        close(at, s);
        break;
      }
      at.T[s.i][s.j] = s.v;
      S.last = [s.i, s.j];
      at.lines.push(["step", s]);
      if (!S.auto || k % 6 === 0) {
        draw();
        await wait(S.auto ? 12 : k < 5 ? 210 : 70);
        if (dead || me !== turn) return;
      }
    }
    if (!at.end && full(at.T)) done(at);
    S.busy = false;
    S.last = null;
    draw();
    if (S.auto) {
      await wait(20);
      if (!dead && me === turn && S.auto) pilot();
    }
  }
  function close(at, s) {
    S.leaves++;
    const line = s.why === "brackets" ? `$(${p(s.x, s.y)})${N[s.z]} = ${p(s.u, s.z)}$ and $${N[s.x]}(${p(s.y, s.z)}) = ${p(s.x, s.v)}$ must be the same. ${s.bad ? `But the table says $${N[s.l]}$ and $${N[s.r]}$.` : `So $${p(s.i, s.j)}$ would be $${N[s.v]}$, and that stands in its row or column already.`}` : s.why === "none" ? `Nothing is left for $${p(s.i, s.j)}$.` : `In ${s.line} $${N[s.i]}$ there is no place left for $${N[s.v]}$.`;
    at.end = { bad: true, line, cells: s.why === "brackets" ? [[s.u, s.z], [s.x, s.v]] : s.why === "none" ? [[s.i, s.j]] : [] };
  }
  function done(at) {
    S.leaves++;
    const [t, what] = name(at.T);
    for (const g of S.groups) {
      const r = renaming(at.T, g.T);
      if (r) {
        const moved = r.map((x, i) => [i, x]).filter(([i, x]) => i !== x);
        at.end = { line: `The table is full. It is $${t}$ again, ${moved.length ? `if one writes ${moved.map(([i, x]) => `$${N[x]}$ for $${N[i]}$`).join(", ")}` : "with the same names"}.` };
        return;
      }
    }
    S.groups.push({ T: at.T, t });
    at.end = { line: `The table is full, and all brackets agree. A group: $${t}$, ${what}.`, T: at.T };
  }
  /** After a closed case: the next one that is open, nearest first. */
  function next() {
    let q = S.at;
    while (q && !q.rest.length) q = q.up;
    if (!q) return finish();
    enter(q);
  }
  function enter(q) {
    const [v, i, j, no] = q.rest.shift();
    const T = copy(q.T);
    T[i][j] = v[0];
    const k = node(T, q, `**Case ${no}.** $${p(i, j)} = ${N[v[0]]}$.${v.length > 1 ? ` (With $${v.slice(1).map((x) => N[x]).join("$ or $")}$ only the names are others.)` : ""}`);
    q.kids.push(k);
    S.at = k;
    S.pick = [i, j];
    follow();
  }
  function choose(i, j) {
    if (S.busy || S.over || S.at.end) return;
    const at = S.at, cs = split(at.T, i, j);
    if (cs.length === 1) {
      const v = cs[0];
      at.lines.push(["say", `Look at $${p(i, j)}$. It is one of $${v.map((x) => N[x]).join(", ")}$, and so far these differ only in their names. Let it be $${N[v[0]]}$.`]);
      at.T[i][j] = v[0];
      S.pick = [i, j];
      follow();
      return;
    }
    const no = at.up ? at.label.match(/Case ([\d.]+)\./)[1] + "." : "";
    at.lines.push(["say", `Look at $${p(i, j)}$. There are ${["", "", "two", "three", "four", "five", "six"][cs.length]} cases.`]);
    at.rest = cs.map((v, k) => [v, i, j, `${no}${k + 1}`]);
    enter(at);
  }
  function finish() {
    S.over = true;
    S.auto = false;
    known[S.n] = S.groups.map((g) => g.T);
    store.set("groups", known);
    const best = store.get(`cases:${S.n}`, 1e9);
    if (!S.tool && S.leaves < best) store.set(`cases:${S.n}`, S.leaves);
    if (S.n === 4) found.find("four");
    if (S.n === 5) found.find("five");
    if (S.n === 6) found.find("six");
    if (S.tool) found.find("tool");
    draw();
    census();
    tool();
  }
  /** The page chooses: the place after which the fewest places stay open. */
  function pilot() {
    if (S.over) return;
    if (S.at.end) return next();
    const T = S.at.T;
    let best = null;
    for (let i = 1; i < S.n; i++)
      for (let j = 1; j < S.n; j++) {
        if (T[i][j] >= 0) continue;
        let cost = 0;
        for (const v of split(T, i, j)) {
          const U = copy(T);
          U[i][j] = v[0];
          for (;;) {
            const s = step(U);
            if (!s) { cost += 1 + U.flat().filter((x) => x < 0).length / 5; break; }
            if (s.bad || s.clash) { cost += 0.1; break; }
            U[s.i][s.j] = s.v;
          }
        }
        if (!best || cost < best[0]) best = [cost, i, j];
      }
    choose(best[1], best[2]);
  }

  /* What one sees. */
  const reason = (s) =>
    s.why === "brackets"
      ? s.side === "right"
        ? `$${p(s.i, s.j)} = ${N[s.x]}(${p(s.y, s.z)}) = (${p(s.x, s.y)})${N[s.z]} = ${p(s.u, s.z)} = ${N[s.v]}$.`
        : `$${p(s.i, s.j)} = (${p(s.x, s.y)})${N[s.z]} = ${N[s.x]}(${p(s.y, s.z)}) = ${p(s.x, s.w)} = ${N[s.v]}$.`
      : `In ${s.line} $${N[s.line === "row" ? s.i : s.j]}$ there is room for $${N[s.v]}$ only at $${p(s.i, s.j)}$.`;
  function write(q) {
    const out = [];
    let run = [];
    const flush = () => {
      if (run.length) out.push(`<p>${inline(`Nothing else is left for ${run.map((s) => `$${p(s.i, s.j)} = ${N[s.v]}$`).join(", ")}.`)}</p>`);
      run = [];
    };
    for (const [k, s] of q.lines) {
      if (k === "step" && s.why === "left") run.push(s);
      else {
        flush();
        out.push(`<p>${inline(k === "say" ? s : reason(s))}</p>`);
      }
    }
    flush();
    for (const c of q.kids) out.push(`<div class="case ${c === S.at && !S.over ? "case--now" : ""}"><p>${inline(c.label)}</p>${write(c)}</div>`);
    if (q.end) out.push(`<p class="case__end ${q.end.bad ? "case__no" : ""}">${q.end.T ? cloth(q.end.T) : ""}${inline(q.end.line)}${q.end.bad ? " This cannot be." : ""}</p>`);
    return out.join("");
  }
  const word = (k) => ["no groups", "one group", "two groups"][k];
  function draw() {
    const { at, n } = S, open = !S.busy && !at.end && !S.over;
    table.style.gridTemplateColumns = `repeat(${n + 1},minmax(0,1fr))`;
    const cell = (i, j) => {
      const v = at.T[i][j], is = (q) => q && q[0] === i && q[1] === j;
      if (v < 0) return `<button type="button" class="blank ${at.end?.cells?.some(is) ? "clash" : ""}" data-i="${i}" data-j="${j}" ${open ? "" : "disabled"} aria-label="${p(i, j)}, empty"></button>`;
      return `<span style="background:${COL[v]}" class="${is(S.last) ? "new" : ""} ${is(S.pick) ? "chosen" : ""} ${at.end?.cells?.some(is) ? "clash" : ""}">${N[v]}</span>`;
    };
    const top = `<span class="headc"></span>${N.slice(0, n).map((x, i) => `<span class="headc" style="--k:${COL[i]}">${x}</span>`).join("")}`;
    table.innerHTML = top + N.slice(0, n).map((x, i) => `<span class="headc" style="--k:${COL[i]}">${x}</span>${N.slice(0, n).map((_, j) => cell(i, j)).join("")}`).join("");
    table.querySelectorAll("button").forEach((b) => b.addEventListener("click", () => choose(+b.dataset.i, +b.dataset.j)));
    paper.innerHTML = `<h2>The groups with ${n} elements</h2><p>${inline(`Call the elements $${N.slice(0, n).join(", ")}$, with $e$ the one that changes nothing. In a row or a column no element stands twice, because one can divide. And $(xy)z = x(yz)$ for all $x, y, z$.`)}</p>${write(S.root)}${S.over ? `<p class="qed">${inline(`**So there ${S.groups.length === 1 ? "is exactly one group" : `are exactly ${word(S.groups.length)}`} with $${n}$ elements**, up to the names: $${S.groups.map((g) => g.t).join("$ and $")}$. $\\blacksquare$`)}</p>` : ""}`;
    const now = paper.querySelector(".case--now > :last-child") ?? paper.lastElementChild;
    if (innerWidth >= 900) paper.scrollTop = S.over ? paper.scrollHeight : now.offsetTop + now.offsetHeight - paper.clientHeight + 70;
    act();
  }
  const button = (label, f, cls = "") => {
    const b = el(`<button type="button" class="${cls}">${label}</button>`);
    b.addEventListener("click", f);
    return b;
  };
  function act() {
    const row = el('<div class="buttons"></div>');
    todo.replaceChildren();
    if (S.over) {
      const best = store.get(`cases:${S.n}`, S.leaves), m = S.leaves;
      todo.append(el(`<div>${md(`The proof is complete. It has **${m === 1 ? "one case" : `${m} cases`}**. ${S.tool ? "" : m === 1 ? "" : `Which places you choose decides how long it becomes.${best < m ? ` You have done it with ${best}.` : " Can you find a shorter one?"}`}`)}</div>`));
      if (S.n > 3 && !S.tool) row.append(button("Look for a shorter one", () => begin(S.n)));
      if (S.n < 7) row.append(button(`Go on to ${S.n + 1} elements`, () => begin(S.n + 1), "go"));
      if (S.n >= 5 && !S.tool) row.append(button("Borrow a theorem", () => begin(S.n, true)));
      todo.append(row);
      return;
    }
    if (S.busy && !S.auto) return;
    if (S.auto) {
      todo.append(el(`<p>Case ${S.leaves + 1}. The page is choosing.</p>`));
      row.append(button("Let me choose again", () => { S.auto = false; draw(); }));
      todo.append(row);
      return;
    }
    if (S.at.end) {
      todo.append(el(`<p>${S.at.end.bad ? "This case is closed: it leads to a contradiction." : "This case is closed: it leads to a group."}</p>`));
      let q = S.at;
      while (q && !q.rest.length) q = q.up;
      row.append(button(q ? "The next case" : "Finish the proof", next, "go"));
    } else {
      todo.append(el(`<p>${S.root.kids.length || S.root.lines.some(([k]) => k === "say") ? "Nothing more is forced. Choose another empty place." : "Choose an empty place. It is not a guess: every value that could stand there becomes a case."}</p>`));
      if (S.n >= 6) row.append(button("Let the page choose from here", () => { S.auto = true; pilot(); }));
    }
    todo.append(row);
  }

  /* A theorem as saved work. */
  function tool() {
    const box = $(".cs__tool");
    if (box.childElementCount || !(known[5] || known[6])) return;
    box.append(
      el("<h2>What a theorem is good for</h2>"),
      el(`<div>${md("With five elements the proof was still short. With six it takes many cases, most of them for nothing. The table does not know where to begin. **You do, if you may name the elements cleverly.**\n\n*Cauchy's theorem.* If a prime number $p$ divides the number of elements, some element has the order $p$: its powers are back at $e$ after exactly $p$ steps.\n\nSo with six elements one may begin with an $a$ of order $3$ and a $c$ of order $2$.")}</div>`),
    );
    const row = el('<div class="buttons"></div>');
    row.append(button("Six elements, with Cauchy", () => { begin(6, true); root.scrollIntoView({ behavior: calm() ? "auto" : "smooth" }); }), button("Seven, with Cauchy", () => { begin(7, true); root.scrollIntoView({ behavior: calm() ? "auto" : "smooth" }); }));
    box.append(
      row,
      say(
        "cauchy",
        "Why is there such an element? Try $p = 3$. Look at all triples $(x, y, z)$ with $xyz = e$, and turn each of them round: $(y, z, x)$.",
        "In a group with $n$ elements there are $n^2$ such triples, for $x$ and $y$ are free and $z$ is then decided. If $xyz = e$, then $yzx = x^{-1}(xyz)x = e$, so turning round leads to such a triple again. A triple that changes comes with two others. Those that do not change are $(x, x, x)$ with $x^3 = e$. So the number of these has the same remainder by $3$ as $n^2$. If $3$ divides $n$, it is a multiple of $3$. It is not $0$, because $(e, e, e)$ is one of them. So there are at least two more. $\\blacksquare$\n\nThe same proof works for every prime $p$. [A ring of beads tells more about it.](R:dev.grp.actions.cauchy.rotating-tuples)",
      ),
    );
  }

  /* Two primes: the table is no longer needed. */
  function more() {
    const box = $(".cs__more"), Q = { p: 3, q: 7, t: 2 };
    box.append(
      el("<h2>Fifteen and twenty-one</h2>"),
      el(`<div>${md("Nobody fills in a table with $225$ places. But the last proof can be carried on. Let $p < q$ be primes, and let the group have $pq$ elements. By Cauchy there is an $a$ of order $q$ and a $c$ of order $p$.\n\n*The powers of $a$ are the only subgroup with $q$ elements.* If there were another one, the two would share only $e$, and then the products of an element of the one with one of the other would be $q \\cdot q > pq$ different elements. So $c\\,a\\,c^{-1}$ is again a power of $a$, say $a^t$. **The whole table is known as soon as one knows $t$**, because $ca = a^tc$ lets one move every $c$ to the right.\n\nWhich $t$ are possible? Do it $p$ times. Then $c^p = e$ has done nothing, and $a$ has become $a^{t^p}$. So $t^p$ must leave the remainder $1$ on division by $q$.")}</div>`),
      el('<div class="cs__pq"><div><div class="buttons cs__pairs"></div><p class="cs__ask"></p><div class="ts"></div><p class="cs__ans" aria-live="polite"></p></div><canvas width="600" height="600" role="img" aria-label="The table of the group as a woven cloth"></canvas></div>'),
      say(
        "pq",
        "For $21$ there are three possible $t$, namely $1$, $2$ and $4$. Why are there not three groups, but two?",
        "Take $c^2$ in the place of $c$. It has the order $3$, too, and it turns $a$ into $a^{t^2}$. So $t = 2$ and $t = 4$ belong to one group in which somebody has chosen another $c$. With $t = 1$ everything commutes, and one gets the turns of a wheel with $21$ positions.\n\nIn general: if $p$ does not divide $q - 1$, only $t = 1$ is possible. For the $t$ from $1$ to $q - 1$ form a group with $q - 1$ elements under multiplication, and an element of order $p$ needs $p$ to divide this number. If $p$ divides $q - 1$, Cauchy's theorem gives a $t$ of order $p$ in that group. Its $p$ powers are all the solutions, because $x^p - 1$ has at most $p$ roots among the remainders by $q$. So all $t$ but $1$ are powers of one another, and they give the same group. That each such $t$ does give a group, one sees from the maps $x \\mapsto t^jx + i$ of the remainders by $q$. $\\blacksquare$",
        { label: "Compare" },
      ),
    );
    // One colour for each power of c, from dark to light along the powers of a.
    const FAMILY = [[255, 181, 69], [92, 200, 232], [255, 122, 89], [143, 214, 148], [214, 162, 232]], NIGHT = [20, 33, 61];
    const shade = (v, w) => `rgb(${FAMILY[v].map((x, i) => Math.round(NIGHT[i] + (x - NIGHT[i]) * (0.28 + 0.72 * w))).join()})`;
    const pow = (t, k, q) => { let r = 1; for (let i = 0; i < k; i++) r = (r * t) % q; return r; };
    const show = () => {
      const { p: P, q, t } = Q, pairs = box.querySelector(".cs__pairs"), ts = box.querySelector(".ts");
      pairs.replaceChildren(...[[3, 5], [3, 7], [2, 11], [3, 11], [3, 13], [5, 11]].map(([x, y]) => { const b = button(`${x * y}`, () => { Object.assign(Q, { p: x, q: y, t: 1 }); show(); found.find("pq"); }); b.setAttribute("aria-pressed", x === P && y === q); return b; }));
      box.querySelector(".cs__ask").innerHTML = inline(`$${P * q} = ${P} \\cdot ${q}$. The remainders of $t^${P}$ on division by $${q}$:`);
      const good = [];
      ts.replaceChildren(...Array.from({ length: q - 1 }, (_, i) => {
        const u = i + 1, r = pow(u, P, q);
        if (r === 1) good.push(u);
        const b = button(`${tex(`${u}^${P}`)}<br>${r}`, () => { Q.t = u; show(); }, r === 1 ? "yes" : "");
        b.disabled = r !== 1;
        b.setAttribute("aria-pressed", u === t);
        return b;
      }));
      box.querySelector(".cs__ans").innerHTML = inline(good.length === 1 ? `Only $t = 1$ is possible. So there is **one group** with $${P * q}$ elements, and in it everything commutes.` : `Possible are $t = ${good.join(", ")}$. The cloth is the table for $t = ${t}$. There are **two groups** with $${P * q}$ elements.`);
      const n = P * q, cv = box.querySelector("canvas"), g = cv.getContext("2d");
      cv.width = cv.height = n * 12;
      for (let x = 0; x < n; x++)
        for (let y = 0; y < n; y++) {
          // a^i c^j · a^k c^l = a^(i + t^j k) c^(j + l)
          const [i, j, k, l] = [x % q, Math.floor(x / q), y % q, Math.floor(y / q)], u = (i + pow(t, j, q) * k) % q, v = (j + l) % P;
          g.fillStyle = shade(v, u / (q - 1));
          g.fillRect(y * 12, x * 12, 12, 12);
        }
    };
    show();
  }

  const COUNT = [1, 1, 1, 2, 1, 2, 1, 5, 2, 2, 1, 5, 1, 2, 1];
  function census() {
    const box = $(".cs__census");
    box.replaceChildren(
      el("<h2>The list so far</h2>"),
      el(`<div class="census">${COUNT.map((c, i) => { const own = known[i + 1]; return `<div class="${own ? "own" : ""}"><small>${i + 1}</small><b>${c}</b>${own ? own.map((T) => cloth(T)).join("") : ""}</div>`; }).join("")}</div>`),
      el(`<div>${md("Above is the number of elements, below the number of groups. What you have proved yourself is in colour. The others are proved in [the page on the groups up to fifteen](R:dev.grp.classification.up-to-fifteen.twenty-eight-groups).\n\nThe number does not grow with the size. It jumps at $8$ and at $12$, and it falls back to one. *It listens to the prime factors.* Before you open the page on the numbers with only one group, make a guess: which are they?")}</div>`),
      say("one", "For which $n$ is there only one group with $n$ elements? You have $1, 2, 3, 5, 7, 11, 13, 15$. Also $33$ is one of them, and $21$ is not.", "Exactly for those $n$ that have no common factor with $\\varphi(n)$, the number of the $k$ from $1$ to $n$ that share no factor with $n$. For $15$ this number is $8$, and for $21$ it is $12$.\n\nOne half you can see from here. If a square $p^2$ divides $n$, two wheels with $p$ positions, side by side, are something else than one wheel with $p^2$. If $p$ and $q$ divide $n$ and $p$ divides $q - 1$, there is a group with $pq$ elements in which not everything commutes. In both cases a wheel with the remaining number of positions completes it. The other half is [a proof of its own](R:dev.grp.classification.cyclic-orders.only-one-group).", { label: "Compare" }),
    );
  }
  begin(4);
  more();
  census();
  tool();
  root.append(found.box);
  root.append(
    foot({
      found: {
        title: "What a proof by cases is",
        text: `The page wrote only what you made necessary. Another choice of places gives another proof of the same theorem, longer or shorter. Three things made it short:

- *Names do not matter.* If two values differ only in what they are called, one case is enough. That is a small group at work on the table: all renamings that keep what is known.
- *Choose the place that decides most.* The first entry on the diagonal says more than one beside it.
- *Begin with an element that a theorem promises.* With six elements as few as two cases are left then, one for each group.

For $8$ elements the same work gives five groups, and the table has no short way. There one asks for a large subgroup first.`,
      },
      readings: [
        ["dev.grp.classification.up-to-fifteen.twenty-eight-groups", "What are the groups of order up to fifteen?", "all $28$, order by order"],
        ["dev.grp.sylow.order-pq.how-many-groups", "How many groups have order $pq$?", "the argument about $t$, with every step"],
        ["dev.grp.classification.order-p-squared-q.two-runs", "What are the groups of order $p^2q$?", "twelve, eighteen, twenty and their relatives"],
        ["dev.grp.classification.order-statistics.counting-orders", "Which numbers tell two groups apart?", "why counting orders is enough up to fifteen, and fails at sixteen"],
        ["dev.grp.classification.cyclic-orders.only-one-group", "Which orders allow only one group?", "the proof behind your last guess"],
      ],
      alone: `Leave out the law about brackets, and keep only that no element stands twice in a row or a column. How many tables with $5$ elements and with a neutral one are there now, up to the names? Where did your proof for groups use the brackets for the first time?`,
      near: [
        ["fixed-points", "Fixed points", "Where Cauchy's theorem comes from: a remainder proves that something is there."],
        ["complements", "Complements", "Two subgroups that make up the whole group, as the powers of $a$ and of $c$ did."],
        ["cycles", "The shape of a permutation", "The exchanges of three things, and of more."],
      ],
    }),
  );
  return () => {
    dead = true;
    turn++;
  };
}
