// The cabinet: "When does repeating a step lead to a solution?" Specimens are put into compartments, and a compartment that must stay empty is a theorem.
import { calm, el, foot, inline, ledger, md, say, store } from "./kit.js";

/* Spaces are parts of the line, and one circle. `row`: 0 compact, 1 complete and not compact, 2 with something missing. */
const SPACES = {
  I: { name: "$0 \\le x \\le 1$", row: 0, from: 0, to: 1, pts: [0.1, 0.3, 0.5, 0.7, 0.9], ends: "both" },
  O: { name: "a circle", row: 0, circle: true },
  L: { name: "$x \\ge 0$", row: 1, from: 0, to: 6, pts: [0.5, 1.5, 2.6, 3.8, 5.2], ends: "left" },
  M: { name: "$x \\ge 1$", row: 1, from: 1, to: 6, pts: [1, 1.7, 2.6, 3.7, 5], ends: "left" },
  R: { name: "all numbers", row: 1, from: -4, to: 4, pts: [-3, -1.6, 0, 1.2, 2.6], ends: "none" },
  J: { name: "$0 < x \\le 1$", row: 2, from: 0, to: 1, pts: [0.08, 0.25, 0.45, 0.7, 1], ends: "right", holes: [0] },
  K: { name: "$0 \\le x < 1$", row: 2, from: 0, to: 1, pts: [0, 0.2, 0.45, 0.7, 0.92], ends: "left", holes: [1] },
  N: { name: "$0 < x < 1$", row: 2, from: 0, to: 1, pts: [0.08, 0.28, 0.5, 0.72, 0.92], ends: "none", holes: [0, 1] },
  Z: { name: "all numbers but $0$", row: 2, from: -4, to: 4, pts: [-3, -1.5, 0.6, 1.5, 3], ends: "none", holes: [0] },
};
/* Maps. For each space: a column (0 one factor, 1 closer without a common factor, 2 some pair keeps its distance and none grows, 3 some distance grows) and the
   points that stay; or a sentence that says where the map leaves the space. */
const MAPS = {
  half: { name: "$\\frac12x$", f: (x) => x / 2, on: { I: [0, [0]], L: [0, [0]], R: [0, [0]], J: [0, []], K: [0, [0]], N: [0, []], Z: [0, []], M: "It sends $1$ to $\\frac12$, and that is not in the space." }, why: "Every distance is halved. The factor is $\\frac12$ for all pairs." },
  mid: { name: "$\\frac12(x + 1)$", f: (x) => (x + 1) / 2, on: { I: [0, [1]], L: [0, [1]], M: [0, [1]], R: [0, [1]], J: [0, [1]], K: [0, []], N: [0, []], Z: "It sends $-1$ to $0$, and that is not in the space." }, why: "Every distance is halved. The factor is $\\frac12$ for all pairs." },
  shrink: { name: "$\\frac{x}{1 + x}$", f: (x) => x / (1 + x), on: { I: [1, [0]], L: [1, [0]], J: [1, []], K: [1, [0]], N: [1, []], M: "It sends $1$ to $\\frac12$, and that is not in the space.", R: "It has no value at $-1$.", Z: "It has no value at $-1$." }, why: "The distance $|x - y|$ becomes $\\frac{|x - y|}{(1 + x)(1 + y)}$. That is less if $x \\ne y$, but near $0$ hardly less. No factor below $1$ serves for all pairs." },
  creep: { name: "$x + \\frac1x$", f: (x) => x + 1 / x, on: { M: [1, []], Z: [3, []], I: "It has no value at $0$.", L: "It has no value at $0$.", R: "It has no value at $0$.", J: "It sends $1$ to $2$, and that is not in the space.", K: "It has no value at $0$.", N: "It sends $\\frac12$ to $2\\frac12$, and that is not in the space." }, why: { M: "The distance $|x - y|$ becomes $|x - y|\\left(1 - \\frac1{xy}\\right)$. That is less if $x \\ne y$, but far out hardly less. No factor below $1$ serves for all pairs.", Z: "The points $1$ and $-1$ have the distance $2$, and their images $2$ and $-2$ have the distance $4$." } },
  one: { name: "$x + 1$", f: (x) => x + 1, on: { L: [2, []], M: [2, []], R: [2, []], I: "It sends $1$ to $2$, and that is not in the space.", J: "It sends $1$ to $2$, and that is not in the space.", K: "It sends $\\frac12$ to $1\\frac12$, and that is not in the space.", N: "It sends $\\frac12$ to $1\\frac12$, and that is not in the space.", Z: "It sends $-1$ to $0$, and that is not in the space." }, why: "Every distance stays as it is." },
  minus: { name: "$-x$", f: (x) => -x, on: { R: [2, [0]], Z: [2, []], I: "It sends $1$ to $-1$, and that is not in the space.", L: "It sends $1$ to $-1$, and that is not in the space.", M: "It sends $1$ to $-1$, and that is not in the space.", J: "It sends $1$ to $-1$, and that is not in the space.", K: "It sends $\\frac12$ to $-\\frac12$, and that is not in the space.", N: "It sends $\\frac12$ to $-\\frac12$, and that is not in the space." }, why: "Every distance stays as it is." },
  swap: { name: "$1 - x$", f: (x) => 1 - x, on: { I: [2, [0.5]], N: [2, [0.5]], R: [2, [0.5]], L: "It sends $2$ to $-1$, and that is not in the space.", M: "It sends $1$ to $0$, and that is not in the space.", J: "It sends $1$ to $0$, and that is not in the space.", K: "It sends $0$ to $1$, and that is not in the space.", Z: "It sends $1$ to $0$, and that is not in the space." }, why: "Every distance stays as it is." },
  same: { name: "$x$ itself", f: (x) => x, all: [2, "all"], why: "Every distance stays as it is." },
  twice: { name: "$2x$", f: (x) => 2 * x, on: { L: [3, [0]], M: [3, []], R: [3, [0]], Z: [3, []], I: "It sends $1$ to $2$, and that is not in the space.", J: "It sends $1$ to $2$, and that is not in the space.", K: "It sends $\\frac12$ to $1$, and that is not in the space.", N: "It sends $\\frac12$ to $1$, and that is not in the space." }, why: "Every distance is doubled." },
};
const ROUND = {
  turn: { name: "a quarter turn", g: (t) => t + Math.PI / 2, is: [2, []], why: "Every distance stays as it is." },
  flip: { name: "a mirror", g: (t) => -t, is: [2, [0, Math.PI]], why: "Every distance stays as it is." },
  same: { name: "leave all alone", g: (t) => t, is: [2, "all"], why: "Every distance stays as it is." },
};
export const DATA = { SPACES, MAPS, ROUND };

const COLS = [
  ["One factor", "$|Tx - Ty| \\le q\\,|x - y|$ for all pairs, with one $q < 1$"],
  ["Closer", "$|Tx - Ty| < |x - y|$ if $x \\ne y$, but no one factor serves"],
  ["Not farther", "$|Tx - Ty| \\le |x - y|$, and some pair keeps its distance"],
];
const ROWS = [
  ["Compact", "every sequence in it crowds together somewhere *in* it"],
  ["Complete", "whatever settles has a place to settle, but the space is not compact"],
  ["With a hole", "something settles, and its place is missing"],
];
const TRAYS = ["none", "one", "several"];

/* Why a tray must stay empty. */
const REASONS = {
  unique: {
    name: "Two that stay",
    trays: [0, 1, 2].flatMap((r) => [0, 1].map((c) => `${r}${c}2`)),
    ask: "Suppose two different points stay where they are. What happens to their distance?",
    proof: "If $Tp = p$ and $Tp' = p'$, their distance after the step is the same as before. But the step brings any two different points closer. So $p = p'$.\n\n*This speaks about the map only, and not about the space.* So it closes six trays at once.",
  },
  walk: {
    name: "The walk that settles",
    trays: ["000", "100"],
    ask: "Begin anywhere and repeat the step: $x$, $Tx$, $T^2x$, and so on. The first step has the length $c$. How far can the walk go in all?",
    proof: "Each step is at most $q$ times as long as the one before. So all steps after the $n$th together are not longer than\n\n$$q^nc + q^{n+1}c + \\dots = \\frac{q^n}{1 - q}\\,c ,$$\n\nand this goes to $0$. The places of the walk settle. Nothing is missing, so they have a limit $p$. The distance from $Tx_n$ to $Tp$ is at most that from $x_n$ to $p$. So the walk also goes to $Tp$, and $Tp = p$. $\\blacksquare$\n\nThis is **Banach's theorem**. It also tells how far one still is: at most $\\frac{q^n}{1 - q}c$ after $n$ steps. The same reason serves for a compact space, since there, too, nothing is missing.",
  },
  least: {
    name: "The one that moves least",
    trays: ["010"],
    ask: "The walk need not settle in a way that one can calculate, since there is no factor. But in a compact space some point *moves least*. Can it move at all?",
    proof: "Let $p$ be a point for which the way from $p$ to $Tp$ is as short as possible. There is one, because this length changes continuously and the space is compact. Suppose $Tp \\ne p$. Then\n\n$$|Tp - T(Tp)| < |p - Tp| ,$$\n\nso $Tp$ moves less than $p$. That cannot be. So $Tp = p$. $\\blacksquare$\n\nNobody has walked here. The space has chosen the point. *What the map does not give, the space gives.* This is often called Edelstein's theorem.",
  },
};
const reasonOf = (id) => Object.keys(REASONS).find((k) => REASONS[k].trays.includes(id));
const HINTS = {
  "001": "Halve something.", "011": "You need a step that brings points closer, but near one place hardly. Divide by $1 + x$.", "020": "On a line segment you will not find it. Take a space without ends.", "021": "Turn a segment round.", "022": "The laziest map of all.",
  101: "Halve something on an endless space.", 110: "The points must come closer and still run away. Look for steps that become shorter and never end.", 111: "The same map as in the compact space.", 120: "Everybody takes the same step.", 121: "Turn the line round.", 122: "The laziest map of all.",
  200: "Let the walk settle exactly where the hole is.", 201: "A hole that the walk does not go to.", 210: "Again a walk into the hole, but with a slower map.", 211: "The slower map, and a hole that it does not go to.", 220: "Turn the line round, and take away the point that would stay.", 221: "Turn round something that has no ends.", 222: "The laziest map of all.",
};

export function cabinet(page) {
  const had = store.get("cabinet", { in: {}, shut: [] });
  const found = ledger("cabinet", [
    ["unique", "Can two points stay, if any two come closer?", "No, whatever the space is."],
    ["walk", "When does one factor give a point that stays?", "Whenever nothing is missing from the space. Then every walk leads to it."],
    ["least", "Can one do without the common factor?", "Yes, if the space is compact. Then the point that moves least does not move."],
    ["turned", "What do the maps know about the space?", "Whether something is missing. A space is complete exactly if every map with one factor, on every closed part that is not empty, leaves a point alone."],
  ]);
  const root = el(`<article class="cab">
    <header class="cab__head"><div><h1>The empty compartments</h1><p class="cab__q">When does repeating a step lead to a solution?</p></div>
      <div class="cab__intro">${md("Halve a number and add $\\frac12$, again and again. Wherever you begin, you are drawn to $1$, the number that the step leaves alone. Other steps leave nothing alone, and some leave everything.\n\nHere is a cabinet for all such steps. Its rows ask about the *space*, its columns about the *map*, and the trays about how many points stay. **Fill it. Some trays will stay empty, whatever you do. Those are the theorems.**")}</div></header>
    <section class="cab__bench"><div class="cab__choose"></div><div class="cab__see"><svg viewBox="0 0 640 250" role="img" aria-label="The map, with points above and their images below"></svg><div class="cab__say" aria-live="polite"></div></div></section>
    <section class="cab__box"></section>
    <section class="cab__after"></section></article>`);
  page.append(root);
  const choose = root.querySelector(".cab__choose"), svg = root.querySelector("svg"), told = root.querySelector(".cab__say"), box = root.querySelector(".cab__box"), after = root.querySelector(".cab__after");
  let space = "I", map = "half", open = null;
  const facts = (s, m) => (SPACES[s].circle ? ROUND[m]?.is : (MAPS[m].all ?? MAPS[m].on[s]));
  const reason = (s, m) => {
    const w = SPACES[s].circle ? ROUND[m].why : MAPS[m].why;
    return typeof w === "string" ? w : w[s];
  };
  const trayOf = (s, m) => {
    const f = facts(s, m);
    if (!Array.isArray(f) || f[0] === 3) return null;
    return `${SPACES[s].row}${f[0]}${f[1] === "all" ? 2 : Math.min(2, f[1].length)}`;
  };

  function chips() {
    const group = (title, list, on, pick) => {
      const g = el(`<fieldset><legend>${title}</legend></fieldset>`);
      for (const [k, x] of Object.entries(list)) {
        const b = el(`<button type="button" aria-pressed="${k === on}">${inline(x.name)}</button>`);
        b.addEventListener("click", () => pick(k));
        g.append(b);
      }
      return g;
    };
    const maps = SPACES[space].circle ? ROUND : MAPS;
    if (!maps[map]) map = Object.keys(maps)[0];
    choose.replaceChildren(
      group("The space", SPACES, space, (k) => { space = k; chips(); look(); }),
      group("The step", maps, map, (k) => { map = k; chips(); look(); }),
    );
  }
  /** The arrow card of a map: a point above, its image below. */
  function card(s, m, big) {
    const S = SPACES[s], out = [];
    const c = (x, y, r, cls) => out.push(`<circle cx="${x}" cy="${y}" r="${r}" class="${cls}"/>`);
    if (S.circle) {
      const g = ROUND[m].g, cx = 320, cy = 125, r = 88;
      out.push(`<circle cx="${cx}" cy="${cy}" r="${r}" class="line" fill="none"/>`);
      const P = (t, k = 1) => [cx + k * r * Math.cos(t), cy - k * r * Math.sin(t)];
      for (let i = 0; i < 8; i++) {
        const t = (i * Math.PI) / 4 + (m === "flip" ? 0 : 0.2), a = P(t), b = P(g(t)), stay = Math.hypot(a[0] - b[0], a[1] - b[1]) < 1;
        if (!stay) out.push(`<path d="M${a} Q${cx} ${cy} ${b}" class="go"/>`);
        c(...a, big ? 6 : 17, stay ? "stay" : "dot");
      }
      return out.join("");
    }
    const X = (x) => 60 + ((x - S.from) / (S.to - S.from)) * 520, f = MAPS[m].f, y1 = 55, y2 = 195, F = facts(s, m), stays = Array.isArray(F) ? F[1] : [];
    for (const y of [y1, y2]) {
      out.push(`<line x1="${S.ends === "none" && !S.holes?.includes(S.from) ? 20 : X(S.from)}" x2="${S.to === 1 ? X(1) : 630}" y1="${y}" y2="${y}" class="line"/>`);
      if (S.to !== 1) out.push(`<path d="M622 ${y - 6} L632 ${y} L622 ${y + 6}" class="line" fill="none"/>`);
      for (const h of S.holes ?? []) c(X(h), y, big ? 7 : 20, "hole");
    }
    for (const p of stays === "all" ? [] : stays) out.push(`<line x1="${X(p)}" x2="${X(p)}" y1="${y1}" y2="${y2}" class="stays"/>`);
    for (const p of S.pts) {
      const q = f(p), x = X(p), z = X(q), inside = Number.isFinite(q);
      if (!inside) continue;
      out.push(`<line x1="${x}" y1="${y1}" x2="${z}" y2="${y2}" class="go"/>`);
      c(x, y1, big ? 5.5 : 16, "dot");
      c(z, y2, big ? 5.5 : 16, "dot dot--to");
    }
    for (const p of stays === "all" ? S.pts : stays) for (const y of [y1, y2]) c(X(p), y, big ? 8 : 24, "stay");
    return out.join("");
  }
  function look() {
    svg.innerHTML = card(space, map, true);
    const F = facts(space, map), id = trayOf(space, map);
    if (typeof F === "string") {
      told.innerHTML = `<p><b>This is no step on this space.</b> ${inline(F)}</p>`;
      return;
    }
    const n = F[1] === "all" ? 3 : F[1].length;
    const stay = F[1] === "all" ? "Every point stays." : n === 0 ? "*No point stays.*" : n === 1 ? `One point stays${SPACES[space].circle ? "" : `: $${F[1][0] === 0.5 ? "\\frac12" : F[1][0]}$`}.` : "Two points stay.";
    told.innerHTML = `<p>${inline(stay)} ${inline(reason(space, map))}</p>`;
    if (!id) {
      told.append(el(`<p>${inline("Some distance grows, so it is outside of this cabinet. There anything can happen.")}</p>`));
      return;
    }
    const mine = had.in[id] ?? [], key = `${space}.${map}`;
    if (mine.includes(key)) told.append(el("<p>It is in its tray.</p>"));
    else {
      const b = el(`<div class="buttons"><button type="button" class="strong">Put it into the cabinet</button></div>`);
      b.firstChild.addEventListener("click", () => {
        had.in[id] = [...mine, key];
        store.set("cabinet", had);
        draw(id);
        look();
      });
      told.append(b);
    }
  }
  function draw(fresh) {
    const filled = Object.keys(had.in).length;
    box.replaceChildren(
      el(`<div class="cab__grid"><div class="cab__corner"><b>${filled}</b> of 27 trays filled${had.shut.length ? `, <b>${had.shut.length}</b> closed for ever` : ""}</div>${COLS.map(([n, t], i) => `<div class="cab__col" style="grid-column:${i + 2}"><h2>${n}</h2><p>${inline(t)}</p></div>`).join("")}</div>`),
    );
    const grid = box.firstChild;
    if (filled >= 5 && filled < 18) {
      const rest = el('<button type="button" class="cab__rest">Fill what can be filled</button>');
      rest.addEventListener("click", () => {
        for (const s of Object.keys(SPACES)) for (const m of Object.keys(SPACES[s].circle ? ROUND : MAPS)) {
          const id = trayOf(s, m);
          if (id && !had.in[id]) had.in[id] = [`${s}.${m}`];
        }
        store.set("cabinet", had);
        draw();
        look();
      });
      grid.firstChild.append(rest);
    }
    ROWS.forEach(([n, t], r) => {
      grid.append(el(`<div class="cab__row"><h2>${n}</h2><p>${inline(t)}</p></div>`));
      COLS.forEach((_, c) => {
        const cell = el(`<div class="cab__cell"><span class="cab__small">${ROWS[r][0]}, ${COLS[c][0].toLowerCase()}</span></div>`);
        TRAYS.forEach((w, k) => {
          const id = `${r}${c}${k}`, list = had.in[id], shut = had.shut.includes(id);
          const b = el(`<button type="button" class="tray ${list ? "tray--full" : shut ? "tray--shut" : ""} ${fresh === id ? "tray--new" : ""} ${open === id ? "tray--open" : ""}" aria-label="${ROWS[r][0]}, ${COLS[c][0].toLowerCase()}, ${w} stay: ${list ? "filled" : shut ? "closed" : "empty"}"><span class="tray__name">${w}</span>${list ? `<svg viewBox="0 20 640 210" aria-hidden="true">${card(...list.at(-1).split("."), false)}</svg>${list.length > 1 ? `<span class="tray__more">and ${list.length - 1} more</span>` : ""}` : shut ? `<span class="tray__why">${REASONS[reasonOf(id)].name}</span>` : ""}</button>`);
          b.addEventListener("click", () => {
            if (list) {
              [space, map] = list.at(-1).split(".");
              open = null;
              chips();
              look();
              root.querySelector(".cab__bench").scrollIntoView({ behavior: calm() ? "auto" : "smooth", block: "start" });
              return draw();
            }
            open = open === id ? null : id;
            draw();
          });
          cell.append(b);
        });
        grid.append(cell);
      });
      if (open?.[0] === String(r)) grid.append(ask(open));
    });
    finish();
  }
  /** What to do with an empty tray: look on, or say that it must stay empty. */
  function ask(id) {
    const [r, c, k] = [...id].map(Number), why = reasonOf(id), shut = had.shut.includes(id);
    const p = el(`<div class="cab__ask"><p class="cab__what">${inline(`**${ROWS[r][0]}, ${COLS[c][0].toLowerCase()}, ${k === 0 ? "and no point stays" : k === 1 ? "and one point stays" : "and several points stay"}.** ${shut ? "This tray is closed for ever." : "Nothing is here yet. Have you not found it, or is there nothing to find?"}`)}</p></div>`);
    const tell = (key) => {
      const R = REASONS[key];
      const s = say(`cab-${key}`, R.ask, R.proof);
      p.append(el(`<h3>${R.name}</h3>`), s);
    };
    if (shut) {
      tell(why);
      return p;
    }
    const line = el('<div class="buttons"></div>'), note = el('<div class="cab__note" aria-live="polite"></div>');
    const never = el('<button type="button">There is nothing to find</button>'), hint = el('<button type="button">Give me a hint</button>');
    never.addEventListener("click", () => {
      if (!why) {
        note.innerHTML = md(`There is something. ${HINTS[id]}`);
        return;
      }
      had.shut = [...new Set([...had.shut, ...REASONS[why].trays])];
      store.set("cabinet", had);
      found.find(why);
      draw();
      box.querySelector(".cab__ask")?.scrollIntoView({ block: "nearest", behavior: calm() ? "auto" : "smooth" });
    });
    hint.addEventListener("click", () => {
      note.innerHTML = md(why ? "Try a few steps for this tray. If each of them ends up in the tray beside it, ask what pushes them there." : HINTS[id]);
    });
    line.append(never, hint);
    p.append(line, note);
    return p;
  }
  function finish() {
    if (after.childElementCount || had.shut.length < 9) return;
    after.append(
      el(`<div class="cab__turn"><h2>Three reasons close nine trays</h2>${md(`The other eighteen can all be filled. So the cabinet is a complete answer to a question that one could not see at the beginning: *which promises about the map, together with which spaces, force a point to stay?*

Go down the first column. In the first two rows the tray "none" is closed. In the third row it can be filled: a map that halves all distances, and still no point stays, because the walk leads into the hole.

**Now turn the question round.** You may not look at the space. But you may name a closed part of it that is not empty, and a map of this part into itself with one factor, and you are told whether a point stays. Can you find out whether something is missing?`)}</div>`),
      say(
        "cab-converse",
        "Suppose something is missing: a sequence $x_1, x_2, \\dots$ settles and has no limit in the space. Build a map with one factor that leaves nobody alone.",
        "Let the points of the sequence themselves be the closed part. Leave out terms, so that all are different. No infinite part of them crowds at a point of the space, so each $x_n$ keeps some distance $\\rho_n > 0$ from all the others. The sequence settles, so from some place on all terms lie within $\\frac12\\rho_n$ of each other. Send $x_n$ to such a late term, and always farther along than $x_{n-1}$ and than $x_n$ itself. Call it $Tx_n$.\n\nIf $m > n$, both images lie among the terms that are within $\\frac12\\rho_n$ of each other. And $|x_n - x_m| \\ge \\rho_n$. So $|Tx_n - Tx_m| \\le \\frac12|x_n - x_m|$. One factor, and everybody has jumped ahead. So nobody stays. $\\blacksquare$\n\nTogether with Banach's theorem: **a space is complete exactly if every map with one factor, on every closed part that is not empty, leaves a point alone.**",
      ),
      el(`<div class="cab__many"><h2>One tray, many theorems</h2>${md("In the proofs above nothing was said about numbers. One needs only distances. So put other things into the row *complete* and the column *one factor*, and each time a theorem comes out of the same tray.")}<table><thead><tr><th>A point is</th><th>The step</th><th>What stays</th></tr></thead><tbody>
        ${[
          ["a vector", "$x \\mapsto b + Ax$, if $A$ shortens by one factor", "the solution of $(1 - A)x = b$"],
          ["a function on a short time", "$x(t) \\mapsto x_0 + \\int_0^t F(s, x(s))\\,ds$", "[the one future of a law of change](R:dev.ana.contract.picard.one-future)"],
          ["a picture", "three copies at half size, on one sheet", "[a picture made of copies of itself](R:dev.ana.contract.banach.one-proof-many-spaces)"],
          ["a number, near a root", "Newton's step", "[the root, and digits that double](R:dev.ana.deriv.newton.what-was-dropped)"],
        ].map((x) => `<tr>${x.map((y) => `<td>${inline(y)}</td>`).join("")}</tr>`).join("")}
        </tbody></table></div>`),
    );
    after.addEventListener("told", () => found.find("turned"));
  }
  chips();
  look();
  draw();
  root.append(found.box);
  root.append(
    foot({
      found: {
        title: "What an empty tray is",
        text: `A tray that is empty means nothing by itself. Perhaps nobody has looked long enough. It becomes a theorem only through a reason, and the reason decides how many trays it closes. *Two that stay* closed six, because it does not ask about the space. *The one that moves least* closed one.

You can build such a cabinet for other questions. Choose two or three properties that something may have or lack. Make a tray for each combination. Fill what you can fill, and then look at what is left.`,
      },
      readings: [
        ["dev.ana.contract.banach.repeating-a-step", "When does repeating a step lead to a solution?", "the walk, step by step, and a second proof without a walk"],
        ["dev.ana.contract.converse.what-fixed-points-know", "What do fixed points know about the space?", "chairs, the point that moves least, and the map that finds a hole"],
        ["dev.ana.deriv.newton.what-was-dropped", "How does Newton's method find a root?", "a step that is much better than one factor"],
        ["dev.ana.contract.picard.one-future", "When does a law of change fix the future?", "where a point is a whole function"],
        ["dev.ana.contract.banach.one-proof-many-spaces", "How many theorems is one contraction?", "matrices, inverse maps, $p$-adic roots and pictures"],
      ],
      alone: `Put a fourth row into the cabinet, or a fourth column. For example: some *power* of the step has one factor. Which trays can be filled now, and which reason closes the others? [All assignments of this inquiry](Q:contraction#alone)`,
      near: [
        ["exchange", "Two limits", "One factor for all pairs, one pace for all points. It is the same kind of promise."],
        ["fixed-points", "Fixed points", "In a finite group no distance is needed. There a remainder proves that something stays."],
      ],
    }),
  );
}
