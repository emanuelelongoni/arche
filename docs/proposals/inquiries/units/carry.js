// A question you carry: the goal is tried first, gets stuck in three places, and each place sends one to a few readings and back.
import { el, inline, md, store } from "./kit.js";
import { buttons, head, reading, text, verdict } from "./parts.js";

const PARTS = {
  begin: {
    short: "An element to begin with",
    ask: "Is there an element of order $5$, and one of order $3$?",
    readings: [
      ["dev.grp.actions.orbit-map.fibres-are-cosets", "Why are the fibres of an orbit map cosets?", "why the pieces in which a group cuts a set have sizes that divide the order"],
      ["dev.grp.actions.fixed-point-congruence.modulo-p", "What does a prime see of a group action?", "the pieces of size one"],
      ["dev.grp.actions.cauchy.rotating-tuples", "How does turning a word round prove Cauchy's theorem?", "exactly what you lack: a prime that divides the number of elements is the order of one of them"],
    ],
    got: "There is an $a$ of order $5$ and a $c$ of order $3$.",
  },
  alone: {
    short: "One subgroup, or several?",
    ask: "Can there be two different subgroups with five elements?",
    readings: [
      ["dev.grp.cosets.lagrange.equal-cosets", "Why do all the cosets of a subgroup have the same size?", "why two such subgroups share only $e$"],
      ["dev.grp.cosets.product-formula.size", "How large is a product of two subgroups?", "why no two of the products are equal"],
    ],
    got: "The powers of $a$ are the only subgroup with five elements. So $cac^{-1}$ is a power of $a$.",
  },
  twist: {
    short: "What $c$ does to $a$",
    ask: "If $cac^{-1} = a^t$, which $t$ are possible?",
    credit: "alone",
    readings: [["dev.grp.products.semidirect.conjugation-twist", "What does the twist of a semidirect product do?", "what one part of a group can do to another, in general"]],
    got: "Only $t = 1$. So $a$ and $c$ commute.",
  },
};

export function carry(page) {
  const S = store.get("carry", { guess: null, why: "", open: [], back: [], at: "goal" });
  const root = el('<article class="exp"></article>');
  page.append(root);
  root.append(head("carry", "A question you carry", "The goal comes first, before you can reach it. You try, and you see what is missing. *You* choose what to follow."));
  const desk = el('<div class="carry"><div class="carry__map"></div><div class="carry__desk" aria-live="polite"></div></div>');
  root.append(desk);
  const map = desk.querySelector(".carry__map"), out = desk.querySelector(".carry__desk");
  const save = () => store.set("carry", S);
  const go = (k) => { S.at = k; save(); draw(); };
  const state = (k) => (S.back.includes(k) ? "back" : S.open.includes(k) ? "open" : "");

  function chart() {
    const all = S.back.length === 3, shown = S.guess !== null;
    map.innerHTML = `<button type="button" class="node node--goal ${all ? "back" : "open"}" data-k="goal" ${S.at === "goal" ? 'aria-current="true"' : ""}><small>${all ? "Your question, ready to be closed" : "Your question"}</small>How many groups have fifteen elements?</button>
      ${shown ? `<div class="branches">${Object.entries(PARTS).map(([k, p]) => `<div class="branch ${state(k)}"><button type="button" class="node ${state(k)}" data-k="${k}" ${S.at === k ? 'aria-current="true"' : ""}><small>${{ "": "not opened", open: "open", back: "answered" }[state(k)]}</small>${inline(p.short)}</button><div class="beads">${p.readings.map(() => "<i></i>").join("")}</div></div>`).join("")}</div>` : ""}
      ${debts().length ? `<p class="debt">${inline(`**On credit:** ${debts().map((k) => PARTS[k].got).join(" ")}`)}</p>` : ""}`;
    map.querySelectorAll("button").forEach((b) => b.addEventListener("click", () => go(b.dataset.k)));
  }
  const debts = () => Object.entries(PARTS).filter(([k, p]) => p.credit && state(k) && !S.back.includes(p.credit)).map(([, p]) => p.credit);

  const why = () => {
    const w = el('<label class="you"><span>Why do you think so?</span><textarea id="carry-why" rows="2"></textarea></label>'), a = w.querySelector("textarea");
    a.value = S.why;
    a.addEventListener("input", () => { S.why = a.value; save(); });
    return w;
  };
  function goal() {
    if (S.guess === null) {
      out.append(
        text("## \nYou know what a group is. Then you can already understand this question, although it looks too hard.\n\nThe turns of a wheel with fifteen positions are one such group. **Are there others? Say what you believe.**".replace("## \n", "")),
        buttons([["Only this one", () => pick("only one")], ["A few", () => pick("a few")], ["Very many", () => pick("very many")], ["I cannot tell", () => pick("no guess")]]),
        words(),
      );
      return;
    }
    if (S.back.length < 3) {
      out.append(
        text(`You said: **${S.guess}**. ${S.back.length ? "Let us see what you have by now." : "Nobody can check that by trying: a table with fifteen rows has far too many fillings."}`),
        why(),
        S.back.length ? text(S.back.map((k) => `- ${PARTS[k].got}`).join("\n"), "have") : text("To get hold of such a group one would like to say: *take this element and that one, and everything else follows.* Three things are missing for that."),
        el("<h3>Which do you want to follow?</h3>"),
        buttons(Object.entries(PARTS).filter(([k]) => !S.back.includes(k)).map(([k, p]) => [p.ask, () => open(k)])),
      );
      return;
    }
    out.append(
      text(`You said at the beginning: **${S.guess}**.`),
      why(),
      text(`Now put it together.

1. There is an $a$ of order $5$ and a $c$ of order $3$.
2. The powers of $a$ are the only subgroup with five elements. Conjugating by $c$ takes it to a subgroup with five elements, so to itself. So $cac^{-1} = a^t$.
3. Doing this three times changes nothing, since $c^3 = e$. So $t^3$ leaves the remainder $1$ on division by $5$, and only $t = 1$ does that.
4. So $ac = ca$. Then $ac$ has the order $15$, and its powers are the whole group.

**There is exactly one group with fifteen elements.** $\\blacksquare$`, "have"),
      text("*Which of the steps would fail for $21 = 3 \\cdot 7$?* Try it before you go on. Then look at $t = 2$: here $2^3 = 8$, and that leaves the remainder $1$ on division by $7$."),
      el("<h3>Questions that you now have, and did not have before</h3>"),
      text("- How many groups have $21$ elements?\n- For which numbers is there only one group?\n- What if the two primes are equal? With $9$ elements, is there still an element of order $9$?"),
      buttons([["Begin again", () => { Object.assign(S, { guess: null, why: "", open: [], back: [], at: "goal" }); go("goal"); }]]),
    );
  }
  const pick = (g) => { S.guess = g; save(); draw(); };
  const open = (k) => { if (!S.open.includes(k)) S.open.push(k); go(k); };
  const words = () => el(`<details class="words"><summary>There are words here that I do not know</summary><p>Then a reading comes first. That is no detour.</p><ul class="foot__list">${[
    ["dev.grp.foundations.units-of-a-monoid.undo", "What do adding, shuffling and turning have in common?", "what a group is"],
    ["dev.grp.foundations.order-of-power.come-back", "When do the powers of an element come back?", "what the order of an element is"],
    ["dev.grp.foundations.subgroup-tests.what-to-check", "How does one recognise a subgroup?", "what a subgroup is"],
  ].map((r) => reading(...r)).join("")}</ul></details>`);

  /* The three smaller questions. Each has a try that goes some way and then stops. */
  const TRY = {
    begin(box, stuck) {
      box.append(text("The order of an element divides $15$. So it is $1$, $3$, $5$ or $15$. An element of order $15$ would give us both: its third power has the order $5$, and its fifth power the order $3$.\n\n**Suppose there is none of order $15$. Could all fourteen elements beside $e$ have the same order?** Those of order $5$ come in fours: a subgroup with five elements holds four of them, and no element lies in two such subgroups. Those of order $3$ come in twos."));
      const ans = el('<div class="answer"></div>');
      const seen = new Set();
      const say = (k) => () => {
        seen.add(k);
        ans.innerHTML = md(k === 5 ? "$14$ is not a multiple of $4$. **So they cannot all have the order $5$.** There is an element of order $3$, and you have just proved it." : "$14 = 7 \\cdot 2$. The count does not object at all. Seven subgroups with three elements each, and nothing else: *is there such a group?* Counting elements does not decide it.");
        if (seen.size === 2) stuck("You have an element of order $3$, by counting alone. For the order $5$ the count is silent. **You need a better idea than counting elements.**");
      };
      box.append(buttons([["All of order $5$?", say(5)], ["All of order $3$?", say(3)]]), ans);
    },
    alone(box, stuck) {
      box.append(text("Suppose $H$ and $K$ are two different subgroups with five elements. They share only $e$, because the number of common elements divides $5$.\n\n**Take all products $hk$, with $h$ from $H$ and $k$ from $K$. If they are all different, how many are there?**"));
      const f = el('<form class="num"><input type="number" inputmode="numeric" aria-label="Number of products"><button>That many</button></form>'), ans = el('<div class="answer"></div>');
      f.addEventListener("submit", (e) => {
        e.preventDefault();
        const v = +f.firstChild.value;
        ans.innerHTML = md(v === 25 ? "$25$ elements, in a group that has $15$. **So there cannot be two such subgroups**, *if* the products are really all different." : v === 9 ? "That counts the elements of $H$ and $K$ themselves. Here each $h$ is multiplied by each $k$." : "Five choices for $h$, and five for $k$.");
        if (v === 25) stuck("Everything hangs on one little word: *different*. Could $hk = h'k'$ happen, with other elements? Try to prove that it cannot. Bring the $h$ to one side and the $k$ to the other. If you prefer, read how it is done.");
      });
      box.append(f, ans);
    },
    twist(box, stuck) {
      box.append(text(`${S.back.includes("alone") ? "You know that $cac^{-1}$ is a power of $a$." : "Let us suppose that $cac^{-1}$ is a power of $a$. *That is not proved yet. You take it on credit, and the page remembers it.*"} Call it $a^t$. Conjugating twice gives $a^{t^2}$, and three times $a^{t^3}$. But $c^3 = e$, so three times is not at all.\n\n**So $a^{t^3} = a$. Which of the four $t$ can do that?** The powers of $a$ only count modulo $5$.`));
      const ans = el('<div class="answer"></div>'), seen = new Set();
      box.append(buttons([1, 2, 3, 4].map((t) => [`$t = ${t}$`, () => {
        seen.add(t);
        ans.innerHTML = md(`$${t}^3 = ${t ** 3}$, and that leaves the remainder $${t ** 3 % 5}$. ${t === 1 ? "**Possible.**" : "Not possible."}`);
        if (seen.size > 2 && seen.has(1)) stuck("Only $t = 1$. So $cac^{-1} = a$, and the two commute. *Here you needed no reading at all.* If you want to see what happens when another $t$ is possible, there is one.", true);
      }])), ans);
    },
  };
  function part(k) {
    const p = PARTS[k];
    if (!S.open.includes(k)) S.open.push(k), save(), chart();
    out.append(el(`<h2>${inline(p.ask)}</h2>`));
    if (S.back.includes(k)) {
      out.append(text(`You brought back: ${p.got}`, "have"), el(`<ul class="foot__list">${p.readings.map((r) => reading(...r)).join("")}</ul>`), buttons([["Back to the question", () => go("goal")]]));
      return;
    }
    const box = el("<div></div>"), then = el("<div></div>");
    out.append(box, then);
    TRY[k](box, (s, free) => {
      if (then.childElementCount) return;
      then.append(
        text(s, "stuck"),
        el(`<h3>${free ? "If you want more" : "Now you know what to look for"}</h3>`),
        el(`<ul class="foot__list">${p.readings.map((r) => reading(...r)).join("")}</ul>`),
        buttons([[free ? "Take it back to the question" : "I have it now", () => { S.back.push(k); go("goal"); }], ["Leave it open, and go back", () => go("goal")]]),
      );
    });
  }
  function draw() {
    chart();
    out.replaceChildren();
    if (S.at === "goal") goal();
    else part(S.at);
  }
  draw();
  root.append(verdict("What this idea is good at", `The reason to read a page is a gap that you have found yourself. One reading was needed for one word, *different*. For another question none was needed.

The map says that 26 readings come before this question. By our count the proof needs what stands in ten of them. A question that is asked first can also shorten the way.

**What it costs.** Somebody must write, for each question, a try that goes some way and then stops at the right place. That is harder than writing a page. And a student may carry too much. Two or three open questions at once are enough.`));
}
