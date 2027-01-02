// The common thread: three theorems one has met, taken apart into who acts and on what; then a wish that is new.
import { el, inline, md, say, store } from "./kit.js";
import { buttons, head, readings, text, verdict } from "./parts.js";

const ACT = { turn: "turn it round", conj: "conjugate by the group", left: "multiply by the subgroup $T$", swap: "exchange two entries" };
const SET = { tuples: "all triples with $xyz = e$", elements: "the elements of the group", cosets: "the cosets $gS$", words: "all rows of $7$ beads in $k$ colours", squares: "all positive $(x, y, z)$ with $x^2 + 4yz = 13$" };
/* What stays, for each pair that makes sense. */
const STAYS = {
  "turn.tuples": "the triples $(x, x, x)$ with $x^3 = e$",
  "turn.words": "the rows of one colour, and there are $k$",
  "conj.tuples": "the triples whose entries commute with everything",
  "conj.elements": "the elements that commute with everything",
  "left.elements": "nothing at all, unless $T$ is trivial. *This proves something else: the order of $T$ divides the order of the group*",
  "left.cosets": "the cosets $gS$ for which $T$ lies inside $gSg^{-1}$",
  "swap.squares": "the triples with $y = z$. For them $13 = x^2 + (2y)^2$",
};
const NO = {
  "left.tuples": "Multiplying an entry changes the product. The triple leaves the set.",
  "conj.cosets": "Conjugating takes a coset of $S$ to a coset of another subgroup. It leaves the set.",
  "swap.tuples": "If $xyz = e$, then $xzy$ need not be $e$. The triple may leave the set.",
  "turn.squares": "Turning $(x, y, z)$ round changes $x^2 + 4yz$. The triple may leave the set.",
  "swap.words": "It can be done. But a group of two only sees whether a number is even, and two beads may agree in rows of many colours.",
};
const WISHES = [
  { key: "cauchy", wish: "In a group with $12$ elements there is an element of order $3$.", is: "turn.tuples", count: "There are $12 \\cdot 12 = 144$ such triples, and $144$ is a multiple of $3$. So the number of those that stay is a multiple of $3$. One of them is $(e, e, e)$. So there are more." },
  { key: "centre", wish: "In a group with $27$ elements something beside $e$ commutes with everything.", is: "conj.elements", count: "The group has $27 = 3^3$ elements and moves $27$ things. So the number of those that stay is a multiple of $3$. One of them is $e$. So there are more." },
  { key: "sylow", wish: "A group has $24$ elements, $S$ is a subgroup with $8$, and $T$ is one with $4$. Then $T$ lies inside some $gSg^{-1}$.", is: "left.cosets", count: "There are $24 : 8 = 3$ cosets. $T$ has $4 = 2^2$ elements, so what moves comes in even numbers. Three is odd. So at least one coset stays." },
];
const NEW = { key: "squares", wish: "$13$ is a sum of two squares.", is: "swap.squares", count: "The triples are $(1, 1, 3)$, $(1, 3, 1)$ and $(3, 1, 1)$. Three is odd, and an exchange moves things in pairs. So one stays: $(3, 1, 1)$, and $13 = 3^2 + 2^2$.\n\n*For $13$ one could have looked.* But the same exchange serves for every prime $p$ that leaves the remainder $1$ on division by $4$. One only has to know that the number of triples is odd. A proof by Don Zagier pairs them in a second way that leaves exactly one alone. We take that on trust here." };

export function thread(page) {
  const S = { got: store.get("thread", []) };
  const root = el('<article class="exp"></article>');
  page.append(root);
  root.append(
    head("thread", "A common thread", "This one comes *after*. You have met three theorems, each with its own proof. Now find out that you have met one."),
    text("Each of the three wishes says that something is there. Each proof does the same thing: *somebody moves the members of a set, and what does not move is what one was looking for.* **For each wish choose who moves, and what is moved.**", "lead"),
  );
  const list = el('<div class="wishes"></div>'), after = el("<div></div>");
  root.append(list, after);
  const card = (w, acts, sets) => {
    const c = el(`<section class="wish"><p class="wish__w">${inline(w.wish)}</p><div class="wish__two"><div><span>Who moves?</span></div><div><span>What is moved?</span></div></div><div class="answer" aria-live="polite"></div></section>`);
    const ch = {}, [l, r] = c.querySelectorAll(".wish__two>div"), ans = c.querySelector(".answer");
    const fill = (host, from, keys, slot) => {
      const row = buttons(keys.map((k) => [from[k], () => { ch[slot] = k; row.querySelectorAll("button").forEach((b, i) => b.setAttribute("aria-pressed", keys[i] === k)); judge(); }, false]));
      host.append(row);
    };
    fill(l, ACT, acts, "a");
    fill(r, SET, sets, "s");
    const judge = () => {
      if (!ch.a || !ch.s) return;
      const id = `${ch.a}.${ch.s}`;
      if (id === w.is) {
        ans.innerHTML = md(`**What stays:** ${STAYS[id]}. *That is the wish.*\n\n${w.count}`);
        c.classList.add("done");
        if (!S.got.includes(w.key)) S.got.push(w.key), store.set("thread", S.got);
        next();
      } else ans.innerHTML = md(STAYS[id] ? `**What stays:** ${STAYS[id]}. That is not what you wished for.` : (NO[id] ?? "That cannot be done with these things."));
    };
    return c;
  };
  WISHES.forEach((w) => list.append(card(w, ["turn", "conj", "left"], ["tuples", "elements", "cosets", "words"])));
  function next() {
    if (after.childElementCount || !WISHES.every((w) => S.got.includes(w.key))) return;
    after.append(
      say("thread-one", "Three proofs, one idea. Say it as one theorem. What must be true of those who move, and what of the set?", "**Theorem.** Let a group whose order is a power of the prime $p$ move the members of a finite set $X$. Then the number of members and the number of those that stay leave the same remainder on division by $p$.\n\n*Proof.* $X$ falls into families, the orbits. The size of an orbit divides the order of the group, so it is $1$ or a multiple of $p$. $\\blacksquare$\n\n*And a way of working:* to prove that a thing is there, look for a group and a set in which *to stay* means to be that thing. Then count the set.", { label: "Compare" }),
      el("<h2 class=\"wish__new\">A wish that you have not met</h2>"),
      card(NEW, ["turn", "swap"], ["words", "squares", "tuples"]),
      readings("The three theorems, if you want to go back", [
        ["dev.grp.actions.cauchy.rotating-tuples", "How does turning a word round prove Cauchy's theorem?", "the first wish"],
        ["dev.grp.actions.class-equation.conjugating-itself", "What does a group learn by conjugating itself?", "the second"],
        ["dev.grp.sylow.conjugacy.conjugate-and-counted", "Why are they all conjugate?", "the third"],
      ]),
    );
  }
  next();
  root.append(verdict("What this idea is good at", `Nobody can discover before the readings that they are one. The student ends with a *way of working*, and proves with it that they have it: on numbers, where there was no group in sight.

**What it costs.** It needs at least three readings that are really alike, and a new wish far away from them. Most inquiries do not have both.`));
}
export const CHECK = { ACT, SET, STAYS, NO, WISHES, NEW };
