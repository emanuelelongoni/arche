// The chain: small problems, each with a check, that add up to the proof of a theorem. Readings are only for looking up.
import { el, inline, md, say, store } from "./kit.js";
import { head, readings, text, verdict } from "./parts.js";

const LINKS = [
  { ask: "A group has $12$ elements. How many triples $(x, y, z)$ of its elements have the product $xyz = e$?", kind: "number", ok: (v) => v === 144, yes: "$x$ and $y$ are free, and then $z = (xy)^{-1}$ is decided.", hint: "How many choices are there for $x$, and for $y$? What is left for $z$?" },
  { ask: "Let $xyz = e$. What is $yzx$?", kind: ["always $e$", "sometimes $e$", "it depends on whether $x$ and $y$ commute"], ok: (v) => v === 0, yes: "$yzx = x^{-1}(xyz)x = x^{-1}x = e$. So the triples can be *turned round*.", hint: "Multiply $xyz = e$ by $x^{-1}$ from the left, and by $x$ from the right." },
  { ask: "Turn a triple round again and again. How many different triples can such a family have?", kind: ["1 or 3", "1, 2 or 3", "always 3"], ok: (v) => v === 0, yes: "After three turns it is back. If $(x, y, z) = (y, z, x)$, all three are equal, and the family has one member. Two is not possible.", hint: "When is $(x, y, z) = (y, z, x)$? And when is $(x, y, z) = (z, x, y)$?" },
  { ask: "Let $f$ be the number of triples that stay when they are turned. Which remainder does $f$ leave on division by $3$?", kind: "number", ok: (v) => v === 0, yes: "The other triples come in threes, and $144$ is a multiple of $3$. So $f$ is one, too.", hint: "$144 = f + 3 \\cdot (\\text{number of families with three members})$." },
  { ask: "One triple that stays is known without any work. So at least how many are there?", kind: "number", ok: (v) => v === 3, yes: "$(e, e, e)$ stays. So $f$ is at least $1$, and a multiple of $3$.", hint: "Which element has $x \\cdot x \\cdot x = e$ in every group?" },
  { ask: "So there is a triple $(x, x, x)$ that stays, with $x \\ne e$. What is the order of $x$?", kind: "number", ok: (v) => v === 3, yes: "$x^3 = e$ and $x \\ne e$. If $x^2$ were $e$, then $x = x^3 = e$. **You have proved that every group with $12$ elements has an element of order $3$.**", hint: "The product of a triple is $e$." },
];

export function chain(page) {
  let at = store.get("chain", 0);
  const root = el('<article class="exp"></article>');
  page.append(root);
  root.append(head("chain", "A chain of problems", "Nobody explains anything. Six small problems, and at the end a theorem that is yours. *The readings are the solutions.*"));
  const list = el('<ol class="chain"></ol>'), after = el("<div></div>");
  root.append(list, after);
  function link(i) {
    const L = LINKS[i], li = el(`<li><p class="chain__ask">${inline(L.ask)}</p></li>`);
    if (i < at) {
      li.classList.add("done");
      li.append(text(L.yes));
      return li;
    }
    const ans = el('<div class="answer" aria-live="polite"></div>');
    const judge = (v) => {
      if (L.ok(v)) {
        at = i + 1;
        store.set("chain", at);
        draw();
        list.children[at]?.querySelector("input,button")?.focus({ preventScroll: true });
      } else ans.innerHTML = md("No. Try once more, or take the hint.");
    };
    if (L.kind === "number") {
      const f = el('<form class="num"><input type="number" inputmode="numeric" aria-label="Your answer"><button>Check</button></form>');
      f.addEventListener("submit", (e) => { e.preventDefault(); if (f.firstChild.value !== "") judge(+f.firstChild.value); });
      li.append(f);
    } else {
      const row = el('<div class="buttons"></div>');
      L.kind.forEach((t, k) => { const b = el(`<button type="button">${inline(t)}</button>`); b.addEventListener("click", () => judge(k)); row.append(b); });
      li.append(row);
    }
    const h = el('<button type="button" class="plain">A hint</button>');
    h.addEventListener("click", () => (ans.innerHTML = md(L.hint)));
    li.append(h, ans);
    return li;
  }
  function draw() {
    list.replaceChildren(...LINKS.slice(0, at + 1).map((_, i) => link(i)));
    after.replaceChildren();
    if (at < LINKS.length) return;
    after.append(
      say("chain-all", "Now without numbers. Let a prime $p$ divide the number $n$ of elements of a group. Prove that there is an element of order $p$. Where do you need that $p$ is a prime?", "Take the rows $(x_1, \\dots, x_p)$ with the product $e$. There are $n^{p-1}$ of them, a multiple of $p$. Turning a row round keeps the product $e$. The size of a family divides $p$, *and because $p$ is a prime*, it is $1$ or $p$. So the number of rows that stay is a multiple of $p$. These are the $(x, \\dots, x)$ with $x^p = e$. One of them comes from $e$, so there is another. Its $x$ is not $e$, and its order divides $p$, so it is $p$. $\\blacksquare$\n\nFor $4$ in the place of $p$ there are families of two, and the theorem is false: two switches make a group with four elements and none of order $4$."),
      readings("The solutions", [["dev.grp.actions.cauchy.rotating-tuples", "How does turning a word round prove Cauchy's theorem?", "the whole chain, told by somebody"], ["dev.grp.actions.fixed-point-congruence.modulo-p", "What does a prime see of a group action?", "links three and four, for every group and every set"]]),
    );
  }
  draw();
  root.append(verdict("What this idea is good at", `The student ends with a proof that nobody has shown them. Some students want exactly that, and for them the readings are in the way.

**What it costs.** Each link says where to go next. The student finds the steps, but not the *idea* to take triples and turn them. It is a second way through an inquiry, and not the inquiry itself.`));
}
export const CHECK = LINKS;
