// The laboratory: words in a ring, a table of trials, and a sentence that the page tries to break.
import { el, inline, md, say, store } from "./kit.js";
import { buttons, head, readings, text, verdict } from "./parts.js";

const COL = ["#1c4fd6", "#ffb000", "#e0442e", "#12a07a"];
const primes = (n) => { const out = []; for (let p = 2, m = n; m > 1; p++) if (m % p === 0) { out.push(p); while (m % p === 0) m /= p; } return out; };
/** k to the power n, modulo m. */
const pow = (k, n, m) => { let r = 1; for (let i = 0; i < n; i++) r = (r * k) % m; return r; };
const IF = {
  any: ["for every length $n$", () => true],
  odd: ["if the length $n$ is odd", (n) => n % 2 === 1],
  prime: ["if the length $n$ is a prime number", (n) => primes(n)[0] === n],
  power: ["if the length $n$ is a power of a prime", (n) => primes(n).length === 1],
};
const BY = { n: ["$n$", (n) => [n]], p: ["every prime that divides $n$", primes] };
/** The first case that breaks the sentence, or null. */
export function broken(i, b) {
  for (let n = 2; n <= 40; n++) if (IF[i][1](n)) for (let k = 2; k <= 5; k++) for (const m of BY[b][1](n)) if (pow(k, n, m) !== k % m) return { n, k, m };
  return null;
}

export function lab(page) {
  const S = { n: 3, k: 2, i: "any", b: "n", rows: store.get("lab", []) };
  const root = el('<article class="exp"></article>');
  page.append(root);
  root.append(head("lab", "A laboratory", "You come with nothing. You experiment, you say what you believe, and the page tries to break it. *What survives is what the readings will prove.*"));
  const box = el(`<div class="lab"><section><div class="lab__set"></div><div class="lab__see"></div><p class="lab__told" aria-live="polite"></p></section><section><h2>Your trials</h2><div class="lab__table"></div></section></div>`);
  root.append(text("Beads in some colours are laid in a row of length $n$. **Take the first bead and put it at the end.** Do this again and again, and a row runs through a small family of rows. Some rows do not change at all.", "lead"), box);
  const $ = (s) => box.querySelector(s);
  function families(n, k) {
    const seen = new Set(), out = [];
    for (let c = 0; c < k ** n; c++) {
      const w = [...Array(n)].map((_, i) => Math.floor(c / k ** (n - 1 - i)) % k);
      if (seen.has(w.join(""))) continue;
      const f = [];
      for (let v = w; !seen.has(v.join("")); v = [...v.slice(1), v[0]]) seen.add(v.join("")), f.push(v);
      out.push(f);
    }
    return out.sort((a, b) => a.length - b.length);
  }
  function draw() {
    const { n, k } = S, all = k ** n;
    $(".lab__set").replaceChildren(
      el("<p>Length</p>"), buttons([2, 3, 4, 5, 6, 7, 8, 9].map((x) => [`${x}`, () => { S.n = x; trial(); }, x === n])),
      el("<p>Colours</p>"), buttons([2, 3, 4].map((x) => [`${x}`, () => { S.k = x; trial(); }, x === k])),
    );
    const F = all <= 300 ? families(n, k) : null;
    $(".lab__see").innerHTML = F ? F.map((f) => `<span class="fam ${f.length === 1 ? "fam--one" : ""}">${f.map((w) => `<span>${w.map((c) => `<i style="background:${COL[c]}"></i>`).join("")}</span>`).join("")}</span>`).join("") : `<p>${all} rows are too many to draw. They are counted.</p>`;
    const sizes = F ? [...new Set(F.map((f) => f.length))] : null;
    $(".lab__told").innerHTML = inline(`**${all}** rows. **${k}** of them do not change. ${sizes ? `The families have ${sizes.length === 1 ? "the size" : "the sizes"} ${sizes.join(", ")}.` : ""}`);
    $(".lab__table").innerHTML = `<table><thead><tr><th>length</th><th>colours</th><th>rows</th><th>do not change</th><th>the others</th></tr></thead><tbody>${S.rows.map(([a, b]) => `<tr><td>${a}</td><td>${b}</td><td>${b ** a}</td><td>${b}</td><td>${b ** a - b} = ${factor(b ** a - b)}</td></tr>`).join("")}</tbody></table>`;
  }
  const factor = (m) => { const out = []; for (let p = 2; m > 1; p++) while (m % p === 0) out.push(p), (m /= p); return out.join(" · "); };
  function trial() {
    if (!S.rows.some(([a, b]) => a === S.n && b === S.k)) S.rows = [...S.rows, [S.n, S.k]].sort((x, y) => x[0] - y[0] || x[1] - y[1]);
    store.set("lab", S.rows);
    draw();
  }
  trial();

  const claim = el(`<section class="claim"><h2>Say a sentence</h2><p>Try at least six lengths before you do. Is the number of the other rows always a multiple of something?</p><p class="claim__s"></p><div class="answer" aria-live="polite"></div></section>`);
  root.append(claim);
  const after = el("<div></div>");
  root.append(after);
  const pick = (list, on, f) => { const s = el(`<select>${Object.entries(list).map(([k, v]) => `<option value="${k}"${k === on ? " selected" : ""}>${v[0].replace(/\$/g, "")}</option>`).join("")}</select>`); s.addEventListener("change", () => f(s.value)); return s; };
  const s = claim.querySelector(".claim__s"), ans = claim.querySelector(".answer");
  s.append("The number of rows and the number of rows that do not change leave the same remainder on division by ", pick(BY, S.b, (v) => (S.b = v)), ", ", pick(IF, S.i, (v) => (S.i = v)), ".");
  claim.querySelector(".answer").before(buttons([["Try to break it", test]]));
  function test() {
    const x = broken(S.i, S.b);
    if (x) {
      ans.innerHTML = md(`**Broken**, by length $${x.n}$ with $${x.k}$ colours. The other rows are $${x.k}^{${x.n}} - ${x.k}${x.k ** x.n < 1e9 ? ` = ${x.k ** x.n - x.k}` : ""}$, and that is no multiple of $${x.m}$. ${S.i === "any" || S.i === "odd" ? "What is special about the lengths that work?" : "The sentence says too much. Divide by something smaller."}`);
      return;
    }
    const best = S.i === "power";
    ans.innerHTML = md(`**It holds in every case that I tried**, up to length $40$ with $2$ to $5$ colours. *That is no proof.* ${best ? "And it says more than the sentence about prime lengths alone." : S.b === "p" ? "For a prime length this says the same as dividing by $n$. Does it hold for more lengths than the primes?" : "Can you make it say something about length $4$ or $9$ as well?"}`);
    if (after.childElementCount) return;
    after.append(
      say("lab-why", "Now it is your sentence. Why should it be true? Look at the sizes of the families for length $5$, for length $4$ and for length $6$.", "Turning a row of length $n$ makes families whose sizes divide $n$. If $n$ is a power of a prime $p$, a family has one member, or its size is a multiple of $p$. So the rows that change make up a multiple of $p$. $\\blacksquare$\n\nFor length $6$ there are families of two and of three, and their sum need not be a multiple of anything.\n\n*Nothing in this proof is about beads.* It works whenever a group whose order is a power of $p$ moves the members of a finite set."),
      readings("What the readings do with your sentence", [
        ["dev.grp.actions.fixed-point-congruence.modulo-p", "What does a prime see of a group action?", "your sentence, for any group of prime power order and any finite set"],
        ["dev.grp.actions.cauchy.rotating-tuples", "How does turning a word round prove Cauchy's theorem?", "put elements of a group in place of beads"],
        ["dev.grp.actions.lucas-congruence.rings-of-beads", "What do rings of beads know about prime numbers?", "count the rows by their colours, and remainders of binomial coefficients come out"],
      ]),
    );
  }
  root.append(verdict("What this idea is good at", `The reader arrives at the first reading with a sentence that is *theirs*, and with the example that broke the first attempt. A page that proves it has something to answer.

**What it costs.** It works when there is something to count, to draw or to compute. After it the inquiry is over. Nobody comes back to it, and the readings must do the rest alone.`));
}
