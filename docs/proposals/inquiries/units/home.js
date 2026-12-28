// The start page: five ideas of a unit, drawn on one line of time, and what our own library says about the order.
import { el, inline, md } from "./kit.js";

/* i: the inquiry, r: a reading, o: a reading one may leave out. */
const LINES = {
  carry: "irirrii",
  lab: "iiirrr",
  word: "iiwrrr",
  thread: "rrriii",
  chain: "iiiiii",
};
export const line = (k) => `<span class="line line--${k}" role="img" aria-label="${{ carry: "The inquiry opens, readings come between, the inquiry closes", lab: "The inquiry, then the readings", word: "The inquiry ends in a definition, then the readings", thread: "The readings, then the inquiry", chain: "The inquiry alone, with readings to look things up" }[k]}">${[...LINES[k]].map((c) => `<i class="${c}"></i>`).join("")}</span>`;

const IDEAS = [
  ["carry", "A question you carry", "around", "You try the question, and you get stuck. *Where* you are stuck decides what you read. You come back, and your answer has changed. At the end you defend it.", "How many groups have fifteen elements?"],
  ["lab", "A laboratory", "before", "You experiment until you dare to say a sentence. The page tries to break it. If it survives, it becomes the heading of the readings, and they prove *your* sentence.", "When does a number prove that a thing is there?"],
  ["word", "A missing word", "before", "You need something that has no name yet. You make it, you find out what it must satisfy, and only then you learn what it is called.", "When can the parts themselves be multiplied?"],
  ["thread", "A common thread", "after", "You know three proofs. What are they all doing? You take them apart, find the one idea, and use it on a wish that you have never seen.", "When does a number prove that a thing is there?"],
  ["chain", "A chain of problems", "instead of", "Nobody explains anything. You prove the theorem yourself, one small problem after another. The readings are where you look if you give up.", "Why is there an element of order three?"],
];

export function home(page) {
  page.append(el(`<article class="hm">
    <header class="hm__head"><h1>A reading gives an answer. An inquiry is a question that <i>you hold until you can answer it.</i></h1></header>
    <section class="hm__chart"><p class="hm__key"><span class="line"><i class="i"></i></span> you find out &nbsp; <span class="line"><i class="r"></i></span> a reading tells you</p>
      ${IDEAS.map(([k, name, when, what, q]) => `<a href="#${k}" class="idea"><div class="idea__line">${line(k)}<b>${when} the readings</b></div><div><h2>${name}</h2><p>${inline(what)}</p><p class="idea__q">Try it: ${q}</p></div></a>`).join("")}
    </section>
    <section class="hm__text"><div><h2>Is an inquiry read before its readings?</h2>${md(`Not as a rule. **It opens before them and closes after them.** Two things can change this.

- *You cannot even be wrong yet.* If the question has words that mean nothing to you, no try is possible. Then a reading comes first.
- *The question is about the readings.* "What do these proofs have in common?" has no sense before one has seen them.

So a page that must be read as a whole, before or after, has the wrong shape. An inquiry needs a beginning, places to come back to, and an end.`)}</div>
    <div><h2>What our own map says</h2>${md(`We looked at the 78 inquiries that are designed, with their 408 readings, and at every reading that has at least nine others under it, 201 in all. We took each as somebody's goal.

- In the middle case the way to it has **17 readings from 7 different inquiries**.
- In the middle case **not one** of these inquiries is read to its end.
- Fifteen inquiries of algebra need each other in a circle. Taken whole, *no order of them works*.

A student who has a goal meets pieces of many inquiries. What can hold the pieces together is a question that stays open.`)}</div></section>
    <section class="hm__path"><h2>A good order towards a goal</h2>${md("**Questions go down, answers come up.** Take the goal *How many groups have fifteen elements?*")}
      <div class="orders"><div><h3>As the map has it today</h3><div class="orders__row">${'<i class="r"></i>'.repeat(26)}<i class="i"></i></div><p>26 readings first, by the list of what each reading needs. The question that they were for comes last. (The map asks it for any two primes, and not only for 15.)</p></div>
      <div><h3>With a question that you carry</h3><div class="orders__row">${'<i class="r"></i>'.repeat(5)}<i class="i"></i>${["rrr", "rr", "r"].map((s) => `<i class="j"></i>${'<i class="r"></i>'.repeat(s.length)}<i class="j"></i>`).join("")}<i class="i"></i></div><p>Five readings for the words: group, order, subgroup. If you know them, you start at the goal. You try, and three smaller questions appear. You choose which to follow. Each sends you to a few readings, and each comes back with a piece. The way is shorter for another reason, too: this question can do with Cauchy's theorem, and the map goes over the theorems of Sylow.</p></div></div>
      ${md("The student decides three things: which question to follow first, whether to read or to try once more, and whether to take an answer *on credit* and prove it later. The page keeps the list of what is open and what is owed. [Go this way yourself.](#carry)")}</section>
    <section class="hm__text"><div><h2>What I would do</h2>${md(`Take **the question you carry** as what an inquiry *is*. The others are ways to begin it or to end it.

- Begin with a **laboratory** when the answer is a sentence.
- Begin with a **missing word** when the question is "what is it?".
- End with a **common thread** when the readings can be done in any order.
- Offer the **chain** as a second way through, for a student who wants to do it all alone.`)}</div>
    <div><h2>What speaks for it, and against it</h2>${md(`Trying first helps on two conditions, says a [review by Loibl, Roll and Rummel (2017)](https://cris.iucc.ac.il/en/publications/towards-a-theory-of-when-and-how-problem-solving-followed-by-inst/): the student compares cases that differ in the right place, or the teaching builds on what the student has tried. A list of readings after a nice puzzle does neither.

There is evidence against it, too. When many things must be held in mind at once, students did better if [the explanation came first](https://link.springer.com/doi/10.1007/s10648-019-09500-5) (Ashman, Kalyuga and Sweller, 2020). So the tries here are small, and a reading is always one step away.

We know both articles from their abstracts only. We found no test of pages like these.`)}</div></section>
    <p class="hm__note">Experiments by Opus 5.6. Nothing here is certified in Lean or independently reviewed. Some links may lead to readings that are not online yet.</p></article>`));
  // The kit writes site links; a link inside this page needs its own.
  page.querySelectorAll(".hm__path p").forEach((p) => (p.innerHTML = p.innerHTML.replace("[Go this way yourself.](#carry)", '<a href="#carry">Go this way yourself.</a>')));
}
