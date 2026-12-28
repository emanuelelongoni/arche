# Raising a reading

The owner, 27 December 2026: all existing readings and all new ones come to the raised form. The forms themselves are described in [library/developments/README.md](../../library/developments/README.md), "What the reader takes in hand". This page says how to go about it. It holds for mathematics, and for the mathematics in physics; readings in philosophy and the like have a design of their own.

Look first at the five readings that are named there, in the site and in their source. Then read the reading that you want to raise from beginning to end, with its `mathematics.yaml` and its drills, before you decide anything.

## What every raised reading has

1. **`<id>/again.yaml`**: one question for each part that carries an idea, and what to compare the answer with. The first lines before any heading, "What to take with you" and "Problems" get none. A good question asks why, or what goes wrong without something. A bad one asks for a number, or can be answered with yes. `say` has two to four sentences, with every hypothesis that the statement needs: it is read alone, far from the text.
2. **A decision about each of the five things below.** Write it in one line in the pull request, also when the answer is "none", with the reason.

## What a reading has where the mathematics asks for it

- **Something in hand.** Ask what the reader would like to vary, and what would then change. If there is an honest answer, build it. The best kind is an example of the reader's own that goes on through the text: a map drawn near the definition is met again at each theorem, and each time the page says what the theorem gives for *it*, also when it gives nothing. One such thread is worth more than four separate toys. Most readings will have one tool, some two or three, and some none. A reading about how a proof runs, or about words and signs, is often better without.
For the next four "none" is the usual answer.

- **"Read it as"** (`:::aloud`), only where a really new sign is introduced, or where nobody could guess from the mathematics they have met before how a sign is spoken (the owner, 27 December 2026). Whoever reads proofs says $q^n c$, $f : X \to Y$, $x_n$, $f'$, $a^{-1}$, $|G|$, $A \cup B$, $\lVert v \rVert$ or $\sum$ without help, and a note on such a sign is condescending. Candidates are $H \vee K$ ("H join K") or $\Gamma \vdash \varphi$ ("Gamma proves phi") where they first appear. Most readings have none. More than three rows in a reading are a fault. A note says how the sign is spoken, not what it means.
- **One statement in several settings** (`::worlds`), only if the settings are cases of one thing and each telling is exact by itself.
- **The proof on the bench**, first of all on the page of the theorem (level 0). In a reading only if its story turns on what each condition is for.
- **The map of proofs** (`::proofs <name>`), always, wherever a reading gives more than one proof of a statement (the owner, 27 December 2026: "Here and everywhere, when multiple proofs are presented"). It stands where both proofs are told and the text begins to compare them. The description is a dozen lines in `<id>/figures/<name>.yaml`; `dev.ana.contract.banach.repeating-a-step` has a small one. Each strut is a claim: what stands above uses what stands below. What the proofs share is one room. Two proofs of two different statements need no map, nor does a proof that is only mentioned in a margin note. A map that shows only what the text says does not change the mathematics. `plates.mjs` does not photograph it, so look at the page itself, at both widths.
- **A large picture** (`:::figure`), where the picture carries the thought. The small pictures in the margin stay, and need no replacement.

Leave out what does not help. A tool that only shows again what the text said, a slider without a surprise, a picture that has to be explained: these make a reading worse.

## What a tool must do

- The reader moves, and the page answers in a sentence. The sentence says what happened to *their* example, and why. Nothing moves by itself.
- It answers well in every state that can be reached. Try the empty set, the trivial group, zero, equal things, the largest size. Often the odd case is the best part: in `set-maps/own-map` an empty source gives an injective map without a way back.
- It begins with an example in which something happens, and offers two to four others by name, among them one for which the theorem says nothing.
- Met again further down, it says something new at once, before the reader moves anything. If it would only show the same plate a second time, leave it out there.
- It obeys the text: the same letters, the same names, the same order of a product, up is up.
- The text must read whole without it. So put it *after* the sentence that it makes tangible, and never refer to it as the only place of a claim.
- It works by touch, by mouse and with the arrow keys, and at a width of 390 as at 1440. It keeps its height while its words change (`--say`).
- Its mathematics stands in a file of its own, without React, and a unit test compares it with a list of all cases, or with the definition.
- What it says in general, for every example, is a claim. If no atom and no entry of `mathematics.yaml` states it, add an entry whose `lean:` has only `scope: To be written.` and `status: open`, without a path. Astra finds it. Numbers that the tool computes for one example need none.

## Where things go

One folder for each area, named by the second and third word of the ID: `dev.lin.svd.axes…` has `web/components/study/hands/lin-svd/`. There is no list to enter a tool in. `::live lin-svd/own-map show=eigen` shows the default export of `own-map.tsx` and hands it `show`.

- From `../kit`: `Scrub` (a number in a sentence), `Grip` (a point of a drawing, in one or two directions), `Choose` (one of a few), `kept` (the reader's example, shared by several tools of a page while it is open), `Mixed` (fractions). From `../numbers`: `clamp`, `dec`. The classes `duo`, `duo__say`, `big`, `lab`, `hands__acts` and `art` are in `web/app/hands.css`.
- A drawing with a `Grip` in it has `role="group"`, not `role="img"`: an image hides the points in it from a screen reader. `tools/hands.py` checks this. Give each `Grip` the `min` and `max` of its number, and `says` where the number alone does not tell the place. A drawing with nothing to take hold of stays an image.
- `lin-shared` has exact row reduction over the rationals and over the remainders by a prime, and a plane with two arrows to pull (from lane linear-1).
- `grp-foundations` has groups by their tables, all subgroups of a small group, and a dial (lane groups-1). `set-maps/layers.tsx` has rows of points with arrows between them, for maps between small finite sets (lane categories-sets). Until their pull requests are merged, look at them there and do not copy them.
- A picture whose content changes keeps one height, or the text below it jumps. It should also fill its place in the smallest case.
- The reading font has the raised digits 1, 2 and 3 but no others. Write powers with `<sup>`.
- A `.ts` file that a unit test reads must import other `.ts` files with their ending, or node cannot load it.
- Round coordinates that come from sine and cosine. Otherwise server and browser write different digits, and React complains.
- A tool brings its own style sheet, `import "./own-map.css"`. Look a class name up in all the others first. Change `kit.tsx`, `numbers.ts` and `hands.css` only by adding, and only for what two areas need.
- A `.ts` file and a `.tsx` file in one folder may not have the same name, nor two files that differ in capital letters only.
- An instrument that several readings of an area use (a permutation, a table of a group, a clock of remainders, a map of the plane, a graph) is one component with a value for each use. Look at the folders of others before you write one.
- Tests: `web/tests/unit/hands-<your lane>.test.ts` and `web/tests/browser/hands-<your lane>.spec.ts`, so that nobody shares a file. In browser tests open a page with `open` from `./plates`: it waits until the tools have come alive.

## How to see it

```sh
cd web && npx next dev -p 3190                                          # start it again after a change in library/
node scripts/plates.mjs http://localhost:3190 dev.a.b.c.d dev.e.f.g.h   # every plate on two sheets, build/plates/1440.png and 390.png
READINGS=dev.a.b.c.d,dev.e.f.g.h npx playwright test --trace off hands.spec -g "every width"   # after a build
```

The browser tests start servers of their own on 3177 and 3178, so take another port, and stop your server before `tools/check.py` runs. Stopping `npx next` leaves its child `next-server` running: stop that too. The same holds for the server on 3100 if you stop `tools/check.py` halfway. Do not work on the site while the tests run.

Look at every plate as a picture, and move it yourself into its odd cases. What reads well in the code often stands badly on the page: a label on a line, a sentence that says "some" of one thing, a name of a setting that does not fit the words before it.

Read the drills and pauses of the part before you place a tool. If it would show an answer, put it after them, and let it begin with another example.

A rule such as `width` in a class of another style sheet reaches SVG shapes too. Look a class name up in all style sheets before you use it.

A test calls an SVG group that consists of straight lines "not visible". Give it a wider area that can be hit, which a finger needs anyway.

## Finishing

- Correct what you find wrong in the text on the way, and say so in the pull request. Otherwise leave the wording alone: this is not a rewriting.
- Write `raised:` with today's date when all of this is done, and not before. `python3 tools/hands.py` checks the forms.
- Work in batches of about eight readings, one commit or more for each. If your session may push to one branch only, later batches come into the same pull request. It is not a draft. Its text has a table: reading, what the reader takes in hand, why, new claims. Run `python3 tools/check.py --base <base> --record`.
- **Say whether the mathematics changed** (the owner, 27 December 2026: Astra reviews a text if and only if its mathematics changed). In the front matter, beside `raised:`, stands `mathematics-changed: yes` or `mathematics-changed: no`. If you are not sure, it is `yes`; a missing line counts as `yes`.
  - `yes`: a new or changed claim in `mathematics.yaml`; a statement, hypothesis, proof step, example or number of the text that was changed, corrected or added; a sentence of a tool that holds for more than the example that the reader has made; an answer in `again.yaml` that says more than the page.
  - `no`: tools that show and compute what the page already says, "Read it as" notes, questions for coming back whose answers are in the page, large pictures of what is there, repaired markup.
  - A `no` counts only in the pull request that adds the line. Whoever changes the mathematics later sets it to `yes`.
  - A later pull request that changes only wording says so by command: `python3 tools/astra.py same --pr <number> reading:<id> --why "<what changed, who compared>"`. The same command serves pages, drills, designs and everything else. It refuses texts that are new or have new claims.
- Say in the pull request which readings changed their mathematics, and which claims have no certificate. New claims are certified as before. Astra's certificates come as pull requests into your own branch, and nothing notifies you. Look for them with `gh api "repos/emanuelelongoni/arche/pulls?state=open&base=<your branch>&per_page=100"`, and accept them as [astra-reviews.md](astra-reviews.md) describes.
