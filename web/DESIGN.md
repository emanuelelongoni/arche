# The reader: design

What `web/` looks like and why. Written before the code, and corrected where building it taught better. It uses the Archē design system in [`design/`](../design/README.md), "air and canopy": light, foliage ink, Newsreader italic headings, hairlines, glass panes, the leaf mark. It is a first version and is expected to be replaced.

## The pages

| Page | What it is for |
|---|---|
| `/` | The garden: one tree for each subject, with every written or gathered development and every atom it shows, from far away to close. |
| `/read/<development>` | One development, to be read like a chapter; or, while it is only gathered, its question and the atoms it will be built from. |
| `/atom/<atom>` | One atom of the catalogue, with what belongs to it. |
| `/inquiry/<name>` | One inquiry: its question, the answer it teaches, its spine and its side branches, what it takes from other inquiries. |
| `/plan`, `/plan/<tree>` | The whole plan: every subject with its treatises and inquiries, designed or only outlined, the ideas that run through several subjects, and the seven questions. |
| `/library/<subject>` | What the library has of a subject, in the order of chapters; a page for each chapter. Only ring theory has one. |
| `/next` | What to do now, for 15, 30 or 60 minutes: what comes back, how to go on, a step deeper or across. Assessments of each subject, and where one is. |
| `/find` | The whole library: by name, by another name, by a formula or by a question. The garden holds three subjects so far, and the library many more; this and the next are the ways to the rest. |
| `/library` | All subjects, each with its families, which are the clusters of the catalogue. |
| `/family/<cluster>` | One family: its definitions and statements, each after what it needs, then its examples, false claims and exercises, folded. |

The home page is for finding one's place and the others are for reading. The home page has almost no words and no chrome; the reading pages have no graph.

## The garden

The trees stand on one ground line, in the order of the plan: groups, linear algebra and rings so far. A tree is a subject of the plan in `docs/proposals/levels`, and it stands here as soon as one of its inquiries is designed in full. Only designed inquiries have a canopy, because an outline has questions and statements but nobody has yet thought about the way through them. Where the canopies stand is in `data/garden.json`; without a place there they are put in tiers by what they need. The feet are on the same line, whatever the heights, and a small tree keeps enough ground for its name.

At the farthest distance there are the crowns, a short name in each canopy, and below the ground line the name of each tree, large, under its trunk, with what is written in it and what is only gathered. A canopy gives its question when it is wide enough on the screen to hold it, which is when one stands before a single tree. That view is what the first version opened with, and group theory looks in it as it did.

**Roots.** What one subject takes from another runs below the ground, from trunk to trunk, one strand for each pair of inquiries. Below ground and not among the branches, because a branch from one crown to the other would pass behind canopies it has nothing to do with, and because the ground is where a tree takes from. A *need* is a solid root, thickest at the tree that takes; a *comparison*, which nobody has to read first, is a dotted line. Strands come from the plan only: what a reading needs from another tree, or else what helps it and where it leads. Pointed at, tapped or in focus, a strand darkens with the two canopies it joins, and a note says what it joins, which of the two kinds it is, and why. Nearer, on a wide screen, each strand carries the names of its two inquiries; on a phone the note alone names them. A strand stands for a pair of inquiries, and its note gives all the reasons. The short roots at each foot join nothing and only hold the tree up.

Three dimensions, or a garden one walks through, are the direction and not this version.

## A tree

It grows from a ground line at the bottom of the scene to the top. What is lower is needed by what is higher. Nothing in it is decoration that pretends to be data: **each leaf is one atom**, each frond one development, each canopy one inquiry, and each branch between canopies or fronds a need that the plan records. Only the twigs from a stem to its leaves are there to hold the leaf up.

One idea carries the three levels: the same leaves are drawn at every distance and only their arrangement changes.

| Level | The leaves | The branches | The words |
|---|---|---|---|
| 3, the garden | As in level 2. | The roots between the trees. | The name of each tree under its trunk; the names of the inquiries, smaller and without their questions. |
| 2, far | Scattered as foliage through the canopy of their inquiry, thicker toward its edge, leaving a clearing for the title. | Tapering trunks, each rising from the inquiry most needed; slighter links between inquiries are thin vines. | The inquiry's name in display italic, its question below. |
| 1, nearer | Gathered into fronds, one per development: leaflets in pairs along a curved midrib. A longer frond has more atoms. | The spine is the main stem, thick at the root. Tangents and bridges leave it as thinner, lighter side branches. | The development's title beside its frond. |
| 0, near | Unfolded from the frond into a shrub of its own, each leaf above the leaves it needs. | One stem from the bottom centre, with a bough to either side on a wide screen. An atom's proofs, examples, false claims and problems grow on that atom's own sprig, and a witness from the tip of its false claim. The stems of the levels above are gone. | The atom's title beside its leaf, on the outer side, or its first words if it has none; the development's title below the sheet. |

**What moves.** Zoom is the one parameter. Between level 2 and level 1 the leaves leave the foliage and gather along their midribs, the canopy's wash thins to a hairline outline, the trunks fade and the inner stems come up. Between level 1 and level 0 the frond turns upright, its foot moves to the middle of the sheet that swells around it, its midrib lengthens into a stem, the boughs and then the sprigs grow out, and the leaves take the shape of their kind. Leaves do not all start together: each has a small delay, from its place on the midrib, so that a transition reads as growth and can be stopped half way. Words cross-fade; they never scale, never fall below 12 px and never overlap: a label with no room is faded out, inquiries before developments before atoms, and within a level the spine first.

**Shape.** No two leaves have the same angle, no two stems the same bend, no two canopies the same outline: each is varied by a hash of its id, so the picture is the same at every visit. Canopies are washes in three uneven layers, like watercolour, with a hairline. There are no circles joined by straight lines.

**Words and lines at level 1.** The question of a development stands under its frond, on the frond's side. Where a stem or the words of another would be in it, the nearest free place is taken instead: a little further out or down, in longer or shorter lines, above the frond, or on the other side. The place is found once for each size of the screen, as seen when the whole canopy is in view, and kept, so that words do not wander while one zooms.

**Words and lines at level 0** have separate ground: stems and twigs keep to the inner side of the leaves and words to the outer side, so no line crosses a word. That is why the shrub is laid out in the pixels of the opened sheet, and again when the window changes size. Where there is not room for every title, what hangs on an atom gives way before the atom: statements and definitions are named first, the rest when pointed at or nearer. What an atom needs is drawn as threads only while it is pointed at or in focus.

What an atom hangs on is what it proves, refutes or solves; failing that, a recorded relation (example of, contrasts with, illuminates); failing that, the last statement or definition it needs. One with none of these stands on the stem. Whatever an atom needs stands lower than it does, also when the two hang on different things: an example, a false claim or a problem that needs something from further up leaves its place and grows higher on a sprig of its own. The one exception is a circle in the library itself, where the definition of a normal subgroup and its equivalent conditions each name the other; there the one read first stands lower.

**Kinds of atom** (level 0) are told by shape first, then by fill, then by tone:

| Kind | Leaf |
|---|---|
| Statement | Full leaf, solid `--canopy`, veins in light |
| Definition | Broad leaf, `--canopy-tint`, outlined, veined |
| Proof | Long narrow leaf, `--moss` |
| Example | Small round leaf, `--mastery-learning` |
| False claim | Outline only, with a piece bitten out |
| Witness | Small bitten leaf, filled `--sage` |
| Problem | A berry, `--vellum` with an evergreen outline |
| Technique, comparison and the rest | Three-lobed leaf, `--sage` |

A small key names them when level 0 is reached.

**States.** *Written*: a frond. *Gathered* (in a designed inquiry and not written, but the atoms it will be built from are in the library): a frond with its real leaves, in the pale green of young foliage, on a dashed midrib as thin as a hair, with the words "to come" by its question. It unfolds like the others; the stem stays dashed and the edge of its sheet too, and the leaves take the shapes and colours of their kinds, since the atoms are as real as any. *Planned* (not written, and its atoms not either): a bud, a closed outline on its stalk with its handle in italic and nothing to open. *Hovered*: the leaf or frond darkens and its branches come forward, others recede a little. *In focus* (keyboard): the same, with a hairline ring in `--canopy`. What only helps is dotted.

**Moving about.** Wheel or pinch zooms to the pointer; dragging pans with a little inertia; a click on a canopy or frond flies to it; a click on a leaf opens its page. The header says where one is, and holds the one button that opens the development or inquiry in view. Escape and the small control at the top step out one level, at the end to the garden. Among the trees the arrow keys also reach the roots, which lie below them. Tab enters the plant; arrow keys go to the nearest neighbour in that direction; Enter goes in, then opens. The view is in the URL (`?in=…&x=…&y=…&z=…`, `?in=<tree>`, or `?at=<development>`), so Back returns to the same place.

**Wind.** After a movement the leaves sway by a degree or two and come to rest in a few seconds, after which nothing is drawn. Under `prefers-reduced-motion` there is no wind, no inertia, and flights become a short cross-fade to the new place.

**The list.** The inquiries and readings as nested lists of links, one keypress or click away ("As a list"), and always present for a screen reader.

**For now the tree stops at the readings.** The smallest thing on it is a reading, and a click on one opens it. The level inside a reading, described above as level 0, is switched off (`INTO_READINGS` in `lib/plant/layout.ts`; while it is off, the page does not carry that level either) and waits for higher levels: its shape is meant for a whole reading in a much larger plant, a leaf for an inquiry, a bubble for a group of inquiries, and a tree for the levels above. Nothing of it was removed.

## Reading

- Newsreader at 19 px on 1.62, measure 34 rem, which is about 68 characters; 18 px on a phone. Headings italic, `--ink`. KaTeX at 1.04 em, set on the server. A wide display scrolls inside its own line and never widens the page; on a wide window it may first use some of the right margin.
- **Atoms** are set apart as a book sets a theorem: a hairline rule at the left in `--moss`, the kind in small capitals, the title in italic, then the body at the same size as the prose. False claims take the `--miss` rule. No boxes and no shadows round mathematics. An opening in bold that only repeats the title is left out, and conditions that run along one line are set one under the other.
- **Exercises** are the one place where the page asks for an answer, so they are the one place with a pane: `--air-2`, hairline, `--r-lg`. The verdict is a chip, `.chip-ok` or `.chip-miss`, with the explanation under it.
- Solutions are folded.
- The way back to the plant is always at the top left, next to the mark, and lands on the node one came from.
- The foot of a reading says where to go next and which side paths leave from here.

## A reading

*A prototype, tried on `dev.grp.cosets.lagrange.equal-cosets` and `dev.grp.cosets.product-formula.ambiguity`.* A development is called a reading on its page. The rule behind all of it: the eye never has to leave the sentence it is on, and what helps stands beside that sentence.

**The page begins with the mathematics.** Title, then the first sentence. No purpose, no list of what is assumed, no status, no counts. That the reading is a draft, and which answers have a Lean certificate, stands at the foot.

**The way through** (`Way.tsx`). A stem stands at the far left, one bud for each part. Buds behind the reader are filled, and where the reader is the bud has opened into a leaf. The words show while the page is at its top, and after that when the pointer or the focus is on the column; between 1000 and 1340 px they lie over the edge of the text on their own ground. Below 1000 px a button, "Contents", opens the same list.

**Notes in the margin.** From 1000 px on, the text has a margin of 228 to 256 px on its right. A note belongs to a phrase, and the phrase is its mark, underlined with dots; there is no raised number, which beside a formula would read as an exponent. Pointing at either one brings out both. The note starts on the line of its phrase and gives way downward to the note before it. Below 1000 px the phrase carries a small plus, and a touch unfolds the note under it. It works without scripts.

What a note is for: a picture of what the sentence says; a habit of mind worth naming; a small proof or a warning that would break the thought if it stood in the text. The text must read whole without its notes.

**Figures in the margin** are SVG files in the reading's `figures/`, 256 units wide, drawn with classes from `reading.css` and no colours of their own: `a`, `b`, `c` for three things to tell apart (solid canopy, solid moss, hollow, so that they differ without colour), `wash` for a region, `l` for a line, `h` for a hairline, `i` for a letter that stands for something. A region is a leaf, a set of points is dots, a map runs downward.

**A pause** asks the reader to stop and think, in italic behind an empty bud. What there is to say about it is folded. At most three in a reading, and only where a guess is worth making.

A question of yes or no has a bubble with *Yes*, *No* and *Not sure* instead (`Ask.tsx`). One press answers and opens what there is to say. *Not sure* is an answer like the others and is never marked as wrong.

**Notes are always shown.** In the margin each stands beside its phrase, or beside the paragraph it belongs to, and waits for the one above it. Where there is no margin it follows the paragraph, so that it does not cut a sentence in two. A teacher's note opens with a few words in canopy that could stand alone.

**Drills** (`Pile.tsx`, `Drill.tsx`; the content is in [library/drills](../library/drills/README.md)). They take little height: one at a time, the next one behind it, and a circle for each. A circle is full for a right answer without help and half full otherwise; there is no score and no streak. Every drill has *Show me*. A finished pile closes to a line. A drill whose numbers change is one case of a list that Lean wrote; the page fetches the list of the family, draws a case not met before, and computes no answer. The exception is a drill that asks for an example: a small program tests what the reader made (`study/Make.tsx`). How far one has come, and each answer with the id of its drill, is kept in the browser (`lib/study/drilled.ts`), and not yet in the account.

**An atom beside the text** (`Sheet.tsx`). The name of a statement leaves for its own page ("A theorem", below). Any other link to an atom, inside a sentence, opens it in a sheet from the right, over the reading, with its proofs and examples; the reading stays where it was. Links inside the sheet stay in the sheet, with a way back. The links are ordinary ones: a new tab, a middle click and a page without scripts reach the atom's own page.

**The map of proofs** (`lib/proofmap.ts`). Where a statement has more than one proof, a picture shows how they hang together. It is read as it grows. Under the ground is what the proofs have in common that is not about this subject, such as "a map, a partition and a relation are one thing"; each proof is a stem that rises from it; they meet again in the statements they share; the conclusion is at the top. It is one body, grown and not drawn: rooms and struts are melted together with fillets, so it has the look of a printed bracket or a bone, thick where much depends on it and open where nothing does, with the printer's layer lines along its edge. Rules:

- a strut is a true dependence: the words in the upper room use those in the lower one. A heavier one matters more;
- a shared statement is one room, never two copies;
- the same words stand in two rooms only to show that two steps are the same;
- there are two shapes, wide and narrow, from one description, and no label is shrunk to fit.

The description is a YAML file of rooms and struts; the body is computed when the site is built, so the next one costs a dozen lines.

## What next

- **A session, as a list or one thing at a time** (`study/Next.tsx`, `Session`). It stays as it was laid out while one works through it. The two forms are there to be compared; one of them will go.
- **One reading, large, with its reason in words**, then two others behind a fold. The reason names what the choice was made by: what the reading needs and whether the reader seems to have it, what stands on it, the aim if there is one. No percentage, no score, no clock, no streak. The minutes a reading takes are a rough help for choosing.
- **A question of the placement says nothing about the answer**: no verdict, no colour. All answers and explanations are at the end, folded. *Not sure* stands beside *Answer*, as large.
- **What comes back is a question, never the page again** (`study/Asked.tsx`). After a miss and its explanation the same is asked in other words.
- **The plant** (`study/Grown.tsx`) is the plan of the readings of one subject, the needed below. A full leaf is had, a pale one uncertain, a bright one proposed, an outline later. Every leaf is a link: nothing is locked, and nothing is greyed so that it looks locked.
- **The reader may contradict it** everywhere: *I know this*, *I do not*, *Not this week*.

## A theorem

The name of a statement in a reading opens a page with everything there is about it (`app/atom/[id]`, `lib/theorem.ts`). From the top: the statement as it stands; its proofs, with their steps, what each uses and how they differ, which is folded; how far the idea of a proof reaches and where it stops, which is not folded, because it is for everybody (`lib/reach.ts`); its neighbours; examples; what is false nearby; exercises; what it rests on and what rests on it; the readings that tell it.

Before each proof stands what one needs to follow it, beyond what the statement itself needs. Everybody sees that. Where a theorem has several proofs, somebody who is signed in and of whom enough is known gets them in the order in which they can follow them (`components/study/Routes.tsx`, `arrange` in `lib/study/next.ts`). Enough is an assessment at `/next`, or eight answers about four of its readings from working in Archē (`knows`). First come the proofs of which the reader probably has everything, and these say so ("You seem to have what it needs"); then the fewer things are probably lacking, the earlier. Visitors, readers of whom little is known, and whoever follows a link to one proof see the proofs as they are listed. Nobody is asked anything on the page.

An atom that much rests on has a page that teaches, written in [library/pages](../library/pages/README.md) (`lib/pages.ts`). It is set as a reading, with drills, notes and pictures in the margin, and its neighbours are listed by kind, each with a word on how far the likeness goes. What the library lists stands below it, without what the page has named already.

Elsewhere the neighbours are drawn as a compass: stronger statements above, weaker ones below, the same idea elsewhere to the left, what it is easily confused with to the right. A side with nothing on it is left out. The way back goes to the place in the reading one came from.

## Writing

One may write anywhere: on a reading, a statement, an inquiry and the tree.

- **A pencil just writes.** No mode has to be entered. A finger still scrolls, and a tap of the pencil is a click. With a mouse, or for the other tools, one opens the pencil case at the bottom right: pen, highlighter, eraser, three inks, a note, a whiteboard, a link, a live object, undo and redo.
- **A mark belongs to the words it was made beside**, not to a place on the screen. It is kept with the nearest passage, so it stays there when the window narrows. If the passage is rewritten, the mark is still kept, but has lost its place.
- **Whiteboards have no edge.** One is put beside a passage, or on another whiteboard, and opens from there. Two fingers zoom, one finger moves.
- **The desk** (`/desk`) holds all whiteboards, the pages kept, the pages written on, and solutions.
- **Mathematics is entered in one field** (`components/study/MathField.tsx`), typed or by hand. Typed text may mix words, LaTeX and Unicode. Every formula is set where it stands, and opens as text while the caret is in it. The keyboard has first the signs that the question uses, and the rest under "More". By hand, the strokes are kept as strokes, and the field opens as paper where a pencil has been used before. It is the only field for an answer: a problem has it under it, a note on a whiteboard is one, and whatever else asks for words uses `components/study/Answer.tsx`. An answer is kept as `answer:<id>`, with the typed text, the strokes, the page and the size asked for; the id is the atom's or reading's, and `/` with a short name where one of them asks several things. The three exercises marked by computing with a typed expression (`components/Check.tsx`) still have their own line.
- **Handwriting is read only when asked**, and line by line: each line of ink with its words below it, uncertain ones marked. The reader puts them right and says "This is what I wrote". The ink is never replaced.
- **A review by a model** is the answer given back as a teacher gives back written work, not a reply in a chat (`components/study/Review.tsx`, `lib/study/marked.ts`). The learner's words, or their ink, stand on their own paper with wide lines, and all marks are in `--redpen`: a drawn line under an error, a broken one and a caret at a gap, a question mark at what is unclear, and a slip of the pen struck out and mended above. What the reviewer has to say is in `--font-hand`, in a margin where there is room for one and otherwise between the lines, under the line it is about. Numbers join notes to passages only where there are several, and in circles, since a raised number would read as an exponent. In ink the whole line is marked and the note quotes the passage, because its place in the line is not known. It never says "correct". The foot is in print and says that a machine wrote it: the hand must not hide that. The reader can disagree.
- **Everything is kept in this browser** (IndexedDB) until there are accounts. Clearing the browser's data loses it, and Safari may clear it for a site not visited for a week of use. So the foot of the desk offers **a copy as a file** (`lib/study/backup.ts`). Bringing one back only adds: strokes and things from both sides stay, of one thing the later form stays, and of two different solutions to one problem the earlier goes on a whiteboard.
- **Every record carries the version of its form.** Whoever changes the form raises `VERSION` in `backup.ts`, adds the step to `upgrade`, and adds a test with a record of the old form.

**Taking something away.** Everything one has placed carries a cross at its corner, always in sight. The eraser takes away the thing it is put down on, Delete the one that is focused, and the bin in the pencil case everything on the page. Each time the page offers to put it back.

A **live object** is one entry in `components/study/objects.tsx`: a name, a first state, and a component that shows a state and reports a new one. The same object can stand in a reading, on a page and on a whiteboard.

## Gathered developments

The page has the question, the opening and the answer, then the atoms the reading will be built from, in full, set as in a development, each after everything on the page that it needs, a proof as soon after its statement as that allows. The prose that would lead from one to the next is what is missing, and nothing is put in its place.

What is gathered is what the design names: the statements, the proofs, examples and false claims it chose, and for a statement without a chosen proof all its proofs. The page opens with the opening and the answer of the design. When the reading is written, the address leads to it.

## By subject

The ring theory atoms that no development uses are most of them, and a plant with two thousand leaves on no branch would say nothing. They are given under ten subjects, each a page with its entries in order, each entry our description of it and links to our atoms. Exercises are marked, and an entry that a development uses links to it. The pages name no book and give no counts. They are reached from the page of the subject in the plan.

## Tokens

Surfaces `--air`, `--air-2`, `--air-3`, `--vellum`; text `--ink`, `--ink-3`, `--ink-4`; the greens for the plant only; `--rule` and `--rule-strong` for hairlines; `--glass-*` for the header and the key; `--ok` and `--miss` for verdicts; `--ease-rail` and the durations for interface motion. `design/tokens.css` and `design/base.css` are imported, not copied. `--font-display`, `--font-body` and `--font-mono` are pointed at the families `next/font` loads. The ē of Archē has a small file of its own, so that no page fetches the whole extended alphabet for it.

New tokens, in `app/globals.css`, because the system has none for them: `--measure` (34 rem), `--fs-read` (19 px) and `--lh-read` (1.62) for long reading.

## Phone

The garden has a second arrangement for a tall screen. The two trees still stand side by side, because one ground is what makes them a garden and the roots have to lie between them; so the first view shows crowns, trunks and the two names, and the inquiries are named when one goes to a tree. In each tree the canopies climb in a zigzag and each is narrow and tall, with the same rules and the same leaves. An opened sheet is as wide as the screen and has the one stem without boughs; a development with many atoms makes a sheet taller than the screen, entered at its foot. One finger pans, two zoom, a tap flies or opens. Reading pages lose their side margins and nothing else.

## Left out on purpose

Accounts, progress and mastery (so none of the mastery meanings, though one of those greens is borrowed), search, comments, analytics, dark mode, deployment. No minimap, no filters, no layout controls. No third dimension.
