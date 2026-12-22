# The reader: design

What `web/` looks like and why. Written before the code, and corrected where building it taught better. It uses the Archē design system in [`design/`](../design/README.md), "air and canopy": light, foliage ink, Newsreader italic headings, hairlines, glass panes, the leaf mark. It is a first version and is expected to be replaced.

## The pages

| Page | What it is for |
|---|---|
| `/` | The garden: one tree for each subject, with every written or gathered development and every atom it shows, from far away to close. |
| `/read/<development>` | One development, to be read like a chapter; or, while it is only gathered, its question and the atoms it will be built from. |
| `/atom/<atom>` | One atom of the catalogue, with what belongs to it. |
| `/inquiry/<name>` | One inquiry: its question, the answer it teaches, its spine and its side branches, what it takes from other inquiries. |
| `/library/<subject>` | What the library has of a subject, in the order of chapters; a page for each chapter. Only ring theory has one. |

The home page is for finding one's place and the others are for reading. The home page has almost no words and no chrome; the reading pages have no graph.

## The garden

Two trees stand on one ground line, group theory at the left and ring theory at the right. A tree is a subject, and everything about it is data in `data/inquiries.json`: its name, its inquiries with their maps, where its canopies stand (or nothing, and they are placed by what they need), and its chapters if it has them. A third tree is a third entry there and needs no code. The trees stand side by side in the order of that file, with their feet on the same line, whatever their heights.

At the farthest distance there are the crowns, a short name in each canopy, and below the ground line the name of each tree, large, under its trunk, with what is written in it and what is only gathered. A canopy gives its question when it is wide enough on the screen to hold it, which is when one stands before a single tree. That view is what the first version opened with, and group theory looks in it as it did.

**Roots.** What one subject takes from another runs below the ground, from trunk to trunk, one strand for each pair of inquiries. Below ground and not among the branches, because a branch from one crown to the other would pass behind canopies it has nothing to do with, and because the ground is where a tree takes from. A *need* is a solid root, thickest at the tree that takes; a *comparison*, which nobody has to read first, is a dotted line. Strands come from three places only: the table in the overview of the ring maps, whose rows `across` in the data file names; the "Assumes" lines of the developments; and the `requires` of ring atoms that name an atom the group theory tree shows. Pointed at, tapped or in focus, a strand darkens with the two canopies it joins, and a note says what it joins, which of the two kinds it is, and why. Nearer, on a wide screen, each strand carries the names of its two inquiries; on a phone the note alone names them. A strand is told for a pair of inquiries even when a single atom passes along it, and the note then names that atom. The short roots at each foot join nothing and only hold the tree up.

Three dimensions, or a garden one walks through, are the direction and not this version.

## A tree

It grows from a ground line at the bottom of the scene to the top. What is lower is needed by what is higher. Nothing in it is decoration that pretends to be data: **each leaf is one atom**, each frond one development, each canopy one inquiry, and each branch between canopies or fronds a dependency that a map records. Only the twigs from a stem to its leaves are there to hold the leaf up.

One idea carries the three levels: the same leaves are drawn at every distance and only their arrangement changes.

| Level | The leaves | The branches | The words |
|---|---|---|---|
| 3, the garden | As in level 2. | The roots between the trees. | The name of each tree under its trunk; the names of the inquiries, smaller and without their questions. |
| 2, far | Scattered as foliage through the canopy of their inquiry, thicker toward its edge, leaving a clearing for the title. | Tapering trunks, each rising from the inquiry most needed; slighter links between inquiries are thin vines. | The inquiry's name in display italic, its question below. |
| 1, nearer | Gathered into fronds, one per development: leaflets in pairs along a curved midrib. A longer frond has more atoms. | The spine is the main stem, thick at the root. Tangents and connections leave it as thinner, lighter side branches. | The development's title beside its frond. |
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

**States.** *Written*: a frond. *Gathered* (in a map and not written, but the atoms it will be built from are in the library): a frond with its real leaves, in the pale green of young foliage, on a dashed midrib as thin as a hair, with the word "gathered" by its question. It unfolds like the others; the stem stays dashed and the edge of its sheet too, and the leaves take the shapes and colours of their kinds, since the atoms are as real as any. *Planned* (in a map, not written): a bud, a closed outline on its stalk with its handle in italic and nothing to open. *Hovered*: the leaf or frond darkens and its branches come forward, others recede a little. *In focus* (keyboard): the same, with a hairline ring in `--canopy`. Optional edges of the maps are dotted.

**Moving about.** Wheel or pinch zooms to the pointer; dragging pans with a little inertia; a click on a canopy or frond flies to it; a click on a leaf opens its page. The header says where one is, and holds the one button that opens the development or inquiry in view. Escape and the small control at the top step out one level, at the end to the garden. Among the trees the arrow keys also reach the roots, which lie below them. Tab enters the plant; arrow keys go to the nearest neighbour in that direction; Enter goes in, then opens. The view is in the URL (`?in=…&x=…&y=…&z=…`, `?in=<tree>`, or `?at=<development>`), so Back returns to the same place.

**Wind.** After a movement the leaves sway by a degree or two and come to rest in a few seconds, after which nothing is drawn. Under `prefers-reduced-motion` there is no wind, no inertia, and flights become a short cross-fade to the new place.

**The list.** The same content as nested lists of links, one keypress or click away ("As a list"), and always present for a screen reader.

## Reading

- Newsreader at 19 px on 1.62, measure 34 rem, which is about 68 characters; 18 px on a phone. Headings italic, `--ink`. KaTeX at 1.04 em, set on the server. A wide display scrolls inside its own line and never widens the page; on a wide window it may first use some of the right margin.
- **Atoms** are set apart as a book sets a theorem: a hairline rule at the left in `--moss`, the kind in small capitals, the title in italic, then the body at the same size as the prose. False claims take the `--miss` rule. No boxes and no shadows round mathematics.
- **Checks** are the one place where the page asks something, so they are the one place with a pane: `--air-2`, hairline, `--r-lg`. The verdict is a chip, `.chip-ok` or `.chip-miss`, with the explanation under it.
- Solutions are folded.
- A quiet line under each title says that the text is a draft and not yet accepted. Lean is mentioned only where the data holds a link, always with its scope.
- The way back to the plant is always at the top left, next to the mark, and lands on the node one came from.
- The foot of a development says what comes next on the spine and which tangents leave from here.

## Gathered developments

The page has the question, the purpose from the map, and a sentence saying that the development is not written and that these are the atoms it will be built from. Then the atoms in full, set as in a development, each after everything on the page that it needs, a proof as soon after its statement as that allows. The prose that would lead from one to the next is what is missing, and nothing is put in its place. The page has the address the development will have, so links to it stay good when it is written.

What is gathered is read from section 5 of the map: the atoms under "Held", the units under "Promised" through the index of the source, and those under "Missing" that have been written since; with their proofs, witnesses and solutions. The page also says how many the map asks for that do not exist. Nothing of this is copied, so a new atom appears after the next build.

## Chapters

The ring theory atoms that no development uses are most of them, and a plant with two thousand leaves on no branch would say nothing. They are given as a book is: ten chapters, each a page with its entries in order, each entry our description of it and links to our atoms. Exercises are marked, and an entry that a development uses links to it. One line says whose order it is. Nothing of the book's wording is on the pages; the descriptions are those of `library/index/R`. The chapters are reached from the foot of the ring tree, the header beside it, and the list.

## Tokens

Surfaces `--air`, `--air-2`, `--air-3`, `--vellum`; text `--ink`, `--ink-3`, `--ink-4`; the greens for the plant only; `--rule` and `--rule-strong` for hairlines; `--glass-*` for the header and the key; `--ok` and `--miss` for verdicts; `--ease-rail` and the durations for interface motion. `design/tokens.css` and `design/base.css` are imported, not copied. `--font-display`, `--font-body` and `--font-mono` are pointed at the families `next/font` loads.

New tokens, in `app/globals.css`, because the system has none for them: `--measure` (34 rem), `--fs-read` (19 px) and `--lh-read` (1.62) for long reading.

## Phone

The garden has a second arrangement for a tall screen. The two trees still stand side by side, because one ground is what makes them a garden and the roots have to lie between them; so the first view shows crowns, trunks and the two names, and the inquiries are named when one goes to a tree. In each tree the canopies climb in a zigzag and each is narrow and tall, with the same rules and the same leaves. An opened sheet is as wide as the screen and has the one stem without boughs; a development with many atoms makes a sheet taller than the screen, entered at its foot. One finger pans, two zoom, a tap flies or opens. Reading pages lose their side margins and nothing else.

## Left out on purpose

Accounts, progress and mastery (so none of the mastery meanings, though one of those greens is borrowed), search, comments, analytics, dark mode, deployment. No minimap, no filters, no layout controls. No third dimension.
