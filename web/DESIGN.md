# The reader: design

What `web/` looks like and why. Written before the code, and corrected where building it taught better. It uses the Archē design system in [`design/`](../design/README.md), "air and canopy": light, foliage ink, Newsreader italic headings, hairlines, glass panes, a mark that is a labyrinth and a tree. It is a first version and is expected to be replaced.

## The pages

| Page | What it is for |
|---|---|
| `/` | Signed out, the page of the day or the reader's own work as they chose. Signed in, Find your way. |
| `/way` | Choose a goal or continue a saved journey. Open to everyone, including visitors. |
| `/about` | What Archē is, for whoever asks. The front page does not say it. |
| `/day`, `/day/<date>` | Today's picture and story, or the page of a particular day. |
| `/map` | The crown: all of mathematics in the plan as one plant seen from above, from the atlas down to a single reading. |
| `/views/<view>` | The whole catalogue in one order, five times: what rests on what, what throws light on what, what is a case of what, what is made of what, and what is proved by what. |
| `/read/<development>` | One development, to be read like a chapter; or, while it is only gathered, its question and the atoms it will be built from. |
| `/atom/<atom>` | One atom of the catalogue, with what belongs to it. |
| `/inquiry/<name>` | One inquiry: its question, the answer it teaches, its spine and its side branches, what it takes from other inquiries. |
| `/inquiry/<name>/<number>` | One chapter of an inquiry that is written out: text, tasks with hints, things to work with, and its question, which is asked again as the reader knows more. Then `/inquiry/<name>` lists the chapters in place of the answer. |
| `/practice/<inquiry>` | The end of a path: questions of which one says only the first move, mixed questions for review, the hard problems, and the way to the paper. Nothing says which tool is meant. Only sums of squares has one. |
| `/practice/<inquiry>/paper` | A timed paper with a soft clock. What came in time and what came later are kept apart, the reader judges, and there is no score. |
| `/plan`, `/plan/<tree>` | The whole plan: every subject with its treatises and inquiries, designed or only outlined, the ideas that run through several subjects, and the seven questions. |
| `/treatise/<name>` | A treatise that has a text of its own: one argument beside one scene, which the text moves. |
| `/subject/<tree>` | A subject that has a text of its own: its history beside one scene, then its neighbours, then its parts. |
| `/library/<subject>` | What the library has of a subject, in the order of chapters; a page for each chapter. Only ring theory has one. |
| `/techniques` | The techniques that serve in every subject, by what one wants to do. What one sees stands on the left, the name on the right, since a reader comes with the first. |
| `/techniques/practice` | A theorem without its proof, and four things one may see in it. Afterwards what its proofs do. Nothing is counted, and no choice is called wrong. |
| `/false` | False claims by the theorem they come from: its converse, or the theorem without one of its assumptions. A few well-known ones, then a page for each subject. |
| `/false/<name>` | The false claims of a subject, or of a family where a subject has too many for one page: first those paired with a theorem, then the rest. |
| `/next` | What to do now, for 15, 30 or 60 minutes: what comes back, how to go on, a step deeper or across. Assessments of each subject, and where one is. |
| `/next/path` | Where one wants to go: four goals proposed, one's own words, or the whole list. Then the path in at most nine stations, and three ways to compare. |
| `/editorial` | For editors only: what they have said on the pages of the site, and who they are. |
| `/find` | The whole library: by name, by another name, by a formula or by a question. The crown holds what the plan has thought about; this and the next are the ways to the rest. |
| `/library` | All subjects, each with its families, which are the clusters of the catalogue. |
| `/family/<cluster>` | One family: its definitions and statements, each after what it needs, then its examples, false claims and exercises, folded. |

A treatise is the one page with a style of its own: its subject chooses paper, ink, type and medium. The frame is the same for all. The picture stands and the text passes beside it; on a phone the picture stands above. The rule for writing one is in `library/treatises/README.md`, the scenes are in `scenes/`, one file each and fetched only by its page.

A chapter of an inquiry has white paper and one colour, which is that of its inquiry. The reader does something before a sentence says it. Hints and our answer are folded, and the place for the reader's own answer is open where the question of the whole inquiry is asked. What one wrote the last time stands above it. The pieces are plain scripts (`library/inquiries/<name>/pieces.js`), each in a shadow tree, so that the style of thirty inquiries and that of the site never meet (`inquiry/index.js`).

The front page is for beginning, the map for finding one's place, and the others are for reading. On a reading page, the tree stays out of the text. The header has the way home, where one is, **Find anything** (Command or Control with K, or a slash; the bar shows the keys, and pages without the bar have them too), the map opened at this place, and the desk. The account icon at the top right goes straight to the account until there is a path. Then it opens a tall panel with the journey tree, each goal and its progress, and links to the full journey and account. The tree opens at the current reading or the next stage. Choose a stage for its inquiry and readings, or **Whole tree** for an overview of a longer path. A bud on that overview opens the same stage. The arrow keys move between stages. Escape backs out one level at a time and returns focus to the icon.

## Four lights

Where other sites have a light and a dark mode, this one has four lights: morning (from 6), day (from 10), evening (from 17) and night (from 21), by the clock of the reader's device. There is no switch, and nothing is stored. `lib/light.ts` writes the light on `<html data-light>` before anything is painted, and changes it at the full hour or when the reader comes back. `design/lights.css` gives the tokens other values for the three lights that are not day. Only what is painted on a canvas has its colours elsewhere: the land in `Terrain.hours` (`app/way/terrain.js`).

So a rule for a surface or a text names a token and never a fixed colour. `--air-2` is a raised surface, not `#fff`, and `--canopy-fg` is what stands on `--canopy-deep`. A canvas that reads colours asks again on `onLight`. Every accent changes with the light too: dew green in the morning, the green of the forest by day, plum in the evening, the aqua of moonlight at night, in pictures as in buttons. Red stays red, and `--other` stays orange.

**A sentence about a picture is true at every hour.** Many captions say "the dark points". So at night the first colour of a figure is still the darker one of the two. What the words say of the colours is found when the page is made (`lib/said.ts`) and stands on the picture as `data-said`: `filled` gives open dots a light filling, `green` keeps both accents green in the evening and at night, `brown` keeps a brown brown, and `shade`, for black, white, pale and the like and for a dark cell, part or line, lays the picture on a moonlit sheet with dark inks. In the pieces of inquiries gold asks for the sheet as well, because it turns brown when light and dark change places. About four figures in a hundred need that sheet. A new hand needs nothing: its own words are read too.

Work with a paper and inks of its own (a treatise, a subject's page, a view, a day, a story, a face of the front page) is a `.light-sheet`: the light of the hour is multiplied over it. At night `lib/sheets.ts` says for each whether its paper is dark already, whether light and dark change places in it, or whether it lies in the moonlight as it is. A chapter of an inquiry is a page like any other, and its pieces turn unless their words forbid it. The bench of a proof is a dark board and has `light-day`: it is the same at every hour. Handwriting on such a sheet has the ink of the day. Text and figures print as by day; a canvas prints as it stands on the screen. `tests/unit/lights.test.ts` holds the contrast of the main pairs of text and ground at 4.5 in all four.

## Find your way

The signed-in front page and `/way` are the same page. Until somebody chooses a goal, it asks what they want to understand and shows the landscape: the whole library as an island of paper mountains, lying in the sea under a low sun. What stands higher rests on more, and white footpaths lead from each chapter to those that need it. It has the light of the reader's hour, like the rest of the site. The land rises once in a visit. Afterwards it is there at once. The search field and the magnifying glass both open **Reference**, where one can type, browse by theme or look through the alphabetical index. **Close** and Escape return to the page and position the reader came from. A result opens the work. **Get here** shows the preparation it needs.

Once a reader chooses a goal, the next question stands on a card before the same land, with the journey drawn on it. However many subjects somebody studies, the footpaths stay quiet: those already walked are gold, the next two stretches ahead stand out, and each chosen subject has the dot of its colour beside its name. Pointing at a subject draws a thread to it from each subject it rests on. The land is drawn once and again only when it moves. Clouds and the pennant are pictures of their own that the browser moves, and the names lie on a layer above them. **The way up** leads to the tree below, which is a poset (`app/way/poset.js`) on the page itself and no landscape: a card for each stage with a leaf for each text, what rests on nothing at the foot, and lines that are as thick at each end as much rests on that end, so that they join to stems. Only a line that runs on between other cards is thin. A line between neighbouring rows is always seen. A line that passes other rows runs through the spaces between their cards, never behind one. In a large poset three dots stand for such a line until the stage is chosen or pointed at. Then everything that the stage rests on stands out, and what rests on it directly (`showWay` in `app/way/tree.js`), here and beside a reading. The texts of a stage also say in words what it rests on. A goal of several hangs at the top in its own colour. Everything has the accents of the hour. The **minimal** version has a leaf for each stage and no names. It stands where one look is enough: on the page of a subject, beside a reading, for each way in the account, and as **Overview** of a journey, where a leaf leads to its card. Gold means what lies behind the reader, marked as completed or known from their answers, on the land, in the tree and in the account. The next stage has a gold ring. At night what lies behind them on the land is lit. **Where this leads** shows a later question that uses this reading and the reason recorded in the plan. Hovering over a node shows its full name, including on the little previews. Keyboard focus on a stage shows the same name. Choosing a stage shows its readings. The list, or strands for several subjects, remains available. The subject choices and **Look around** are on this same page. **Pictures and stories** brings together the map, the five views, the catalogue, the plan, techniques, search and today's picture and story. Earlier links such as `/way#subjects` and `/way#more` lead to those sections.

**Read** opens the text in the same tab. On scrolling up and at the end of the text, a green bar offers the way back to the tree, the neighbouring steps and a reversible mark of completion. It gives way to the pencil while writing. The question at the end draws on the reading's own stated aim. Only a deliberate mark records completion. Opening a text or following a link says nothing about what the reader knows.

The planner and **What next?** use the same order and the same record. A single journey keeps the order of its stages when revisiting pages. For several journeys the planner orders the work ahead, with the completed readings behind in order of completion. Resting goals take no turns. Entries still needed after the readings are steps too. An inquiry, chapter or higher overview has a mark of its own. Reading an overview leaves the marks of its individual readings alone.

**Your account** begins, for whoever is signed in, with **Your country**: the same land with everything behind them in gold, then the reader's own ways as minimal posets, the last answers in their own words, and their pages and whiteboards. Somebody who has not begun sees only the account. For whoever is not signed in, signing in comes first.

[Pictures of the raised land](../docs/screenshots/terrain/) show the start, a journey by day and by night and the account. [Pictures of the tree](../docs/screenshots/poset/) show it in the four lights. [Older screenshots](../docs/screenshots/home/) were taken before that. They show the signed-out page, choosing a goal, Reference, returning to a tree, looking around and reading.

## The page of the day

One thing to do, large, that opens a reading. A new one comes at midnight where the reader is (`lib/days/days.ts`, `components/days/`).

- **Families say what the reader does**, not what subject it is: something to move, a game, a proof to look at, a wager, a trick, something to build, a riddle, something from the world. Neighbouring days are of different families, and the subjects take turns. A family for each subject would ask of every idea to which subject it belongs, and would give each subject one kind of post for ever.
- **The subject shows in the look.** A post sets the roles by its `data-style` (`--ground`, `--paper`, `--ink`, `--quiet`, `--line`, `--accent`, `--on-accent`, `--display`, `--text`), may add a few rules, and names the real things that its look comes from. What stays the same everywhere: the way home, the date line, where the words stand, how a button behaves, the way to the reading.
- **It must work before it is explained.** One thing to do in the first five seconds, a true picture, a title that states or asks something, and then the reading. Every sentence in it is mathematics and is checked as such.
- **A special reading** (`components/days/stories/`), under the picture and in the colours of the day. It opens when somebody asks for it, so that the page stays short, and has the address `/day/<date>#story`. It is for everybody: no knowledge is asked for, and it is not trivial. It has one idea, told through people, places and things that really happened, with the thought itself made plain once, and it ends where the picture began. Something to try may stand in the middle. Every fact has a source that was opened, named at the end. What a story says without a proof, and without a link to one, it names there too (`trust`). So it can be linked from readings and found again. The owner's word for the tone: like an article in Quanta Magazine.
- **Pictures in every story** (the owner, 27 December 2026). A story has several, spread over its length, one wherever a sentence asks the reader to see something: a board, a graph, a solid, a calendar leaf. They stand in `components/days/pictures/`, one file for each story, drawn with `Plate` in the colours of the day, and wherever they can they are computed from the same numbers as the text. A caption says what one sees, and `says` tells it to somebody who can't. They are mathematics and are checked as such. Look at each at 390 pixels too.
- **What a story does not do.** It doesn't speak about itself. An argument that it quotes stands in its author's words, and then the story says what they mean and where they fall short. It tells what people believed, theology above all, as they meant it and no larger than the source has it, and never so that they look foolish.
- **Three things from the library**, chosen by hand with a reason in words: one step further, what it stands on, alike somewhere else. They exist already and are not made for the day. Their pictures are figures of those readings in the colours of the day (`node scripts/day-art.mjs`, from `lib/days/cards.ts`). A past day keeps its three.
- **Chosen in advance**: `PLAN` has one post for each day from `FIRST`. A day that is over is never changed. After the last planned day the posts come round again, and the page says when they were first shown. Days to come are not offered anywhere and have no page, though the pictures and texts of planned days lie on the server from the moment they are merged.
- A new post needs an entry in `POSTS`, a component, its story, its rules in `app/days.css`, its pictures (`node scripts/day-art.mjs`, then `node scripts/day-posters.mjs <site> <id>`) and a line in `PLAN`. `tests/unit/days.test.ts` checks its links, titles and pictures.
- **Midnight.** The server guesses the date from where a request comes from, and the browser puts it right. An open page turns by itself, unless somebody has touched it: then it offers to.

**Focus.** At the foot of the signed-out front page a reader can choose the page of the day, their own work first with the day's in one line below, or only their own work. The saved choice (`lib/study/door.ts`, the record `set:door`) applies only here. It cannot hide the picture at `/day` or change the signed-in front page. With the first choice, one line under the picture leads back to where they were reading. The day never appears on a reading, nothing counts days seen or missed, and nobody is asked to sign in to see it. What was read last, and how far, is kept in this browser only (`lib/study/trail.ts`).

## The signed-out front page

The picture of the day is the same for both. Below it the page answers a different question: "what is this?" or "what do I do now?".

- **Who has begun.** Somebody who has said something at `/next` or answered a question, or who has read three pages in this browser (`begun` in `lib/study/trail.ts`). A line in the head of the page decides before anything is drawn (`FIRST_LOOK`), so nothing jumps.
- **A visitor finds Reference**, the catalogue, right under the page of the day, and no sentence that speaks for Archē (asked for on 31 December 2026): the library shows itself, so that nobody takes the site for a magazine. How it looks changes each day; see below. The one line at the foot says that the texts are drafts written by AI. What Archē is stands at `/about` (`components/Welcome.tsx`), where the numbers are counted at each build (`lib/welcome.ts`). No praise from others, no pictures of people, no request to sign up.
- **Somebody who has begun** sees no advertisement (`components/days/Yours.tsx`): where they were reading, one next step with its reason and its time, and the way to what they chose, as a line of stations that ends in a golden fruit. The step is the one that `/next` proposes, never another. The picture is lower on a large screen, so that the step is seen without scrolling. Whoever has not said what they want is asked that, once, in this place.
- **The way** is the path of `/next/path` (`lib/study/path.ts`), drawn from top to bottom, since the name of a station is often a whole question. Of its stations the front page shows the last one behind, where one is with its reason, the next two and the goal (`lib/study/near.ts`). Without a goal three are offered here, and one press chooses.
- The choice of what Archē opens with (above, "Focus") is offered from the first page read.

## A new face of Reference each day

Under the page of the day stands the whole catalogue, or something very large cut out of it, with another design each day (`lib/faces/faces.ts`, `components/faces/`). `/day/<date>` shows the face of that date, from `FIRST_FACE` on.

- **Shown, not told.** No word stands above it, not even its name: the design begins at the edge of the page (the owner, 31 December 2026). The heading "Reference" is there for whoever hears the page. There is no sentence about the library, no count and no invitation. What one sees is the library's own: titles, formulas, figures, claims, and what rests on what, taken from it at each build (`lib/faces/make/`). A maker leaves out what a library does not have, because a release may hold texts back. Nothing may come from a subject that is withdrawn (`listed` in `lib/subjectKeys.ts`): the makers that read the whole catalogue ask for it, and a unit test holds the chosen entries of the others to it. Nothing is written by hand for a face, so nothing in it needs a review of its own; the choice of entries does need a look.
- **Each is a design from the ground up**: its own colour, scale, type and movement. Two that follow each other share none of these. `look` in `FACES` says what each one is, so that the next one can be something else. Ask of a new one: would somebody who cares nothing for mathematics stop at it, and would a mathematician stay?
- **Everything leads somewhere.** Whatever one can press opens its entry or its reading. The first link under it, Reference, opens `/library`.
- **It works on a phone, from the keyboard and without movement.** Nothing moves by itself. Look at each at 390 and at 1440 pixels.
- **It is light.** Only the face that is shown is fetched, code, style and data, and only once it is near. The first data stays under 200 kB as sent; more comes when somebody asks for it (the film fetches the sentences of 400 entries at a time).
- **Chosen in advance**, like the days: `FACE_PLAN` has one for each day from `FIRST_FACE`. New ones go to the end; a day that is over is never changed. After the last one they come round again.
- **A new face** needs an entry in `FACES`, a component and a style sheet of the same name in `components/faces/`, a maker in `lib/faces/make/` (listed in `all.ts`) and a line in `FACE_PLAN`. `node scripts/faces.mjs <face>` writes its data for `npm run dev`; `tests/unit/faces.test.ts` and `tests/browser/faces.spec.ts` check it.

| Face | What one sees |
|---|---|
| `film` | White on ultramarine: the titles in tiny print, and a glass to read it with. |
| `descent` | Strata from sky to black earth: one theorem and what it rests on, along one proof, down to the ground. |
| `quilt` | Squares in nine strong colours: figures of the readings without their words. |
| `formulas` | Black on yellow: nothing but formulas, each row as wide as the sheet. |
| `struck` | Black and red on white: false sentences, struck out as one reads on. |
| `numbers` | Lilac on dark green: one numeral as large as the sheet, counted by hand, and the titles that speak of it. |
| `overprint` | Pink, yellow and blue ink on paper: three figures printed over each other, to be pulled apart. |
| `line` | White and orange on black: a whole proof in one line of letters as high as the screen, and the same proof small, which shows where one is. |
| `spiral` | Crimson on pink: every question of the catalogue on one spiral, which winds as the page is scrolled. |
| `stripes` | Upright stripes in nine soft colours: a row for each subject, a stripe for each family, one open in each row. |
| `hinge` | Black typewriter letters on vermilion: titles that share one word, which stands on a strip of white. A press on another word turns them all to that one. |
| `signs` | Aubergine on mint: signs of mathematics, each stretched to fill a box of a printer's case, roughly the larger the more entries use it. One that is pressed swells and shows entries written with it, and the others make room. |

## The crown

The first version was a garden: a tree for each subject on one ground line, with roots between them. It did not survive thirteen subjects. The trees became small and the sky above them empty, the roots lay on top of one another, and nothing said that there was anything above an inquiry. It also asked of every inquiry to which tree it belongs, while of the 1,363 needs between inquiries in the plan 602 go from one subject to another.

So there is **one plant, seen from above**. It grows from a seed in the middle, and all subjects share it.

| What one sees | What it is |
|---|---|
| Distance from the middle | How much an inquiry rests on: the number of readings beneath its own, directly or not, on average. What rests on least is in the middle. It is a rank, so that the disc fills evenly. The rings are only there to compare distances by. |
| A leaf | One reading. Deep green: written. Pale green: its atoms are gathered. An outline: planned. |
| A shoot with its leaves | One inquiry. |
| A branch | A need: the inquiry it comes from is one that this one needs, and of those the one that it leans on most, near by and further in. Its thickness is what it carries. Where the plan knows of no need, a thinner and lighter branch only holds the shoot near its own. In a turned crown a branch is any link. |
| The name of a subject | Stands in a clearing among the inquiries of that subject. There is no border and no colour for a subject. |
| The green | Turns slowly from olive to blue-green with the place, and says nothing by itself. A leaf keeps its green when the crown is turned, so one sees where it came from. |

An outline for which no need is traced gets the median height of its subject: in the middle it would claim to rest on nothing.

**The levels** stand in one line at the foot, from the widest to the nearest: *Atlas, Arcs, Treatises, Subjects, Inquiries, Readings*. The last three are distances: pressing one goes there, and zooming moves the mark along. The first three are set in italic and open a list of pages: first those one can read, then what is to come.

The plan divides each subject into groups of inquiries and calls these treatises. On the map they are *parts*, because since December 2026 a treatise is a text of its own, one argument beside one moving picture. A part that has such a text leads to it, and its name is larger and darker. Subjects, arcs and pages of the atlas lead to their texts in the same way.

- **An arc** is a thread in `--sun` through the inquiries it visits, with its steps numbered on the crown and told in the panel.
- **A page of the atlas** (a question, or turn, of the plan) turns the crown: the inquiry at its root comes to the middle, and everything else finds its place by how long the way to it is along the links. Any inquiry can be put in the middle in the same way.
- `--sun` is used for these two only.

**The panel** says what is chosen and leads on from there: a subject to its page, its treatises, its parts and to the subjects it takes most from and gives most to; a part to its treatise and its inquiries; an inquiry to its readings, the arcs that pass through it, what it rests on, what goes on from it and what to compare it with, with the plan's reason where somebody wrote one. This is what the roots were for. Threads are drawn on the crown at the same time, but nobody has to hit one with the pointer. On a phone the panel is a sheet over the lower half.

**Words.** A subject has its name at every distance; parts, inquiries and readings get theirs when there is room (`PARTS`, `INQUIRIES`, `READINGS` in `lib/crown/engine.ts` say from how many pixels an inquiry has). Words are never smaller than 13 px and never lie across one another: one without room waits. What is pointed at or chosen always has its name. Leaves grow more slowly than the picture, which makes room for words near by.

**Moving about.** Wheel or pinch zooms to the pointer, dragging pans. A click on a name or a shoot chooses it; near by, a click on a leaf opens its reading. Arrow keys go from inquiry to inquiry, Enter to the panel, plus and minus zoom, Escape closes, turns back and goes out, in this order. The address holds what is chosen and the view (`?in=<subject, part or inquiry>`, `?idea=`, `?ask=`, `?at=<reading>`, `?middle=`, `?view=`), so Back returns to the same place.

**Growth.** On a first visit the crown grows from the seed in 1.7 seconds. After that nothing moves by itself, and nothing is drawn while nothing moves. Under `prefers-reduced-motion` there is no growth, no inertia and no flight.

**How it is laid out** (`lib/crown/layout.ts`). Subjects that share many links are put side by side; then each inquiry is drawn to its own, along its links and back to its distance, and pushed out of the room of others and of the names. The result depends only on the plan, so it is the same at every visit, and it changes when the plan does. There are two arrangements, wide and tall. The site is built with both; a turned crown is laid out in the browser, in less than a fifth of a second.

**Growing further.** A new subject is a new file in the plan and needs nothing here. Other disciplines can grow in the same crown or in one beside it; that is not decided.

**The list.** The designed inquiries and their readings as nested lists of links, one press away ("As a list"), and always present for a screen reader.

## The views

The crown answers one question, where something stands. Whoever comes with another one had only the list by name. So since December 2026 there are five more pictures of the same catalogue. Each shows one relation that the library records, and nothing else. One bar joins them with the map and the list by name, on all seven pages (`components/views/ViewBar.tsx`).

| View | The relation | The picture |
|---|---|---|
| `rests-on` | `needs` of the plan, between written readings, also through readings that are not written yet. A need that others already give is left out. | A mountain of paper. A sheet is a step: a reading stands one higher than the highest that it needs. The subjects lie round it. |
| `throws-light-on` | `illuminates` between atoms, with the reason. | A town at night. A family stands together, and what helps to see others hangs above it as a lamp, brighter the more it helps. |
| `is-a-case-of` | `generalises` and `specialises` between atoms. | Mobiles. A statement hangs from the least general one that covers it; a dashed wire leads to the others. Thirty-four hang at a time: the largest, those of one subject, or any that is looked for. |
| `is-made-of` | What an atlas page, an arc, a subject, a treatise and an inquiry go through or link to. | Six storeys of glass. |
| `is-proved-by` | `techniques` on proofs, for ideas that prove at least four statements. | A cloth: a thread for an idea, a column for a subject, a knot for the theorems. It is a table, and stays one for a screen reader. |

`helps` and `leads` of the plan have no view, because together they run in large circles and give no order. History has none either, until dates with their sources are in the library.

**A colour world for each.** As for a treatise, the matter chooses paper and ink: green paper, night, the colours of Calder on white, ochre, madder red. They are set in `app/views/views.css` under the names of the tokens, so that the line at the top follows.

**The panel says the same in words.** Everything one can find in a picture is in the panel too, as lists of buttons: a search among the titles, what is chosen, and what is directly below and above it. Beside it stands the reason where somebody wrote one. The canvas needs no pointer: arrow keys turn it, plus and minus zoom, Escape lets go.

**A way on the mountain.** One marks where one wants to get and what one knows; the panel lists what lies between, from the bottom up, and the mountain shows it. This says only what rests on what. How sure the site is that somebody knows something, and what to do today, is for `/next/path`.

**The address** holds what is chosen (`?at=`), the goals (`?to=`), what is known (`?know=`) and the subject (`?in=`), so Back returns to the same place and a way can be sent to somebody.

**How it is made.** The server writes one file for each view when the site is built (`lib/views/data.ts`), and only its own page fetches it. `lib/views/space.ts` is the camera, the hand and the words; `lib/views/scenes/` has one file for each picture. There is no library for three dimensions: the pictures are points, lines and sheets, drawn from the back to the front on a flat canvas, and only when something changes. A picture comes in with one short turn, and not under `prefers-reduced-motion`.

## The mark

A labyrinth, drawn by its path instead of its walls: one line that never offers a choice and ends in the middle. Seen as a picture it is a tree with a trunk, a crown and one fruit. The owner chose it on 25 December 2026, after the two circles and the leaf (too near the signs of other firms) and a stonecutter's alpha (it recalls a lodge).

**What it means.** The path is Ariadne's thread. What waits in the middle of the old labyrinth is half a bull, and the letter A began as the head of an ox, so that the beginning, *archē*, stands at the end of the way. The figure belongs to many peoples and to no single subject. And the ways in which such a line can cross a cut through its rounds are the meanders, for whose number [no formula is known to us](https://oeis.org/A005316).

**How it is built.** Draw a cross and a dot in each corner, then join the ends two by two over the top. These are the walls, one distance apart, and the path keeps to the middle between them. With an angle in each corner between cross and dot, the same rule gives the seven rounds of the [tablet from Pylos](https://www.math.stonybrook.edu/~tony/whatsnew/oct15/labyrinths.html), baked about 1200 BC. So the sign can have more rounds where it is large: a cover, a poster, a wall. The line is 0.54 of the distance between two walls, the fruit has a radius of 0.42. `node design/brand/make.mjs` draws all of it and holds the numbers.

**How to use it.**

- Three rounds up to the size of a hand, seven above. Not under 16 px.
- Around it stays free at least the width of one round.
- On a light ground the line is `--sign` and the fruit `--fruit`. On a dark one, the pair of `mark-dark.svg`. A page of the day, or a subject with its own look, may colour it from its own palette, with the fruit in the brightest colour.
- With one colour only, the fruit is left out (`mark-one-colour.svg`).
- It is never mirrored, turned, filled between the lines, or shown as walls.

The files are in `design/brand/`: `mark.svg`, `mark-dark.svg`, `mark-one-colour.svg`, `mark-seven.svg`, `tile.svg` for a square of colour, and `wordmark.svg` with the name in outlines of Newsreader italic. The tab has `web/app/icon.svg`, which follows a dark browser, and `favicon.ico`; the phone has `apple-icon.png`, made from `tile.svg`.

The leaf stays what it was in the crown: one reading, with the proportion of 1 to √3 and a shaded half. It is not a sign of Archē and does not stand alone.

## Reading

- Newsreader at 19 px on 1.62, measure 34 rem, which is about 68 characters; 18 px on a phone. Headings italic, `--ink`. KaTeX at 1.04 em, set on the server. A wide display scrolls inside its own line and never widens the page; on a wide window it may first use some of the right margin.
- **Atoms** are set apart as a book sets a theorem: a hairline rule at the left in `--moss`, the kind in small capitals, the title in italic, then the body at the same size as the prose. False claims take the `--miss` rule. No boxes and no shadows round mathematics. An opening in bold that only repeats the title is left out, and conditions that run along one line are set one under the other.
- **Exercises** are the one place where the page asks for an answer, so they are the one place with a pane: `--air-2`, hairline, `--r-lg`. The verdict is a chip, `.chip-ok` or `.chip-miss`, with the explanation under it.
- Solutions are folded.
- The way back to the crown is always at the top left, next to the mark, and lands on the inquiry one came from.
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

**What the reader takes in hand** (`app/hands.css`, `study/hands/<area>/`, no list of them: `study/Live.tsx` finds a tool by its name, `Bench.tsx`, `Worlds.tsx`, `ComeBack.tsx`; the forms are in [library/developments](../library/developments/README.md)). A plate is as wide as the text and its margin, on a pale green ground, without a border; the bench alone is dark, because there a proof is worked on. At most one thing at a time asks to be touched: a number that can be pulled has a green ground and a line below it, a point that can be pulled is larger than the others. The first walker is canopy and solid, the second is amber and hollow, so that they differ without colour. Everything works with the arrow keys and says its result in words. A plate keeps its height while its words change. The pencil does not write on it. Class names are looked up in the other style sheets before they are taken: `.board` was a whiteboard already.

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

**False claims.** Which claim is the converse of which theorem, or a theorem with an assumption changed, stands in [library/false-claims.yaml](../library/false-claims.yaml), and every page takes it from there (`lib/false.ts`). A theorem's page shows them under *What is not true*, each below the word for what was changed, unless its teaching page has explained them already (*Easily confused with it*); the claim's page names the theorem. A false claim is never shown without a word or a heading that says it is false.

**A Lean certificate** (`components/Certificate.tsx`) stays folded. Opened, it says in words what was checked, shows the formal statement or definition, where it is found, below the lines on universes and variables in force where it stands, with a sentence on which variables and assumptions count, links to the file in the public repository, and says that comparing the two is the reader's task. The statement is fetched when the fold is opened (`/api/lean`), and is cut out of the files when the site is built (`lib/lean-pack.ts`). In inquiries nothing of this is shown.

**An exercise** offers the techniques by what is wanted (*No idea how to begin?*), and never says there which one its solution uses. Those stand behind the solution, beside what the exercise practises. A second fold (*Still no idea? See what helps*) names the theorems on which the solution leans most, one or two, only for whoever asks again. How they are chosen: `lib/practises.ts`.

**The first question of an assessment** of one subject, or of all, comes from a subject in which the reader says they have come somewhere, first one they want to study, and is about something they probably have. Where they have begun nothing, and in other assessments, the question that tells most comes first.

An atom that much rests on has a page that teaches, written in [library/pages](../library/pages/README.md) (`lib/pages.ts`). It is set as a reading, with drills, notes and pictures in the margin, and its neighbours are listed by kind, each with a word on how far the likeness goes. What the library lists stands below it, without what the page has named already.

Elsewhere the neighbours are drawn as a compass: stronger statements above, weaker ones below, the same idea elsewhere to the left, what it is easily confused with to the right. A side with nothing on it is left out. The way back goes to the place in the reading one came from.

## Writing

One may write anywhere: on a reading, a statement, an inquiry and the crown.

- **A pencil just writes.** No mode has to be entered. A finger still scrolls, and a tap of the pencil is a click. With a mouse, or for the other tools, one opens the pencil case at the bottom right: pen, highlighter, eraser, three inks, a comment, a note, a whiteboard, a link, a live object, undo and redo.
- **A mark belongs to the words it was made beside**, not to a place on the screen. It is kept with the nearest passage, so it stays there when the window narrows. If the passage is rewritten, the mark is still kept, but has lost its place.
- **Highlights and comments are tied to words** (`components/study/Marks.tsx`, `lib/anchor.ts`). The highlighter over words marks the words and not the place: whole words and whole formulas, on as many lines as they take at any width. For a moment a small sign offers to let go of them again; then what was drawn is ink, as it was drawn. Beside words the highlighter draws as before. The comment tool takes words in the same way, or, pressed without moving, puts a comment where it was pressed. A comment is shut until it is opened, which a note is not. If the words are changed, the mark goes to what now stands between the same neighbours; if they are gone, it is still on the desk with the words it was about. A few words that stand elsewhere, beside other words, are not taken for the same ones. The eraser takes highlights in passing, but a comment only when it is put down on it. It is kept with the page's record like all other writing, as a thing of type `mark`. Only the reader sees it: no other reader, no editor, no assistant, and the box says so. What editors say about a text is something else, with a store and a look of its own.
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

Surfaces `--air`, `--air-2`, `--air-3`, `--vellum`; text `--ink`, `--ink-3`, `--ink-4`; the greens for the plant only; `--rule` and `--rule-strong` for hairlines; `--glass-*` for the header; `--ok` and `--miss` for verdicts; `--ease-rail` and the durations for interface motion. `design/tokens.css` and `design/base.css` are imported, not copied. `--font-display`, `--font-body` and `--font-mono` are pointed at the cuts of Newsreader in `public/fonts/` (README.md, "How fast it is") and at the code letters that `next/font` loads. The ē of Archē has a small file of its own, so that no page fetches the whole extended alphabet for it.

New tokens, in `app/globals.css`, because the system has none for them: `--measure` (34 rem), `--fs-read` (19 px) and `--lh-read` (1.62) for long reading; `--sun` and `--sun-soft` for ideas and questions; `--leaf-warm` and `--leaf-cool`, the ends of the green of the crown.

## Phone

The crown has a second arrangement for a window that is higher than wide, with more room for the names. One finger pans, two zoom, a tap chooses, and near by it opens a leaf. The panel is a sheet over the lower half. Reading pages lose their side margins and nothing else.

## Left out on purpose

Accounts, progress and mastery (so none of the mastery meanings, though one of those greens is borrowed), search, comments, analytics, dark mode, deployment. No minimap, no filters, no layout controls. No third dimension.
