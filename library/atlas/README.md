# The atlas

An atlas is the seventh kind of page (level 6). It has no first page and no order. One opens it with a question, and the question is put to every map. That is a *turn* of the atlas. This folder holds the turns that have a page of their own, one file for each, read at `/atlas/<name>`.

## What makes a page

- **One question, put to every subject.** The page keeps one thing fixed (a net, a list, a number) and changes the map under it. A treatise carries one argument through one subject, an arc leads through several in an order. A turn shows that the same thing answers in all of them.
- **At least one answer is proved here**, with everything it needs. The others may lean on it.
- **It says what has not been explained.** That two maps show the same coast can be a theorem, or something that was only observed. The page has to say which, place by place. What the library proves is linked and not taken on trust.
- **No kinship by name alone.** If two subjects only use one word, or one picture, they do not belong here.

The form of the file, the marks `{T0:…}`, `{T:…}`, `{O:…}` and `{key}`, and the way in which a scene is built are those of the treatises: see [the README there](../treatises/README.md). The field `turn` names the turn in `docs/proposals/levels/arcs.yaml`, whose inquiries are listed at the end of the page.

## State

| Page | Question | Scene | Checked |
|---|---|---|---|
| `lists` | Why does one list answer so many questions? | `web/scenes/lists.js` | By its writer (Opus 5.6). A script played the game of the scene from 300 random beginnings on each of six nets and compared the number of moves with the count of roots, and tried the balanced nets, the curves of two knots, the mirrors and the cross-ratio. GPT-6.3 Astra reviewed it independently and wrote the Lean certificates of its marked claims, which are in `certificates/lists.json`. |
| `reversed` | What becomes small when this becomes large? | `web/scenes/reversed.js` | By its writer (Opus 5.6), 28 December 2026. No independent review and no certificate yet. A script ran the scene's own code: 3,000 random tables for the three rules, all 4,096 sets of hours for the product 12 and for the waves, all elements of the field, 3,000 random polygons and their partners, and all sets of the twelve sentences. |
