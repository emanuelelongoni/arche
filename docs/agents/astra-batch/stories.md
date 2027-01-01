# Stories of the day

Each story is a page of the front page with a fixed day. Read them one at a time.

- `story:Whole`, `story:Isle` and `story:Lamps` have been online since 25 to 27 December.
- `story:Whole` has a new passage since 28 December (#2898, reason in #2895): on the group of Tate and Shafarevich, the proof of its finiteness announced on 19 December 2026, what was checked by computer, and that mathematicians had not yet judged it. If you have read the story before, read only this passage, its sources and the `trust` prop. Open the sources, and say what they support on the day you read them.
- `story:Chomp`, `story:Boxes`, `story:Fifths` and `story:Nails` are for 3 to 6 January, in this order, and are not online. Their `trust` prop names what they take on trust. In Chomp, look hard at the claims about three rows, which rest on a preprint (arXiv 2605.23837); in Boxes, at the sum for long loops and the exchange of two slips; in Nails, at the drawing that turns the cord into three rings.

- The text stands in TypeScript. Read what the reader sees; the program matters only where it computes (in `web/lib/days/`, whichever files the story and its picture import).
- Check every mathematical sentence, and every number.
- What the reader plays with at the head of the page, `web/components/days/<Name>.tsx`, is given as context. Read its sentences too.
- The first three have no closing line `trust` yet, which names what a story tells without proof (`Pair.tsx` has one). Say what it should name.
- Names, dates and history: say which you could check, and against what source.
- No Lean certificate is needed.
- Begin the report, under its first line, with a verdict: may it go or stay online as it stands, or which sentences must change first.
