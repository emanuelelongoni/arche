# The first shelf

Five pages of level 0 and two readings of level 1 in Early Christian Studies, in one self-contained page, with the two inquiries of level 2 joined to them. Written by Opus 5.6 on 26 December 2026. No independent review has happened yet.

| Page | Level | What the reader does |
|---|---|---|
| Hypostasis | 0 | lets a jar settle, and sets two dictionaries against each other |
| Papyrus 52 | 0 | turns the scrap over, works out the page and the book, and stretches a date |
| The small print | 0 | reads Tischendorf's apparatus sign by sign, makes a copyist's slip, writes an entry |
| How a year is written | 0 | slides six tapes of years under one line |
| The Didache | 0 | weighs five witnesses, stands at the door, sees what a later hand added |
| What was the crime? | 1 | advises Pliny in four cases and is shown the rule behind the answers |
| When did the New Testament have twenty-seven books? | 1 | fills a cupboard from eight old lists |

## What is different from the pages in mathematics

- **Threads.** `threads.yaml` holds 28 things and 28 links between them. Each link says how it is known: *shown* by a source, *reported or argued* by scholars, *ours*, or *sought* and not found. The front page draws them in time. Each page has what came before it at its left and what came after at its right.
- **Questions that come back** after 1, 3, 7 and 21 days. They train the craft: who is speaking in this source, what does silence prove, which year is this. Each option has its reason.
- **Written answers with a review.** Inside Claude the page can ask for a review, by the rules in `app.js` (`RULES`): it says what it takes the reader to claim, quotes the weakest place, asks one question, and never says which side of a controversy is right. Elsewhere the reader checks alone against the criteria. The answer stays in the browser until the reader asks.
- **The degree.** The map of `../programme.yaml`, levels 0 to 6 and the prerequisites, with what each inquiry needs and what builds on it.

## Files

`pages/*.html` the texts; `passages.yaml`, `positions.yaml` the records of every quotation and every scholar's view, copied from an opened page; `drills.yaml` the questions; `app.js` the way between pages, questions, answers; `scenes.js` the pictures; `maps.js` the two maps; `figures/` strips cut from Tischendorf 1869 (public domain); `fonts/` Gentium Book Plus and GFS Neohellenic, both under the SIL Open Font License 1.1.

```sh
python3 check.py                   # records, links, questions, pages
python3 check.py --fetch DIR       # finds every quotation again at its address
python3 build.py OUT.html
```

## What was checked, and what was not

- `check.py --fetch` found 96 quotations word for word at their address on 26 December 2026. Thirteen were compared by eye, because they stand on a page image or a site that refuses programs.
- Three Opus 5.6 subagents that had not seen the work doubted every sentence, one more doubted the corrections, and one read everything on a screen as a beginner. This is not an independent review.
- Known only through others: Roberts 1935, Orsini and Clarysse, de Ste Croix, Sherwin-White, Rothschild, Sundberg, Guignard. Each is marked so on the page. Several facts rest on Wikipedia articles and say so.
- Dates of the manuscripts in the scene of the small print are common knowledge of the handbooks. No record stands behind them yet.
- The review of written answers was tried against its rules by reading, and not yet with real answers.
