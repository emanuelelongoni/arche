# Early Christian Studies: a first inquiry

Status: a proposal, not ruled on. The form of pages outside mathematics is undecided, so nothing here is on the site.
Written by Opus 5.6. No independent review has happened, and no historian has read it.

[the-fourteenth-day](the-fourteenth-day) is an inquiry (level 2): one thing carried through. The thing is a single day,
the fourteenth of the moon, and the question is why the early Christians disagreed about the date of Easter. It goes
from the marble calendar of Ravenna, through the quarrel of about 190, Nicaea and the lists of Verona, back to the stone.

## The files

| File | What it holds |
|---|---|
| `page.html` | The text. Quotations and scholars appear only as `{{p:id}}` and `{{s:id}}`, never typed in. |
| `passages.yaml` | One record for each ancient passage: words, translation, edition, link, and how the words were checked. |
| `positions.yaml` | One record for each scholar's position: page, short quotation, whether the scholar asserts, reports or rejects it, and whether we read the page, read about it, or read only a summary. |
| `stone.json`, `stone.jpg` | The reading of the Ravenna calendar, made without knowing the expected numbers, and the photograph. |
| `check.py` | Compares the records with the open editions, and the page with the records. |
| `calendar_check.py` | Compares the stone with the calculation, and the lists of Verona with the moon. |
| `build.py`, `style.css`, `scenes.js` | `python3 build.py OUT.html` makes one file that needs nothing from the network. |

The arithmetic is certified in `lean/Arche/Developments/TheFourteenthDay/Calendar.lean`.

## The method, for the next page

1. Open the source first, record it, and write only from the record. Never write from memory and check afterwards.
2. A record says how far we got: the page itself, through someone else, or a summary. The page shows this to the reader.
3. Compare words with an open edition by program. Where the only copy is a photograph of a page, read it by eye and say so.
4. Calculate what can be calculated, and certify that. Say what the certificate does not cover.
5. Show the positions. The page rules on none of them, and says at the end what is still open.
6. What nobody could open goes on a list for a person to check in a library.

## Rights

The repository is under Apache 2.0. These parts are not:

- `stone.jpg`, and the straightened wedges made from it: Apatak, Wikimedia Commons, CC BY-SA 4.0.
- Greek text taken from the Perseus Digital Library and from Open Greek and Latin: CC BY-SA 4.0. The passages are short,
  with credit. How pages with mixed licences should be marked is still to be decided.
- The fonts: SIL Open Font License 1.1.
- One translation is under copyright and quoted in one or two sentences, with its source (Melito).

Scholars' books and articles are quoted in single sentences. The copies we read are not in the repository.
