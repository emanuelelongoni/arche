# Translations

Preparation only. The owner wants to begin once the texts have settled, and nothing here is on the site. The English texts are stored as before: a translation is a separate file, and no translation is kept in this repository yet.

## How it works

```sh
python3 tools/translations.py units <source> > <translation>   # the English in numbered pieces
# replace each piece by its translation, and ?? by the language (it, ar, sw)
python3 tools/translations.py check <source> <translation>
python3 tools/translations.py stamp <source> <translation>     # numbers become fingerprints of the English
python3 tools/translations.py build <source> <translation>     # the whole text in the form of its source
```

A source is a reading, a guide or a story. A piece is one paragraph, title or heading. Formulas on a line of their own, names of input boxes, drills and pictures are copied from the source, so they can't be mistranslated, and words inside pictures and drills are not translated yet.

After `stamp`, a translation knows which English paragraph each piece belongs to. When the English changes, `check` names the paragraphs to translate again, and only those.

## What the check compares

| Error | Warning |
|---|---|
| a paragraph left out, still in English, or older than the English | numbers in the prose |
| formulas, apart from words inside them and the decimal comma | much longer or shorter than the English |
| links, tags, notes, figures | a word of the glossary not used |
| number of headings and of points in a list | number of stars for emphasis |
| signs that would break the code of a story | English words left over, Latin commas in Arabic |

A warning may be right: "row" in "fifteen heads in a row" is not the row of a matrix.

**What it can't see.** A sentence that is fluent and false. A wrong word that is not in the glossary. A tone that is not ours. In the pilot, "whole number" had become "numero intero" where the English meant 0, 1, 2 and so on, so that the Italian claimed too much, and one Arabic word stood for both an interval and an integral domain. Both were found by reading, and no comparison of formulas would have found them. So every translation needs a reader who did not write it, and a new language needs a mathematician who teaches in it.

## The glossary

[glossary.yaml](glossary.yaml) gives one word for each term, and says where else the word was found. No single source is enough: the printed school glossaries of the State of New York give "negative number" for "irrational number" in Arabic, and "sound" for "volume" in Swahili. "Found" means only that the word stands there beside the English one. `source: none` is the list to put before a teacher first: 5 of 54 words in Italian, 6 in Arabic, 28 in Swahili.

## A second reader

The check can't see a wrong word, so a model from another company reads each piece beside the English, with a few errors planted in its copy to see how far it can be trusted. In the pilot Gemini Helium (High) found both errors planted in the Italian, and over 100 places worth changing that two readings by the translator's model had passed. Its suggestions are not to be copied unread: one of them made a true sentence false ("shrink towards nothing" became "fino a zero").

## Rules for all languages

- Translate the thought, sentence by sentence, and keep the claim exactly as strong as it is: "need not be" is not "is not".
- Keep the order of the paragraphs and what stands in a formula. Text in `\text{}` is translated.
- "Whole number" in English may or may not include the negative ones. Look which is meant, and use the exact word.
- One word for one thing within a text, and not the same word for two things.
- Avoid forms that fix the reader's gender where the language allows it.
- Titles and wordplay may be changed so that they work. Quotations keep the original where the English keeps it.
- The house style holds: no page speaking about itself, prose that flows, fairness to people and beliefs.

## Italian

"Tu". Quotation marks « ». Decimal comma, written `{,}` in formulas. Numero naturale for 0, 1, 2 and so on, numero intero with the negative ones. Cartesio and Eulero, other names as they are.

Traps met in the pilot, most of them English showing through:

- "Exactly if" is "esattamente quando", not "esattamente se". "In terms of" is "in funzione di".
- "Stretches by the factor s" is "allunga del fattore s". Without the word "fattore" it says that s is added.
- "Can be undone", of a map, is "si può invertire". "Annullare" means to make zero.
- "Let S be" is "Sia S" or "Supponi che S sia", not a bare "S sia".
- Look what each "lo", "ne", "lui" and "tutti" refers to: the gender of the noun often changed with the translation.
- "Tile" is "tassellare", not "ricoprire".

## Arabic

Modern standard Arabic. European digits (0 to 9), Latin letters and formulas from left to right, as in university books of several countries; schools in others write formulas from right to left with Arabic letters. Decimal point. Arabic comma, semicolon and question mark. The masculine singular addresses the reader. Sums in the prose, such as 8 − 12 + 6 = 2, have to be marked as running from left to right on the page, or the browser turns them round.

## Swahili

Standard Swahili with the words of Tanzanian schools (shufwa, witiri, namba tasa). School has words up to about algebra. Beyond that most are loans chosen by the translator (ringi, matriksi, ranki, normu). Decimal point, quotation marks “ ”.
