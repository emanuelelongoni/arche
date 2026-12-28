# Analytic philosophy: a first sample, and how it uses its sources

**Status: 26 December 2026. A proposal by Opus 5.6, on a pull request that is not to be merged before the owner has ruled on the form of pages outside mathematics.** The owner has ruled that Archē never decides a scholarly controversy but shows the positions, that pages draw on primary and secondary sources and never on one resource alone, that no position and no reference is invented, and that no certainty is promised that the subject cannot give. This file proposes how a page can keep to that, and names what the sample leaves open.

**Newer, and also waiting for a ruling:** [a form of its own for philosophy and the course of action](plan.md), [a trial page](dispute/index.html), and [the map of a degree](map/README.md).

## The sample

One inquiry, *What is not there* ([design](../levels/designs/absent.yaml)), asks what a sentence says about something that does not exist. One sentence runs through its four pages: "The present king of France is bald."

| Page | Answer it follows | Main sources |
|---|---|---|
| [Is it false?](../../../library/developments/dev.phil.absent.denial.two-ways-not-bald.md) | three claims, and two places for "not" | Russell 1905, Meinong, Frege |
| [Neither true nor false?](../../../library/developments/dev.phil.absent.gap.thirty-three-people.md) | a sentence with a gap | Frege 1892, von Fintel 2004, an experiment of 2013 |
| [Something in its place?](../../../library/developments/dev.phil.absent.stand-in.root-of-one.md) | an agreement, as in Frege's symbolic language and in proof assistants | Frege 1893, Buzzard 2020 and his critics |
| [The wrong words?](../../../library/developments/dev.phil.absent.pointing.the-murderer.md) | pointing with "the" | Devitt 2007, Bach 2007, Schwarz 2019 |

It was chosen for three reasons. Logic is already in the library, so the pages have something to build on. Each answer has a part that can be proved, and this part can be kept apart from what is disputed. And the main texts are open.

## Three kinds of support, never mixed

1. **What is proved.** The definitions and theorems are atoms like all others, in the cluster `logic-descriptions`. They say what follows from an answer. They never say that the answer is right, and the page says so where a reader might think it.
2. **What was counted.** Numbers from an experiment, with the table or page they come from, and with what the authors do and do not conclude.
3. **What somebody holds.** A position, given in the words of the one who holds it or marked as read through somebody else.

Our own comparisons are marked as ours ("this is our way to put it").

Margin notes begin with a mark, so that a reader sees how we know a thing:

| Mark | Meaning |
|---|---|
| *Read.* | We opened this source and read the passage. |
| *Read, and translated here.* | The same, and the translation is ours. The original stands beside it. |
| *Read through …* | We know it from somebody else, who is named. |
| *Abstract only.* | We read no more than the abstract. |
| *Counted.* | Numbers taken from a table of the source. |
| *Tried.* | We ran it, for instance in Lean. |

## The record of a page's sources

Beside each page stands `sources.yaml`. It is written while reading and before the page, so nothing is written from memory and looked up afterwards. `python3 tools/sources.py` checks it.

- For each work: `id`, `work` (full reference), `url`, `copy` (the name of the file in which we searched), `access` (`direct`, `through`, `abstract`), `opened` (the day), `rights`.
- For each passage: `place`, `quote` (word for word), `found_as` if the copy has scanning errors, `translation`, `says` (what the author says, in our words), `stance` (`asserts`, `reports`, `rejects`, `asks`, `measures`), `used` (the words of the page that rest on it), `second_reader`.
- `examples`: phrases in quotation marks that quote nobody, such as example sentences.

The tool finds a quotation without a record, a quotation that is not in the copy, an unused passage, and a passage without a second reader. It cannot find out whether a passage was understood. That is the work of the second reader.

**The second reader** gets the source, the quotation and the page, but not our paraphrase. They first write down what the author says, and whether the author asserts, reports or rejects it, and only then compare. In this sample the second reader was an Opus 5.6 subagent. It found faults on each page. Two of the worst: a warning of Frege's was used against procedures like his own, though he says in the next sentence that his procedure avoids the danger; and a sentence that was to state the disagreement of Devitt and Bach fairly presupposed that Bach is right.

**No independent review has happened yet**, neither by another model nor by a philosopher.

## Which texts, and on which terms

- Public domain: Russell 1905 and 1919, Frege 1892 and 1893, Meinong 1904 and 1907. Our translations are our own.
- Open articles under a licence: Abrusán and Szendrői 2013 (CC BY-NC 3.0; we take numbers and short quotations, and the drawing is ours), Schwarz 2019 (CC BY 4.0).
- Free to read, all rights reserved: the *Stanford Encyclopedia of Philosophy*, von Fintel 2004, Devitt 2007, Bach 2007, Buzzard 2020 with its comments. Short quotations only.
- Not used: anything behind a login. No program was used on Logos, Perlego, DeepDyve or JSTOR.

Copies of the texts are not in the repository.

## What waits for a person with the books

These works carry a part of the argument and were not found open. The pages know them through others and say so.

- Strawson, "On Referring" (1950), and his later articles of 1954 and 1964
- Russell, "Mr. Strawson on Referring" (1957)
- Donnellan, "Reference and Definite Descriptions" (1966)
- Kripke, "Speaker's Reference and Semantic Reference" (1977)
- Neale, *Descriptions* (1990)
- Rostworowski and Pietrulewicz (2019), which is open, but whose publisher did not answer on 25 December 2026

## Open questions for the owner

1. **Is this the form?** A philosophical page as a reading with atoms, drills and problems, with marks in the margin.
2. **Is the record worth its price?** It is about as long as the page.
3. **Which shelf?** The atoms stand in the cluster `logic-descriptions`, since they are logic. The readings have the name `phil`, and a tree *philosophy* was added to the plan.
4. **Should a page say that a question is open?** These pages end with where the positions part. They do not say which has more followers, because we have not counted.

## What the sample leaves out

It speaks of English nearly throughout. Proper names, stories, and objects that do not exist would need inquiries of their own, and so would the work on presupposition after 1970. The theories of presupposition that work with contexts are only named in margin notes.
