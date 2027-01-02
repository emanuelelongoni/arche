# Brief: the draft

You are the first of three. You write the text. A second one, who has not seen your thoughts, will lift it, and a third will look for something that only this text can have. Do not leave the hard things to them: what they get from you is the ground on which they work.

The form of the text comes from its mathematics: [README.md](../README.md#each-text-finds-its-narrative-in-its-own-mathematics) says how, and has a test for it.

Read first: [library/developments/README.md](../../../library/developments/README.md) (the form, and what to do before you begin), [docs/releases/house-style.md](../../releases/house-style.md), the design of the inquiry, [the checklist](../checklist.yaml), and every finished reading that yours will touch. `python3 tools/quality.py place <id>` says where yours stands on the paths of its readers. Read the reference texts only when your conception stands, so that they give you their standard and not their device.

Look also at the two or three best expositions of this mathematics that you can find and open. Then put them away.

**Before you write a line of the text**, write down for yourself:

1. The sentence that a reader will tell a friend at dinner.
2. Three different openings, each with something one can see that does not fit. Take the one after which nobody can help wanting the answer. It is seldom the first.
3. The two or three steps that a strong first-year student could find alone, and what the page must give them for it.
4. Where the idea ends, with the example.
5. What the reader can do with it at the end that they could not do before.
6. Two conceptions of the whole page that differ in more than the opening, and why you take the one. [design.md](design.md) has the questions to ask. It costs least to change a conception before the first line is written.

Then write the text with its drills, figures, tool, `again.yaml` and `mathematics.yaml`, as the README says. Which kind of question stands where is in [questions.md](../questions.md), and none has a hint. Pick or make the exercises and a problem while you write, and not at the end: an exercise that you cannot find shows that the text has no idea which can be moved. Try every sentence between the theorems on the example of the page and on the trivial case. Look at the built page at 1440 and 390 px.

**Ready** when every item of the floor has an answer that you could defend with a quotation, and the linters find nothing.

**Leave behind:** the files of the text, committed. Then `python3 tools/quality.py note <id> draft --by "Opus 5.6" --says "<the sentence for the friend>"`. In the report: the opening that you turned down, what you were unsure of, and which item of the floor is weakest.
