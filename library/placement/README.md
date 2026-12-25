# Placement

Which questions tell whether a reader already has what a reading gives, and which steps lead further from it. The page `/next` asks a few of them, draws what follows from the answers through the links between the readings, and proposes what to read next. The reasons for the design, and how it was tested, are in [the proposal](../../docs/proposals/next/README.md).

## The questions

There is one file for each tree of the plan, `<tree>.yaml`, and one for its steps, `steps/<tree>.yaml`. The page `/next` uses every tree that has a file here. [groups.yaml](groups.yaml) names readings of [the plan](../../docs/proposals/levels) as `inquiry/reading`, and for each a list of questions, the most telling first:

- `drill: <id>`, a drill of [library/drills](../drills);
- `check: <reading>.check-NN`, an older exercise of the reading. Only a choice, a table and a single number can be asked here.

`say` puts a sentence before the question where the question leans on its own page. `needs` names what a question asks for beyond the readings before it, from [background.yaml](../drills/background.yaml). A drill has marks of its own, which count too. But they leave out what its page assumes, and here nobody has opened the page: so `needs` adds that. A reader who has said that they lack it is not asked that question.

What a reading needs is not repeated here. It comes from the plan, `docs/proposals/levels/designs`.

## Rules for a question

1. **It can be answered by whoever has the reading, and hardly by anybody else.** A question that good sense alone answers says nothing.
2. **It stands alone.** No “in the opening example”, no “the second proof”.
3. **The key is certified in Lean**, as for every drill.
4. **It asks for one reading.** If it can only be answered with a later reading, it belongs there.
5. **Two for each reading**, so that one can be asked again on another day in another form.

Whoever writes a reading names its two questions here. When a reader comes back to a reading later, any of its other drills may be asked too, so those need words that stand alone as well. A reading without a question can still be proposed: then what is known about it comes from its neighbours only.

## Steps further

[steps/groups.yaml](steps/groups.yaml) names what a reader who has a reading can look at beyond the next reading. `deepen` stays with the matter: does the converse hold, what if a hypothesis goes, where else does the idea work. `expand` leads into another subject by the same idea. Under each reading stands a list:

- `to`, an atom, or a written reading of the plan as `inquiry/reading`;
- `ask`, the question that the target answers. A reading of the plan brings its own;
- `why`, what the reader has already that leads there;
- `after`, further readings that must be there, and `needs`, from [background.yaml](../drills/background.yaml);
- `in`, the subject, for a step into another one.

Rules:

1. **The target answers that very question**, and not a neighbouring one.
2. **The question does not give the answer away**, least of all for a refuted claim. It does not suggest a falsehood either.
3. **The reading does not answer it already.** An atom that its page shows is no step further: the site leaves such a step out, and `tools/placement.py` names it, so that whoever wrote the page can choose another.
4. **A link of the library joins the target and an atom of the reading.** Its reason was written for editors, so the `why` is written anew.
5. **Every sentence of `why` is a claim** and is read as strictly as a theorem.

The page also takes steps between subjects from the arcs of the plan, where one idea goes through several inquiries that are designed and begin with a written reading.

`python3 tools/placement.py` checks both files, except rules 1, 2 and 5.
