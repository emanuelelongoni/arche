# Placement

Which questions tell whether a reader already has what a reading gives. The page `/next` asks a few of them, draws what follows from the answers through the links between the readings, and proposes what to read next. The reasons for the design, and how it was tested, are in [the proposal](../../docs/proposals/next/README.md).

## The file

[groups.yaml](groups.yaml) names readings of [the plan](../../docs/proposals/levels) as `inquiry/reading`, and for each a list of questions, the most telling first:

- `drill: <id>`, a drill of [library/drills](../drills);
- `check: <reading>.check-NN`, an older exercise of the reading. Only a choice, a table and a single number can be asked here.

`say` puts a sentence before the question where the question leans on its own page. `needs` names what a question asks for beyond the readings before it, from [background.yaml](../drills/background.yaml). For a drill its own marks say so. A reader who has said that they lack it is not asked that question.

What a reading needs is not repeated here. It comes from the plan, `docs/proposals/levels/designs`.

## Rules for a question

1. **It can be answered by whoever has the reading, and hardly by anybody else.** A question that good sense alone answers says nothing.
2. **It stands alone.** No “in the opening example”, no “the second proof”.
3. **The key is certified in Lean**, as for every drill.
4. **It asks for one reading.** If it can only be answered with a later reading, it belongs there.
5. **Two for each reading**, so that one can be asked again on another day in another form.

Whoever writes a reading names its two questions here. A reading without a question can still be proposed: then what is known about it comes from its neighbours only.

`python3 tools/placement.py` checks the file.
