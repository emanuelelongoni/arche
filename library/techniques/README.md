# Techniques

A **technique** is an argument that one can recognise and carry out. To recognise it one needs a cue: something that shows in the question before one knows the proof. To carry it out one needs a method. And it has places where it fails.

`situations.yaml` lists the techniques that serve in every subject, by what somebody wants to do. The texts are atoms in `../atoms/techniques/`. Beside them stand some 260 narrower ones from group theory; their families are in `../clusters/techniques.json`.

## When a technique earns a page here

All of these hold:

1. **At least three proofs of different theorems use it**, from at least two subjects, better from three. They are tagged, so that the page can show them.
2. **Its cue can be said without naming it.** If the cue is "one can use induction", there is nothing to recognise.
3. **It can fail**, and there is a concrete example in which one step breaks.
4. **It is not itself a theorem.** Lagrange's theorem is cited. Counting by fibres is done.

Contradiction, contraposition and cases get no page: every proof may use them, and they say nothing about where to begin. A narrower technique, such as acting on cosets, belongs in its family and need not meet the first condition.

Look for the same move under another name first (`python3 tools/show_atom.py <id>` prints an atom).

## The page

`title` is an instruction in plain words. `gist` says the whole move in one or two sentences. `details.cue` is one sentence about what one sees; it never names the technique, and the site shows it as an answer to choose, so it must be fair without its page. The body has six parts, each a heading in italics alone on its line:

| Part | What it holds |
|---|---|
| *What one sees* | The situation from inside, before the idea, with one small example. |
| *The move* | Steps (a), (b), … Then which step is the hard one, and what to ask oneself there. |
| *The same move in different places* | A table with five or six proofs from at least three subjects. The rows name the proof, the columns the parts that the technique has. Each proof in it is tagged. A few lines after it say what the table shows. |
| *Where it fails* | Two or three concrete examples, each with the step that breaks. |
| *Not the same* | The questions that tell it from its neighbours. The same neighbours stand under `details.near` and as `confusable-with`, with a reason of the form "There …. Here …." |
| *Try it* | Three theorems of the library, each with a question that helps to begin and does not give the idea away. |

About 750 words. `requires` names only what one cannot read the page without. `details.instances` is not used on new pages: where a technique is at work is told by the proofs.

## Naming a technique in a proof

The proof says it, once, and everything on the site follows from that:

```yaml
techniques:
- atom: tech.choose-an-extremal-object
  citation: Among the walks without repeated edges a longest one is taken. If it missed an edge, it could be made longer.
  distance: 1
  span: whole
```

- `citation` says in one or two sentences what plays which part *in this proof*. It must be clear to somebody who knows the theorem and has not read the proof. Never only "Step 1".
- `distance` is 1 for a model of the technique, 2 where the likeness is clear once it is pointed out, 3 where one has to look for it.
- `span` is `whole`, one step or a range, as in [the contract](../CONTRACT.md).
- Tag what the proof turns on, seldom more than two. A proof with no technique worth naming gets none.

## What the site makes of it

- The technique's page lists the theorems in whose proofs it is at work, the clearest one of each subject first.
- Each proof shows its technique with the citation, and one place in another subject where the same is done.
- A reading ends with what its proofs do.
- `/techniques` is `situations.yaml`. `/techniques/practice` shows short theorems from readings and asks which of four cues fits. One is at work in a proof of the theorem. No proof here uses the other three, and one of those is a neighbour of the first where it has one. The answer says so and never says that they are impossible.
