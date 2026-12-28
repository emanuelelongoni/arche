# What the owner has raised, as rules

The house reader reads each finished text against this list before it goes to the owner or online. Every rule came from remarks of the owner, given here in our words. `python3 tools/house_style.py <files>` finds the places a machine can see. The rest needs a reader, and a hit is a place to look at, not a fault by itself.

| Rule | What is wrong | How to see it |
|---|---|---|
| `self` | The page speaks about itself: "this reading asks", "an atlas has no first page". | The tool lists candidates. Ask whether the sentence says anything about the subject. Saying which part holds a proof is fine. |
| `known` | It tells readers what they plainly know: how $q^n c$ is said, what a category is in a later reading on categories, that something is easy. | Name the reader who would need the sentence. If it is nobody who got this far, it goes. More than three "Read it as" rows are always too many. |
| `apparatus` | Prerequisites, certificates, or a notice about AI stand between the reader and the text: "What it rests on", "You need", "checked by Lean". | The tool finds the usual words. What a text assumes belongs in its front matter. |
| `picture` | Something is described that should be shown: "think of a cube that is turned". A front-page story has too few pictures. | Look at every passage that asks the reader to imagine. The tool names texts with no picture and no tool at all. |
| `on-trust` | Mathematics is used without a proof in Archē. The text then waits until it is proved ([README.md](README.md)): hand it back and leave no note. Allowed is a theorem out of reach that is told as history, with its source, if no argument leans on it. | The tool finds the words. Also look for a theorem that is used by name, with no link and no proof: the words do not give it away. |
| `thin` | The text stops where it becomes interesting, or gives less mathematics than its title promises. A history that ends at some year without a reason. | Write down the question a good reader has at the end. If the text could have answered it, it is thin. |
| `flow` | One setting or case follows the other without a reason. | Read only the first and last sentence of each part. They should tell one story. |
| `fair` | A person or a tradition looks foolish, or a claim is larger than its author made it. | Compare with the source. Let the author speak first, then explain. Doubt always sends the text to the owner. |
| `names` | "Proof A", "Proof B". | The tool finds them. A proof is named by what it does. |
| `carried` | The reader chooses an example, and the next part forgets it. | Change each choice and read on. |

## What the house reader does

1. Read the whole text as a reader would, on the built page where that is possible, before looking at the tool's list.
2. Repair what breaks a rule with the smallest edit that does it. If the repair touches the mathematics, or needs a new picture or more substance, do not patch it: hand it back to the thread that wrote it, and leave no note, so that the text waits.
3. Declare the wording changes: `python3 tools/astra.py same --pr <number> <text> --why "…"`.
4. Leave the note described in [README.md](README.md), with two to four places where the owner's judgement is worth having.

Do not search for mathematical errors as a task of its own, since Lean and Astra did that. If you see one, report it in the pull request, and leave no note.
