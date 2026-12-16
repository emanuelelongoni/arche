# Can you recover the first move?

[Exercise 7.23](../study/involution.html#question) ·
[Plane](../study/involution.html#plane) ·
[Return](../study/involution.html#return) ·
[Source map](../sources/L.x7.23.json) ·
[Blueprint](../clusters/involution.json) ·
[Lean source](../../lean/Arche/Lessons/Involution.lean) ·
[Public import](../../tests/involution.lean)

## What is being claimed?

In Roman I, *Linear Algebra* 2.2.0, Chapter 7 opens on finite-dimensional
spaces (PDF 277). The challenge in the exercises is about linear operators,
independent of an inner product. The formulas below use no bound on
dimension. A line already tests the question in its chapter setting.

| Location | Role |
| --- | --- |
| [Exercise 23](../atoms/swap-field/x.lin.swap.involution.yaml), PDF 304, printed p. 298, y = 633.3 | Between the four idempotent questions in 22 and the two complex matrices. The condition J² = I allows I. Neither field characteristic nor a construction method is specified. |
| [Selected answer 23](../atoms/involution/lin.involution.answer.yaml), PDF 475, printed p. 475, y = 271.1 | Between answers 21 and 25. Same rule and direction. It expands the forward square, asserts injectivity, squares the candidate inverse and sends it back. The first missing justification is cancellation of 2. |
| [Earlier field visit](swap-field.md) · M074, #237 | The same prompt and [surjectivity claim](../atoms/swap-field/lin.swap.recipe.yaml) retain their IDs. The [witness](../atoms/swap-field/lin.swap.recipe.witness.yaml) misses Frobenius. It does not exclude other pairings. |
| [Worked solution](../atoms/involution/x.lin.swap.involution.solution.yaml) · M033, #196 | Keep the unconditional first part. Require 2 ≠ 0 for this bijection. Test the stronger request for any bijection on a scalar line in characteristic two. |

The two printed labels agree. Both locators were checked against the
commissioned edition digest. The exercise number also occurs as a theorem
number elsewhere. That theorem about coefficients is unrelated.
