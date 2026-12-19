# Which triangle has turned round?

[Try the square](../study/opposite.html) · [Study the dual claim](../study/opposite.html#dual)
· [Cluster](../clusters/cat-square.json) · [Smith locators](../sources/S.p071-074.paths.json)
· [Lean](../../lean/Arche/Lessons/Category/SlipSquare.lean) · [Public import](../../tests/opposite.lean)

## Read it in three ways

The [integer reader](../atoms/cat-arrows/cat.arrows.slips.yaml) reappears
here in Set. Only its rule on pairs is needed. A new reader can begin
with integer subtraction and ordered pairs. The guided route introduces
[functions, composition, identities and equality](../atoms/cat-products/cat.products.arrows.yaml).
The shorter route retains the notation. A reader who knows triangles can
start at the dual claim. Its two triangle equations are given there again.
For the return to slips, P denotes all pairs of integers and N the integers.

The detour in the other direction starts at the end of
[the original study](../study/round-trips.html). Each opens the other in
a new tab. Leave the first tab open to keep the unfinished attempt.
The initial reader g becomes r here. Its companion writer from M013
is absent from the square. No earlier attempt and no group calculation
are presumed. The page has five local attempts, two hints per task and
worked comparisons. The hints record their own inputs in the problem
atoms. A different valid explanation stays available for human comparison.
No marks, persistence after reload or automatic judgement of prose.

| What stays fixed | Objects in use | First triangle | Second triangle |
| --- | --- | --- | --- |
| Display N in Set | d, n, r | r from d to n | s from d to r |
| Input P in Set | r, s, d | n from r to d | r from s to d |
| Input N in Setᵒᵖ | n★, r★, d★ | r★ from n★ to d★ | s★ from r★ to d★ |

The first two rows use exactly the same two function equations.
The third uses their opposites. The [triangle task](../atoms/cat-square/cat.square.triangles.yaml)
and [answer](../atoms/cat-square/cat.square.triangles.solution.yaml)
keep the endpoints even when the same connecting map recurs.
Smith's source and target convention matters in the third row.

## Check the reasoning

The namespace is `Arche.SlipSquare`. Lean writes f followed by g as
`f ≫ g`, the page as g ∘ f. A star becomes `.op` on arrows, with an
`op` wrapper on the objects. The concrete instance of Set is `Type 0`
with all functions. `reader` uses `RoundTrips.readSlip` from M013.
`flipSign`, `exchange` and `diagonal` mean n, s and d. The public test
checks all four by evaluating at variables.

| Consumer | Steps and scope |
| --- | --- |
| [Temperature](../atoms/cat-square/cat.square.temperature.solution.yaml) | `paths` computes all four intermediate values. The arbitrary-input proof passes to functions with `TypeCat.homEquiv`, negates a difference, evaluates the swap and compares both results with d. `idleFails` keeps the endpoints legal, compares the results at (4, 7) and rules out function equality. |
| [Faulty note](../atoms/cat-square/cat.square.note.solution.yaml) | The public test types the three edges individually. `#check_failure reader.op ≫ flipSign.op` should report a type mismatch. The second arrow must start at the pair type. This is a malformed expression, so there is no proposition to refute. `reversed` uses `op_comp` twice, then the two path values. `collision` evaluates a proposed recovery identity on two inputs, forcing equality of first entries. |
| [Six triangles](../atoms/cat-square/cat.square.triangles.solution.yaml) | `triangles` uses `paths` and `reversed` to construct all six arrows with `Over.homMk` and `Under.homMk`. Each conjunct states the exact adapter. The category structures and triangle interface in Mathlib are inputs. |
| [Universal problem](../atoms/cat-square/cat.square.dual.solution.yaml) | Use [terminality](../atoms/cat-products/cat.products.empty.yaml) only in the sense of exactly one incoming arrow from each object. `terminalIdentity` chooses the adapter f, uses the right identity in Lean order, then forces every adapter by `Over.w`. `initialIdentity` chooses f, uses the left identity and forces the adapter by `Under.w`. With endpoints fixed, the extensionality lemmas identify whole triangles. Both the object universe and the morphism universe are arbitrary. These are direct proofs of a particular dual pair. |
| [Return](../atoms/cat-square/cat.square.return.solution.yaml) | `writers` keeps the slice and changes just the requested arrow. The two subtraction identities make actual arrows in `Over ℤ`. Evaluation at zero distinguishes them. This tests the tempting change of direction within one category. |

The assignment shares the elementary category convention and the
definition of terminal object with earlier products work. The universal
proofs concern identities in slices and coslices. Neither the empty
product proof nor the group isomorphism criterion proves them. No
matching live ID, pending group citation, historical alias or competing
open PR was found for this square. The three attempted claims are Archē
examples. None is attributed to Smith. The mistake in the note has its
own task and stays distinct from a well-formed false equation.

## Source and relay

M015 under [#178](https://github.com/emanuelelongoni/arche/issues/178)
and [#170](https://github.com/emanuelelongoni/arche/issues/170).
Opening key `M015/S.p071-074/square/temperature`. All 33 `cat.square.*`
drafts live in one cluster. The passage map owns these results and
retains the later printed occurrences in reading order. Its edition
digest was checked against Peter Smith, *Introducing Category Theory*,
third edition 3.4a. Physical PDF pages below precede printed pages in
parentheses. The heading positions are in points from the top. All five
problems and their solutions are original. No printed exercise, informal
question, whole passage or independent reading has been marked complete.

| Unit | Use and continuing work |
| --- | --- |
| S.p071-074 (53–56) | Definitions 18, 20 and 20* plus the path convention. `M015/S.p071-074/pasting/two-squares` is next. On PDF 73 paste two commuting squares by rebracketing and substituting both inner equations. Preserve the earlier associativity picture, the distinction of Definition 19, repeated labels and identity example, the warning about mere drawings, and the fork motivating 20*. The wider planar claim needs a precise domain before a proof. Since #484 the [pasting of squares](../atoms/cat-diagrams/cat.diagrams.pasting.yaml), the distinction of Definition 19, the identity example and a [condition for the planar claim](../atoms/cat-diagrams/cat.diagrams.polygons.yaml) are covered in the cluster `cat.diagrams`. |
| S.p075-078 (57–60) | Definition 25 supplies the opposite construction. `M015/S.p075-078/quotient/monoid` addresses the challenge on 77. Compare quotienting before and after passing to one object. Specify the sense of sameness. This and the subcategory cautions, products, congruences and homotopy example are covered since #483 in the cluster `cat.build`. Keep the source/target remarks open. The laws of the opposite category are drafted in [`cat.square.opposite-laws`](../atoms/cat-square/cat.square.opposite-laws.yaml) and the double opposite in [`cat.square.twice`](../atoms/cat-square/cat.square.twice.yaml). |
| S.p079-082 (61–64) | Definition 26, both versions of Definition 27 and the coslice discussion. `M015/S.p079-082/slice/tagged-identities` is the next independent task here. Explain why bare identities collide in the untyped presentation, repair identity and composition with complete triangles and check the laws including the coslice. Keep the coloured and pointed examples, the language of duality and both arguments for Theorem 11 distinct. The slice task, the coslice check and the coloured and pointed examples are covered since #485 in the cluster `cat.slices`. The language of duality and Theorem 11 are in `cat.duality`. |
| S.p083-083 (65) | Definition 28 begins on 82. `M015/S.p079-082/arrow/square-pasting` owns the identity and composition questions overleaf, with a backlink here. `M015/S.p083-083/variable/two-stages` then interprets the two stages in Set. Both are covered since #485 in the cluster `cat.slices`. |

In each unit the remaining survey includes notes, attributions, diagrams
and informal questions. Preserve the page of each prompt before assigning
a local ordinal. The passage keys subsist independently of the opening issue.

## Replay

Open the HTML directly or use the [preview setup](../study/README.md).
Try the malformed order, follow the link back to the integer problem,
then return to the attempt. The browser tests exercise keyboard controls,
the narrow view, both entries, disabled scripts, both detours and the
evidence links. Native disclosures work offline. Browser Find may open
closed answers when scripts are disabled.

```sh
NODE_PATH="$PWD/build/study/node_modules" node --test --test-concurrency=1 tests/opposite.test.cjs tests/round-trips.test.cjs
python3 tools/source.py cat.square.slice
python3 tools/source.py S.p071-074.paths
python3 tools/work.py coverage --edition S --unit S.p071-074
python3 tools/work.py coverage --edition S --passage S.p079-082
python3 tools/validate_atoms.py --report
python3 tools/validate.py
python3 tools/gen_anchor_check.py --check
python3 -m pytest -q tests
cd lean
export LEAN_NUM_THREADS=2
lake build Arche TauCeti.CategoryTheory.ActionAsFunctor.Basic TauCeti.CategoryTheory.Yoneda
lake env lean ../tests/opposite.lean
```

The writing pass used a cloned cache of the pinned dependencies and
Lean 4.37.0-rc1. The project build and the public import passed on the
M015 files over `dc410ee7`. The axiom checks allow only `propext`,
`Quot.sound` and `Classical.choice`. The last appears in the proofs
using Mathlib's slice and coslice machinery. The arithmetic and the
witnesses are proved in Lean. No separate finite replay is claimed.
Dependency checks help spot proof substitutions. Independent mathematical,
source and assembled teaching readings remain open, as does owner acceptance.
