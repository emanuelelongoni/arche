# Groups with continuous operations

Drafted for [#405](https://github.com/emanuelelongoni/arche/issues/405).
[Cluster](../clusters/top-groups.json). There is no study page. These atoms close
the units `RG.n4.euclidean-topological-group` and
`RG.n4.general-linear-topological-group` of the
[index of Roman's *Group Theory*](../index/RG/README.md), PDF 84 and 85.

| Atoms | Scope |
| --- | --- |
| [Definition](../atoms/top-groups/top.groups.definition.yaml) | A group with a topology that makes the product and the inversion continuous. No separation is assumed. An [earlier theorem](../atoms/cat-internal/cat.internal.top.yaml) identifies these with the group objects in the category of spaces. |
| [Real space](../atoms/top-groups/top.groups.euclidean.yaml) | Every n ≥ 0, under addition. The proof reduces each coordinate to the addition of the real line. The book argues by convergent sequences, for n = 1 only. |
| [General linear group](../atoms/top-groups/top.groups.general-linear.yaml) | Every n ≥ 1, under multiplication, with the subspace topology from the space of matrices. Inversion is continuous by the adjugate formula. The book gives no proof and prints addition as the operation, which cannot be meant. |

## What is quoted

* Addition and multiplication of real numbers are continuous, and so is division
  where the denominator is not zero ([the real line](../atoms/top-family/top.family.line.yaml)).
* A map into a product or into a subspace is continuous exactly when its
  coordinates, or its composite with the inclusion, are continuous.
* The product topology on ℝⁿ is the topology of the Euclidean distance.
* A adj(A) = adj(A) A = det(A) I.

## Lean

The [Lean file](../../lean/Arche/Lessons/Topology/TopologicalGroups.lean) certifies both
proofs. It states the conditions of the definition one by one. The general linear group
carries the topology induced from the matrices there, not the units topology of Mathlib.
The comparison with the Euclidean distance is quoted only.

## Open

Review on the pull request by an agent the writer did not brief, and owner acceptance.
