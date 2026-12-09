# Checking the lessons with a computer algebra system

This directory records a check of the concrete mathematical claims in the test lessons with GAP 4.12, a computer algebra system for group theory, with its SmallGroups library. It was started on 9 December 2026 at the owner's request: "Check all lessons for mathematical correctness using a computer algebra system."

The check stands apart from each lesson's own `checks/*.py`. Those scripts were written by the session that wrote the lesson, in hand-rolled Python. Here the claims are taken again from the lesson text and recomputed by GAP. The existing scripts were read only afterwards, to find places where a script and its lesson disagree.

GAP is not available to the gate or to CI. So nothing here is a `checks/*.py` script, and the gate does not run these files.

## What a CAS can and cannot check

A CAS can recompute a concrete claim: an order, a count, a list of subgroups, a class equation, a witness to a false statement, the answer to a `compute`, `true-false` or `example-hunt` exercise. It can also search all groups up to a modest order for a counterexample to a general statement. That search is evidence, not proof.

A CAS cannot check a general proof, a claim about infinite groups beyond a few finitely presented instances, or the marking of `prove` and `explore` exercises. Each findings file counts these as *not CAS-checkable* and does not count them as checked.

Nothing here makes a unit reviewed, proved or machine-checked. No `check=` marker was upgraded because of this check. A unit found wrong is marked `disputed` as `FORMAT.md` §8 says, with a visible `> **Disputed.**` line, and is not deleted or rewritten.

## Files

| File | What it is |
|---|---|
| `README.md` | This file: the conventions and the procedure. |
| `<cluster>.g` | The GAP code for one cluster. Run it with `gap -q <cluster>.g < /dev/null`. |
| `<cluster>-findings.md` | For each lesson of the cluster: the claims checked, what GAP printed, and the verdict. |
| `REPORT.md` | The summary across all clusters. |

## Conventions: the lessons against GAP

Most false alarms come from conventions that differ. Translate them before you compare.

| Lessons | GAP |
|---|---|
| $D_n$ is the dihedral group **of order $2n$** | `DihedralGroup(2*n)` |
| Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$ | GAP composes left to right: `(s*t)` applies `s` first. The lesson's $\sigma\tau$ is GAP's `t*s`. |
| Conjugation $g x g^{-1}$ of **permutations**, composed right to left | The lesson's product $xy$ is GAP's `y*x`, so the lesson's $g x g^{-1}$ is GAP's `g^-1*x*g`, which is `x^g`. Check: it relabels each cycle entry $i$ of $x$ as $g(i)$. For `g := (1,2,3)` and `x := (1,2)(3,4)`, `x^g` is `(1,4)(2,3)`. |
| Conjugation $g x g^{-1}$ in a group that is **not** given by permutations (a pc group, a finitely presented group, a matrix group) | There is no order to reverse: the lesson's $xy$ is GAP's `x*y`. The lesson's $g x g^{-1}$ is `g*x*g^-1`, which is `x^(g^-1)`. |
| Commutator: read the lesson's own definition; it may be $aba^{-1}b^{-1}$ or $a^{-1}b^{-1}ab$ | GAP's `Comm(a,b)` is $a^{-1}b^{-1}ab$. |
| $Q_8$, $V_4$, $C_n$ | `QuaternionGroup(8)`, `ElementaryAbelianGroup(4)`, `CyclicGroup(n)` |
| $\mathrm{Dic}_n$, the dicyclic group: check the lesson's order convention | `QuaternionGroup(4*n)` is the dicyclic group of order $4n$ |
| The affine group of $\mathbb{F}_p$ | for example `SmallGroup(20,3)` for $p=5$; check it with `StructureDescription` |

- `Size(ConjugacyClassSubgroups(G,H))` counts the conjugates of `H`. `H^G` is not a list.
- `IdGroup` is unavailable for some orders, among them 512, 1536 and orders above 2000 with many groups. Use `IdGroup` only where it is available. Otherwise compare invariants.
- `AllSmallGroups(n)` lists every group of order `n` up to isomorphism. For order 256 that is 56,092 groups, too many to sweep. Keep sweeps to orders where they finish in a few minutes.
- `StructureDescription` names a group, but the name does not determine the group up to isomorphism. To decide isomorphism, use `IdGroup` or `IsomorphismGroups`.
- For finitely presented groups, use `F := FreeGroup("a","b"); G := F / [relators];`. Then `Size(G)` may not terminate. Wrap uncertain calls in a small coset enumeration with a limit, or use `LowIndexSubgroupsFpGroup`.

## Procedure for one cluster

1. **Take every claim from the lesson text.** Read the existing `checks/*.py` only after you have taken the claims, and only to find disagreements.
2. **Check in this order of priority.** First the answers to `compute`, `true-false` and `example-hunt` exercises. Then the witnesses of `false-statement` units: check that the witness meets every hypothesis and fails the conclusion. Then `example` and `pair` units. Then concrete numbers inside theorems and proofs. Also check `find-flaw`, `fill-step` and `order-lines` exercises where the claimed flaw or step is a concrete computation.
3. **Sweep general theorems for counterexamples** over `AllSmallGroups` up to a modest order, where the statement is finite and decidable. Record the range swept.
4. **Have GAP compute and print the value. Then compare it with the text.** Do not write an assertion and adjust it until it passes.
5. **Reproduce every discrepancy** with a minimal standalone GAP snippet, and put the snippet in the findings file. Then classify the discrepancy:
   - **error**: the mathematics in the lesson is wrong;
   - **slip**: a typo or a wrong number with no effect on the argument;
   - **convention**: the lesson is right under its own conventions;
   - **script disagreement**: the lesson's own `checks/*.py` says something different from the lesson.

## Findings file format

```markdown
# <cluster>: findings

## NN-<slug>.md

Checked: <n> claims in <m> units. Not CAS-checkable: <k> units (prove/explore exercises, general proofs, infinite groups).

| Unit | Claim | GAP | Verdict |
|---|---|---|---|
| x.grp.sylow.conjugacy-and-counting.01 | n_2(D_6) = 3 | 3 | agrees |

### Discrepancies

#### <unit id>: <one line>
Claim, as written in the lesson: ...
GAP: (snippet and output)
Classification: error / slip / convention / script disagreement. Why.
```
