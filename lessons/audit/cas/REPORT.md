# Checking the lessons with GAP: report

Date: 9 December 2026. Request from the owner: "Check all lessons for mathematical correctness using a computer algebra system." The procedure and the GAP conventions are in [`README.md`](README.md). Each cluster has a GAP file and a findings file in this directory.

## Result

The check covered the 206 lessons that existed when it began at commit `e890ef8`: 184 cluster lessons and 22 technique lessons, holding 8,752 units. GAP 4.12, with the SmallGroups library, recomputed **7,949 concrete claims**, counted as printed check lines. Many lines carry several values or a whole sweep. These claims touch **5,285 units**. The other **3,467 units had no check of their own**: most could not be reached by a CAS, but a good number could have been and were not examined (see "What was not covered").

- **One error was found.** It is a false sentence in the solution of an exercise. The exercise's answer is unaffected. The unit is now marked `disputed` with a visible note (see below).
- **One bookkeeping mismatch was fixed.** Two unit ids in a technique lesson's script did not match the lesson.
- **Two lists were found incomplete.** Neither lesson claims its list is complete. Both are left as they are and recorded below.
- No other discrepancy was found. Every lesson's own `checks/*.py` script ran and passed. No script was found to disagree with its lesson's mathematics.

This does **not** mean the lessons are correct. A CAS reaches only the concrete part of a lesson: orders, counts, lists of subgroups, witnesses, the answers of `compute`, `true-false` and `example-hunt` exercises, and finite sweeps of general statements. It does not check proofs, `prove` or `explore` exercises, or most claims about infinite groups. Each findings file counts those units as not CAS-checkable. No `check=` marker was upgraded because of this check.

## Per cluster

| Cluster | Lessons | Units | Units with a check | Units without | Claims | Discrepancies | Findings |
|---|---:|---:|---:|---:|---:|---|---|
| foundations | 12 | 589 | 263 | 326 | 482 | none | [foundations-findings.md](foundations-findings.md) |
| cosets | 13 | 609 | 255 | 354 | 494 | none | [cosets-findings.md](cosets-findings.md) |
| homomorphisms | 12 | 522 | 304 | 218 | 481 | none | [homomorphisms-findings.md](homomorphisms-findings.md) |
| products | 9 | 480 | 282 | 198 | 337 | none; one doubled word | [products-findings.md](products-findings.md) |
| permutations | 9 | 456 | 363 | 93 | 677 | none | [permutations-findings.md](permutations-findings.md) |
| actions | 12 | 534 | 302 | 232 | 457 | none | [actions-findings.md](actions-findings.md) |
| pgroups | 10 | 423 | 281 | 142 | 476 | none | [pgroups-findings.md](pgroups-findings.md) |
| sylow | 10 | 431 | 277 | 154 | 361 | none | [sylow-findings.md](sylow-findings.md) |
| abelian | 10 | 421 | 227 | 194 | 254 | none | [abelian-findings.md](abelian-findings.md) |
| series | 7 | 287 | 156 | 131 | 249 | none | [series-findings.md](series-findings.md) |
| solvable | 10 | 419 | 290 | 129 | 356 | none; one smaller example noted | [solvable-findings.md](solvable-findings.md) |
| nilpotent | 8 | 371 | 218 | 153 | 339 | none | [nilpotent-findings.md](nilpotent-findings.md) |
| free | 8 | 375 | 193 | 182 | 246 | none | [free-findings.md](free-findings.md) |
| classification | 11 | 375 | 281 | 94 | 380 | none; three script-label gaps | [classification-findings.md](classification-findings.md) |
| linear | 7 | 310 | 210 | 100 | 221 | none | [linear-findings.md](linear-findings.md) |
| extensions | 9 | 318 | 191 | 127 | 303 | none | [extensions-findings.md](extensions-findings.md) |
| zoo | 14 | 655 | 440 | 215 | 751 | none | [zoo-findings.md](zoo-findings.md) |
| order | 13 | 653 | 274 | 379 | 387 | none; one incomplete list | [order-findings.md](order-findings.md) |
| techniques, first 11 | 11 | 260 | 247 | 13 | 364 | none | [techniques-a-findings.md](techniques-a-findings.md) |
| techniques, last 11 | 11 | 264 | 231 | 33 | 334 | one error, one id mismatch | [techniques-b-findings.md](techniques-b-findings.md) |
| **Total** | **206** | **8,752** | **5,285** | **3,467** | **7,949** | | |

## Findings

### Error: `x.tech.define-on-generators-and-check-relations.11`

**Where.** The solution's paragraph "Why H does not belong".

**What the lesson says.** The witness of `tech.define-on-generators-and-check-relations.false-relations-hold-so-the-map-is-injective`, the map $V_4 \to C_2$ with $a, b \mapsto c$, "has such a kernel whenever its two generators are sent to different places in a larger target as well".

**Why it is wrong.** A homomorphism from $V_4$ that sends $a$ and $b$ to two different elements of order 2 is injective. The witness has a kernel only because $a$ and $b$ go to the same element.

**What GAP gives.** Of the 24 homomorphisms $V_4 \to S_4$ that send $a$ and $b$ to different involutions, none has a kernel.

```gap
V := Group((1,2),(3,4)); a := (1,2); b := (3,4);
homs := AllHomomorphisms(V, SymmetricGroup(4));
Number(homs, f -> Image(f,a) <> Image(f,b) and Order(Image(f,a)) = 2 and Order(Image(f,b)) = 2);                          # 24
Number(homs, f -> Image(f,a) <> Image(f,b) and Order(Image(f,a)) = 2 and Order(Image(f,b)) = 2 and Size(Kernel(f)) > 1);  # 0
```

**Effect on the exercise.** The answer still stands: line H does not belong. A correct example is the quotient map $Q_8 \to Q_8/\lbrace \pm 1 \rbrace$, which sends $i$ and $j$ to different elements and has a kernel of order 2. The same sentence also calls the cited unit "the first false statement of this lesson's second kind", but it is the lesson's second false statement.

**What was done.** The unit is marked `check=script,disputed`, with a visible `> **Disputed.**` line, as `FORMAT.md` §8 requires. Its text was not rewritten. The fix is left to the lesson's next fixer.

### Script disagreement, fixed: two unit ids in `lessons/techniques/checks/define-on-generators-and-check-relations.py`

The script labelled its checks of two false statements with ids that exist in no lesson:

| Id in the script | Id in the lesson |
|---|---|
| `false-the-relations-i-know-are-enough` | `false-some-relations-are-enough` |
| `false-relations-hold-so-the-copy-is-faithful` | `false-relations-hold-so-the-map-is-injective` |

The mathematics agreed with GAP. The labels now use the lesson's ids, and the script still passes.

### Incomplete list, not changed: `x.grp.order.mixed-sheet.11`

The solution lists seven non-cyclic groups of order at most 16 with exactly three maximal subgroups. It says the list comes from "the groups of order at most 16 that the script builds". There are twelve. The five not listed are SmallGroup(16,3), SmallGroup(16,4) ($C_4 \rtimes C_4$), SmallGroup(16,6) ($M_{16}$), SmallGroup(16,8) ($SD_{16}$) and SmallGroup(16,9) ($Q_{16}$).

The conjecture and its proof are right, and all twelve groups satisfy them. A reader could still take the seven as the complete list. A fixer may want to say that the list is not complete.

```gap
L := Filtered(Concatenation(List([1..16], AllSmallGroups)), G -> not IsCyclic(G)
       and Sum(ConjugacyClassesMaximalSubgroups(G), Size) = 3);;
List(L, IdGroup);   # 12 groups
```

### Minor notes

- **`grp.products.false-centre-has-complement`:** the text has the doubled word "and and".
- **Three units in classification lessons 02 and 06** are marked `script`, but no script names them by id. Their content is asserted under their parent units' labels in `orders_up_to_7.py` and `order_12_complete.py`. The units are:
  - `grp.classification.order-4.proof-largest-order`
  - `grp.classification.order-up-to-7.proof-assemble`
  - `grp.classification.s4-index-two-is-a4.proof-three-cycles-are-squares`
- **`x.grp.solvable.supersolvable-groups.16`:** the lesson's example has order 200. A smaller group with the same property exists: SmallGroup(72,40) $= (S_3 \times S_3) \rtimes C_2$. It is not supersolvable, and it is the product of two proper normal supersolvable subgroups of order 36. The lesson does not claim 200 is the least order.

## What was not covered

- **Lessons added after the check began.** Another session added twelve cluster lessons to this branch while the check ran. None of them was checked here:
  - `abelian/11-divisible`
  - `abelian/12-not-sums-of-cyclics`
  - `extensions/10-representations-and-maschke`
  - `extensions/11-characters`
  - `foundations/13-coprime-orders`
  - `free/09-presentations-of-standard-groups`
  - `linear/07-projective-space`
  - `nilpotent/09-frattini-subgroup`
  - `permutations/10-a5-simple`
  - `pgroups/11-cyclic-maximal-subgroup`
  - `products/10-semidirect-families`
  - `series/08-minimal-normal-subgroups`

  `CLAUDE.md` now asks the attackers of new lessons to recompute their concrete claims with GAP.
- **Within reach but not examined.** Agents put their effort on exercise answers, witnesses and examples. Many units a CAS could have tested were left without a line of their own: theorems not swept under their own id, concrete numbers inside proofs, and `fill-step`, `order-lines` and `find-flaw` exercises not read for computations. The agents' own counts of such units include:
  - extensions: 127 units;
  - nilpotent: 113 units;
  - linear: 78 units;
  - products: 15 sweepable theorems;
  - actions: numbers inside proofs, and 18 `fill-step` and `order-lines` exercises;
  - free and sylow: some theorems not swept.

  Other agents counted such units together with the unreachable ones. The "Units without" column of the table includes both kinds.
- **Out of the CAS's reach.** These were not checked: proofs, `prove` and `explore` exercises, units about infinite groups beyond finite models, and `order-lines` and `fill-step` exercises whose point is an argument. Each findings file counts these per lesson.
- **Out of this GAP install's reach.** The groups of order 512, and of orders 3393, 3600 and 4095, are not in the library. Neither are the full census totals up to order 2000. The same goes for some sweeps of order 64 and 128, which did not finish in time. Each findings file names its cut ranges.
- **Sweeps.** A sweep tests a statement over small groups, mostly up to order 32–100. It is evidence, not proof.
- **Scripts.** The lesson scripts were compared with the lessons by their literal values and by unit ids. They were not read line by line.

## How the check ran

One agent checked each cluster, and the technique lessons were split into two halves. Each agent took its claims from the lesson text before reading the lesson's own script. It had GAP compute and print each value, and compared the value with the text. Every reported discrepancy and observation was reproduced by the orchestrating session before it was recorded: the error, the order-16 list, the group SmallGroup(72,40), the doubled word and the three classification ids.

**Agreement was not re-checked line by line.** Each "agrees" verdict rests on one agent comparing GAP's output with the lesson text by hand. The orchestrating session did two things to test these verdicts:

- It re-ran `sylow.g` and `homomorphisms.g` in full. Their labels had been edited after the agents' last runs. The results are given below under "Re-runs".
- It searched every GAP file for check lines that print a fixed value instead of computing one. Five lines were found: four in `homomorphisms.g` (lines 59, 386, 574 and 597) and one in `products.g` (line 646). They are counted among the claims but compute nothing. The solvable agent reported, and fixed, two more lines of this kind. The search catches only the simplest form of such a line, so a few more may remain.

Several agents first raised false alarms. In every case the cause was in the agent's own GAP code, not in a lesson: the conjugation convention, elements taken from two separately built copies of a group, GAP's `FactorsInt(1)`, and a wrong embedding after `AutomorphismGroup`. The findings files record these.

One correction came out of this. The README's first translation of the lessons' $gxg^{-1}$ for permutations was wrong; it is `x^g` in GAP, not `x^(g^-1)`. It was fixed early, and every finding that involved conjugation was rechecked under the correct rule.

### Re-runs

The orchestrating session ran two of the committed files again on the final tree:

| File | Exit code | Wall time | Output lines | GAP errors |
|---|---|---|---|---|
| `sylow.g` | 0 | 6 min 36 s | 426 | none |
| `homomorphisms.g` | 0 | 6 min 10 s | 1,148 | none |

The session compared the `eg-order-twenty` lines of `sylow.g` with the lesson text by hand, and they agree:

- $n_2$ is $1$, $5$ and $5$ for $C_{20}$, $D_{10}$ and $F_{20}$.
- One Sylow $2$-subgroup acting on all five has orbits of sizes $1, 2, 2$ in $D_{10}$ and $1, 4$ in $F_{20}$.
- Two Sylow $2$-subgroups meet in the centre in $D_{10}$ and in $e$ in $F_{20}$.

The other output lines of these two files were not compared again. The other eighteen GAP files were not run again.
