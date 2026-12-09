# sylow: findings

Cluster: `lessons/groups/sylow/`, lessons 01 to 10. The GAP code is `sylow.g` in this directory; run it with `timeout 900 gap -q sylow.g < /dev/null`. RUNTIME_NOTE While GAP reads the file it prints some "Unbound global variable" syntax warnings. They come from variables that are bound by a loop before the line runs, and they do no harm.

**Summary.** No discrepancy was found in any of the ten lessons. No `checks/*.py` script disagrees with its lesson on any value compared. Every value GAP printed agrees with the lesson text once the lesson's own conventions are applied.

**How to read the counts.**

- *Claims* is the number of check lines GAP prints for the lesson. Each line was compared with the text by hand.
  - Many lines carry several values, and a sweep line stands for many groups, so this is a lower bound on the values compared.
- *Units* counts the units with at least one value that GAP recomputed. A theorem counts here only if it was swept over small groups.
- *Not CAS-checkable* counts these units:
  - definitions;
  - all proofs (their concrete numbers were recomputed under the theorem, example or exercise they serve);
  - `prove` exercises with no concrete computation, and `fill-step` or `order-lines` exercises whose point is a logical step;
  - units about infinite groups.
- *Not swept* counts general theorems that are finite and decidable but for which `sylow.g` has no sweep of their own. Most of them are used inside other sweeps.
- For an `explore` exercise, and for a `prove` exercise with a concrete part, only the concrete values were recomputed.

**Unit ids.** Unit ids are shortened in the tables:

- `false-x`, `eg-x` and a theorem name `t` stand for `grp.sylow.false-x`, `grp.sylow.eg-x` and `grp.sylow.t` (lesson 06 has one theorem in `grp.classification`, lessons 08 to 10 some in `grp.classification` and `grp.simple`);
- `Ex n` stands for the lesson's exercise `n`;
- `pair` is the lesson's pair unit.

**Conventions, as in `README.md`.**

- The lessons define a Sylow $p$-subgroup as a maximal $p$-subgroup. `MaxPSubs` computes these from the full subgroup lattice, without Sylow's theorems, where the lesson's point depends on it (lesson 01).
- Lessons compose permutations right to left, so the lesson's product $xy$ is GAP's `y*x`; the helper is `LP(x, y)`. The lesson's $g x g^{-1}$ of permutations is GAP's `x^g` (`LConj(g, x)`).
- The lesson's $D_n$ has order $2n$ and is GAP's `DihedralGroup(IsPermGroup, 2*n)` (`Dih(n)`).
- $n_p(G)$ is computed as $[G : N_G(P)]$ (`np`). The "allowed" values of $n_p$ for an order $n$ are the divisors of the $p'$-part of $n$ that are $1 \bmod p$ (`Allowed`), and "forced at $p$" means that list is $\{1\}$.
- Affine groups $x \mapsto ax + b$ over $\mathbb{F}_q$ are built as permutation groups (`AffGrp`). $\mathrm{GL}_3(\mathbb{F}_2)$ is built as permutations of the 7 non-zero column vectors, vector $(x_1,x_2,x_3)$ numbered $x_1 + 2x_2 + 4x_3$, so that the lesson's matrices $A$ and $B$ can be compared cycle by cycle.

**Sweeps.** A sweep over `AllSmallGroups` is evidence for a general statement, not a proof of it. The range of each sweep is given in its lesson's table. Orders 64, 96, 128, 192, 256 and 384 are skipped in some sweeps to keep the run short; each skip is printed on the line it affects.

**Script disagreements.** The 10 `checks/*.py` scripts were read only after the claims had been taken. All of them run and pass, each in under a minute.

- Their literal expected values were compared with the GAP output, for example the element censuses in lesson 08 and the table of orders below 60 in lesson 09 (58 rows, compared by script with GAP's values: no mismatch).
- The lessons' descriptions of what each script checks were compared with the script source. Examples: lesson 01, $k \le 16$; lesson 03, $D_{10}$, $D_{36}$ and $D_{136}$; lesson 05, 315 for $n = 7, 8$; lesson 09, Exercise 14 to $n < 3000$, the list of Exercise 17, parities for $p \le 13$, the bound $m < 60$; lesson 10, $K$ transitive with point stabilisers of order 10, the normal closure, the 168 matrices.
- No disagreement was found.

**Not checked, with reasons.**

- **Lesson 09, `eg-orders-324-3393-4095`, orders 3393 and 4095.** The SmallGroups library installed here has no groups of these orders, so only the arithmetic (allowed $n_p$, the factorial and counting tests) was recomputed, not the claims about the groups themselves.
- **Range cuts for run time.** No computation was dropped for running too long, but some sweeps were cut to keep the run near 10 minutes:
  - lesson 03, Exercise 15(b) (Burnside), orders 1 to 60;
  - lesson 09, `prime-power-factorial-test`, $n \le 100$ without 64 and 96; `sylow-intersection-normaliser`, $n \le 60$;
  - lesson 08, `elements-of-order-p` part 3 and the no-room lemma, $n \le 100$ without 64 and 96.

LESSON_SECTIONS
