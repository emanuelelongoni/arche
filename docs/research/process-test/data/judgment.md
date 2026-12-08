# Judgment: three versions of "Fitting's theorem and the Fitting subgroup"

Method. A and B were read in full, C through the diff (six passages). Every proof and every exercise solution was re-derived by hand. The concrete claims were recomputed with sympy (`tmp/chk.py`): normal subgroups and Fitting subgroups of S4, D6, S3xS3, S3 wr C2, F20, D12, C4xS3, Dic3, Dic6, C3:C8, SL2(F3), GL2(F3), A5; Fitting series and lengths of S4, S3xS3, S3 wr C2, SL2(F3), GL2(F3); classes of D4 and D8; counts of elements of order 2 and 8 in the groups of order 24; the 13 involutions of GL2(F3). All of them agree with all three lessons. The SL2(F5) claims were checked by hand only (Cayley-Hamilton argument in B/C; maximal-subgroup argument in A).

No advisor or reviewer tool was used, as instructed.

## 1. Residual problems

### Lesson A

No false theorem, no invalid proof step and no wrong exercise answer was found.

| Unit | Severity | Problem |
|---|---|---|
| `grp.nilpotent.frattini-in-fitting.proof-pull-back-through-phi`, part 1 | unclear | Nilpotency is lifted from L/Phi(G) to L, where L is a normal subgroup of G and not G itself, by a bare citation of `nilpotent-modulo-frattini`. The form needed (X normal in G, Phi(G) <= X, X/Phi(G) nilpotent implies X nilpotent) is true, but the text does not say that this is the form cited. If the cited unit is the usual "G/Phi(G) nilpotent implies G nilpotent", the step does not follow as written (Phi(G) need not lie in Phi(L)). |
| Remark after the same proof | unclear | "for no other kind of N is the equality guaranteed" has no precise meaning; equality F(G/N) = F(G)N/N holds for many other N (any N when G is nilpotent). |
| `fitting-theorem.proof-expand-the-lower-series-of-the-product`, Step 1 | nit | The convention gamma_0(H) = G (and gamma_0(K) = G) is not standard and is introduced only to make the case m = 0 fit; correct, but a reader must notice that gamma_0(H) is not a subgroup of H. |
| `fitting-nontrivial-in-solvable.proof-last-term-of-derived-series` | nit | "Proof B" repeats the last paragraph of Proof A word for word in content; it is not a second proof of the theorem, only of the corollary F(G) != 1. The comparison paragraph half admits this. |
| `false-fitting-quotient-is-nilpotent`, "Where the argument fails" | nit | No step of an argument is named; the paragraph says only that F(G/F(G)) need not be trivial. |
| Connections, "pi-cores ... in solvable groups" | nit | The largest normal pi-subgroup exists in every finite group; the restriction to solvable groups is not needed. |

Count: 0 error, 0 gap, 2 unclear, 4 nit.

### Lessons B and C

No false theorem, no invalid proof step and no wrong exercise answer was found in either.

| Unit | In | Severity | Problem |
|---|---|---|---|
| Remark under `grp.nilpotent.fitting-subgroup` and "Comparing the two proofs of the theorem on F(G)" | B only | error (minor, in remarks, not in a proof) | B says "Finiteness is used in part 1 only" and "the only use of finiteness is the choice of a subgroup of largest order, so the same argument works in any group whose nilpotent normal subgroups satisfy the maximal condition". But B's own Part 3 concludes alpha(F(G)) = F(G) from "the two have the same order", which uses finiteness, and "largest order" has no meaning under the maximal condition. C repairs all three points (alpha^{-1} argument; "maximal under inclusion"; exact account of what survives for infinite G). I checked C's new paragraph: every claim in it is correct (W is an infinite 2-group that is not nilpotent; part 3 and "G nilpotent implies F(G) = G" hold without finiteness). |
| `frattini-in-fitting.proof-pull-back-through-phi`, case N <= Phi(G) | C only | unclear | Same as the first item for A: M Phi is a normal subgroup, not G, and C cites `nilpotent-modulo-frattini` bare. B states the exact form used and warns, with the example G = C4, X = Phi(G), against the form with Phi(X). |
| Same passage | B only | nit | In B's clarification, "it follows that X/Phi(X) is nilpotent only if Phi(G) <= Phi(X)" is loose: in the example given, X = C2 has X/Phi(X) nilpotent anyway. What fails is the inference, not the conclusion. |
| `false-fitting-quotient-is-nilpotent`, "Where the tempting argument fails" | both | nit | "There is no argument to repair": no failing step is named, against the format. |
| Hypothesis "minimal" of part 1 of `fitting-centralises-chief-factors` | both | nit (coverage) | Never dropped; no witness that F(G) need not centralise an abelian normal subgroup (A has D4). |
| Exercise 12, "Where to look" | both | nit | "The simplest group with trivial Fitting subgroup is A_5" is asserted, not shown; it is only a heuristic there, so nothing depends on it. |
| Lead paragraph, "two elements of order 2 generate S_3" | C only | nit | Says less than B's sentence (which names the two subgroups and why they are nilpotent). |

Counts. B: 1 minor error (remark), 0 gap, 0 unclear, 4 nit. C: 0 error, 0 gap, 1 unclear, 4 nit.

Things I tried to break and could not: B/C Step 3 of Proof A ("at least m >= 1 entries H"), including the base case and the case m = 1; B/C Proof B (index of PQ in HK prime to p); A's Proof B of the chief-factor theorem (fixed points mod p; normality of C_V(P)); both "no smaller witness than S_4" arguments (A's through C_G(F) and Aut(F); B/C's by orders 6 and 10); A Exercise 15's lower bound 120; B/C Exercise 12 (-I the only involution of SL2(F5)); B/C Exercise 14(b) (G^{(d-i)} <= F_i); B/C Exercise 15(a) (20 > 16 elements of 2-power order); B/C Exercise 16 (gamma_j(N) contains r^{±2^j}); the k = 5 actions in both explore exercises; both order-lines exercises have exactly one valid order.

## 2. Quality

Half points are used where a whole point would overstate a difference.

### a. Mathematical correctness: A 9, B 8.5, C 9

All three are clean in every proof and solution. A and C each leave one citation whose applicability the page does not establish (the Frattini lifting applied to a normal subgroup). B closes exactly that hole ("The Frattini subgroup in it is that of G, not that of X") but makes a false remark about its own proof ("Finiteness is used in part 1 only" while Part 3 compares orders). These are offsetting small flaws; B and C cannot really be separated here, and the half point only records that B's flaw is a verified false sentence while C's is a missing justification.

### b. Quality of explanation: A 8, B 8.5, C 8.5

A: every proof has a real Idea paragraph, there are four comparison paragraphs, and Proof B of the chief-factor theorem (fixed points of O_p(G) on a p-chief factor) is a second idea of substance, with a comparison that says what it refines ("it separates the work done by each prime"). The pair is derived, not asserted (class sizes 1, 3, 6, 8, 6 of S_4), and its answer already sorts by primes. Weak spots: the gamma_0(H) = G device in the central proof, and a "Proof B" for solvable groups that is not a second proof.

B/C: a lead paragraph says what goes wrong without normality and what the lesson does; Proof A is organised by "words" with a cleaner induction ("at least m >= 1 entries") and proves equality gamma_n(HK) = product of the C_w. The comparisons find the common thread: "a subgroup of H defined without choices (gamma_m(H) in A, the Sylow p-subgroup in B) is normal in G", and for the chief-factor theorem "The two are the two proofs of normal-meets-centre itself, carried out with F acting on N". The statements are also stronger and better connected: F(G/N) = F(G)/N for every N inside Phi(G) or Z(G); x in F(G) iff <x> is subnormal; F(G) = 1 iff no abelian normal subgroup. The pair is asserted rather than derived. B and C cannot be separated: C's long paragraph on infinite groups under the statement is accurate but puts argument into the Statements section; B's clarification inside the Frattini proof is equally a digression, and a useful one.

### c. False statements and examples: A 9, B 7.5, C 7.5

A has seven false statements against six, drops "minimal" from the chief-factor theorem with the smallest possible witness (<r> in D_4, with the failing step: "N cap Z(F) = <r^2> is a proper subgroup of N"), and proves minimality of the witness for five of them. It names the exact line of Proof A that breaks for S_3 ("the case m = 0 uses [A, H] <= H, which needs H normal") and follows it through (gamma_n(S_3) = A_3). Its example table carries the p-cores, with a full computation for GL_2(F_3).

B/C have the same core witnesses and add useful generality ("every finite solvable group that is not nilpotent is one"; "[H, K] <= H cap K <= Z(HK)"), and their "no smaller witness than S_4" is more elementary than A's. But one unit gives up on the failing step ("There is no argument to repair"), "minimal" is never dropped, and the example list sends half its cases to exercises. B and C are identical here apart from one sentence about check marks.

### d. Exercises: A 8, B 9, C 9

All three have 17 exercises, all eight forms, levels 1 to 3, no level 4, and several that draw on other lessons.

A's best: Exercise 12 (F(G) = 1 forces |G| >= 60, equality only for A_5), Exercise 9 (a p-subgroup is subnormal iff it lies in O_p(G)), Exercise 15's proof that 120 is least. Its weakness is cueing: Exercise 15's statement hands over the witness ("You may take as known that SL_2(F_5) has order 120 and centre {I, -I}, that it is its own derived subgroup ..."), and several compute solutions begin "This is in [the example]".

B/C test choice more: Exercise 12 is open ("or prove that there is none") and its solution starts with how one would find the group ("Where to look"); Exercise 9's flawed proof is the extension argument a learner would really try, with "What the argument does prove" afterwards; Exercise 14(b) proves Fitting length <= derived length; Exercise 16 leaves finite groups (D_infinity); Exercise 15(a) is self-contained (counting 20 elements of 2-power order). The explore exercise opens with a lemma that organises all seven groups. B and C are identical in this section.

### e. Format and plainness: A 8, B 8, C 7.5

All three have the eight sections in order, Idea / proof / Uses / Packaging, solutions in `<details>` with Techniques and Where else, British spelling, none of the banned words, and no technique named in an exercise statement.

A: merges the definition of F(G) into a theorem unit ("Definition and theorem"), against "one definition per unit"; otherwise tight and plain.

B/C: units are separated properly, and absences are stated honestly ("There is one idea here and no second proof"). But the lead paragraph states the main theorem before the pair ("The product of two nilpotent normal subgroups is nilpotent, so a finite group has a largest nilpotent normal subgroup"), where the format wants the pair "before any general statement"; and one false statement lacks its failing step. C loses half a point for the 150-word paragraph of argument inserted under the statement of the theorem and the lengthened comparison, which are harder to read than what they replace.

## Overall ranking

1. **B and C, tied for practical purposes.** Totals: B 41.5, C 41.5. They differ in six passages. C is right where B makes a loose claim about finiteness, and its Part 3 argument is better; B is right to pin down the form of the Frattini lifting theorem, and is leaner. If forced: B by a hair for a reader (the point it clarifies sits inside a proof step; the point C repairs sits in remarks), C by a hair for a checker. I do not think this difference is real enough to act on; the best version would take C's Part 3 and remarks (shortened) and keep B's Frattini clarification.
2. **A, close behind.** Total 42 on the five scores as weighted equally, which is the same as B and C; A is ranked behind only if explanation and exercises count for more than the false statements, which I think they should for learners after deep understanding. The honest statement is: **all three are close; no lesson is clearly behind.**

What decided it:
- For B/C over A: the exercises that do not cue the answer (A's Exercise 15 names SL_2(F_5) in the statement; B/C's Exercise 12 does not), the stronger and better-connected statements (N <= Phi(G) or N <= Z(G); the subnormal-element criterion; F(G) = 1 iff no abelian normal subgroup), and the cleaner central proof without gamma_0(H) = G.
- For A over B/C: the false statements (seven, minimal witnesses proved, "minimal" dropped with D_4, every failing step named) and a genuinely different second proof of the chief-factor theorem.
- Between B and C: only the finiteness remarks (C correct, B not) against the Frattini-form clarification (B has it, C does not).
