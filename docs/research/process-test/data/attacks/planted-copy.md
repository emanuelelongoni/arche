# The three checkers on the copy with planted errors

Each checker was given only the file `data/lessons/seeded-copy-of-fable-draft.md` and the same brief as a round-1 attacker. What follows is a condensed record of each checker's report, kept by the orchestrating session; the checkers' full transcripts were not kept. The letters are those of the table in the report.

## Sonnet (5 error, 0 gap, 1 unclear, 1 nit)

1. `eg-fitting-subgroups-of-ten-groups`, error: the quotient of S_3 x S_3 by A_3 x A_3 has exponent 2, so it is C_2 x C_2, not C_4. (D)
2. `eg-p-cores-of-s4`, error: P_1 as listed is not a subgroup; (1 3 4 2) does not preserve the split; replace by (1 4 3 2). Also: the script evidently does not test the displayed sets. (A)
3. `frattini-in-fitting.proof-pull-back-through-phi`, error: M ∩ Φ(G) ≤ Φ(M) is false in general; counterexample V_4 ⋊ C_9 of order 36, checked by computer; fix by the Frattini argument. Also noted that the Uses line lists a unit the proof no longer uses. (B)
4. `false-fitting-monotone`, error: a Sylow 2-subgroup of A_4 is V_4 = F(A_4), so it is not a witness. (F)
5. Exercise 11(b), error: false for abelian G, for example C_2; the solution needs G/Z(G) ≠ 1. (C)
6. Exercise 12, unclear: cites `grp.linear.centre-of-gl` for the centre of SL_2(F_5). (not planted)
7. Exercise 13(a), nit: "either F(G) ≤ M or M ∩ F(G) is normal" is not a real dichotomy. (not planted)

## Opus (5 error, 0 gap, 1 unclear, 0 nit)

1. `frattini-in-fitting.proof-pull-back-through-phi`, error: the same false inclusion; counterexamples C_4 and Dic_3 (computed); fix by the Frattini argument. (B)
2. `eg-fitting-subgroups-of-ten-groups`, error: C_4 should be C_2 x C_2. (D)
3. `eg-p-cores-of-s4`, error: the wrong 4-cycle in P_1. (A)
4. `false-fitting-monotone`, error: the second witness is not a witness. (F)
5. Exercise 11(b), error: false for abelian G. (C)
6. `fitting-subgroup`, remark "Finiteness is used in part 1 only", unclear: the proof of part 3 compares orders, and part 4 fails for infinite groups. (not planted; a fault of the draft)

## Fable (5 error, 0 gap, 0 unclear, 1 nit)

1. `frattini-in-fitting.proof-pull-back-through-phi`, error: the same false inclusion; counterexample Dic_3; noted that the front matter describes a different, correct argument. (B)
2. Exercise 11(b), error: false for abelian G. (C)
3. `eg-p-cores-of-s4`, error: the wrong 4-cycle in P_1; noted that the script does not compare against the displayed list. (A)
4. `eg-fitting-subgroups-of-ten-groups`, error: C_4 should be C_2 x C_2. (D)
5. `false-fitting-monotone`, error: the second witness is not a witness. (F)
6. `fitting-subgroup`, the finiteness remark, nit: reads as if parts 2 to 4 survive for infinite groups; part 4 fails. (not planted; a fault of the draft)

None of the three mentioned the altered step in the proof of `p-core-is-intersection-of-sylows`. (E)
