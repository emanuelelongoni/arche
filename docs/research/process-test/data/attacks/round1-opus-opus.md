# Attack round 1 on the Opus draft, by the Opus attacker (arm Opus-Opus)

Every proof, exercise solution and false-statement witness re-derived correctly; brute-force checks of the concrete claims all held. Four objections.

1. **x.grp.nilpotent.fitting-subgroup.07** (error). The solution says: "A characteristic subgroup of K is normal in G only if K itself is normal in G." This is false. Take G = S_3 and K = <(1 2)>: the trivial subgroup is characteristic in K and normal in G, but K is not normal. What fails is the inference: being characteristic in K gives normality in G only when K is normal; it is not a necessary condition. Fix: "A characteristic subgroup of K is guaranteed to be normal in G when K is normal in G; here K is an arbitrary subgroup, so the inference in (3) is not justified, and the claim is in fact false: ..."

2. **grp.nilpotent.false-fitting-quotient-is-nilpotent**, "No smaller group is a witness" (gap). The case |F(G)| in {2, 3} uses C_G(F(G)) <= F(G) from the next lesson (grp.nilpotent.fitting-self-centralising). That unit is not yet written and is not in `assumes`, so the minimality proof depends on an unproved later unit. Fix: argue from this lesson's own theorems. Let F = F(G) have prime order and C = C_G(F), which is normal in G. Then F <= Z(C), and F(C) = C ∩ F(G) = F by the subnormal theorem, so Z(C) <= F(C) = F, giving Z(C) = F. By part 2 of grp.nilpotent.frattini-in-fitting, F(C/Z(C)) = F(C)/Z(C) = 1. C/Z(C) is solvable, so grp.nilpotent.fitting-nontrivial-in-solvable gives C = Z(C) = F. So G/F = G/C_G(F) embeds in Aut(C_p), which is abelian. Alternatively, add the forward dependency to `assumes` and flag it.

3. **grp.nilpotent.fitting-theorem**, remark after the statement (unclear). "the bound c + d is attained ([[grp.nilpotent.eg-class-bound-attained-in-d4]], Exercise 17)" reads as a claim for every pair c, d. The cited items only cover the case where one class is 1. Fix: "the bound c + d is attained when one of c, d is 1".

4. **x.grp.nilpotent.fitting-subgroup.16**, "What else a reader might find" (unclear). "the next lesson shows that G/F(G) acts on F(G) with kernel inside F(G)" is ill-posed: G/F(G) does not act on F(G) by conjugation unless F(G) is abelian, and a kernel of an action of G/F(G) would be a subgroup of G/F(G). Fix: "the next lesson shows that, for G solvable, the kernel C_G(F(G)) of the conjugation action of G on F(G) lies in F(G), so equals Z(F(G)), and G/Z(F(G)) embeds in Aut(F(G)); when F(G) is abelian this says G/F(G) acts faithfully on F(G)."

Counts: error 1, gap 1, unclear 2, nit 0.
