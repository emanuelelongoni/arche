# Attack round 1 on the Fable draft, by the Sonnet attacker (arm Fable-Sonnet)

The attacker re-derived every proof and solution and recomputed by brute force: the normal subgroups of S_4 and D_6; F(S_4), F(GL_2(F_3)), F(SL_2(F_3)) and F(S_3 wr C_2); the 12 involutions of GL_2(F_3) outside SL_2(F_3); the element-order statistics of D_6, Dic_3, D_12, Dic_6, C_4 x S_3 and C_3:C_8. Two objections.

1. Unit **grp.nilpotent.frattini-in-fitting.proof-pull-back-through-phi** (the case N <= Phi(G)), severity **gap**.
   - The proof says that MΦ is normal in G, contains Φ = Φ(G), and has MΦ/Φ nilpotent, and then "By [[grp.nilpotent.nilpotent-modulo-frattini]], MΦ is nilpotent".
   - That lemma is the statement "X/Φ(X) nilpotent implies X nilpotent", or a variant with a normal subgroup N <= Φ(X) of the group X itself. Here the group is X = MΦ and the subgroup is Φ(G). Nothing shows Φ(G) <= Φ(X), and that inclusion is false in general. For example, G = C_4 and X = Φ(G) = C_2 give Φ(X) = 1 but Φ(G) = X.
   - The conclusion is true, but it needs an argument that uses G as a whole. Let P be a Sylow p-subgroup of X. Then PΦ/Φ is characteristic in the nilpotent group X/Φ, so PΦ is normal in G. The Frattini argument gives G = PΦ·N_G(P) = Φ·N_G(P). Since Φ consists of non-generators, G = N_G(P). So P is normal in X, and X is nilpotent by the finite characterisation.
   - Fix: either state nilpotent-modulo-frattini in the form "if Φ(G) <= X, X is normal in G and X/Φ(G) is nilpotent, then X is nilpotent" and prove it as above, or insert the argument here. The reason given for this assumption in the front matter describes the form needed, so the cited unit has to be stated that way too. Please check it.

2. Introduction, first paragraph, severity **nit**. "two elements of order 2 generate S_3" is false as a general statement. Fix: write "two suitable elements of order 2 (for example (1 2) and (1 3)) generate S_3".

Count: error 0, gap 1, unclear 0, nit 1.
