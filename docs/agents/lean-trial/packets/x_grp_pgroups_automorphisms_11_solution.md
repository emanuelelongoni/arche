ENTRY x.grp.pgroups.automorphisms.11.solution
Kind: solution

It solves the exercise x.grp.pgroups.automorphisms.11:

Let $G$ be a finite $p$-group with $d = d(G) \ge 1$, and let $\mathcal{T}$ be the set of ordered $d$-tuples of elements of $G$ that generate $G$. The lines below, in the right order, prove that $\lvert \operatorname{Aut}(G) \rvert$ divides $\lvert \mathcal{T} \rvert$. Two of the lines do not belong to the proof. Give the order of the others.

- (A) Hence the stabiliser of every tuple in $\mathcal{T}$ is trivial.
- (B) Since any generating $d$-tuple can be sent to any other by an automorphism, $\mathcal{T}$ is a single orbit.
- (C) The set $\mathcal{T}$ is the disjoint union of the orbits, so $\lvert \operatorname{Aut}(G) \rvert$ divides $\lvert \mathcal{T} \rvert$.
- (D) For $\alpha \in \operatorname{Aut}(G)$ and $t = (y_1, \dots, y_d) \in \mathcal{T}$ put $\alpha \cdot t = (\alpha(y_1), \dots, \alpha(y_d))$; the elements $\alpha(y_k)$ generate $\alpha(G) = G$, so $\alpha \cdot t \in \mathcal{T}$, and this is an action of $\operatorname{Aut}(G)$ on $\mathcal{T}$.
- (E) Therefore every orbit has exactly $\lvert \operatorname{Aut}(G) \rvert$ elements.
- (F) Each $y_k$ lies outside $\Phi(G)$, so $\alpha(y_k) = y_k$.
- (G) Suppose $\alpha \cdot t = t$ for some $t = (y_1, \dots, y_d) \in \mathcal{T}$. Then $\alpha$ agrees with the identity on a generating set of $G$, so $\alpha$ is the identity.

TEXT OF THE ENTRY 
**Answer.** D, G, A, E, C. The lines B and F do not belong.

D sets up the action. G shows that an automorphism fixing one tuple is the identity ([[grp.homs.determined-on-generators]]); A restates this as a statement about stabilisers; E applies [[grp.actions.orbit-stabiliser-finite-count]]; C adds up the orbits.

Line B is false in general: in $D_4$ no automorphism sends the generating pair $(r, s)$ to $(s, r)$. If it were true the proof would give equality, which fails for $D_4$ ($8 \ne 24$). Line F is a non sequitur: lying outside $\Phi(G)$ does not make an element fixed by automorphisms, and the proof never needs it.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.homs.determined-on-generators] : **Theorem (homomorphisms are determined on generators).** Let $f, g \colon G \to H$ be homomorphisms.

1. The set $E = \lbrace x \in G : f(x) = g(x) \rbrace$, where $f$ and $g$ agree, is a subgroup of $G$.
2. If $f(s) = g(s)$ for every $s$ in a subset $S$ of $G$, then $f$ and $g$ agree on the subgroup $\langle S \rangle$. In particular, if $S$ generates $G$, then $f = g$.

Both hypotheses are used: that $f$ and $g$ are homomorphisms (a false neighbour below drops it), and that $S$ generates $G$ (without it, $f$ and $g$ agree on $\langle S \rangle$ and nothing more is claimed).

[grp.actions.orbit-stabiliser-finite-count] Finite orbit–stabiliser formula: *The result*

Let a finite group $G$ act on any set $X$ on the left and let $x\in X$. Then $$|G|=|G\cdot x|\,|G_x|.$$
