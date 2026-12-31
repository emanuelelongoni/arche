ENTRY grp.homs.false-intersection-distributes.witness
Kind: witness

It refutes the false claim grp.homs.false-intersection-distributes:

**False: "for subgroups $X, Y, Z$ of a group, $X \cap YZ = (X \cap Y)(X \cap Z)$."**

*Why it is tempting.* The Dedekind proof of the lemma on the body and the wings computes $C \cap A_0(A \cap B_0)$ as $(C \cap A_0)(C \cap (A \cap B_0))$, which looks like an instance of this rule; and for sets, intersection does distribute over union.

TEXT OF THE ENTRY 
Let $V_4 = \lbrace e, a, b, ab \rbrace$ be the Klein four-group, in which $a$, $b$ and $ab$ have order $2$ ([[grp.zoo.v4]]). Take $X = \lbrace e, ab \rbrace$, $Y = \lbrace e, a \rbrace$ and $Z = \lbrace e, b \rbrace$. Then $YZ = \lbrace e, a, b, ab \rbrace = V_4$, so $X \cap YZ = X$, which has two elements; but $X \cap Y = X \cap Z = \lbrace e \rbrace$, so the right side is $\lbrace e \rbrace$.

*Where the argument fails.* An element $ab$ of $X \cap YZ$ is a product of an element of $Y$ and an element of $Z$, but neither factor need lie in $X$. The rule that is true is Dedekind's law ([[grp.cosets.dedekind-law]]): if $Z \le X$ then $X \cap YZ = (X \cap Y)Z$, since then from $x = yz \in X$ and $z \in X$ one gets $y = xz^{-1} \in X$. In the butterfly the factor $A \cap B_0$ lies inside $C$, which is exactly the containment Dedekind's law asks for.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.zoo.v4] The Klein four-group: Let $\lbrace 1, a \rbrace$ and $\lbrace 1, b \rbrace$ be two cyclic groups of order $2$, each with identity $1$. Their direct product $C_2 \times C_2$ has the four elements

$$(1, 1), \quad (a, 1), \quad (1, b), \quad (a, b),$$

multiplied coordinate by coordinate. Write $e = (1, 1)$ and, abusing notation, $a = (a, 1)$ and $b = (1, b)$; then $(a, b) = (a, 1)(1, b) = ab$. The **Klein four-group** is this group,

$$V_4 = \lbrace e, a, b, ab \rbrace, \qquad a^2 = b^2 = e, \quad ab = ba,$$

or any group isomorphic to it. Its table is

| $\cdot$ | $e$ | $a$ | $b$ | $ab$ |
|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $ab$ |
| $a$ | $a$ | $e$ | $ab$ | $b$ |
| $b$ | $b$ | $ab$ | $e$ | $a$ |
| $ab$ | $ab$ | $b$ | $a$ | $e$ |

The data sheet:

1. $V_4$ has order $4$ and is abelian.
2. Every element other than $e$ has order $2$: one element of order $1$, three of order $2$, none of order $4$. So

[grp.cosets.dedekind-law] : **Theorem (Dedekind's modular law).** Let $H$, $K$, $L$ be subgroups of $G$ with $H \le L$. Then

$$H(K \cap L) = HK \cap L \qquad\text{and}\qquad (K \cap L)H = KH \cap L .$$

These are equalities of sets; neither side need be a subgroup. The first equality can also be written $H(K \cap L) = L \cap HK$; with letters $A \le B$ and $C$ it reads $A(B \cap C) = B \cap AC$ after renaming. Only $L$ needs to be a subgroup: $H$ may be any subset of $L$ and $K$ any subset of $G$ ([[x.grp.cosets.dedekind-law.08]] for the first equality; the second follows by the mirror argument of [[x.grp.cosets.dedekind-law.02]], which also uses only that $L$ is a subgroup containing $H$).
