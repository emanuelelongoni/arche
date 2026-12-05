---
id: lesson.tech.check-well-definedness
title: Check that the definition does not depend on the choice
technique: tech.check-well-definedness
state: draft
near:
  - tech.factor-through-the-quotient
  - tech.turn-coset-equality-into-membership
  - tech.choose-a-section-and-measure-its-failure
  - tech.track-a-parity-invariant
checks:
  scripts: [checks/check-well-definedness.py]
  attack: {date: 2026-12-05, objections: 29, open: 0, note: "two rounds, 17 + 12 objections"}
---

# Check that the definition does not depend on the choice

Notation used throughout. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. For elements $x, y$ of a group, $[x, y] = x^{-1} y^{-1} x y$. $D_n$, for $n \ge 3$, is the group of the $2n$ symmetries of a regular $n$-gon; $r$ is the rotation through one $n$-th of a turn and $s$ is a reflection, so that $s r s = r^{-1}$; the elements are $r^i$ (rotations) and $r^i s$ (reflections) for $0 \le i < n$. $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with $i^2 = j^2 = k^2 = -1$, $ij = k = -ji$, $jk = i = -kj$, $ki = j = -ik$. For a subgroup $H$, a *left transversal* is a set containing exactly one element of each left coset of $H$.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.zoo.q-and-q-mod-z]]). Let $\mathbb{Q}/\mathbb{Z}$ be the additive group of rational numbers modulo the integers. For which rational numbers $q$ does the rule $x + \mathbb{Z} \mapsto qx + \mathbb{Z}$ define a map from $\mathbb{Q}/\mathbb{Z}$ to itself? For which of these $q$ is the map a bijection?

<details>
<summary>Solution</summary>

It defines a map exactly when $q$ is an integer, and the map is a bijection exactly when $q = 1$ or $q = -1$.

The rule is stated in terms of a rational number $x$, but its input is a class $x + \mathbb{Z}$, and a class has many names: $x$ and $x'$ name the same class exactly when $x' - x$ is an integer. So the question is whether two names of one class always give two names of one output class.

*If $q$ is not an integer, the rule fails.* The numbers $0$ and $1$ both name the class $\mathbb{Z}$. The rule sends them to $0 + \mathbb{Z}$ and $q + \mathbb{Z}$, and these are different classes because $q - 0 = q$ is not an integer. One input, two outputs: no map.

*If $q = m$ is an integer, the rule works.* Let $x' = x + k$ with $k \in \mathbb{Z}$. Then $m x' = m x + m k$, and $m k$ is an integer, so $m x' + \mathbb{Z} = m x + \mathbb{Z}$. The output does not depend on the name.

*Bijections.* For $m = 1$ the map is the identity and for $m = -1$ it is $x + \mathbb{Z} \mapsto -x + \mathbb{Z}$, which is its own inverse. For $m = 0$ every class goes to $\mathbb{Z}$. For $\lvert m \rvert \ge 2$ the class $\tfrac{1}{m} + \mathbb{Z}$ is not $\mathbb{Z}$, because $\tfrac{1}{m}$ is not an integer, and it goes to $1 + \mathbb{Z} = \mathbb{Z}$, as $\mathbb{Z}$ itself does; so the map is not injective.

</details>

**Problem 2** (from [[grp.extensions.commutators-depend-on-cosets]]). Let $G$ be a group with centre $Z$. Show that the commutator $[x, y]$ depends only on the cosets $xZ$ and $yZ$. Deduce that if $Z$ has finite index $n$ in $G$, then $G$ has at most $n^2$ different commutators, even when $G$ is infinite. Test this on $\mathbb{Z} \times S_3$.

<details>
<summary>Solution</summary>

Take other representatives of the two cosets: $x' = xz$ and $y' = yw$ with $z, w \in Z$. Then

$$[x', y'] = z^{-1} x^{-1}\, w^{-1} y^{-1}\, x z\, y w = (z^{-1} z)(w^{-1} w)\, x^{-1} y^{-1} x y = [x, y],$$

where the middle step moves $z^{-1}$, $w^{-1}$, $z$ and $w$ to the front, which is allowed because each of them commutes with every element of $G$. So the rule $(xZ, yZ) \mapsto [x, y]$ is a well-defined map from the set of pairs of cosets of $Z$ to $G$. Every commutator is a value of this map. If $[G : Z] = n$ there are $n^2$ pairs of cosets, so at most $n^2$ commutators.

In $G = \mathbb{Z} \times S_3$ the centre is $\mathbb{Z} \times \lbrace e \rbrace$, because $S_3$ has trivial centre, and its index is $6$. So there are at most $36$ commutators. In fact the commutator of $(a, \sigma)$ and $(b, \tau)$ is $(-a - b + a + b, [\sigma, \tau]) = (0, [\sigma, \tau])$, and the commutators of $S_3$ are $e$, $(1\,2\,3)$ and $(1\,3\,2)$: for instance $[(1\,2), (1\,3)] = \bigl((1\,2)(1\,3)\bigr)^2 = (1\,3\,2)^2 = (1\,2\,3)$. So this infinite group has exactly $3$ commutators.

Note what the target of the map is: $G$ itself, not a quotient of $G$. The output does not change at all when the representatives change.

</details>

**Problem 3** (from [[grp.permutations.sign]]). Show that no permutation of $\lbrace 1, \dots, n \rbrace$ is both a product of an even number of transpositions and a product of an odd number of transpositions.

<details>
<summary>Solution</summary>

For a permutation $\pi$ let $c(\pi)$ be the number of its cycles, counting each fixed point as a cycle of length $1$; so $c(e) = n$.

*Lemma: for every permutation $\pi$ and every transposition $\tau = (a\,b)$, $c(\pi\tau) = c(\pi) \pm 1$.* The product $\pi\tau$ agrees with $\pi$ except at $a$ and $b$: $(\pi\tau)(a) = \pi(b)$ and $(\pi\tau)(b) = \pi(a)$.

- If $a$ and $b$ lie in one cycle of $\pi$, write that cycle as $a \to c_1 \to \dots \to c_p \to b \to d_1 \to \dots \to d_q \to a$, with $p, q \ge 0$. In $\pi\tau$, $a$ goes to $\pi(b)$, then on through the $d$'s and back to $a$; and $b$ goes to $\pi(a)$, then on through the $c$'s and back to $b$. So the cycle splits into $(a\, d_1 \dots d_q)$ and $(b\, c_1 \dots c_p)$, and the other cycles are unchanged: one cycle more.
- If $a$ and $b$ lie in different cycles $(a\, c_1 \dots c_p)$ and $(b\, d_1 \dots d_q)$, then in $\pi\tau$, $a$ goes to $\pi(b)$, through the $d$'s to $b$, then to $\pi(a)$ and through the $c$'s back to $a$. The two cycles merge into $(a\, d_1 \dots d_q\, b\, c_1 \dots c_p)$: one cycle fewer.

Now let $\sigma = \tau_1 \tau_2 \cdots \tau_k$ with each $\tau_i$ a transposition. Build the product from the left, $e$, $e\tau_1$, $e\tau_1\tau_2$, …: each step multiplies on the right by a transposition and so changes the number of cycles by $1$, which changes its parity. After $k$ steps, $c(\sigma) \equiv n + k \pmod 2$, that is,

$$k \equiv n - c(\sigma) \pmod 2.$$

If $\sigma$ is also $\tau'_1 \cdots \tau'_l$, the same holds for $l$, so $k \equiv n - c(\sigma) \equiv l \pmod 2$. The two numbers of factors have the same parity.

For example $(1\,2\,3) = (1\,3)(1\,2) = (1\,2)(2\,3)$, two factors each time, and $n - c = 3 - 1 = 2$.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

In each problem something was defined from a *name* of an object rather than from the object: a rational number naming a class modulo $1$, two elements naming two cosets of the centre, a list of transpositions naming a permutation. The definition is legitimate only if every name of the same object gives the same output, and in each solution the work was to take two names of one object and compare the outputs.

How the two names were compared differed. In Problems 1 and 2 two names are linked by a formula ($x' = x + k$, $x' = xz$), so one name can be substituted into the rule and the result simplified. In Problem 3 two factorisations of one permutation are not linked by any usable formula, so each was compared with a quantity that needs no choice, $n - c(\sigma)$, and they agree because both agree with it.

The share of the work differs too. In Problems 1 and 2 the substitution is the whole of the well-definedness part. In Problem 3 the move only sets the task (find a quantity that needs no choice and compare each factorisation with it); finding $n - c(\sigma)$ and showing that every transposition changes its parity is a second technique, [[tech.track-a-parity-invariant]], which does most of the work.

In Problem 1 the comparison also found where the rule breaks: two names of one class with different outputs settle the matter.

In each, the check produced a map and no more. Whether it is a bijection (Problem 1), how many values it takes (Problem 2) or whether it is a homomorphism needed a separate argument.

</details>

## The move

A definition reads "pick a name $a$ of the object $A$; let $F(A)$ be $f(a)$". Before using $F$, take two names $a$ and $a'$ of the same object and show $f(a) = f(a')$, where "$=$" is equality in the place where $F$ is to take its values (often itself a set of classes, as in Problem 1).

- **When names are linked by a formula**, substitute. For left cosets of $H$: $aH = a'H$ means $a' = ah$ with $h \in H$ ([[grp.cosets.coset-equality]]), so the task is $f(ah) = f(a)$ for all $a$ and all $h \in H$.
- **When the definition makes several choices**, change one at a time, holding the others fixed, and join the steps; this is enough because equality is transitive ([[tech.change-one-argument-at-a-time]], proposed by the order cluster and not yet in the registry).
- **When names are not linked by a usable formula** (two bases, two factorisations, two decompositions), show that $f(a)$ equals some quantity $Q(A)$ defined with no choice at all. Then $f(a) = Q(A) = f(a')$.
- **When the definition chooses a whole transversal** (one name for each of many objects at once), write the second transversal in terms of the first, $s_i = t_i k_i$, and follow how each piece of the output changes. Often each piece does change and only some combination of them does not.

**What you need.** A description of when two names name the same object, in a form that can be computed with.

**What it gives.** A map (or an operation, or an action) on the objects themselves.

**What it does not give.** Anything else. That the map is a homomorphism, is injective or is surjective are separate statements. Injectivity is the converse of well-definedness: "same object, so same output" against "same output, so same object" ([[grp.order.false-well-defined-so-injective]]).

## The cue

Reach for the move when a definition, yours or someone else's, contains a choice that the defined thing does not mention:

- "pick an element of the coset", "let $g$ be a representative", a formula with $gN$, $x + \mathbb{Z}$ or $[x]$ on the left and $g$ or $x$ on the right;
- "write the element as a product of generators", "write $\sigma$ as a product of transpositions", "write $A$ as a product of cyclic groups";
- "choose a basis", "choose a transversal", "choose a section", "label the points $1, \dots, n$".

What looks like the cue and is not:

- **A choice made inside a proof, not inside a definition.** "Choose a generator $g$ of the cyclic group $G$; a subgroup $H \ne \lbrace e \rbrace$ is then generated by $g^k$ for the least $k \ge 1$ with $g^k \in H$" ([[grp.foundations.subgroups-of-cyclic]]) uses the choice to prove a statement, "every subgroup of a cyclic group is cyclic", that does not mention it. Any choice will do, and nothing needs checking.
- **A definition from the whole class.** "The product of the subsets $aN$ and $bN$", that is $\lbrace xy : x \in aN,\ y \in bN \rbrace$, or "the set of inverses of the elements of $gH$" names no representative, so there is nothing to check for it to be defined; finding such a definition is [[tech.define-without-choosing]] (proposed by the order cluster and not yet in the registry). What it says about the result is still owed: that the product of $aN$ and $bN$ is again a coset, $abN$, needs $N$ to be normal. For $H = \lbrace e, (1\,2) \rbrace$ in $S_3$ the product of the subsets $H$ and $(1\,3)H$ is $\lbrace (1\,3), (1\,3\,2), (1\,2\,3), (2\,3) \rbrace$, four elements, which is not a coset of $H$.
- **A map out of a quotient group that comes from a homomorphism defined on the whole group.** The move still works, but its check is then the statement that the subgroup lies in the kernel, and [[tech.factor-through-the-quotient]] makes that same check and delivers the homomorphism property with it, through [[grp.homs.quotient-universal-property]]. The move is not wrong there; factoring does more with the same work.
- **A choice that is part of the data.** "Fix a generator $g$ of $C_n$; then the integer $k$ goes to $g^k$…" gives different maps for different $g$, and that is intended: the map depends on $g$ and says so. Well-definedness is owed only for choices that the notation hides. The same sentence hides one if $k$ is read as a residue modulo $n$: then $k$ is a chosen name of its class, its other names are the integers $k + jn$, and the check ($g^{k + jn} = g^k (g^n)^j = g^k$, as $g^n = e$) is owed.
- **A choice of canonical names.** Taking the least non-negative representative of each residue class gives a map without any check, but it moves the check to the next step; see the third false statement below.

## Worked instances

The five instances go in order of increasing disguise. In the first the move is the whole content. In the fourth, the rank, the definition chooses a basis but no map is in sight: nothing is substituted into a rule, and two bases are compared through a quantity that needs none. In the fifth, the transfer, the statement is a definition, but each piece of the output changes with the choice and only their product does not.

<!-- unit: kind=example id=tech.check-well-definedness.eg-coset-product check=attacked -->
**Multiplying cosets of a normal subgroup.** *Serves* [[grp.cosets.coset-multiplication-well-defined]] and [[grp.cosets.quotient-group]].

Let $N$ be a normal subgroup of $G$. The rule $(aN)(bN) = abN$ chooses a name for each factor. Change both: $a' = an$ and $b' = bm$ with $n, m \in N$. Then

$$a'b' = a n b m = ab\,(b^{-1} n b)\, m,$$

and $b^{-1} n b \in N$ because $N$ is normal, so $a'b' \in abN$ and $a'b'N = abN$. The product of cosets is well defined, and the group axioms for $G/N$ then come from those of $G$.

The check is not only enough but forced. Suppose $H \le G$ and the rule $(aH)(bH) = abH$ is well defined. The elements $e$ and $h \in H$ both name the coset $H$; multiplying each by the name $g$ of a coset $gH$ gives $gH$ and $hgH$, which must be equal. So $hg \in gH$, that is, $g^{-1} h g \in H$, for all $g \in G$ and $h \in H$: $H$ is normal. Normality is exactly what the check uses.

<!-- unit: kind=example id=tech.check-well-definedness.eg-induced-map check=attacked,script -->
**The map on cosets in the first isomorphism theorem.** *Serves* [[grp.homs.first-isomorphism]].

Let $f \colon G \to H$ be a homomorphism with kernel $K$. The rule $gK \mapsto f(g)$ chooses a name $g$. Another name is $gk$ with $k \in K$, and $f(gk) = f(g) f(k) = f(g)$. So the rule defines a map $\bar f \colon G/K \to H$.

Read backwards, the same computation is injectivity. If $f(g) = f(g')$ then $f(g^{-1} g') = e$, so $g^{-1} g' \in K$ and $gK = g'K$. The single equivalence "$g^{-1} g' \in K$ if and only if $f(g) = f(g')$" gives well-definedness in one direction and injectivity in the other. That $\bar f$ is a homomorphism uses the product on $G/K$, itself well defined by the previous instance: $\bar f(gK \cdot g'K) = \bar f(gg'K) = f(gg') = f(g) f(g')$.

The two directions come apart when the subgroup is smaller than the kernel. With $f$ the sign $S_4 \to \lbrace 1, -1 \rbrace$, the rule $gM \mapsto \operatorname{sgn}(g)$ is well defined both for $M = A_4$, the kernel, and for $M = V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, which lies inside it; for $M = A_4$ it is injective, and for $M = V_4$ it sends the $6$ cosets onto $2$ values.

<!-- unit: kind=example id=tech.check-well-definedness.eg-projective-line check=attacked,script -->
**The projective group acts on lines.** *Serves* [[grp.linear.projective-groups]] and [[grp.linear.exceptional-isomorphisms]].

Let $F$ be a field and let $P$ be the set of lines through the origin in $F^2$. Write $\langle v \rangle$ for the line spanned by a non-zero vector $v$; then $\langle v \rangle = \langle v' \rangle$ exactly when $v' = \mu v$ with $\mu \ne 0$. Let $Z$ be the group of non-zero scalar matrices $\lambda I$, which is the centre of $GL_2(F)$ ([[grp.linear.centre-of-gl]]), and write $[A]$ for the coset $AZ$ in $PGL_2(F) = GL_2(F)/Z$. The rule

$$[A] \cdot \langle v \rangle = \langle A v \rangle$$

makes two choices at once: a matrix in the coset $[A]$ and a vector spanning the line. Change both: $A' = \lambda A$ and $v' = \mu v$. Then $A' v' = \lambda\mu\, Av$, and $\lambda\mu \ne 0$, so $\langle A'v' \rangle = \langle Av \rangle$. (Also $Av \ne 0$, because $A$ is invertible, so $\langle Av \rangle$ is a line.) The output is itself a class, and equality is checked as classes.

It is an action: $[I] \cdot \langle v \rangle = \langle v \rangle$, and $[A] \cdot ([B] \cdot \langle v \rangle) = \langle ABv \rangle = [AB] \cdot \langle v \rangle$, where $[A][B] = [AB]$ is the product in the quotient group. It is faithful. Suppose $A$ sends every line to itself. Then $A e_1 = \alpha e_1$, $A e_2 = \beta e_2$ and $A(e_1 + e_2) = \gamma (e_1 + e_2)$ for some scalars, where $e_1, e_2$ are the standard basis vectors. The last gives $\alpha e_1 + \beta e_2 = \gamma e_1 + \gamma e_2$, so $\alpha = \beta = \gamma$, and $A = \alpha I$ is scalar, so $[A]$ is the identity of $PGL_2(F)$.

Over the field $F_3$ with three elements: $F_3^2$ has $8$ non-zero vectors and each line contains $2$ of them, so $P$ has $4$ elements. $GL_2(F_3)$ has $(9 - 1)(9 - 3) = 48$ elements ([[grp.linear.order-of-gl]]) and $Z$ has $2$, so $PGL_2(F_3)$ has $24$. A faithful action on $4$ points is an injective homomorphism into $S_4$, which also has $24$ elements, so $PGL_2(F_3) \cong S_4$.

<!-- unit: kind=example id=tech.check-well-definedness.eg-rank check=attacked -->
**The rank of a free abelian group.** *Serves* [[grp.abelian.rank-well-defined]].

Let $F$ be an abelian group, written additively, with a basis $e_1, \dots, e_n$: every element of $F$ is $a_1 e_1 + \dots + a_n e_n$ for exactly one list of integers $a_1, \dots, a_n$. Bases here are finite lists. The rank is defined as "the number of elements of a basis", which chooses a basis. If $f_1, \dots, f_m$ is a second basis, writing each $f_j$ in the $e_i$ and each $e_i$ in the $f_j$ gives an integer matrix $P$ with $n$ rows and $m$ columns and an integer matrix $Q$ with $m$ rows and $n$ columns such that $PQ = I_n$ and $QP = I_m$, where $I_n$ is the identity matrix of size $n$. One way to finish uses traces: for any $P$ of size $n \times m$ and $Q$ of size $m \times n$, $\operatorname{tr}(PQ) = \sum_{i, j} P_{ij} Q_{ji} = \operatorname{tr}(QP)$, so $n = \operatorname{tr}(I_n) = \operatorname{tr}(PQ) = \operatorname{tr}(QP) = \operatorname{tr}(I_m) = m$. That route needs the matrices of a change of basis, and these exist only because $F$ is abelian. The route below uses no matrices: it compares each basis with a quantity that needs no basis, the quotient $F/2F$, where $2F = \lbrace 2x : x \in F \rbrace$. The same comparison, through the quotient by the squares or through the homomorphisms to $C_2$, proves that the rank of a free group is well defined ([[grp.free.rank]]), where the group is not abelian and a change of basis has no matrix.

Given the basis $e_1, \dots, e_n$, the rule $a_1 e_1 + \dots + a_n e_n \mapsto (a_1 \bmod 2, \dots, a_n \bmod 2)$ is a map $F \to (\mathbb{Z}/2)^n$, because the coefficients are unique. It is a homomorphism: adding $\sum a_i e_i$ and $\sum b_i e_i$ gives $\sum (a_i + b_i) e_i$, so by uniqueness the coefficients of a sum are the sums of the coefficients. It is onto: a list of residues $(c_1, \dots, c_n)$ with each $c_i \in \lbrace 0, 1 \rbrace$ is the image of $c_1 e_1 + \dots + c_n e_n$. Its kernel is the set of elements all of whose coefficients are even, which is $2F$: such an element is $2 \sum (a_i/2) e_i$, and conversely $2 \sum b_i e_i$ has the even coefficients $2 b_i$. By [[grp.homs.first-isomorphism]], $F/2F \cong (\mathbb{Z}/2)^n$ has $2^n$ elements. The same argument with the basis $f_1, \dots, f_m$ gives $\lvert F/2F \rvert = 2^m$. So $2^n = 2^m$ and $n = m$.

For instance $(1, 0), (0, 1)$ and $(2, 1), (1, 1)$ are two bases of $\mathbb{Z}^2$; the second is a basis because $(a, b) = (a - b)(2, 1) + (2b - a)(1, 1)$, with coefficients that are forced, as the matrix of the two vectors has determinant $2 \cdot 1 - 1 \cdot 1 = 1$. Both have $2$ elements, and $\mathbb{Z}^2/2\mathbb{Z}^2$ has $4$.

The disguise is that no map appears: the definition chooses a basis, and the check is a comparison of two bases through a number, $\lvert F/2F \rvert$, defined with no choice (the move's third form), not a substitution of one name into a rule.

<!-- unit: kind=example id=tech.check-well-definedness.eg-transfer check=attacked,script -->
**The transfer does not depend on the transversal.** *Serves* [[grp.extensions.transfer]].

Let $H$ be a subgroup of index $n$ in $G$, let $H'$ be its derived subgroup, so that $H/H'$ is abelian ([[grp.solvable.derived-subgroup]]), and let $t_1, \dots, t_n$ be a left transversal of $H$. An element $g$ permutes the left cosets of $H$ ([[grp.actions.coset-action]]); write $g(i)$ for the index with $g t_i H = t_{g(i)} H$, and $h_i$ for the element of $H$ with

$$g t_i = t_{g(i)}\, h_i .$$

The transfer is $V(g) = h_1 h_2 \cdots h_n H'$, an element of $H/H'$. Because $H/H'$ is abelian, the order in which the $t_i$ are listed does not matter. The transversal is a choice.

Take a second transversal and list it as $s_1, \dots, s_n$ with $s_i \in t_i H$, say $s_i = t_i k_i$ with $k_i \in H$. Then

$$g s_i = g t_i k_i = t_{g(i)}\, h_i k_i = s_{g(i)}\; k_{g(i)}^{-1} h_i k_i ,$$

and $s_{g(i)}$ is the element of the second transversal in the coset containing $g s_i$, so the second transversal leaves behind $h'_i = k_{g(i)}^{-1} h_i k_i$. Each $h'_i$ may differ from $h_i$. But in the abelian group $H/H'$,

$$h'_1 \cdots h'_n H' = \Bigl(\prod_i k_{g(i)}\Bigr)^{-1} \Bigl(\prod_i h_i\Bigr) \Bigl(\prod_i k_i\Bigr) H' = h_1 \cdots h_n H',$$

because $i \mapsto g(i)$ is a permutation of $1, \dots, n$, so the products of the $k_{g(i)}$ and of the $k_i$ have the same factors. Only the product, and only modulo $H'$, is independent of the choice; without passing to $H/H'$ the claim is false ([[grp.extensions.false-transfer-without-abelianising]]).

*A computation.* In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$ (abelian, so $H' = \lbrace e \rbrace$) and the transversal $e, (1\,3), (2\,3)$, the element $g = (1\,2)$ gives $g e = e \cdot (1\,2)$, $g (1\,3) = (1\,3\,2) = (2\,3)(1\,2)$ and $g (2\,3) = (1\,2\,3) = (1\,3)(1\,2)$, so $h_1 = h_2 = h_3 = (1\,2)$ and $V((1\,2)) = (1\,2)$. For each of the $8$ left transversals of $H$ and each $g \in S_3$, $V(g)$ is $(1\,2)$ when $g$ is odd and $e$ when $g$ is even: the transfer is the sign, read through $H \cong \lbrace 1, -1 \rbrace$.

## Where it fails

<!-- unit: kind=false-statement id=tech.check-well-definedness.false-parity-for-conjugate-generators check=attacked,script -->
**False: "as with transpositions, the parity of the number of factors is well defined for any generators that are all conjugate."**

*The claim.* The $3$-cycles generate $A_n$ for $n \ge 3$ ([[grp.permutations.an-generated-by-3-cycles]]) and are all conjugate in $S_n$, just as the transpositions generate $S_n$ and are all conjugate. So if an even permutation is a product of $k$ three-cycles and also of $l$ three-cycles, then $k \equiv l \pmod 2$.

*Why it is tempting.* Problem 3 seems to rest on the shape of the generators, and $3$-cycles have the same uniformity as transpositions.

*A witness.* In $S_3$: $(1\,3\,2)^2 = (1\,2\,3)$, because $(1\,3\,2)$ sends $1 \mapsto 3 \mapsto 2$, $2 \mapsto 1 \mapsto 3$, $3 \mapsto 2 \mapsto 1$. So $(1\,2\,3)$ is a product of one $3$-cycle and of two. The group generated, $A_3$, has order $3$, and $n = 3$ is the least $n$ for which $3$-cycles exist.

In $A_3$ the two $3$-cycles are not conjugate to each other ($A_3$ is abelian), and in $A_4$ the eight $3$-cycles fall into two conjugacy classes, so a reader might blame the failure on that difference from transpositions, which are conjugate inside $S_n$, the group they generate. It is not the cause. The same equation $(1\,3\,2)^2 = (1\,2\,3)$ holds in $S_n$ for every $n \ge 3$, and for $n \ge 5$ all $3$-cycles are conjugate in $A_n$ itself, so the generators are as uniform as transpositions and the claim still fails.

*The step that breaks.* Problem 3 used that each factor changes the number of cycles by exactly $1$, an odd amount. A $3$-cycle is a product of two transpositions, so multiplying by it changes the number of cycles by $-2$, $0$ or $2$: always an even amount, so the count of cycles carries no information about the parity of the number of $3$-cycles. In terms of relations: the parity of the number of factors is well defined exactly when every relation among the generators has even length, and $(1\,2\,3)^3 = e$ is a relation of length $3$. That is the check of [[tech.define-on-generators-and-check-relations]] for a homomorphism to $\lbrace 1, -1 \rbrace$ sending every generator to $-1$.

<!-- unit: kind=false-statement id=tech.check-well-definedness.false-irredundant-generating-sets check=attacked,script -->
**False: "every irredundant generating set of a free abelian group has as many elements as a basis."**

*The claim.* Call a generating set *irredundant* if no element can be removed from it and leave a generating set. In a free abelian group of rank $n$, every irredundant generating set has $n$ elements; more generally, the number of elements of an irredundant generating set of a finitely generated abelian group does not depend on the set.

*Why it is tempting.* In a vector space an irredundant spanning set is a basis, and all bases have the same size. A basis of a free abelian group is irredundant, and the rank is well defined (worked instance above).

*A witness.* $\mathbb{Z}$, of rank $1$. The set $\lbrace 2, 3 \rbrace$ generates, because $1 = 3 - 2$; and it is irredundant, because $\langle 2 \rangle = 2\mathbb{Z}$ and $\langle 3 \rangle = 3\mathbb{Z}$ do not contain $1$. So $\lbrace 1 \rbrace$ and $\lbrace 2, 3 \rbrace$ are irredundant generating sets of sizes $1$ and $2$. For the general claim the same pair works in $\mathbb{Z}/6$, and $\mathbb{Z}/6$ is the smallest finite witness: in each group of order at most $5$ ($C_1, \dots, C_5$ and $V_4$) all irredundant generating sets have the same size.

*The step that breaks.* The rank argument compared each basis with the choice-free number $\lvert F/2F \rvert$, and it could do so because a basis of $F$ becomes a basis of $F/2F$ over the field with two elements. An irredundant generating set of $F$ becomes only a generating set of $F/2F$, which may be redundant there: in $\mathbb{Z}/2\mathbb{Z}$ the element $2$ becomes $0$. The chosen object no longer determines the choice-free quantity, so the comparison has nothing to pass through.

<!-- unit: kind=false-statement id=tech.check-well-definedness.false-canonical-representatives check=attacked,script -->
**False: "with canonical representatives nothing needs checking."**

*The claim.* If each class has a canonical name (the least non-negative residue, the reduced fraction) and a rule is applied to that name, then the resulting map exists, and it has every property that the rule has on names: for instance, it is a homomorphism if the rule is additive.

*Why it is tempting.* The first half is true: one name per class, one output per class. It is natural to think the check has been avoided rather than postponed.

*A witness.* $f \colon \mathbb{Z}/2 \to \mathbb{Z}/3$, $f([x]_2) = [x_0]_3$, where $x_0 \in \lbrace 0, 1 \rbrace$ is the least non-negative representative of $[x]_2$. The rule $x \mapsto x$ is additive on $\mathbb{Z}$, but $f([1]_2 + [1]_2) = f([0]_2) = [0]_3$ while $f([1]_2) + f([1]_2) = [2]_3$. The source has the least possible order, and the target cannot be smaller: into $\mathbb{Z}/2$ the same recipe gives the identity map, which is a homomorphism.

*The step that breaks.* The canonical name of a sum is not the sum of the canonical names: $[1]_2 + [1]_2$ is named $0$, not $1 + 1 = 2$. To prove $f([x] + [y]) = f([x]) + f([y])$ one must compare the outputs at the two names $(x + y)_0$ and $x_0 + y_0$ of one class, which is exactly the check the canonical choice was meant to avoid. Here it fails, because $0$ and $2$ name the same class modulo $2$ but not modulo $3$.

## Near techniques

**[[tech.factor-through-the-quotient]].** Both prove that $G/Z(G)$ is isomorphic to the group $\operatorname{Inn}(G)$ of inner automorphisms ([[grp.homs.inner-automorphisms]]). Write $c_g$ for the automorphism $x \mapsto g x g^{-1}$. *By the move:* define $gZ \mapsto c_g$ and check: for $z$ central, $c_{gz}(x) = g z x z^{-1} g^{-1} = g x g^{-1}$, so $c_{gz} = c_g$. Then show separately that the map is a homomorphism, injective and onto $\operatorname{Inn}(G)$. *By factoring:* $g \mapsto c_g$ is a homomorphism $G \to \operatorname{Aut}(G)$ with image $\operatorname{Inn}(G)$, and $c_g$ is the identity exactly when $g$ commutes with every $x$, so its kernel is $Z(G)$; the first isomorphism theorem does the rest. Factoring does the check once, inside the proof of [[grp.homs.quotient-universal-property]], and delivers the homomorphism property at the same time; it is shorter whenever a homomorphism out of $G$ is in sight. It is not available when there is no homomorphism upstairs: in Problem 2 the commutator map is not a homomorphism and its source is a set of pairs of cosets; for the transfer no homomorphism out of $G$ is visible until independence of the transversal has been shown. In the projective-line instance it takes over half of the work. Once the move has shown that $\langle Av \rangle$ does not depend on the vector $v$ spanning the line, $A \mapsto (\langle v \rangle \mapsto \langle Av \rangle)$ is a homomorphism from $GL_2(F)$ to the group of permutations of $P$, the scalar matrices lie in its kernel, and factoring gives the action of $PGL_2(F)$ with no check on the matrix. The choice of vector is still the move's to check. For $Q_8$ and for $D_4$ both routes give an inner automorphism group of order $4$.

**[[tech.turn-coset-equality-into-membership]].** This is the first line of the move whenever the objects are cosets: "$aH = a'H$" becomes "$a' = ah$ with $h \in H$", which puts the second name in a form that can be substituted (eg-coset-product, eg-induced-map, Problem 2). It also works alone, where no map is being defined: to show that two left cosets $aH$ and $bH$ are equal or disjoint ([[grp.cosets.coset]]), suppose $z$ lies in both; then $z = ah = bk$ with $h, k \in H$, so $a = b k h^{-1} \in bH$ and $aH = bH$. Membership is the whole argument. And the move often needs more than it: when the objects are not cosets (factorisations in Problem 3, bases in the rank instance), there is no membership to turn to.

**[[tech.choose-a-section-and-measure-its-failure]].** Same starting point, opposite aim. Let $G = \mathbb{Z}/9$ and $A = \lbrace 0, 3, 6 \rbrace$, so that $G/A$ has three elements, the classes of $0, 1, 2$. A section $s$ picks a representative of each class, and the factor set is $f(x, y) = s(x) + s(y) - s(x + y)$, an element of $A$. With $s = (0, 1, 2)$, $f(1, 1) = 1 + 1 - 2 = 0$; with $s' = (0, 4, 2)$, $f'(1, 1) = 4 + 4 - 2 = 6$. So here the factor set *depends* on the section, and the move, asked to prove independence, cannot. The near technique does not try to remove the dependence; it takes the change itself as the object of study, and what is independent of the section is a class of factor sets, not a factor set ([[grp.extensions.factor-set]]). The transfer sits between the two: each $h_i$ changes with the transversal by a controlled amount, as with a section, and the changes cancel in the product modulo $H'$, so the move succeeds in the end.

**[[tech.track-a-parity-invariant]].** In Problem 3 both are at work and they do different jobs. The move frames the problem: "even" was defined through a chosen factorisation, so two factorisations must be compared. The parity invariant performs the comparison: $n - c(\sigma)$ changes parity at every transposition. The parity invariant also works where no definition by choice is in question: a knight that returns to its starting square after a sequence of moves on a chessboard has made an even number of moves, because every move changes the colour of its square. There the invariant, the colour, is a property of the square and nothing is chosen. And the move works where no parity is available: the transfer and the projective line take values in groups that are not $\lbrace 1, -1 \rbrace$. The first false statement shows that a parity of the number of factors is not automatically defined.

## Choose the technique

Seventeen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.check-well-definedness.01 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 1.** In $D_4$, the group of the eight symmetries of a square, true or false for each subgroup $H$: the rule $(aH)(bH) = abH$ makes the set of left cosets of $H$ into a group.

(a) $H = \lbrace e, r^2 \rbrace$. (b) $H = \lbrace e, s \rbrace$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The rule names each coset by an element, so before any group axiom the question is whether the product changes when the names change. Once it does not, the axioms come from those of $D_4$.

**Answer.** (a) True. (b) False.

(a) The element $r^2$ commutes with $r$, and with $s$ because $s r^2 s = (s r s)^2 = r^{-2} = r^2$; so it commutes with every element of $D_4$. Let $a' = ah$ and $b' = bk$ with $h, k \in H$. Since $h$ commutes with $b$, $a'b' = a h b k = ab\, hk$, and $hk \in H$. So $a'b'H = abH$, and the rule is a well-defined product on cosets. It is associative because $(ab)c = a(bc)$ in $D_4$, the coset $H = eH$ is an identity, and $a^{-1}H$ is an inverse of $aH$; so the cosets form a group of order $4$.

(b) The coset $rH = \lbrace r, rs \rbrace$ has the two names $r$ and $rs$. Multiply each on the right by $b = r$: $r \cdot r = r^2$, and $rs \cdot r = r (s r) = r\, r^{-1} s = s$, using $s r = r^{-1} s$. The coset $r^2 H = \lbrace r^2, r^2 s \rbrace$ is not $sH = H$. So one pair of cosets has two different products: the rule is not even an operation on the cosets, let alone a group law.

**Techniques.** [[tech.check-well-definedness]], with [[tech.turn-coset-equality-into-membership]] to write the second names as $ah$ and $bk$.

**Where else.** [[grp.cosets.coset-multiplication-well-defined]]; [[grp.cosets.false-quotient-by-any-subgroup]] gives the same failure in $S_3$; [[tech.check-well-definedness.eg-coset-product]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $\mathbb{R}/\mathbb{Z}$ be the additive group of real numbers modulo the integers. Which of these rules define a map on $\mathbb{R}/\mathbb{Z}$? For those that do, is the map a homomorphism?

(a) $x + \mathbb{Z} \mapsto 2x + \mathbb{Z}$, to $\mathbb{R}/\mathbb{Z}$. (b) $x + \mathbb{Z} \mapsto x^2 + \mathbb{Z}$, to $\mathbb{R}/\mathbb{Z}$. (c) $x + \mathbb{Z} \mapsto \cos(\pi x)$, to $\mathbb{R}$. (d) $x + \mathbb{Z} \mapsto \cos(2\pi x) + i \sin(2\pi x)$, to the non-zero complex numbers under multiplication.

<details>
<summary>Solution</summary>

*How the choice could be made.* Each rule is written in a real number $x$ that names a class; two names differ by an integer $k$. Replace $x$ by $x + k$ and compare.

**Answer.** (a) A map and a homomorphism. (b) Not a map. (c) Not a map. (d) A map and a homomorphism.

(a) $2(x + k) = 2x + 2k$ and $2k \in \mathbb{Z}$. It is a homomorphism because $2(x + y) = 2x + 2y$.

(b) $(x + k)^2 - x^2 = 2kx + k^2$, which need not be an integer. With $x = \tfrac13$ and $k = 1$: $\tfrac{16}{9} - \tfrac{1}{9} = \tfrac{5}{3}$, not an integer, so the names $\tfrac13$ and $\tfrac43$ of one class give different classes.

(c) The names $0$ and $1$ of the class $\mathbb{Z}$ give $\cos 0 = 1$ and $\cos \pi = -1$.

(d) Cosine and sine have period $2\pi$, so $2\pi(x + k)$ and $2\pi x$ give the same value. By the addition formulas for cosine and sine the value at $x + y$ is the product of the values at $x$ and at $y$, so the map is a homomorphism from $(\mathbb{R}/\mathbb{Z}, +)$ to the non-zero complex numbers.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** [[grp.zoo.circle]]; [[grp.homs.eg-circle-as-quotient]] reaches (d) by factoring instead; [[grp.order.eg-roots-of-unity]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.03 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 3.** Let $H$ be a subgroup of a group $G$. The following proof that there are as many left cosets of $H$ as right cosets has one step missing. Supply it.

1. Send the left coset $gH$ to the right coset $Hg^{-1}$.
2. (Missing.)
3. So this is a well-defined map $L$ from the set of left cosets of $H$ to the set of right cosets.
4. In the same way, $Hg \mapsto g^{-1}H$ is a well-defined map $R$ from right cosets to left cosets.
5. $R(L(gH)) = R(Hg^{-1}) = gH$ and $L(R(Hg)) = L(g^{-1}H) = Hg$, so $L$ and $R$ are inverse bijections.

<details>
<summary>Solution</summary>

*How the choice could be made.* Step 3 concludes that a rule written with a representative $g$ is a map, so the missing step must show that the output does not depend on $g$.

**The missing step.** Suppose $gH = g'H$. Then $g' = gh$ for some $h \in H$ ([[grp.cosets.coset-equality]]), so $g'^{-1} = h^{-1} g^{-1}$ and

$$H g'^{-1} = H h^{-1} g^{-1} = H g^{-1},$$

because $H h^{-1} = H$ for $h^{-1} \in H$. So the right coset assigned to $gH$ does not depend on the name $g$.

The check could also have been avoided: the set of inverses of the elements of $gH$ is $\lbrace h^{-1} g^{-1} : h \in H \rbrace = Hg^{-1}$, a description that uses the coset and no name of it. The rule $gH \mapsto Hg$, without the inverse, fails the check unless $H$ is normal ([[grp.order.false-left-coset-to-right-coset]]).

**Techniques.** [[tech.check-well-definedness]] and [[tech.turn-coset-equality-into-membership]]; [[tech.define-without-choosing]] (a proposed technique, not yet in the registry) is the alternative.

**Where else.** [[grp.cosets.left-right-bijection]]; [[grp.cosets.index]], which needs this bijection to speak of the index without saying which side; [[grp.actions.coset-action]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.04 form=prove marking=judged level=1 check=script -->
**Exercise 4.** Let $N$ be a normal subgroup of a finite group $G$, let $p$ be a prime, and suppose that the coset $xN$ has order $p$ in $G/N$. Show that $G$ has an element of order $p$. Your element will be built from the representative $x$: does it depend on which representative of the coset $xN$ is used, and does that matter?

<details>
<summary>Solution</summary>

*How the choice could be made.* A representative of a coset is picked, and the question asks whether something depends on it, which looks like the cue. But nothing is being defined on the coset: the representative is used once, inside a proof, to produce an element, and the statement to be proved, "$G$ has an element of order $p$", does not mention it. So any representative will do and there is nothing to check; the work is a computation with orders.

**Answer.** The element is a power of $x$. It may change when the representative changes, and that does not matter.

Let $k$ be the order of $x$ in $G$, which is finite because $G$ is. Then $x^k = e$, so $(xN)^k = x^k N = N$, the identity of $G/N$. The order of an element divides every exponent that sends it to the identity ([[grp.foundations.order-of-element]]), so $p$ divides $k$. Put $y = x^{k/p}$. By [[grp.foundations.order-of-power]], $y$ has order $k / \gcd(k, k/p) = k / (k/p) = p$.

*Different representatives can give different elements.* In the additive group $G = \mathbb{Z}/6$ take $N = \lbrace 0, 3 \rbrace$; the coset $1 + N = \lbrace 1, 4 \rbrace$ has order $3$ in $G/N$, because $2 \cdot 1 = 2$ and $1$ do not lie in $N$ while $3 \cdot 1 = 3$ does. With the representative $1$, of order $6$, the recipe gives $2 \cdot 1 = 2$; with the representative $4$, of order $3$, it gives $1 \cdot 4 = 4$. These are different elements, each of order $3$. Each answers the question, because the question asks only that such an element exist.

**Techniques.** None from the registry. The solution applies the formula for the order of a power, $\lvert g^d \rvert = \lvert g \rvert / d$ for $d$ dividing $\lvert g \rvert$, to a representative.

**Where else.** [[grp.cosets.order-in-quotient]], where the order of $xN$ divides the order of $x$; [[grp.foundations.order-of-power]]; [[x.tech.check-well-definedness.17]], where a choice is also made inside a proof.

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.05 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 5.** In $D_6$, the group of the twelve symmetries of a regular hexagon, let $r$ be the rotation through a sixth of a turn. True or false: $r$ is a product of an odd number of reflections.

<details>
<summary>Solution</summary>

*How the choice could be made.* After the transpositions of Problem 3 one might frame this as "the parity of the number of reflections in a product equal to $r$ is well defined" and compare factorisations. But nothing is defined from a factorisation here: the claim is that something cannot be done in an odd number of steps, and a property of each element, whether it is a rotation or a reflection, changes at every step and settles it.

**Answer.** False.

The element $rs$ is a reflection and $rs \cdot s = r$, so $r$ is a product of reflections, for instance of two; the question is whether an odd number can also do.

The six rotations form the subgroup $\langle r \rangle$ of index $2$, which is normal ([[grp.cosets.index-two-normal]]); so $\varepsilon \colon D_6 \to \lbrace 1, -1 \rbrace$, sending rotations to $1$ and reflections to $-1$, is a homomorphism: it is the projection onto $D_6/\langle r \rangle$, a group of order $2$. A product of $k$ reflections is sent to $(-1)^k$. If it equals $r$, then $(-1)^k = \varepsilon(r) = 1$, so $k$ is even. So $r$ is not a product of an odd number of reflections.

**Techniques.** [[tech.track-a-parity-invariant]]: every reflection flips the value of $\varepsilon$.

**Where else.** [[grp.zoo.dn]]; [[grp.zoo.euclidean-plane]], where the same parity separates the isometries that keep orientation from those that reverse it; [[grp.permutations.sign]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** The following argument claims that there is a homomorphism $f$ from $D_3$ onto $\lbrace 1, -1 \rbrace$ with $f(r) = -1$. Exactly one step is wrong. Which one, and why?

1. Every element of $D_3$ is a product of copies of $r$ and $s$ (no inverses are needed, since $r^{-1} = r^2$ and $s^{-1} = s$).
2. For $g \in D_3$, write $g$ as such a word and put $f(g) = (-1)^m$, where $m$ is the number of letters $r$ in the word.
3. This does not depend on the word chosen. Two words for the same element are related by the rules $s s = e$, which removes no letter $r$, and $s r s r = e$, which removes two; so $m$ changes by an even number.
4. Joining two words adds their numbers of letters $r$, so $f(gh) = f(g) f(h)$.
5. $f(r) = -1$, so $f$ is onto.

<details>
<summary>Solution</summary>

*How the choice could be made.* Step 2 defines $f$ from a chosen word, so step 3 is the independence check, and it is the step to test: has every way of rewriting a word been considered?

**Answer.** Step 3.

The rules listed omit $r r r = e$, which removes three letters $r$. So the words $r$ and $rrrr$ both name $r$ (since $r^3 = e$), with $m = 1$ and $m = 4$, and step 2 assigns them $-1$ and $1$. The rule is not well defined, and in fact no homomorphism $D_3 \to \lbrace 1, -1 \rbrace$ sends $r$ to $-1$: it would send $r^3 = e$ to $(-1)^3 = -1$.

For even $n$ the same rule does define a homomorphism $D_n \to \lbrace 1, -1 \rbrace$ with $r \mapsto -1$ and $s \mapsto 1$: the relations $r^n = e$, $s^2 = e$, $srsr = e$ each contain an even number of letters $r$.

**Techniques.** [[tech.check-well-definedness]]; the repair is [[tech.define-on-generators-and-check-relations]], which says exactly which rewritings must be considered.

**Where else.** [[tech.check-well-definedness.false-parity-for-conjugate-generators]]; [[grp.zoo.dn]]; [[grp.free.von-dyck]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.07 form=prove marking=judged level=2 check=script -->
**Exercise 7.** For a finite set $X$ with $n \ge 1$ elements and a permutation $\sigma$ of $X$, choose a bijection $\beta \colon X \to \lbrace 1, \dots, n \rbrace$ and put $\operatorname{sgn}_X(\sigma) = \operatorname{sgn}(\beta \sigma \beta^{-1})$, the sign of a permutation of $\lbrace 1, \dots, n \rbrace$.

(a) Let $X \subseteq Y$ be finite sets, with $X$ not empty, and let $\sigma$ be a permutation of $Y$ that fixes every point of $Y$ outside $X$. Then $\sigma$ maps $X$ onto $X$; let $\sigma_X$ be the permutation of $X$ that agrees with $\sigma$ on $X$. Show that $\operatorname{sgn}_Y(\sigma) = \operatorname{sgn}_X(\sigma_X)$.

(b) The number of *inversions* of a permutation $\pi$ of $\lbrace 1, \dots, n \rbrace$ is the number of pairs $i < j$ with $\pi(i) > \pi(j)$. Does the number of inversions of $\beta\sigma\beta^{-1}$ depend on $\beta$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The two sides are computed with labellings of $Y$ and of $X$ chosen separately. They would be easy to compare with labellings that fit together, but the definition allows any. So first show that the labelling does not matter, a choice hidden by the notation $\operatorname{sgn}_X(\sigma)$; two labellings differ by a permutation of $\lbrace 1, \dots, n \rbrace$, which gives a formula linking the two outputs.

**(a)** *The labelling does not matter.* Let $\beta$ and $\beta'$ be two bijections $X \to \lbrace 1, \dots, n \rbrace$ and $\pi = \beta' \beta^{-1}$, a permutation of $\lbrace 1, \dots, n \rbrace$. Then $\beta' = \pi \beta$ and

$$\beta' \sigma \beta'^{-1} = \pi\, (\beta \sigma \beta^{-1})\, \pi^{-1} .$$

The sign is a homomorphism to the abelian group $\lbrace 1, -1 \rbrace$ ([[grp.permutations.sign]]), so $\operatorname{sgn}(\pi \rho \pi^{-1}) = \operatorname{sgn}(\pi)\operatorname{sgn}(\rho)\operatorname{sgn}(\pi)^{-1} = \operatorname{sgn}(\rho)$ for every $\rho$. Hence $\operatorname{sgn}(\beta'\sigma\beta'^{-1}) = \operatorname{sgn}(\beta\sigma\beta^{-1})$. The same holds for $Y$.

*Labellings that fit.* Let $Y$ have $m$ elements. Choose a bijection $\beta_Y \colon Y \to \lbrace 1, \dots, m \rbrace$ with $\beta_Y(X) = \lbrace 1, \dots, n \rbrace$, and let $\beta_X \colon X \to \lbrace 1, \dots, n \rbrace$ be its restriction to $X$. By the first step these labellings may be used to compute both sides. The permutation $\rho = \beta_Y \sigma \beta_Y^{-1}$ fixes each $j > n$, because $\beta_Y^{-1}(j)$ lies outside $X$ and is fixed by $\sigma$; and on $\lbrace 1, \dots, n \rbrace$ it agrees with $\rho_X = \beta_X \sigma_X \beta_X^{-1}$. So the cycles of $\rho$ are those of $\rho_X$ together with $m - n$ fixed points. The sign of a permutation $\pi$ of $\lbrace 1, \dots, N \rbrace$ with $c(\pi)$ cycles is $(-1)^{N - c(\pi)}$ (the congruence $k \equiv N - c(\pi)$ of Problem 3), so

$$\operatorname{sgn}(\rho) = (-1)^{m - c(\rho_X) - (m - n)} = (-1)^{n - c(\rho_X)} = \operatorname{sgn}(\rho_X).$$

Without the first step this would prove the equation only for labellings chosen to fit, not for the ones the definition allows.

**(b)** Yes. Let $X = \lbrace a, b, c \rbrace$ and let $\sigma$ swap $a$ and $b$ and fix $c$. With $\beta \colon a, b, c \mapsto 1, 2, 3$ the permutation $\beta\sigma\beta^{-1}$ is $(1\,2)$, whose values at $1, 2, 3$ are $2, 1, 3$: one inversion. With $\beta' \colon a, b, c \mapsto 1, 3, 2$ it is $(1\,3)$, with values $3, 2, 1$: three inversions. The parity agrees, as the first step of (a) requires, and the number does not.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** [[grp.permutations.sign-formulas]], where the parity of the number of inversions is one formula for the sign; [[grp.permutations.conjugacy-is-cycle-type]], whose cycle type is another quantity that does not depend on labels; [[tech.check-well-definedness.eg-projective-line]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.08 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 8.** Let $F_5$ be the field with five elements, $F_5^\times$ its group of non-zero elements, and $PGL_2(F_5) = GL_2(F_5)/Z$, where $Z$ is the group of non-zero scalar matrices; write $[A]$ for the coset of $A$. True or false?

(a) The rule $[A] \mapsto \det A$ defines a map $PGL_2(F_5) \to F_5^\times$.

(b) The rule "send $[A]$ to $1$ if $\det A$ is the square of an element of $F_5^\times$, and to $-1$ otherwise" defines a homomorphism from $PGL_2(F_5)$ onto the group $\lbrace 1, -1 \rbrace$ under multiplication.

<details>
<summary>Solution</summary>

*How the choice could be made.* Both rules are written in a matrix $A$ that names a coset, and two names differ by a non-zero scalar: $A' = \lambda A$. Compute what the scalar does to the output.

**Answer.** (a) False. (b) True.

For $2 \times 2$ matrices, $\det(\lambda A) = \lambda^2 \det A$.

(a) $I$ and $2I$ both name the identity of $PGL_2(F_5)$, but $\det I = 1$ and $\det(2I) = 4$.

(b) The squares in $F_5^\times$ are $1^2 = 1$, $2^2 = 4$, $3^2 = 9 = 4$, $4^2 = 16 = 1$: the subgroup $S = \lbrace 1, 4 \rbrace$, of index $2$. Changing the name multiplies $\det A$ by the square $\lambda^2$, which does not change its coset modulo $S$. So $[A] \mapsto (\det A)\,S$ is a well-defined map to the group $F_5^\times/S$ of order $2$, and the rule in (b) is this map followed by the isomorphism $F_5^\times/S \to \lbrace 1, -1 \rbrace$ that sends $S$ to $1$ and the other coset to $-1$. For the homomorphism property, read the same computation upstairs: $A \mapsto (\det A)\,S$ is a homomorphism from $GL_2(F_5)$ to $F_5^\times/S$, because the determinant is multiplicative and $F_5^\times \to F_5^\times/S$ is a homomorphism, and $Z$ lies in its kernel because $\det(\lambda I) = \lambda^2 \in S$. By [[grp.homs.quotient-universal-property]] the map it induces on $PGL_2(F_5)$, which is the map above, is a homomorphism. It is onto because the diagonal matrix with entries $2$ and $1$ has determinant $2$, which is not in $S$. Since $GL_2(F_5)$ has $(25 - 1)(25 - 5) = 480$ elements and $Z$ has $4$, $PGL_2(F_5)$ has $120$, and the kernel of this homomorphism is a subgroup of order $60$.

**Techniques.** [[tech.check-well-definedness]] for (a) and for the map in (b); [[tech.factor-through-the-quotient]] for the homomorphism property in (b), where the map comes from a homomorphism on all of $GL_2(F_5)$.

**Where else.** [[grp.linear.projective-groups]]; [[grp.order.eg-class-functions]], where the determinant on the cosets of $SL_n$ passes the same check; [[tech.check-well-definedness.eg-projective-line]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.09 form=compute marking=rule level=2 check=attacked -->
**Exercise 9.** How many homomorphisms are there from the additive group $\mathbb{Q}/\mathbb{Z}$ to the additive group $\mathbb{Z}/6$? How many homomorphisms from $\mathbb{Q}/\mathbb{Z}$ to itself have a finite image?

<details>
<summary>Solution</summary>

*How the choice could be made.* Both questions ask for all homomorphisms out of $\mathbb{Q}/\mathbb{Z}$, so trying rules on representatives one at a time cannot settle them: each check confirms or kills one rule. Look instead for a property of $\mathbb{Q}/\mathbb{Z}$ that every homomorphism must carry to its image, and that the target, or a finite image, cannot have.

**Answer.** $1$ and $1$: only the zero homomorphism, each time.

*From $\mathbb{Q}/\mathbb{Z}$ to $\mathbb{Z}/6$.* Every element of $\mathbb{Q}/\mathbb{Z}$ is six times an element: $x + \mathbb{Z} = 6\,(x/6 + \mathbb{Z})$. So for a homomorphism $f$, $f(x + \mathbb{Z}) = 6\, f(x/6 + \mathbb{Z})$, and six times any element of $\mathbb{Z}/6$ is $0$. Only the zero homomorphism exists.

*From $\mathbb{Q}/\mathbb{Z}$ to itself, with finite image.* Let $f$ be such a homomorphism and let its image $I$, a subgroup of $\mathbb{Q}/\mathbb{Z}$, have $m$ elements. Every element of $I$ is $m$ times an element of $I$: if $y = f(x + \mathbb{Z})$, then $y = f\bigl(m\,(x/m + \mathbb{Z})\bigr) = m\, f(x/m + \mathbb{Z})$. And $m$ times any element of $I$ is $0$, because the order of each element of $I$ divides $m$ ([[grp.cosets.lagrange]]). So every element of $I$ is $0$, and $f$ is zero. The finiteness matters: for an integer $k$, multiplication by $k$ is a map from $\mathbb{Q}/\mathbb{Z}$ to itself by Problem 1, it is additive because $k(x + y) = kx + ky$, and for $k \ne 0$ it is onto, since $x + \mathbb{Z} = k\,(x/k + \mathbb{Z})$.

The second count contains the first. The class $\tfrac16 + \mathbb{Z}$ has order $6$ in $\mathbb{Q}/\mathbb{Z}$, since $\tfrac{a}{6}$ is an integer only when $6$ divides $a$; so the subgroup it generates is cyclic of order $6$, and there is an isomorphism $\iota$ from $\mathbb{Z}/6$ onto it ([[grp.foundations.cyclic-classification]]). A homomorphism $f \colon \mathbb{Q}/\mathbb{Z} \to \mathbb{Z}/6$ followed by $\iota$ is a homomorphism of $\mathbb{Q}/\mathbb{Z}$ into itself with finite image, which is zero by the second count; as $\iota$ is injective, $f$ is zero too. The first count is given separately because its argument is the same in its simplest case.

**Techniques.** [[tech.study-the-nth-power-map]] (proposed by the abelian cluster; not yet in the registry), for both counts: multiplication by $6$, or by $m$, is onto the image and is zero there.

**Where else.** [[grp.zoo.q-and-q-mod-z]]; [[grp.abelian.divisible-group]], the general property used in both counts; [[grp.abelian.power-and-torsion-subgroups]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.10 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 10.** Find a group $G$, a subgroup $H$ and an element $g$ such that the left coset $gH$ is equal to some right coset of $H$ but not to $Hg$, or show that there is none.

<details>
<summary>Solution</summary>

*How the choice could be made.* Nothing is defined here, so no output depends on a name. The question is an equation between cosets, and the way to settle such an equation is to turn it into a statement about elements.

**Answer.** There is none.

Suppose $gH = Hk$. Then $g = ge \in gH = Hk$, so $g = hk$ for some $h \in H$, and $Hg = Hhk = Hk$. Hence $gH = Hk = Hg$.

**Techniques.** [[tech.turn-coset-equality-into-membership]].

**Where else.** [[grp.cosets.normal-subgroup]], where "every left coset is a right coset" is one of the equivalent forms of normality for this reason; [[grp.cosets.false-left-coset-is-right-coset]]; [[grp.cosets.coset-equality]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.11 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 11.** Identify the quotient group $D_4/\lbrace e, r^2 \rbrace$ among the groups of order $4$.

<details>
<summary>Solution</summary>

*How the choice could be made.* One could build an explicit isomorphism out of the quotient by choosing representatives and checking. But a group of order $4$ is determined by whether it has an element of order $4$, and orders in a quotient can be computed with any representative.

**Answer.** It is the Klein four-group $V_4 = C_2 \times C_2$.

$N = \lbrace e, r^2 \rbrace$ is the centre of $D_4$, so it is normal, and the quotient has $8/2 = 4$ elements. For a rotation, $(r^i)^2 = r^{2i}$, which is $e$ or $r^2$; a reflection has square $e$. So $g^2 \in N$ for every $g$, that is, $(gN)^2 = N$ in the quotient. A group of order $4$ in which every element has square the identity has no element of order $4$, so it is not cyclic, and the only other group of order $4$ is $V_4$ ([[grp.classification.order-up-to-7]]).

**Techniques.** [[tech.work-in-a-quotient]]: "$g^2$ lies in $N$" becomes "$(gN)^2$ is the identity".

**Where else.** [[grp.zoo.d4]]; [[grp.pgroups.order-p-squared]]; [[grp.cosets.order-in-quotient]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.12 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 12.** Let $m_1, \dots, m_k$ and $n_1, \dots, n_l$ be integers, all at least $2$, such that $\mathbb{Z}/m_1 \times \dots \times \mathbb{Z}/m_k \cong \mathbb{Z}/n_1 \times \dots \times \mathbb{Z}/n_l$. True or false?

(a) $k = l$.

(b) As many of the $m_i$ as of the $n_j$ are even.

<details>
<summary>Solution</summary>

*How the choice could be made.* The two products are two decompositions of one group $A$, so each statement says that a number read off a chosen decomposition is a property of $A$. Two decompositions are not linked by any simple formula. So either find two decompositions that disagree, or compare each decomposition with a quantity that is defined from $A$ alone.

**Answer.** (a) False. (b) True.

(a) $\mathbb{Z}/6 \cong \mathbb{Z}/2 \times \mathbb{Z}/3$, because the element $(1, 1)$ of $\mathbb{Z}/2 \times \mathbb{Z}/3$ has order $\operatorname{lcm}(2, 3) = 6$ ([[grp.products.crt]]), so it generates this group of order $6$. One factor against two.

(b) Let $A$ be the common group, written additively, and suppose $A \cong \mathbb{Z}/m_1 \times \dots \times \mathbb{Z}/m_k$. An element $(x_1, \dots, x_k)$ satisfies $2x = 0$ exactly when $2x_i \equiv 0 \pmod{m_i}$ for each $i$. In $\mathbb{Z}/m$ the equation $2y \equiv 0$ has the two solutions $0$ and $m/2$ when $m$ is even, and only $y = 0$ when $m$ is odd. So the number of solutions of $2x = 0$ in $A$ is $2^e$, where $e$ is the number of $m_i$ that are even. An isomorphism carries solutions of $2x = 0$ to solutions of $2x = 0$, so this number is defined from $A$ without any decomposition, and so is $e$; the same count for the $n_j$ gives the same $e$. For example $\mathbb{Z}/2 \times \mathbb{Z}/6 \cong \mathbb{Z}/2 \times \mathbb{Z}/2 \times \mathbb{Z}/3$, with $e = 2$ both times, and $4$ solutions.

**Techniques.** [[tech.check-well-definedness]], comparing each decomposition with the choice-free count; [[tech.study-the-nth-power-map]] (proposed by the abelian cluster; not yet in the registry) for the count, which is the size of the kernel of $x \mapsto 2x$.

**Where else.** [[tech.check-well-definedness.eg-rank]], where $F/2F$ plays the same part; [[grp.abelian.finite-structure]], whose uniqueness half extends this count to all primes and powers; [[grp.abelian.invariant-factors]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.13 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 13.** Let $A$ be an abelian normal subgroup of a group $G$.

(a) Show that the rule $(gA) \cdot a = g a g^{-1}$ defines an action of the group $G/A$ on the set $A$, in which each element of $G/A$ acts by an automorphism of $A$.

(b) Show by an example that for a normal subgroup $N$ that is not abelian, the same rule does not define an action of $G/N$ on $N$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The acting element is a coset and the rule uses a representative $g$ of it; the first thing to settle is whether another representative acts in the same way.

**(a)** *Well defined.* Another name of $gA$ is $gb$ with $b \in A$. Then $(gb) a (gb)^{-1} = g\,(b a b^{-1})\,g^{-1} = g a g^{-1}$, because $a$ and $b$ lie in the abelian group $A$ and so commute.

*An action.* The identity coset $A$ has the name $e$ and acts by $a \mapsto a$. For cosets $gA$ and $kA$, $(gA) \cdot ((kA) \cdot a) = g k a k^{-1} g^{-1} = (gk) a (gk)^{-1} = (gkA) \cdot a$, and $gkA = (gA)(kA)$.

*By automorphisms.* The map $a \mapsto g a g^{-1}$ sends $A$ into $A$ because $A$ is normal, it respects products, $g a a' g^{-1} = (g a g^{-1})(g a' g^{-1})$, and it has the inverse $a \mapsto g^{-1} a g$.

**(b)** Let $G = N = S_3$. Then $G/N$ has one element, the coset $N$, so an action would have to fix every point. But the name $(1\,2)$ of that coset sends $(1\,2\,3)$ to $(1\,2)(1\,2\,3)(1\,2) = (1\,3\,2) \ne (1\,2\,3)$. A non-abelian group has at least $6$ elements, so this witness is the smallest possible.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** [[grp.extensions.extension]], where the quotient of an extension acts in this way on an abelian kernel; [[grp.homs.n-over-c]]; [[grp.products.semidirect-product]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.14 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 14.** In $Q_8$ let $A = \lbrace 1, -1 \rbrace$, its centre, and $Q = Q_8/A$, whose elements are $\bar 1 = A$, $\bar\imath = \lbrace \pm i \rbrace$, $\bar\jmath = \lbrace \pm j \rbrace$ and $\bar k = \lbrace \pm k \rbrace$. A *section* $s$ picks one element $s(x)$ in each $x \in Q$, with $s(\bar 1) = 1$, and its *factor set* is $f(x, y) = s(x)\, s(y)\, s(xy)^{-1}$, an element of $A$.

(a) For $s(\bar\imath) = i$, $s(\bar\jmath) = j$, $s(\bar k) = k$, compute $f(\bar\imath, \bar\imath)$, $f(\bar\imath, \bar\jmath)$ and $f(\bar\jmath, \bar\imath)$.

(b) The same for the section $s'$ with $s'(\bar\imath) = -i$ and $s' = s$ otherwise.

(c) Is there a section with $f(\bar\imath, \bar\imath) = 1$? What does the answer say about the subgroups of $Q_8$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The factor set is built from a choice of representatives, which is the cue for the move; but (b) already hints that the values change with the choice. The aim is then not to prove independence but to see what changes and what does not.

**Answer.** (a) $-1$, $1$, $-1$. (b) $-1$, $-1$, $1$. (c) No.

(a) $f(\bar\imath, \bar\imath) = i \cdot i \cdot 1^{-1} = -1$. Since $\bar\imath\bar\jmath = \bar k$, $f(\bar\imath, \bar\jmath) = i j k^{-1} = k k^{-1} = 1$. Since $\bar\jmath\bar\imath = \bar k$ as well, $f(\bar\jmath, \bar\imath) = j i k^{-1} = (-k) k^{-1} = -1$.

(b) $f'(\bar\imath, \bar\imath) = (-i)(-i) = i^2 = -1$; $f'(\bar\imath, \bar\jmath) = (-i) j k^{-1} = -1$; $f'(\bar\jmath, \bar\imath) = j(-i)k^{-1} = -(ji)k^{-1} = 1$. So the factor set depends on the section: two of the three values changed sign.

(c) $f(\bar\imath, \bar\imath) = s(\bar\imath)^2$, and both possible values $\pm i$ square to $-1$. So this value is the same for every section. If $Q_8$ had a subgroup $K$ meeting $A$ only in $1$ and mapping onto $Q$, taking $s(x)$ to be the element of $K$ in $x$ would give a section that is a homomorphism, with $f(x, y) = 1$ everywhere. So no such $K$ exists: $Q_8$ is not a semidirect product of $A$ by $Q$. Directly: every element of $Q_8$ outside $A$ has order $4$, so a subgroup of order $4$ containing no element of $A$ other than $1$ cannot exist.

**Techniques.** [[tech.choose-a-section-and-measure-its-failure]].

**Where else.** [[grp.extensions.factor-set]]; [[grp.extensions.central-extension]]; [[grp.zoo.q8]].

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.15 form=order-lines marking=rule level=2 check=script -->
**Exercise 15.** Let $A$ be a subgroup of the centre of a group $G$, and $Q = G/A$. A *section* $s$ picks one element $s(x)$ in each coset $x \in Q$, with $s(A) = e$, and its *factor set* is $f(x, y) = s(x)\, s(y)\, s(xy)^{-1}$, which lies in $A$ because $s(x)\, s(y)$ and $s(xy)$ both lie in the coset $xy$. Let $s'$ be a second section, with factor set $f'$. Does the factor set depend on the section? The lines below, put in the right order and with the lines that do not belong removed, answer the question for every $G$ and $A$. Give the order and name the lines that do not belong. Then say what the answer is for $Q_8$ over its centre $\lbrace 1, -1 \rbrace$, and for the additive group $\mathbb{Z}/4$ over $\lbrace 0, 2 \rbrace$.

- **A.** For each $x \in Q$, $s(x)$ and $s'(x)$ lie in the same coset $x$ of $A$, so $s'(x) = s(x)\, c(x)$ for an element $c(x)$ of $A$, with $c(A) = e$.
- **B.** Then $f'(x, y) = s(x)\, c(x)\, s(y)\, c(y)\, c(xy)^{-1}\, s(xy)^{-1}$.
- **C.** The elements $c(x)$, $c(y)$ and $c(xy)^{-1}$ lie in $A$, which is central, so they can be moved to the end: $f'(x, y) = s(x)\, s(y)\, s(xy)^{-1}\; c(x)\, c(y)\, c(xy)^{-1}$.
- **D.** So $f'(x, y) = f(x, y)\; c(x)\, c(y)\, c(xy)^{-1}$ for all $x, y \in Q$, and $f' = f$ exactly when $c \colon Q \to A$ is a homomorphism.
- **E.** Since $s(x)$ and $s'(x)$ name the same coset $x$, the two sections define the same map on $Q$, and so $f' = f$.
- **F.** Because $A$ is abelian, $c(xy) = c(x)\, c(y)$ for all $x, y \in Q$, so the extra factor in D is $e$.
- **G.** Conversely, every function $c \colon Q \to A$ with $c(A) = e$ arises as in line A from some second section: $x \mapsto s(x)\, c(x)$ is a section, because $c(x) \in A$ keeps $s(x)\, c(x)$ in the coset $x$. So all sections have the same factor set exactly when every such function $c$ is a homomorphism.

<details>
<summary>Solution</summary>

*How the choice could be made.* The factor set is built from chosen representatives, and the question asks whether it depends on them: the cue for the move. Two sections are linked by a formula, $s'(x) = s(x)\, c(x)$, so the move's way of comparing them is to write the second through the first and follow the change, which is what lines A to D do. The result is not a proof of independence but a measure of the change, and that measure is what [[tech.choose-a-section-and-measure-its-failure]] then studies.

**Answer.** A, B, C, D, G. Lines E and F do not belong. The factor set depends on the section for some $G$ and $A$ and not for others: it does for $Q_8$ over $\lbrace 1, -1 \rbrace$, and it does not for $\mathbb{Z}/4$ over $\lbrace 0, 2 \rbrace$.

*Why this order.* A introduces the function $c$, which B uses when it substitutes $s'(x) = s(x)\, c(x)$ into the definition of $f'$, with $s'(xy)^{-1} = c(xy)^{-1} s(xy)^{-1}$. C rearranges B, moving $c(x)$ past $s(y)$ and then the product of the $c$'s past $s(xy)^{-1}$, which is allowed because they are central. D reads $f(x, y)$ off C; since $A$ is abelian, $c(x)\, c(y)\, c(xy)^{-1} = e$ exactly when $c(xy) = c(x)\, c(y)$. G turns D into a test on $G$ and $A$ alone: by A every second section gives a function $c$, by G every function $c$ gives a second section, and by D the factor set changes exactly when $c$ is not a homomorphism.

*The two cases.* In $Q_8$, with $\bar\imath = \lbrace \pm i \rbrace$, $\bar\jmath = \lbrace \pm j \rbrace$ and $\bar k = \lbrace \pm k \rbrace$, the function with $c(\bar\imath) = -1$ and $c(\bar 1) = c(\bar\jmath) = c(\bar k) = 1$ is not a homomorphism: $c(\bar\imath)\, c(\bar\jmath) = -1$ while $c(\bar\imath\bar\jmath) = c(\bar k) = 1$. So the factor set depends on the section. Concretely, $s(\bar\imath) = i$, $s(\bar\jmath) = j$, $s(\bar k) = k$ gives $f(\bar\imath, \bar\jmath) = i j k^{-1} = 1$, and $s'$, equal to $s$ except that $s'(\bar\imath) = -i$, gives $f'(\bar\imath, \bar\jmath) = (-i) j k^{-1} = -1$. In $\mathbb{Z}/4$, written additively, $Q$ has the two elements $A$ and $1 + A$, and a function $c$ with $c(A) = 0$ is fixed by $c(1 + A) \in \lbrace 0, 2 \rbrace$. It is a homomorphism: the only sum to test that does not involve $A$ is $(1 + A) + (1 + A) = A$, and $c(1 + A) + c(1 + A) \in \lbrace 0, 4 \rbrace = \lbrace 0 \rbrace = \lbrace c(A) \rbrace$. So the factor set does not depend on the section: both sections, $s(1 + A) = 1$ and $s(1 + A) = 3$, give $f(1 + A, 1 + A) = 2$ (as $1 + 1 - 0 = 2$ and $3 + 3 - 0 = 6 = 2$), and the value $0$ whenever an argument is $A$.

*Why E does not belong.* It assumes the check instead of making it. The factor set is computed from the chosen elements, not from the cosets, and $s$ and $s'$ choose different elements. E is also false in general: the $Q_8$ sections above give $f'(\bar\imath, \bar\jmath) \ne f(\bar\imath, \bar\jmath)$.

*Why F does not belong.* $c$ is any function from $Q$ to $A$ with $c(A) = e$, and an abelian target does not make it a homomorphism: the $Q_8$ function above is not one. And D then gives $f'(\bar\imath, \bar\jmath) = 1 \cdot (-1) \cdot 1 \cdot 1^{-1} = -1$, as computed directly.

**Techniques.** [[tech.check-well-definedness]], in its form for a choice of many representatives at once: write the second choice through the first and follow the change; [[tech.choose-a-section-and-measure-its-failure]], whose object is the change D measures.

**Where else.** [[grp.extensions.factor-set]]; [[grp.extensions.central-extension]]; [[tech.check-well-definedness.eg-transfer]], where the change of transversal is measured in the same way and cancels in the end.

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** Let a finite group $G$ act on a set $X$, let $O$ be one orbit, and let $x$ and $y$ be points of $O$. For each of the following objects attached to a point, prove that it is the same at $x$ as at $y$, or give an example where it is not; in that case, find a related object that is the same at all points of $O$.

(a) The stabiliser $G_x$. (b) Its order $\lvert G_x \rvert$. (c) The number of points of $O$ fixed by every element of $G_x$. (d) The largest normal subgroup of $G$ contained in $G_x$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Each object is attached to the orbit through a point, which is a choice of name for the orbit, and two points of one orbit are linked by a formula: $y = g \cdot x$. So substitute and compare, using $G_{g \cdot x} = g G_x g^{-1}$ ([[grp.actions.stabilisers-conjugate]]).

**(a) Depends on $x$.** $S_3$ acting on $\lbrace 1, 2, 3 \rbrace$ has one orbit, and $G_1 = \lbrace e, (2\,3) \rbrace$ while $G_2 = \lbrace e, (1\,3) \rbrace$. What does not depend on $x$ is the set $\lbrace G_y : y \in O \rbrace$, which is the set of all conjugates of $G_x$.

**(b) Does not depend on $x$.** $g G_x g^{-1}$ has the same number of elements as $G_x$. A description with no choice: $\lvert G \rvert / \lvert O \rvert$, by [[grp.actions.orbit-stabiliser]].

**(c) Does not depend on $x$.** Let $y = g \cdot x$. If $z \in O$ is fixed by every $k \in G_x$, then $g \cdot z$ is fixed by every element $g k g^{-1}$ of $G_y$, because $(g k g^{-1}) \cdot (g \cdot z) = g \cdot (k \cdot z) = g \cdot z$. So $z \mapsto g \cdot z$ maps the fixed points of $G_x$ in $O$ into those of $G_y$, and $z \mapsto g^{-1} \cdot z$ maps back; the two numbers are equal. The number is $[N_G(G_x) : G_x]$: a point $k \cdot x$ is fixed by $G_x$ exactly when $G_x \subseteq G_{k \cdot x} = k G_x k^{-1}$, which for finite subgroups of equal order means $G_x = k G_x k^{-1}$, that is, $k \in N_G(G_x)$; and $k \cdot x = k' \cdot x$ exactly when $k G_x = k' G_x$. For $S_4$ acting on the six $2$-element subsets of $\lbrace 1, 2, 3, 4 \rbrace$, the stabiliser of $\lbrace 1, 2 \rbrace$ has $4$ elements and fixes exactly the two subsets $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$, and its normaliser has $8$ elements.

**(d) Does not depend on $x$.** The largest normal subgroup contained in $G_x$ is its core, the intersection of the conjugates of $G_x$ ([[grp.cosets.core]]). The conjugates of $G_x$ are exactly the $G_y$ for $y \in O$, so the core is $\bigcap_{y \in O} G_y$, a description with no choice: the set of elements that fix every point of $O$, which is the kernel of the action of $G$ on $O$. In the example of (c) it is trivial.

*What else a reader might find.* Whether $G_x$ is normal does not depend on $x$; nor does the number of orbits of $G_x$ on $O$, by the same transport $z \mapsto g \cdot z$. The subgroup $N_G(G_x)$ is $g N_G(G_x) g^{-1}$ at $g \cdot x$, so its order is the same at every point, but the subgroup itself may change from point to point: for $S_3$ on $\lbrace 1, 2, 3 \rbrace$, $N_G(G_1) = G_1$ and $N_G(G_2) = G_2$, which differ. It is the same at every point when $G_x$ is normal, since then $N_G(G_x) = G$.

**Techniques.** [[tech.check-well-definedness]].

**Where else.** [[grp.actions.coset-action]], whose kernel is the core of (d); [[grp.actions.transitive-is-coset-action]]; [[tech.check-well-definedness.eg-rank]], another comparison through a choice-free description.

</details>

<!-- unit: kind=exercise id=x.tech.check-well-definedness.17 form=prove marking=judged level=1 check=attacked -->
**Exercise 17.** Let $Z$ be the centre of a group $G$, and suppose that $G/Z$ is cyclic, generated by a coset $gZ$. Show that $G$ is abelian. Does your argument, or its conclusion, depend on which element $g$ of the generating coset is used, or on which generating coset?

<details>
<summary>Solution</summary>

*How the choice could be made.* A representative of a coset is chosen and the question asks whether something depends on it, which looks like the cue. But the choices of a generating coset and of a representative are used to prove a statement, "$G$ is abelian", that does not mention them, and nothing is defined from them. So any choice will do and there is nothing to check: the answer to the last question is no, and the work is to lift an equation from $G/Z$ to $G$.

Choose $g \in G$ such that the coset $gZ$ generates $G/Z$. For $x \in G$, the coset $xZ$ is a power $(gZ)^a = g^a Z$, so $x = g^a z$ for some integer $a$ and some $z \in Z$. Let $y = g^b w$ be another element, with $w \in Z$. Since $z$ and $w$ commute with everything,

$$x y = g^a z g^b w = g^{a + b} z w \quad\text{and}\quad y x = g^b w g^a z = g^{a + b} w z = g^{a + b} z w .$$

So $xy = yx$. The argument used only that $gZ$ generates $G/Z$ and that $g$ lies in $gZ$, so it runs unchanged with any generating coset and any representative of it.

**Techniques.** [[tech.work-in-a-quotient]], read upwards: the equation $xZ = (gZ)^a$, which holds in the small group $G/Z$, is lifted to $x = g^a z$ with an error $z$ that is central and so does no harm. [[tech.rule-out-cyclic-central-quotient]] is the habit of applying this result once it is proved, so it is not tagged here.

**Where else.** [[grp.cosets.quotient-by-centre-cyclic]]; [[grp.pgroups.order-p-squared]], which uses this to show that groups of order $p^2$ are abelian; [[grp.nilpotent.central-series]].

</details>

## Where it lives

The move is [[tech.check-well-definedness]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Quotients and cosets.** [[grp.cosets.coset-multiplication-well-defined]] and [[grp.cosets.quotient-group]] (the product of cosets); [[grp.extensions.commutators-depend-on-cosets]] (the commutator as a function of two cosets of the centre); [[grp.cosets.left-right-bijection]] and [[grp.cosets.index]] (left and right cosets correspond); [[grp.order.well-defined-map]], [[grp.order.well-defined-operation]], [[grp.order.congruence-on-group]] and [[grp.order.map-between-quotients]], which state the move in general for equivalence relations.
- **Maps out of quotients.** [[grp.homs.first-isomorphism]] (the induced map) and [[grp.homs.inner-automorphisms]], each of which can also be done by [[tech.factor-through-the-quotient]], since a homomorphism out of the whole group is in sight and the subgroup is normal.
- **Maps out of sets of cosets of a subgroup that need not be normal.** [[grp.actions.orbit-stabiliser]] (the bijection from the left cosets of a stabiliser to an orbit) and [[grp.actions.coset-action]] (the action on left cosets). There is no quotient group and the bijection is not a homomorphism, so factoring does not apply; these are cases of the set-level statement [[grp.order.well-defined-map]].
- **Choices of a factorisation or a labelling.** [[grp.permutations.sign]], with several proofs, and [[grp.permutations.sign-formulas]]; [[grp.series.jordan-holder]], which says that the composition factors do not depend on the composition series chosen.
- **Choices of a basis or a decomposition.** [[grp.abelian.rank-well-defined]] and [[grp.free.rank]]; [[grp.abelian.finite-structure]], whose uniqueness half shows that the factors do not depend on the decomposition.
- **Matrices up to scalars.** [[grp.linear.projective-groups]] and [[grp.linear.exceptional-isomorphisms]].
- **Choices of a transversal or a section.** [[grp.extensions.transfer]]; [[grp.extensions.extension]] and [[grp.extensions.factor-set]], where the action of the quotient on an abelian kernel does not depend on the section while the factor set does.
- **Rules on representatives of numbers.** [[grp.zoo.q-and-q-mod-z]] and [[grp.zoo.circle]].
- **In this lesson.** Problems 1 to 3 (in Problem 3 with [[tech.track-a-parity-invariant]] doing the comparison); the worked instances [[tech.check-well-definedness.eg-coset-product]], [[tech.check-well-definedness.eg-induced-map]], [[tech.check-well-definedness.eg-projective-line]], [[tech.check-well-definedness.eg-rank]] and [[tech.check-well-definedness.eg-transfer]]; and ten of the seventeen exercises: [[x.tech.check-well-definedness.01]], [[x.tech.check-well-definedness.02]], [[x.tech.check-well-definedness.03]], [[x.tech.check-well-definedness.06]], [[x.tech.check-well-definedness.07]], [[x.tech.check-well-definedness.08]] (with [[tech.factor-through-the-quotient]] for the homomorphism property in (b)), [[x.tech.check-well-definedness.12]] (with [[tech.study-the-nth-power-map]], proposed, for the count), [[x.tech.check-well-definedness.13]], [[x.tech.check-well-definedness.15]] (with [[tech.choose-a-section-and-measure-its-failure]]) and [[x.tech.check-well-definedness.16]]. The other seven, [[x.tech.check-well-definedness.04]], [[x.tech.check-well-definedness.05]], [[x.tech.check-well-definedness.09]], [[x.tech.check-well-definedness.10]], [[x.tech.check-well-definedness.11]], [[x.tech.check-well-definedness.14]] and [[x.tech.check-well-definedness.17]], are solved by other moves; [[x.tech.check-well-definedness.04]], [[x.tech.check-well-definedness.14]] and [[x.tech.check-well-definedness.17]] are worded with a choice of representatives all the same.

## Check record

**State.** The lesson has been attacked twice, both times on 5 December 2026, by two independent agents given only the text: seventeen objections in the first attack and twelve in the second, twenty-nine in all. Every objection was checked again by the writer, with the script where it helps, and answered; none is open and no unit is disputed. Units are marked `attacked` where the attacked text stands or was changed only to answer an objection. After the second attack these units contain work that no attacker has seen and are not marked `attacked`: Exercise 4 (a new exercise in place of the old one), Exercise 7 (part (a), new after the first attack; it drew no objection in the second, but this record cannot confirm that the second attacker re-derived it) and Exercise 15 (line G and the answer are new). Exercise 9, whose second question was new after the first attack, was attacked in the second (objection 8 below) and is now marked `attacked`. Of the seventeen exercises, ten are solved by the move, three of them with a second technique tagged as well (8, 12 and 15), and seven by other moves. Nothing here has been read by a mathematician.

**First attack (2026-12-05).** This lesson was written and scripted, then attacked on 5 December 2026: a second agent, given only the text, re-derived every unit and raised the seventeen objections below. Every objection was checked again by the writer, with the script where it helps, and all seventeen were accepted and fixed; none is open. Units are marked `attacked` where the attacked text stands or was changed only to answer an objection. Three units contain work written after the attack and are not marked `attacked`: Exercise 7 (part (a) is new), Exercise 9 (the second question is new) and Exercise 15 (a new exercise in place of the old one). Nothing here has been read by a mathematician.

**Proposed techniques.** Three of the technique ids cited here are not in the registry: [[tech.study-the-nth-power-map]] (proposed by the abelian cluster) in Exercises 9 and 12, and [[tech.change-one-argument-at-a-time]] and [[tech.define-without-choosing]] (proposed by the order cluster) in "The move", "The cue" and Exercise 3. They are cited from those clusters' proposals and are marked as proposed where they appear.

**Objections and answers, first attack.** Numbered as the attacker numbered them. Exercise numbers in this list refer to the exercises as they then stood; the old Exercise 4 has since been replaced (second attack, objection 5).

1. *"Where it lives", maps out of quotients* (error). The bullet said that [[grp.actions.orbit-stabiliser]] and [[grp.actions.coset-action]] can also be done by factoring through the quotient; but a stabiliser, or any subgroup $H$, need not be normal, and the bijection from cosets to an orbit is not a homomorphism. Accepted. *Fixed:* the factoring remark is now limited to [[grp.homs.first-isomorphism]] and [[grp.homs.inner-automorphisms]], and the other two are listed separately as cases of the set-level statement [[grp.order.well-defined-map]].
2. *Near techniques, factoring paragraph* (error, overstated). It said factoring is not available in the projective-line instance. Accepted: once the vector choice is checked, $A \mapsto (\langle v \rangle \mapsto \langle Av \rangle)$ is a homomorphism $GL_2(F) \to \operatorname{Sym}(P)$ with the scalars in its kernel. *Fixed:* the paragraph now says that factoring handles the matrix choice and that the vector choice is still the move's. The script now asserts that this map is a homomorphism over $F_3$.
3. *x.tech.check-well-definedness.09* (unclear, misclassification). The second count, $\operatorname{Hom}(\mathbb{Z}/6, \mathbb{Q}/\mathbb{Z})$, is done by the move run over a parameter $q$ ($[k]_6 \mapsto kq + \mathbb{Z}$ is well defined exactly when $6q \in \mathbb{Z}$), so "rules on representatives cannot settle it" was wrong. Accepted. *Fixed:* the second question is replaced by "how many homomorphisms from $\mathbb{Q}/\mathbb{Z}$ to itself have a finite image?" (answer: one), which, like the first, is settled by divisibility and not by the move, so the exercise stays a decoy. The new question was not attacked; the unit is `check=none`.
4. *x.tech.check-well-definedness.07(a)* (gap). "Show that $\operatorname{sgn}_X$ is a homomorphism" can be done for one fixed labelling without meeting independence. Accepted. The attacker's second suggestion, $\operatorname{sgn}_X(\tau\sigma\tau^{-1}) = \operatorname{sgn}_X(\sigma)$, was rejected as a replacement because it too follows for a fixed labelling from the homomorphism property. *Fixed:* (a) now asks to show $\operatorname{sgn}_Y(\sigma) = \operatorname{sgn}_X(\sigma_X)$ for $X \subseteq Y$ and $\sigma$ fixing $Y \setminus X$, which needs independence of the labelling in order to use labellings that fit. The new part was not attacked; the unit is `check=script` (the script tests every $X \subseteq \lbrace 0, \dots, 4 \rbrace$, every such $\sigma$ and every pair of labellings).
5. *Exercise wording cues the move* (unclear). Statements of Exercises 1, 12, 15 and 16 named or paraphrased the move, Exercise 1 prescribed the method, and no decoy was worded like a move exercise. Accepted. *Fixed:* Exercise 1 now asks whether the rule makes the cosets into a group, with no method hint; Exercise 12 is stated as two implications about isomorphic products of cyclic groups, without "depend"; Exercise 16 asks whether objects attached to points are the same at $x$ as at $y$, without "defined by choosing" or "depends only on $O$". In the other direction three decoys are now worded like move exercises: Exercise 4 ("does the rule $gN \mapsto gM$ define a homomorphism?", best done by factoring), Exercise 5 ("does the parity depend on the product chosen?", done by a parity invariant) and the new Exercise 15 ("does the factor set depend on the section?", done by measuring the change). Besides, the forward references to Exercises 4, 5, 10, 14 and 17 in "The cue" and "Near techniques", which told the reader in advance which exercises do not use the move, were removed; "Where it lives" now lists both groups after the exercises. Of the seventeen exercises, nine use the move (1, 2, 3, 6, 7, 8, 12, 13, 16) and eight do not.
6. *x.tech.check-well-definedness.15* (nit). The old order-lines exercise repeated the transfer instance almost word for word. Accepted. *Fixed:* it is replaced by a new order-lines exercise at level 2, the change of a factor set under a change of section over a central subgroup, which is a decoy for [[tech.choose-a-section-and-measure-its-failure]]. It was not attacked; it is `check=script`.
7. *tech.check-well-definedness.eg-rank* (gap). (a) "related by an invertible integer matrix" presupposed $n = m$; (b) the infinite-basis parenthesis went beyond the finite bases defined; (c) "homomorphism and onto" had no reason. Accepted. *Fixed:* (a) the relation is now through an $n \times m$ matrix $P$ and an $m \times n$ matrix $Q$ with $PQ$ and $QP$ identities; (b) the parenthesis is dropped and bases are said to be finite lists; (c) reasons are given for the homomorphism property (uniqueness of coefficients), for surjectivity and for the kernel being $2F$.
8. *tech.check-well-definedness.false-parity-for-conjugate-generators* (nit). In $A_3$ and $A_4$ the $3$-cycles are not all conjugate, so a reader could blame that. Accepted. *Fixed:* the unit now says that $(1\,3\,2)^2 = (1\,2\,3)$ holds in every $S_n$ with $n \ge 3$ and that for $n \ge 5$ all $3$-cycles are conjugate in $A_n$. The script asserts the equation in $S_3, \dots, S_6$ and that the $3$-cycles form two classes in $A_3$ and $A_4$ and one in $A_5$ and $A_6$.
9. *The cue, "a choice that is part of the data"* (unclear). If $k$ is a residue modulo $n$, "$k \mapsto g^k$" hides a choice. Accepted. *Fixed:* the rule is now on integers $k$, and a sentence says that reading $k$ as a residue makes the check owed, and gives it.
10. *Worked instances, opening sentence* (nit). It described two instances as one. Accepted. *Fixed:* the sentence now names the rank as the statement that does not look like a definition and the transfer as the one whose pieces change.
11. *Problem 3* (nit). The comparison is done by [[tech.track-a-parity-invariant]], the move only frames it. Accepted. *Fixed:* the answer to "What did the three share?" now says so. Problem 3 is kept, since its solution does follow the move's third form (compare each name with a quantity that needs no choice).
12. *x.tech.check-well-definedness.17* (nit). It said "None from the registry", but the registry lists [[grp.cosets.quotient-by-centre-cyclic]] under [[tech.work-in-a-quotient]]. Accepted. *Fixed:* the solution is tagged [[tech.work-in-a-quotient]] (the equation $xZ = (gZ)^a$ in $G/Z$ lifted to $x = g^a z$), with a sentence on why [[tech.rule-out-cyclic-central-quotient]], the habit of applying this result, is not tagged.
13. *x.tech.check-well-definedness.04* (nit). "the obvious rule" goes against the writing rules. Accepted. *Fixed:* the sentence was rewritten with the rewording of Exercise 4 and the word is gone.
14. *x.tech.check-well-definedness.08(b)* (nit). The labels *square* and *non-square* did not say which is the identity. Accepted. *Fixed:* the rule now sends squares to $1$ and the rest to $-1$, onto $\lbrace 1, -1 \rbrace$; the script now also asserts that this map is multiplicative on all of $GL_2(F_5)$.
15. *x.tech.check-well-definedness.16, "what else"* (nit). "$N_G(G_x)$ does depend on $x$" is false when $G_x$ is normal. Accepted. *Fixed:* the text now says the normaliser may change from point to point, with $S_3$ on three points as the example (asserted by the script), and that it does not when $G_x$ is normal.
16. *Check record* (nit). (a) "by $0$ or $2$" disagreed with the unit's "$-2$, $0$ or $2$"; (b) Exercise 2(a) and (d) were marked `script` while tested only numerically. Accepted. *Fixed:* (a) the record and the script now say $-2$, $0$ or $2$, and the script asserts the signed change; (b) the script now asserts (a) and (d) exactly with sympy (for real $x$, $y$ and integer $k$: the change $2k$, additivity, periodicity of $\cos 2\pi x + i \sin 2\pi x$ and its multiplicativity), so `script` is now earned; the numerical test is kept as a second check.
17. *Technique ids not in the registry* (nit). [[tech.study-the-nth-power-map]], [[tech.change-one-argument-at-a-time]] and [[tech.define-without-choosing]] are proposals only. Accepted. *Fixed:* each is marked as proposed where it is cited, and the paragraph "Proposed techniques" above records them; they were already recorded by the orchestrating session.

**Second attack (2026-12-05).** A second, independent agent examined the units changed after the first attack and raised twelve objections: two errors, five points marked unclear and five nits. Each was checked again by the writer, with the script where it helps. All twelve were accepted, in full or in part, and fixed; none is open.

1. *x.tech.check-well-definedness.15* (error). The answer "the factor set depends on the section" and line G said so in general, but by line D two sections give the same factor set exactly when $c$ is a homomorphism, and for some $G$ and $A$ every $c$ is one: for $\mathbb{Z}/4$ over $\lbrace 0, 2 \rbrace$ both sections give one factor set. Line G also did not follow from A to D. Accepted; the script confirms one factor set for $\mathbb{Z}/4$ over $\lbrace 0, 2 \rbrace$ and for $\mathbb{Z}/2 \times \mathbb{Z}/2$ over $\mathbb{Z}/2 \times 0$, two for $D_4$ over its centre, four for $\mathbb{Z}/6$ over $\lbrace 0, 3 \rbrace$. *Fixed:* line G now says that every function $c$ with $c(A) = e$ comes from some second section, so that all sections share a factor set exactly when every such $c$ is a homomorphism; the exercise asks for the answer for $Q_8$ over $\lbrace 1, -1 \rbrace$ (it depends, with a $c$ that is not a homomorphism) and for $\mathbb{Z}/4$ over $\lbrace 0, 2 \rbrace$ (it does not). The script asserts line G's criterion on five groups and both cases. The new line and answer were not attacked; the unit is `check=script`.
2. *x.tech.check-well-definedness.15* (unclear, classification). Lines A to D are the move's fourth form, so the move is not the wrong choice. Accepted. *Fixed:* the exercise is now counted with the move and tagged with both [[tech.check-well-definedness]] and [[tech.choose-a-section-and-measure-its-failure]]; its "how the choice could be made" says so.
3. *tech.check-well-definedness.eg-rank* (error). "Nothing about $n$ and $m$ can be read off that relation without the theory of rank for matrices" is false: $n = \operatorname{tr}(PQ) = \operatorname{tr}(QP) = m$. Accepted. *Fixed:* the sentence is deleted; the trace argument is given as one route, and $F/2F$ is presented as the route with no matrices, which carries over to free groups ([[grp.free.rank]], whose planned proofs go through the quotient by squares and through homomorphisms to $C_2$). The script asserts $\operatorname{tr}(PQ) = \operatorname{tr}(QP)$ for symbolic $2 \times 3$ and $3 \times 2$ matrices and the trace instance for the two bases of $\mathbb{Z}^2$.
4. *Worked instances, opening sentence, and eg-rank's last paragraph* (unclear). The rank instance is a definition ("the number of elements of a basis"), so "does not look like a definition at all" was wrong. Accepted. *Fixed:* both now say that the definition chooses a basis but no map is in sight, and the check compares two bases through a number defined with no choice.
5. *x.tech.check-well-definedness.04 against .08(b)* (unclear, classification). The old Exercise 4 was tagged as factoring though the move did it in one line, while 8(b), a rule on cosets coming from a homomorphism upstairs, was tagged as the move only. Accepted: for a rule $gN \mapsto f(g)$ with $f$ a homomorphism on $G$, the move's check is the statement $N \le \ker f$, so such exercises are both. *Fixed:* 8(b) now takes the homomorphism property from $A \mapsto (\det A)S$ on $GL_2(F_5)$ through [[grp.homs.quotient-universal-property]] and is tagged with [[tech.factor-through-the-quotient]] as well, still counted with the move. The old Exercise 4 is replaced by a new decoy at the same level and form: an element of prime order in $G/N$ gives one in $G$, with the question whether the element depends on the representative; it does, and nothing needs checking, because the choice is made inside a proof. The new exercise was not attacked; it is `check=script` (the $\mathbb{Z}/6$ example, and the argument on every coset of prime order of every normal subgroup of $S_4$, $D_4$, $D_6$ and $Q_8$).
6. *x.tech.check-well-definedness.05* (unclear, classification). Asking whether a parity "does not depend on the product chosen" makes the move legitimate, as in Problem 3 and Exercise 12(b). Accepted. *Fixed:* the exercise is reworded as a pure parity claim, "true or false: $r$ is a product of an odd number of reflections" (false), and its "how the choice could be made" now says that nothing is defined from a factorisation. The argument of the solution is unchanged, so the unit stays `attacked,script`.
7. *"The cue" and "Near techniques"* (unclear). Their illustrations gave away Exercises 17, 10, 5 and 15, and the decoys a reader can get wrong carried little cue wording. Accepted. *Fixed:* the first non-cue now illustrates a choice inside a proof with "every subgroup of a cyclic group is cyclic"; the membership paragraph uses "two left cosets are equal or disjoint"; the parity paragraph uses a knight's tour on a chessboard; the $\mathbb{Z}/9$ paragraph keeps its numbers but no longer states the formula for the change, which is line D of Exercise 15. Exercise 17 is reworded to ask whether the argument or its conclusion depends on the representative of the generating coset (it does not), and the new Exercise 4 asks the same kind of question; with Exercise 14 these are three decoys worded with a choice of representatives. Exercise 10 was not reworded: a "depends on the representative" wording would make it a move exercise.
8. *x.tech.check-well-definedness.09* (nit). The second question contains the first, and Problem 1 proved only that multiplication by an integer is defined. Accepted. *Fixed:* the solution now says that $\mathbb{Z}/6$ is isomorphic to the subgroup generated by $\tfrac16 + \mathbb{Z}$, so the first count follows from the second, and it gives additivity of multiplication by $k$ in one line, citing Problem 1 for definedness only. The script asserts that $\tfrac16 + \mathbb{Z}$ has order $6$.
9. *The cue, "a choice that is part of the data"* (nit). The other names of the residue $k$ are $k + jn$ for every integer $j$. Accepted. *Fixed:* the check is now $g^{k + jn} = g^k (g^n)^j = g^k$.
10. *The cue, "a definition from the whole class"* (nit). That the product of $aN$ and $bN$ is again a coset needs normality. Accepted. *Fixed:* the bullet now says this is still owed and gives $H = \lbrace e, (1\,2) \rbrace$ in $S_3$, where the product of $H$ and $(1\,3)H$ has four elements and is not a coset; the script asserts it.
11. *"What did the three share?"* (nit). "The substitution is the whole solution" contradicted the same answer's last paragraph. Accepted. *Fixed:* "the whole of the well-definedness part".
12. *"Where it lives"* (nit). The list must follow objections 2, 5 and 6, should give ids, should not list [[grp.cosets.order-in-quotient]] (the order of $gN$ involves no choice, as [[grp.order.eg-order-in-quotient]] says), and filed [[grp.extensions.commutators-depend-on-cosets]] under sections. Accepted. *Fixed:* the in-lesson list gives exercise ids, says which second technique is tagged alongside the move in 8, 12 and 15, and lists the seven other exercises by id; the order of a coset is dropped; the commutator unit is under "Quotients and cosets".

**Script.** `checks/check-well-definedness.py` runs in a few seconds and prints one line for each unit or problem it checks. It builds each finite group concretely (permutations, quaternions, $2 \times 2$ matrices over $F_3$ and $F_5$, residues) and decides by brute force, over all representatives of every class, whether a rule on representatives is well defined; it uses sympy for the identities of Exercise 2.

**Units marked `script`.** Every concrete claim in the unit is asserted: [[tech.check-well-definedness.eg-induced-map]] (the sign on $S_4$ over $A_4$ and over $V_4$); [[tech.check-well-definedness.eg-projective-line]] (the orders $48$ and $24$, the $4$ lines over $F_3$, independence of both choices for every matrix and vector, the kernel of the action on lines being the $2$ scalar matrices, and $24$ distinct permutations); [[tech.check-well-definedness.eg-transfer]] (all $8$ left transversals of $\lbrace e, (1\,2) \rbrace$ in $S_3$, for every $g$); the three false statements, including that every group of order at most $5$ has all its irredundant generating sets of one size and that a $3$-cycle changes the number of cycles by $-2$, $0$ or $2$ in $S_3, \dots, S_6$; and Exercises 1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14 and 15. For Exercise 4, the $\mathbb{Z}/6$ example is asserted, and the general argument is tested on every coset of prime order of every normal subgroup of $S_4$, $D_4$, $D_6$ and $Q_8$, with every representative. For Exercise 2, (b) and (c) are asserted exactly and (a) and (d) symbolically with sympy, as in objection 16. For Exercise 5, the script lists every product of at most $6$ reflections in $D_6$ and finds $r$ only among the products of an even number. For Exercise 6, it confirms that $D_3$ has no homomorphism to $\lbrace 1, -1 \rbrace$ with $r \mapsto -1$, and that $D_4$ and $D_6$ have one with $r \mapsto -1$ and $s \mapsto 1$. For Exercise 7, (a) is a general statement and the script tests it on every subset $X$ of a $5$-element set, every permutation fixing the rest and every pair of labellings; (b) is asserted. For Exercise 8, the script also asserts that $\det(\lambda I) = \lambda^2$ is a square for every $\lambda$. For Exercise 15, line D is asserted for all $8 \times 8$ pairs of sections of $Q_8$ over $\lbrace 1, -1 \rbrace$ and of $D_4$ over $\lbrace e, r^2 \rbrace$; line G's criterion (one factor set exactly when every $c$ is a homomorphism) on $Q_8$, $D_4$, $\mathbb{Z}/4$, $\mathbb{Z}/6$ and $\mathbb{Z}/2 \times \mathbb{Z}/2$; the two sections of $\mathbb{Z}/4$ over $\lbrace 0, 2 \rbrace$ and their common value $2$; and the witnesses against lines E and F. The three opening problems and the computations under "Near techniques" are not units; their concrete claims are asserted as well (Problem 1 for every rational $q$ with denominator at most $6$ and numerator between $-12$ and $12$, on a grid of representatives; Problem 2 in $D_4$, $Q_8$, $S_3$ and $D_6$, and the three commutators of $S_3$; Problem 3's lemma in $S_2, \dots, S_6$ and the parity formula for every product of at most $5$ transpositions in $S_4$; the homomorphism $GL_2(F_3) \to \operatorname{Sym}(P)$; that two left cosets are equal or disjoint, for every subgroup of $S_4$ and $Q_8$; and, under "The cue", the four-element product of $H$ and $(1\,3)H$ in $S_3$).

**Units not marked `script` for which the script checks instances only.** [[tech.check-well-definedness.eg-coset-product]]: for every subgroup of $S_3$, $S_4$, $D_4$, $D_6$ and $Q_8$, the product of cosets is well defined exactly when the subgroup is normal. [[tech.check-well-definedness.eg-rank]]: the basis $(2, 1), (1, 1)$ of $\mathbb{Z}^2$, the $4$ classes of $\mathbb{Z}^2/2\mathbb{Z}^2$, the identity $\operatorname{tr}(PQ) = \operatorname{tr}(QP)$ for symbolic $2 \times 3$ and $3 \times 2$ matrices, and the trace route for the two bases of $\mathbb{Z}^2$. Exercise 3: $gH \mapsto Hg^{-1}$ for every subgroup of $S_4$. Exercise 9: that $\tfrac16 + \mathbb{Z}$ has order $6$, the divisibility step on the finite subgroup $\tfrac{1}{36}\mathbb{Z}/\mathbb{Z}$, the fact that $m$ kills a cyclic group of order $m$, and the surjectivity of multiplication by a few integers on finite pieces. Exercise 10: every subgroup of $S_4$, $Q_8$ and $D_4$. Exercise 16: $S_3$ on $\lbrace 1, 2, 3 \rbrace$ (including the two different normalisers) and $S_4$ on $2$-element subsets.

**Not checked by the script.** Exercise 17, a general argument with no concrete claim.
