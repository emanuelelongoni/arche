---
id: lesson.tech.fibres-are-cosets
title: The fibres are cosets
technique: tech.fibres-are-cosets
state: draft
near:
  - tech.partition-and-compare-sizes
  - tech.identify-a-quotient-by-a-surjection
  - tech.compute-order-by-orbit-and-stabiliser
checks:
  scripts: [checks/fibres-are-cosets.py]
  attack: {date: 2026-12-05, objections: 20, open: 0}
---

# The fibres are cosets

Notation used throughout. The *fibre* of a map $f \colon G \to Y$ over a point $y$ of $Y$ is the set $f^{-1}(y) = \lbrace g \in G : f(g) = y \rbrace$; it is empty when $y$ is not a value of $f$. Permutations compose right to left: $(\sigma\tau)(i) = \sigma(\tau(i))$. For $n \ge 3$, $D_n$ is the group of the $2n$ symmetries of a regular $n$-gon; $r$ is the rotation through one $n$-th of a turn and $s$ is a reflection, so that $s r s = r^{-1}$, and the elements are $r^k$ and $r^k s$ for $0 \le k < n$. $\mathbb{F}_p$ is the field with $p$ elements and $\mathbb{F}_p^\times$ its group of non-zero elements under multiplication. When a group $G$ acts on a set $X$, $G_x$ is the stabiliser of the point $x$ and $G \cdot x$ its orbit.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.linear.order-of-sl]]). How many $2 \times 2$ matrices with entries in $\mathbb{F}_5$ have determinant $3$?

<details>
<summary>Solution</summary>

There are $120$.

A matrix of determinant $3$ is invertible, so the matrices asked for lie in $GL_2(\mathbb{F}_5)$, which has $(5^2 - 1)(5^2 - 5) = 24 \times 20 = 480$ elements ([[grp.linear.order-of-gl]]). The determinant is a homomorphism $\det \colon GL_2(\mathbb{F}_5) \to \mathbb{F}_5^\times$, because $\det(AB) = \det A \det B$, and the matrices asked for are its fibre over $3$. Its kernel is $SL_2(\mathbb{F}_5)$.

Two matrices $A$ and $B$ have the same determinant exactly when $\det(A^{-1}B) = (\det A)^{-1}\det B = 1$, that is, when $A^{-1}B \in SL_2(\mathbb{F}_5)$, that is, when $B$ lies in the coset $A \cdot SL_2(\mathbb{F}_5)$. So each non-empty fibre of $\det$ is a coset of $SL_2(\mathbb{F}_5)$, and all of them have the same size. Every value is taken: the diagonal matrix with diagonal entries $d$ and $1$ has determinant $d$. So the $480$ matrices fall into $4$ fibres of equal size, and each has $480 / 4 = 120$ elements. The matrices of determinant $3$ are exactly the products $DS$ with $D$ the diagonal matrix with entries $3, 1$ and $S \in SL_2(\mathbb{F}_5)$.

Only one matrix of determinant $3$ had to be written down.

</details>

**Problem 2** (from [[grp.permutations.conjugacy-is-cycle-type]]). Let $c$ be the $7$-cycle $(0\,1\,2\,3\,4\,5\,6)$, a permutation of the set $\lbrace 0, 1, \dots, 6 \rbrace$. Find every permutation $\sigma$ of this set with $\sigma c \sigma^{-1} = c^2$.

<details>
<summary>Solution</summary>

They are the seven maps $x \mapsto 2x + b \pmod 7$, for $b = 0, 1, \dots, 6$.

The group $S$ of all permutations of the seven points acts on itself by conjugation, $\sigma \cdot x = \sigma x \sigma^{-1}$, and the permutations asked for are the elements of $S$ that carry $c$ to $c^2$. If $\tau$ is one of them, then $\sigma$ is another exactly when $\sigma c \sigma^{-1} = \tau c \tau^{-1}$, that is, $(\tau^{-1}\sigma) c (\tau^{-1}\sigma)^{-1} = c$, that is, when $\tau^{-1}\sigma$ lies in the centraliser $C_S(c)$. So the answer is the left coset $\tau\, C_S(c)$, and two things are needed: one solution $\tau$, and the centraliser.

*One solution.* Read the points as integers modulo $7$. Then $c$ is the map $x \mapsto x + 1$ and $c^2$ is $x \mapsto x + 2$, and $\sigma c \sigma^{-1} = c^2$ says $\sigma c = c^2 \sigma$, that is, $\sigma(x + 1) = \sigma(x) + 2$ for every $x$. The map $\tau(x) = 2x$ satisfies this, and it is a permutation because $2$ is invertible modulo $7$ ($2 \times 4 = 8 \equiv 1$).

*The centraliser.* The orbit of $c$ under conjugation is its conjugacy class, the set of all $7$-cycles ([[grp.permutations.conjugacy-is-cycle-type]]). A $7$-cycle can be written $(0\,a_1\,a_2\,\dots\,a_6)$ in exactly one way, with $a_1, \dots, a_6$ an arrangement of $1, \dots, 6$, so there are $6! = 720$ of them. By [[grp.actions.orbit-stabiliser]], $|C_S(c)| = 7!/720 = 7$. The subgroup $\langle c \rangle$ has $7$ elements and lies in $C_S(c)$, so $C_S(c) = \langle c \rangle$.

*All solutions.* They are $\tau c^k$ for $k = 0, \dots, 6$, that is, $x \mapsto 2(x + k) = 2x + 2k$. As $k$ runs through the residues modulo $7$, so does $2k$. So the solutions are the seven maps $x \mapsto 2x + b$.

</details>

**Problem 3** (from [[grp.foundations.units-mod-n]]). Find every integer $x$ with $0 \le x \le 34$ and $x^2 \equiv 4 \pmod{35}$.

<details>
<summary>Solution</summary>

They are $2$, $12$, $23$ and $33$.

Such an $x$ is coprime to $35$: if $5$ divided $x$, it would divide $x^2$ and $x^2 - 4$, hence $4$; and the same for $7$. So $x$ lies in the group $U$ of residues modulo $35$ coprime to $35$, under multiplication. $U$ is abelian, so the squaring map $q(x) = x^2$ is a homomorphism from $U$ to itself: $(xy)^2 = x^2 y^2$. The residues asked for form the fibre of $q$ over $4 = q(2)$, which is the coset $2K$ of the kernel $K = \lbrace x \in U : x^2 \equiv 1 \rbrace$ ([[grp.homs.fibres-of-homomorphism]]).

*The kernel.* $x^2 \equiv 1 \pmod{35}$ means that $5$ and $7$ both divide $(x - 1)(x + 1)$, and since they are primes, that $x \equiv \pm 1 \pmod 5$ and $x \equiv \pm 1 \pmod 7$. The $x$ from $0$ to $34$ with $x \equiv 1$ or $6 \pmod 7$ are $1, 6, 8, 13, 15, 20, 22, 27, 29, 34$, and of these the ones with $x \equiv 1$ or $4 \pmod 5$ are $1, 6, 29, 34$. So $K = \lbrace 1, 6, 29, 34 \rbrace$.

*The fibre.* $2K = \lbrace 2, 12, 58, 68 \rbrace = \lbrace 2, 12, 23, 33 \rbrace$ modulo $35$. As a check, $12^2 = 144 = 4 \times 35 + 4$.

The same reasoning gives more. Every non-empty fibre of $q$ has $|K| = 4$ elements and $|U| = 24$, so exactly $24/4 = 6$ residues coprime to $35$ are squares, and each has exactly four square roots.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

Each problem was about a map out of a group that is not injective (the determinant, $\sigma \mapsto \sigma c \sigma^{-1}$, squaring), and asked which elements, or how many, the map sends to one given value. Each solution found a subgroup ($SL_2(\mathbb{F}_5)$, the centraliser $\langle c \rangle$, the kernel $K$) such that two elements have the same value exactly when they differ by an element of that subgroup. So each fibre is a coset of the subgroup. In Problem 1 that gave the size of the fibre without listing it: equal fibres, a known total, a known number of values. In Problems 2 and 3 it gave the whole fibre from one member of it: one guessed solution, multiplied by the subgroup.

In no problem was the whole fibre searched for directly.

</details>

## The move

There are two forms, one for homomorphisms and one for actions.

- **A homomorphism.** Let $f \colon G \to H$ be a homomorphism with kernel $N$. For $a, b \in G$, $f(a) = f(b)$ exactly when $f(a^{-1} b) = e$, that is, when $a^{-1} b \in N$. So the fibre of $f$ over $f(a)$ is the coset $aN$, which is also $Na$ because $N$ is normal ([[grp.homs.fibres-of-homomorphism]]).
- **An action.** Let $G$ act on $X$ and let $x \in X$. For $g, h \in G$, $g \cdot x = h \cdot x$ exactly when $h^{-1} g \cdot x = x$, that is, when $h^{-1} g \in G_x$. So if $h \cdot x = y$, the set of elements carrying $x$ to $y$ is the left coset $h G_x$ ([[grp.actions.transporter-is-coset]]). It is empty when $y$ is not in the orbit of $x$.

**What it gives.** Three things, of which a problem may need any one.

1. *Which elements.* To list a fibre, find one element of it and multiply by the subgroup.
2. *How many.* All the non-empty fibres have the same size, $|N|$ or $|G_x|$. For a finite group, $|G| = |N| \cdot |\operatorname{im} f|$ and $|G| = |G_x| \cdot |G \cdot x|$, so any one of the three numbers is found from the other two.
3. *A bijection.* The rule $aN \mapsto f(a)$, or $hG_x \mapsto h \cdot x$, is well defined and injective from the cosets to the image. This is the content of [[grp.homs.first-isomorphism]] and of [[grp.actions.orbit-stabiliser]].

**What you need.** A map out of a group that is a homomorphism, or the map $g \mapsto g \cdot x$ of an action. Many maps that are neither become one of them after a small change: composed with a bijection (the fifth worked instance below), or recognised as the orbit map of an action of the group it is defined on (the fourth: $H \times K$ acting on $G$ by $(h, k) \cdot g = h g k^{-1}$, with orbit map at $e$).

**What it does not give.** Whether a fibre is empty: the move describes a fibre once one element of it is known, so the image has to be found separately. And in the action form the side matters: the set of elements carrying $x$ to $y$ is a left coset of $G_x$, and a right coset of $G_y$, and in general not of $G_x$.

## The cue

Reach for the move when a map out of a group is not injective and the question is which elements, or how many, the map sends to a value. It appears under several names:

- **the solutions of an equation** $f(x) = b$ with $f$ a homomorphism: $x^n = b$ in an abelian group, $ax = b$ in $\mathbb{Z}/n$, a system of linear equations, $\det A = d$;
- **the elements that carry one thing to another**: that conjugate $x$ to $y$, that move a point, a line or a subset to another;
- **the matrices, permutations or words that represent one element** of a quotient or of an image;
- **the size of an image or of an orbit**, when the kernel or the stabiliser is the easier thing to find, or the reverse;
- **"one solution has been found; find them all"**, as in linear algebra, where the general solution is a particular one plus the solutions of the homogeneous system.

What looks like the cue and is not:

- **A map that is not a homomorphism and not an orbit map**: squaring or cubing in a group that is not abelian, the trace of a matrix, the number of fixed points. Its fibres can have different sizes ([[tech.fibres-are-cosets.false-squaring-has-equal-fibres]]). Check the map first, or find the action it comes from.
- **Only a divisibility is wanted, and no map out of the group is in sight**: [[tech.partition-and-compare-sizes]].
- **The order of a group of symmetries is wanted**, and a transitive action with an easy stabiliser is at hand. Quoting [[grp.actions.orbit-stabiliser]] and multiplying is enough: [[tech.compute-order-by-orbit-and-stabiliser]]. The move is underneath it, and need not be redone.
- **An isomorphism with a quotient is wanted**: [[tech.identify-a-quotient-by-a-surjection]]. The move gives sizes and lists; it says nothing about the group structure of the quotient.
- **A sum of sizes that differ**, such as the fixed points of all the elements or the sizes of all the classes: there is no single map whose fibres are being counted, and [[tech.count-two-ways]] or [[tech.count-orbits-by-averaging]] is the tool.

## Worked instances

The five instances are in order of increasing disguise. In the first the map is a named homomorphism. In the last the map is neither a homomorphism nor an orbit map until it is taken apart.

<!-- unit: kind=example id=tech.fibres-are-cosets.eg-sign-halves-the-symmetric-group check=attacked -->
**Half the permutations are even.** *Serves* [[grp.permutations.alternating-group]] and [[grp.homs.order-of-image]].

*For $n \ge 2$, $|A_n| = n!/2$, and the odd permutations are exactly the products $(1\,2)\sigma$ with $\sigma \in A_n$.*

The sign $\varepsilon \colon S_n \to \lbrace 1, -1 \rbrace$ is a homomorphism ([[grp.permutations.sign]]) with kernel $A_n$, and it is onto because $\varepsilon((1\,2)) = -1$. By the move its two fibres are cosets of $A_n$: the fibre over $1$ is $A_n$, and the fibre over $-1$ is $(1\,2) A_n$, since $(1\,2)$ lies in it. The two fibres have the same size and together make up $S_n$, so each has $n!/2$ elements.

In $S_3$: $A_3 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, and $(1\,2)(1\,2\,3) = (2\,3)$ and $(1\,2)(1\,3\,2) = (1\,3)$, so $(1\,2)A_3 = \lbrace (1\,2), (2\,3), (1\,3) \rbrace$, the three odd permutations.

Here the move is the whole argument. Nothing about the sign was used beyond its being a homomorphism onto a group of order $2$.

<!-- unit: kind=example id=tech.fibres-are-cosets.eg-matrices-behind-a-projective-group check=attacked,script -->
**How many matrices stand for one projective transformation.** *Serves* [[grp.linear.projective-groups]].

*Each element of $PGL_2(\mathbb{F}_7)$ is the image of exactly $6$ invertible matrices under $GL_2(\mathbb{F}_7) \to PGL_2(\mathbb{F}_7)$, and each element of $PSL_2(\mathbb{F}_7)$ is the image of exactly $2$ matrices of $SL_2(\mathbb{F}_7)$ under $SL_2(\mathbb{F}_7) \to PSL_2(\mathbb{F}_7)$. So $|PGL_2(\mathbb{F}_7)| = 336$ and $|PSL_2(\mathbb{F}_7)| = 168$.*

The quotient map $\pi \colon GL_2(\mathbb{F}_7) \to PGL_2(\mathbb{F}_7)$ is a surjective homomorphism whose kernel is the centre, the $6$ scalar matrices $aI$ with $a \in \mathbb{F}_7^\times$ ([[grp.linear.centre-of-gl]]). By the move the fibre over $\pi(A)$ is the coset $A \cdot Z$, that is, the six matrices $aA$. Since $|GL_2(\mathbb{F}_7)| = (49 - 1)(49 - 7) = 2016$, there are $2016/6 = 336$ fibres.

For the special linear group, $|SL_2(\mathbb{F}_7)| = 2016/6 = 336$, because the fibres of $\det$ are the $6$ cosets of $SL_2(\mathbb{F}_7)$, as in Problem 1. The centre of $SL_2(\mathbb{F}_7)$ consists of the scalar matrices $aI$ of determinant $a^2 = 1$ ([[grp.linear.centre-of-gl]], the part on the centre of $SL_n$); in a field $a^2 = 1$ means $(a - 1)(a + 1) = 0$, so $a = \pm 1$, and the centre is $\lbrace I, -I \rbrace$. The quotient map $SL_2(\mathbb{F}_7) \to PSL_2(\mathbb{F}_7)$ has fibres $\lbrace A, -A \rbrace$, so $|PSL_2(\mathbb{F}_7)| = 336/2 = 168$.

The disguise is slight: an element of a quotient group is a coset by definition. The work lies in naming the kernel.

<!-- unit: kind=example id=tech.fibres-are-cosets.eg-three-pairings check=attacked,script -->
**The three ways to split four things into two pairs.** *Serves* [[grp.actions.transitive-is-coset-action]] and [[grp.actions.orbit-stabiliser]].

There are three ways to split $\lbrace 1, 2, 3, 4 \rbrace$ into two pairs: $P_1 = \lbrace\lbrace 1, 2 \rbrace, \lbrace 3, 4 \rbrace\rbrace$, $P_2 = \lbrace\lbrace 1, 3 \rbrace, \lbrace 2, 4 \rbrace\rbrace$ and $P_3 = \lbrace\lbrace 1, 4 \rbrace, \lbrace 2, 3 \rbrace\rbrace$. The group $S_4$ permutes them: $g$ sends a split into the pairs $\lbrace a, b \rbrace, \lbrace c, d \rbrace$ to the split into $\lbrace g(a), g(b) \rbrace, \lbrace g(c), g(d) \rbrace$.

*The orbit map.* The stabiliser $D$ of $P_1$ consists of the permutations that send the pair $\lbrace 1, 2 \rbrace$ to itself or to $\lbrace 3, 4 \rbrace$:

$$D = \lbrace e,\ (1\,2),\ (3\,4),\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3),\ (1\,3\,2\,4),\ (1\,4\,2\,3) \rbrace .$$

The transposition $(2\,3)$ sends $P_1$ to $P_2$, so by the move the permutations sending $P_1$ to $P_2$ are the eight elements of $(2\,3)D$; in the same way $(2\,4)$ sends $P_1$ to $P_3$, and eight permutations do so. That accounts for all $24$ elements, so the action is transitive, and the rule $gD \mapsto g \cdot P_1$ is a bijection from the three left cosets of $D$ to the three splits. It respects the action, $h \cdot (gD) = (hg)D \mapsto hg \cdot P_1$: this is [[grp.actions.transitive-is-coset-action]] for this action.

*The homomorphism.* The action is a homomorphism $\rho$ from $S_4$ to the group of permutations of $\lbrace P_1, P_2, P_3 \rbrace$, a copy of $S_3$. Its kernel is the set of permutations fixing all three splits, the intersection of the three stabilisers, which is $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. By the move every non-empty fibre of $\rho$ has $4$ elements, so the image has $24/4 = 6$ elements: $\rho$ is onto. The six fibres are the six cosets of $V$.

The move was used twice, once on an orbit map and once on a homomorphism, with two different subgroups.

<!-- unit: kind=example id=tech.fibres-are-cosets.eg-a-product-set-in-a4 check=attacked,script -->
**The product of two subgroups.** *Serves* [[grp.cosets.product-formula]] and [[grp.cosets.product-fibres]].

Let $H$ and $K$ be subgroups of a group $G$. The map $(h, k) \mapsto hk^{-1}$ from $H \times K$ to $G$ is not in general a homomorphism (it is one when $G$ is abelian), but it is always an orbit map. The direct product $H \times K$ acts on $G$ by $(h, k) \cdot g = h g k^{-1}$: the identity $(e, e)$ fixes every $g$, and $(h, k) \cdot ((h', k') \cdot g) = h h' g k'^{-1} k^{-1} = (hh', kk') \cdot g$. The orbit of $e$ is the set of all $hk^{-1}$, which is $HK$ because $k^{-1}$ runs through $K$ as $k$ does. The stabiliser of $e$ is the set of pairs with $hk^{-1} = e$, that is, $h = k \in H \cap K$:

$$(H \times K)_e = \lbrace (x, x) : x \in H \cap K \rbrace .$$

By the move, the pairs $(h, k)$ with $hk^{-1} = h_0 k_0^{-1}$ form the coset $(h_0, k_0)(H \times K)_e$, that is, the pairs $(h_0 x, k_0 x)$ with $x \in H \cap K$. So every element of $HK$ is hit by exactly $|H \cap K|$ pairs, and for finite $H$ and $K$

$$|H| \cdot |K| = |HK| \cdot |H \cap K| .$$

*In $A_4$.* Take $H = \langle (1\,2\,3) \rangle$ and $K = \langle (1\,2\,4) \rangle$, each of order $3$. Their intersection is a subgroup of both, so it has order $1$ or $3$; it is not $K$, because $(1\,2\,4) \in K$ moves $4$ and no element of $H$ does. So $H \cap K = \lbrace e \rbrace$, and the nine products $hk$ are all different. Since $9$ does not divide $12$, the set $HK$ is not a subgroup of $A_4$ ([[grp.cosets.lagrange]]). The subgroup generated by $H$ and $K$ contains the nine elements of $HK$, so its order is at least $9$; it also divides $12$, so it is $12$, and the subgroup is $A_4$.

The disguise: the pairs of $H \times K$ are not elements of $G$, and the map into $G$ need not respect any multiplication. The move applies once an action is found whose orbit map it is. [[tech.count-two-ways]] reaches the same formula by sorting the pairs by their product; the move describes each fibre outright.

<!-- unit: kind=example id=tech.fibres-are-cosets.eg-commutators-with-a-fixed-element check=attacked -->
**Commutators with one fixed element.** *Serves* [[grp.cosets.class-size-is-index]].

*Let $G$ be a finite group and $g \in G$. The map $\kappa(x) = x g x^{-1} g^{-1}$ takes exactly $[G : C_G(g)]$ values, each exactly $|C_G(g)|$ times. Its values are the elements $y g^{-1}$ with $y$ in the conjugacy class of $g$.*

Nothing about $\kappa$ looks like a homomorphism: $\kappa(e) = e$, but $\kappa(xy)$ is not $\kappa(x)\kappa(y)$ in general. Take it apart: $\kappa(x)$ is $x g x^{-1}$, the image of $g$ under conjugation by $x$, followed by right multiplication by $g^{-1}$. Right multiplication by $g^{-1}$ is injective, so $\kappa(x) = \kappa(x')$ exactly when $x g x^{-1} = x' g x'^{-1}$. So the fibres of $\kappa$ are the fibres of the orbit map $x \mapsto x g x^{-1}$ of the conjugation action, and by the move these are the left cosets of the stabiliser, which is the centraliser $C_G(g)$. There are $[G : C_G(g)]$ of them, each of size $|C_G(g)|$, and the values of $\kappa$ are the conjugates of $g$ multiplied on the right by $g^{-1}$.

*In $S_4$, with $g = (1\,2)$.* The conjugates of $(1\,2)$ are the six transpositions, so $C_{S_4}((1\,2))$ has $24/6 = 4$ elements; they are $e$, $(1\,2)$, $(3\,4)$ and $(1\,2)(3\,4)$. The six values $\tau (1\,2)$, for $\tau$ a transposition, are

$$e, \quad (3\,4)(1\,2) = (1\,2)(3\,4), \quad (1\,3)(1\,2) = (1\,2\,3), \quad (1\,4)(1\,2) = (1\,2\,4), \quad (2\,3)(1\,2) = (1\,3\,2), \quad (2\,4)(1\,2) = (1\,4\,2),$$

and each is taken by exactly $4$ of the $24$ elements $x$.

The disguise is that no subgroup appears in the definition of $\kappa$. It appears once $\kappa$ is written as an orbit map followed by a bijection.

## Where it fails

<!-- unit: kind=false-statement id=tech.fibres-are-cosets.false-squaring-has-equal-fibres check=attacked,script -->
**False: "squaring takes each of its values equally often."**

*The claim.* In every finite group $G$, the map $x \mapsto x^2$ takes each of its values the same number of times.

*Why it is tempting.* In an abelian group squaring is a homomorphism, and the move applies: each square has exactly as many square roots as $e$ has, as in Problem 3.

*A witness.* $G = S_3$. The identity and the three transpositions square to $e$; $(1\,2\,3)^2 = (1\,3\,2)$ and $(1\,3\,2)^2 = (1\,2\,3)$. So the value $e$ is taken $4$ times and the values $(1\,3\,2)$ and $(1\,2\,3)$ once each. No smaller witness exists: every group of order less than $6$ is abelian, and then squaring is a homomorphism.

*The step that breaks.* The move needs $x^2 = y^2$ to say something about $x^{-1}y$. In an abelian group $x^2 = y^2$ gives $(x^{-1}y)^2 = e$. Here $x = (1\,2)$ and $y = (1\,3)$ have $x^2 = y^2 = e$, but $x^{-1}y = (1\,2)(1\,3) = (1\,3\,2)$ has order $3$. The set of elements that square to $e$, which has $4$ elements, is not a subgroup of $S_3$ at all.

<!-- unit: kind=false-statement id=tech.fibres-are-cosets.false-a-right-coset-of-the-stabiliser check=attacked,script -->
**False: "the elements carrying $x$ to $y$ form a right coset of $G_x$."**

*The claim.* Let $G$ act on $X$, let $x \in X$ and let $h \cdot x = y$. Then $\lbrace g \in G : g \cdot x = y \rbrace = G_x h$.

*Why it is tempting.* In the homomorphism form the side does not matter, because a kernel is normal and $aN = Na$. And in an abelian group every left coset is a right coset.

*A witness.* $S_3$ acting on $\lbrace 1, 2, 3 \rbrace$, with $x = 1$, $y = 2$ and $h = (1\,2)$. The stabiliser is $G_1 = \lbrace e, (2\,3) \rbrace$. The permutations sending $1$ to $2$ are $(1\,2)$ and $(1\,2\,3)$. But $G_1 h = \lbrace (1\,2), (2\,3)(1\,2) \rbrace = \lbrace (1\,2), (1\,3\,2) \rbrace$, and $(1\,3\,2)$ sends $1$ to $3$. In fact the set $\lbrace (1\,2), (1\,2\,3) \rbrace$ is not a right coset of $G_1$ at all. No smaller witness exists, since in an abelian group left and right cosets agree, and $S_3$ is the smallest group that is not abelian.

*The step that breaks.* The condition $g \cdot x = h \cdot x$ becomes $h^{-1} g \in G_x$, which says $g \in h G_x$; it does not say $g h^{-1} \in G_x$. The set is a right coset, but of the other stabiliser: $g \cdot x = y$ exactly when $g h^{-1}$ fixes $y$, so the set is $G_y h$. In the witness $G_2 = \lbrace e, (1\,3) \rbrace$ and $G_2 (1\,2) = \lbrace (1\,2), (1\,2\,3) \rbrace$, as it should be. The equation $h G_x = G_y h$ is the statement that stabilisers along an orbit are conjugate ([[grp.actions.stabilisers-conjugate]]).

<!-- unit: kind=false-statement id=tech.fibres-are-cosets.false-every-fibre-is-non-empty check=attacked,script -->
**False: "every equation $x^n = a$ has as many solutions as $x^n = e$."**

*The claim.* Let $A$ be a finite abelian group and $n \ge 1$. Then for every $a \in A$, the equation $x^n = a$ has exactly as many solutions in $A$ as the equation $x^n = e$.

*Why it is tempting.* It looks like the move applied to the homomorphism $x \mapsto x^n$, whose kernel is the set of solutions of $x^n = e$.

*A witness.* $A = C_2 = \lbrace e, a \rbrace$ and $n = 2$. The equation $x^2 = e$ has two solutions, and $x^2 = a$ has none. This is the smallest witness: in the trivial group the claim holds.

*The step that breaks.* The move speaks of non-empty fibres. A fibre is a coset $bN$ only once it is known to contain some $b$; over a point outside the image the fibre is empty. The values of $x \mapsto x^n$ are $|A| / |\lbrace x : x^n = e \rbrace|$ in number, so in a finite abelian group either every equation $x^n = a$ has exactly one solution (when $x \mapsto x^n$ is injective, hence onto), or some equation $x^n = a$ has none.

## Near techniques

**[[tech.partition-and-compare-sizes]].** Both prove $|A_n| = n!/2$. Partitioning: the even and the odd permutations split $S_n$ into two pieces, and $\sigma \mapsto (1\,2)\sigma$ is a bijection from one to the other, so they have the same size. The move: the sign is a homomorphism onto $\lbrace 1, -1 \rbrace$ with kernel $A_n$ (the first worked instance). On this problem the two give the same thing, since $\sigma \mapsto (1\,2)\sigma$ carries $A_n$ onto the coset $(1\,2)A_n$; they separate on the next problem. The partition also works where no map out of the group is in sight. Problem: show that in a finite group the number of elements of prime order $p$ is a multiple of $p - 1$. Sort these elements by the subgroup of order $p$ that each generates. A subgroup of order $p$ is cyclic and contains exactly $p - 1$ elements of order $p$, and two different subgroups of order $p$ meet only in $e$, since their intersection is a subgroup of each and so has order $1$ or $p$ ([[grp.cosets.lagrange]]). So the pieces have $p - 1$ elements each. Here each piece is counted directly; the bijections of the partition technique are there too, since for elements $x$ and $y$ of order $p$ the rule $x^k \mapsto y^k$, $1 \le k < p$, carries the piece of $\langle x \rangle$ onto the piece of $\langle y \rangle$. For $p \ge 3$ no piece is a fibre of a homomorphism or of an orbit map out of $G$, because such fibres are cosets and a piece is not. If a set $X$ were a left coset $xL$ of a subgroup $L$, then $X^{-1}X = \lbrace a^{-1}b : a, b \in X \rbrace$ would be $L^{-1}x^{-1}xL = L$, with $|X|$ elements; if it were a right coset $Lx$, then $XX^{-1}$ would be $L$. For the piece $X = \langle x \rangle \setminus \lbrace e \rbrace$ of a subgroup of order $p$, both $X^{-1}X$ and $XX^{-1}$ consist of the powers $x^{j - i}$ with $1 \le i, j \le p - 1$. The exponents $j - i$ run through the $2p - 3$ consecutive integers from $-(p - 2)$ to $p - 2$, and these cover every residue modulo $p$ once $2p - 3 \ge p$, that is, once $p \ge 3$; so $X^{-1}X$ and $XX^{-1}$ are all of $\langle x \rangle$, with $p$ elements, not $p - 1$. (For $p = 2$ each piece is a single element, a coset of $\lbrace e \rbrace$.) In $S_5$, with $c = (1\,2\,3\,4\,5)$, the piece $X = \lbrace c, c^2, c^3, c^4 \rbrace$ of $\langle c \rangle$ has $X^{-1}X = XX^{-1} = \langle c \rangle$, with $5$ elements, not $4$. (In $S_5$ there are $24$ elements of order $5$ and $20$ of order $3$, multiples of $4$ and of $2$.)

**[[tech.identify-a-quotient-by-a-surjection]].** Both start from the determinant $GL_2(\mathbb{F}_5) \to \mathbb{F}_5^\times$, a surjective homomorphism with kernel $SL_2(\mathbb{F}_5)$. The quotient technique concludes that $GL_2(\mathbb{F}_5)/SL_2(\mathbb{F}_5)$ is isomorphic to $\mathbb{F}_5^\times$, a cyclic group of order $4$: a statement about group structure. The move concludes that each of the four values is the determinant of exactly $120$ matrices, which are $D \cdot SL_2(\mathbb{F}_5)$ for any one of them (Problem 1): a statement about sizes and lists. The same three facts (a homomorphism, onto, this kernel) feed both. They separate in both directions. To show that $\mathbb{C}^\times / S^1$ is isomorphic to the positive reals under multiplication, take $z \mapsto |z|$; the fibres are circles, and nothing is to be counted. And in Problem 2 the move works where there is no quotient group to identify: the map $\sigma \mapsto \sigma c \sigma^{-1}$ lands in a conjugacy class, which is only a set, and its fibres are the cosets of $\langle c \rangle$, which is not normal in $S_7$: conjugating $c$ by $(0\,1)$ gives $(1\,0\,2\,3\,4\,5\,6)$, which sends $1$ to $0$ and $0$ to $2$, while each power of $c$ is a map $x \mapsto x + k$ and would add the same $k$ to both. In fact $\langle c \rangle$ has $120$ conjugates. A subgroup of order $7$ in $S_7$ is generated by an element of order $7$, which is a $7$-cycle (the order of a permutation is the least common multiple of its cycle lengths; for the prime $7$ to be that multiple, some length must be divisible by $7$, and the lengths are at most $7$), and all $7$-cycles are conjugate ([[grp.permutations.conjugacy-is-cycle-type]]), so every subgroup of order $7$ is conjugate to $\langle c \rangle$; there are $720$ seven-cycles and each such subgroup contains six of them, so there are $120$ such subgroups.

**[[tech.compute-order-by-orbit-and-stabiliser]].** Both work on the group $T$ of rotations of a regular tetrahedron with vertices $1, 2, 3, 4$. To find $|T|$: $T$ acts transitively on the four vertices, and the rotations fixing vertex $1$ are the rotations about the line through vertex $1$ and the centre of the opposite face that carry that face to itself, three of them; so $|T| = 4 \times 3 = 12$. That technique quotes [[grp.actions.orbit-stabiliser]] and multiplies. The move answers a finer question: the rotations carrying vertex $1$ to vertex $2$ are $h T_1$ for any one such rotation $h$, so there are exactly three of them, found from one. (As permutations of the vertices the rotations are the even permutations ([[grp.actions.tetrahedron-is-a4]]), and the three sending $1$ to $2$ are $(1\,2)(3\,4)$, $(1\,2\,3)$ and $(1\,2\,4)$.) The two separate where no transitive action is in view: in Problems 1 and 3 the map is a homomorphism and the order of the group is known; in Problem 1 the move runs from $|G|$ and the size of the image to the size of a fibre ($480/4 = 120$), and in Problem 3 from $|G|$ and the size of the kernel to the size of the image ($24/4 = 6$ squares). In the other direction, when only the order of a group of symmetries is asked, quoting the theorem is all that is needed.

## Choose the technique

Sixteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** In the additive group $\mathbb{Z}/24$, find every $x$ with $9x = 6$, and every $x$ with $9x = 5$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The map $x \mapsto 9x$ is a homomorphism from $\mathbb{Z}/24$ to itself, and each question asks for one of its fibres. So find the kernel and one solution, or show that the value is not in the image.

**Answer.** $9x = 6$ for $x = 6, 14, 22$; $9x = 5$ for no $x$.

The map $m(x) = 9x$ is a homomorphism, since $9(x + y) = 9x + 9y$. Its kernel: $24$ divides $9x$ exactly when $8$ divides $3x$, that is, when $8$ divides $x$; so $\ker m = \lbrace 0, 8, 16 \rbrace$. One solution of $9x = 6$ is $x = 6$, since $54 = 2 \times 24 + 6$. By the move the solutions are $6 + \ker m = \lbrace 6, 14, 22 \rbrace$.

For $9x = 5$: the residue of $9x$ modulo $24$ is $9x - 24t$ for an integer $t$, a multiple of $3$, and $5$ is not. So $5$ is not in the image, and the fibre over it is empty. The image consists of the $24/3 = 8$ multiples of $3$, each hit exactly three times.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** [[grp.homs.homs-between-cyclic]]; [[grp.homs.fibres-of-homomorphism]]; Problem 3 above, in a multiplicative group.

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** In the dihedral group $D_5$, find every element $g$ with $g s g^{-1} = rs$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The question asks for all the elements that conjugate one given element to another: a fibre of the orbit map $g \mapsto g s g^{-1}$ of the conjugation action. Find one such $g$ and multiply it by the centraliser of $s$.

**Answer.** $g = r^3$ and $g = r^3 s$.

From $s r s = r^{-1}$ follows $s r^k = r^{-k} s$ for every $k$. *One solution.* For a rotation, $r^k s r^{-k} = r^k r^k s = r^{2k} s$, which is $rs$ exactly when $2k \equiv 1 \pmod 5$, that is, $k = 3$. *The centraliser of $s$.* A rotation $r^k$ commutes with $s$ exactly when $r^k s = s r^k = r^{-k} s$, that is, $r^{2k} = e$, which for $0 \le k < 5$ happens only for $k = 0$. A reflection $r^k s$ commutes with $s$ exactly when $r^k s s = s r^k s$, that is, $r^k = r^{-k}$, again only for $k = 0$. So $C_{D_5}(s) = \lbrace e, s \rbrace$. By the move the answer is $r^3 \lbrace e, s \rbrace = \lbrace r^3, r^3 s \rbrace$. As a check, $r^3 s$ is its own inverse, and $(r^3 s)\, s\, (r^3 s) = r^3 \cdot r^3 s = r^6 s = rs$.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** [[grp.actions.transporter-is-coset]]; [[grp.actions.class-size]], which counts the conjugates the same way; [[grp.zoo.dn]].

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** What fraction of the matrices in $GL_2(\mathbb{F}_7)$ have a determinant that is a square in $\mathbb{F}_7$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The condition is on the value of the determinant, a homomorphism onto $\mathbb{F}_7^\times$. If its fibres all have the same size, the fraction is the proportion of values that are squares, and no matrix need be counted.

**Answer.** One half.

The determinant is a homomorphism $GL_2(\mathbb{F}_7) \to \mathbb{F}_7^\times$ with kernel $SL_2(\mathbb{F}_7)$, and it is onto, since the diagonal matrix with entries $d$ and $1$ has determinant $d$. By the move its six fibres are cosets of $SL_2(\mathbb{F}_7)$ and have the same size. The squares in $\mathbb{F}_7^\times$ are $1^2 = 6^2 = 1$, $2^2 = 5^2 = 4$ and $3^2 = 4^2 = 2$: three of the six values. So three of the six equal fibres consist of matrices with square determinant, which is half of $GL_2(\mathbb{F}_7)$: $1008$ of its $2016$ elements.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** [[grp.linear.order-of-sl]]; [[grp.linear.psl-inside-pgl]], where the square classes of determinants measure how far $PSL$ is from $PGL$; Exercise 16.

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false? The $48$ matrices of $GL_2(\mathbb{F}_3)$ are shared equally among the three possible traces $0$, $1$ and $2$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The trace is a map out of the group, but it is not a homomorphism to anything: the trace of a product is not determined by the traces of the factors. The identity $I$ has trace $2$ and $I \cdot I = I$ has trace $2$; but the matrices $A$ with rows $(1, 1), (0, 1)$ and $B$ with rows $(1, 0), (1, 1)$ also both have trace $2$, while $AB$, with rows $(2, 1), (1, 1)$, has trace $0$. And no action of the group is in sight whose orbit map the trace is. So there is no reason for its fibres to have the same size, and they have to be counted.

**Answer.** False: $18$ matrices have trace $0$, and $15$ each have trace $1$ and trace $2$.

A matrix of trace $0$ over $\mathbb{F}_3$ has rows $(a, b)$ and $(c, -a)$; there are $27$ of them, and the determinant is $-a^2 - bc$. Count the singular ones, those with $a^2 + bc = 0$, by first choosing $a$. If $a = 0$, then $bc = 0$: $b = 0$ with $c$ free, or $c = 0$ with $b$ free, which is $3 + 3 - 1 = 5$ pairs. If $a = \pm 1$, then $bc = -1 = 2$, and $(b, c)$ is $(1, 2)$ or $(2, 1)$: $2$ pairs for each of the two values of $a$. So $5 + 4 = 9$ are singular and $27 - 9 = 18$ are invertible.

The other $48 - 18 = 30$ invertible matrices have trace $1$ or $2$. The map $A \mapsto -A$ sends $GL_2(\mathbb{F}_3)$ into itself, because $\det(-A) = (-1)^2 \det A$, and it is its own inverse, so it is a bijection of $GL_2(\mathbb{F}_3)$ to itself. It sends trace $1$ to trace $-1 = 2$ and back. So $15$ have trace $1$ and $15$ have trace $2$.

The unequal counts confirm, after the fact, that the trace is neither a homomorphism nor an orbit map of any action of $GL_2(\mathbb{F}_3)$: by the move, the non-empty fibres of either would all have the same size.

**Techniques.** None from the registry. The solution counts the singular matrices of trace $0$ by splitting into cases by the value of $a$ and adding, and matches trace $1$ with trace $2$ by the bijection $A \mapsto -A$.

**Where else.** [[grp.linear.order-of-gl]]; [[grp.linear.conjugacy-classes-of-gl2]], where the trace and determinant sort the matrices into classes of different sizes.

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.05 form=true-false marking=rule level=1 check=attacked -->
**Exercise 5.** True or false? If $G$ is a finite group in which no two different elements have the same square, then the order of $G$ is odd.

<details>
<summary>Solution</summary>

*How the choice could be made.* The hypothesis is about the fibres of $x \mapsto x^2$, which is not a homomorphism unless $G$ is abelian, so the move does not apply. But the question is only whether some fibre has two elements, and two elements with square $e$ would do. The elements of order $2$ can be found by pairing each element with its inverse.

**Answer.** True.

Suppose the order of $G$ is even; we find two different elements with the same square. Pair each element $x$ with $x^{-1}$. The elements with $x \ne x^{-1}$ fall into pairs $\lbrace x, x^{-1} \rbrace$, so there is an even number of them. Hence the number of elements with $x = x^{-1}$ is $|G|$ minus an even number, which is even. It includes $e$, so it is at least $2$, and there is an $x \ne e$ with $x = x^{-1}$, that is, $x^2 = e = e^2$. So $x$ and $e$ are two different elements with the same square.

The converse also holds: if $|G| = 2m + 1$ then $x = x^{2m+2} = (x^2)^{m+1}$, so $x$ is determined by $x^2$.

**Techniques.** [[tech.pair-off-with-an-involution]].

**Where else.** [[grp.actions.cauchy]], whose case $p = 2$ is this argument; [[tech.fibres-are-cosets.false-squaring-has-equal-fibres]], which shows that the fibres of squaring need not be cosets.

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.06 form=example-hunt marking=rule level=1 check=attacked,script -->
**Exercise 6.** Find groups $G$ and $H$ and a map $f \colon G \to H$ with $f(e) = e$ and $f(g^{-1}) = f(g)^{-1}$ for every $g \in G$, such that two non-empty fibres of $f$ have different sizes; or show that there are none. What is the smallest possible order of $G$?

<details>
<summary>Solution</summary>

*How the choice could be made.* The two conditions are consequences of being a homomorphism, not the definition. The move needs the definition, so the claim that the fibres are equal has no support, and a search through the smallest groups should settle the question.

**Answer.** $G = C_3 = \lbrace e, a, a^2 \rbrace$, $H = C_2 = \lbrace e, b \rbrace$, $f(e) = e$, $f(a) = f(a^2) = b$. The smallest possible order of $G$ is $3$.

The conditions hold: $f(e) = e$, and $f(a^{-1}) = f(a^2) = b = b^{-1} = f(a)^{-1}$, and likewise for $a^2$. The fibres are $\lbrace e \rbrace$ and $\lbrace a, a^2 \rbrace$, of sizes $1$ and $2$. The map is not a homomorphism: $f(a \cdot a) = f(a^2) = b$, while $f(a) f(a) = b^2 = e$.

No group of order $1$ or $2$ will do. For $|G| = 1$ there is one fibre. For $G = \lbrace e, g \rbrace$, either $f(g) = e$ and there is one fibre $\lbrace e, g \rbrace$, or $f(g) \ne e$ and there are two fibres of size $1$.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** [[grp.homs.false-identity-and-inverses-suffice]], the same pair of conditions failing to make a homomorphism; [[grp.zoo.counterexamples]].

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.07 form=example-hunt marking=rule level=1 check=attacked -->
**Exercise 7.** Find a group of order $24$ acting transitively on a set of $6$ points such that, for some two points $x \ne y$, exactly three elements of the group carry $x$ to $y$; or show that there is none.

<details>
<summary>Solution</summary>

*How the choice could be made.* "The elements that carry $x$ to $y$" is a fibre of the orbit map $g \mapsto g \cdot x$, so it is a coset of the stabiliser of $x$, whose order the data fix.

**Answer.** There is none.

Let $G$, of order $24$, act transitively on a set $X$ of $6$ points, and let $x, y \in X$. The orbit of $x$ is all of $X$, so $|G_x| = 24/6 = 4$ by [[grp.actions.orbit-stabiliser]]. Since the action is transitive there is an $h$ with $h \cdot x = y$, and by the move the elements carrying $x$ to $y$ form the coset $h G_x$, which has $4$ elements. So the number is $4$ for every pair of points, never $3$. An action of this kind exists: $S_4$ acting on the six two-element subsets of $\lbrace 1, 2, 3, 4 \rbrace$.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** [[grp.actions.transporter-is-coset]]; [[grp.actions.transitive-orbit-stabiliser]].

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.08 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 8.** Take as known that the rotations of space that carry a regular icosahedron to itself form a group, that this group can carry any vertex to any other vertex, and that the rotations in it that fix a vertex $v$ are the five rotations about the line through $v$ and the centre through multiples of a fifth of a turn. The icosahedron has $12$ vertices.

(a) How many rotations carry the icosahedron to itself?

(b) Let $v$ and $w$ be two vertices. How many of these rotations carry $v$ to $w$?

<details>
<summary>Solution</summary>

*How the choice could be made.* Part (a) asks only for the order of a group of symmetries, and a transitive action on the vertices and the stabiliser of a vertex are given, so quoting the orbit–stabiliser theorem is enough. Part (b) asks which elements carry one point to another, a fibre of the orbit map $g \mapsto g \cdot v$; the order of the group does not answer it by itself, and the move does.

**Answer.** (a) $60$. (b) $5$, for every pair $v$, $w$.

**(a)** The group $R$ of these rotations acts on the $12$ vertices, transitively, so the orbit of a vertex $v$ has $12$ elements. The stabiliser $R_v$ has $5$ elements. By [[grp.actions.orbit-stabiliser]], $|R| = 12 \times 5 = 60$.

**(b)** Since the action is transitive, some rotation $h$ carries $v$ to $w$. A rotation $g$ carries $v$ to $w$ exactly when $g \cdot v = h \cdot v$, that is, $h^{-1} g \cdot v = v$, that is, $h^{-1} g \in R_v$. So the rotations carrying $v$ to $w$ form the left coset $h R_v$, which has $|R_v| = 5$ elements. (When $w = v$ the coset is $R_v$ itself.) The count does not follow from (a) alone: (a) says only that the $60$ rotations are shared among the $12$ possible images of $v$; the move says they are shared equally.

**Techniques.** (a) [[tech.compute-order-by-orbit-and-stabiliser]]; (b) [[tech.fibres-are-cosets]].

**Where else.** For (a), [[grp.actions.rotation-group-orders]] and [[grp.linear.rotation-groups-of-the-solids]]; for (b), [[grp.actions.transporter-is-coset]].

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $B$ be the group of invertible upper triangular $2 \times 2$ real matrices, and $U$ the set of those whose diagonal entries are both $1$. Show that $U$ is a normal subgroup of $B$ and that $B/U$ is isomorphic to $\mathbb{R}^\times \times \mathbb{R}^\times$, where $\mathbb{R}^\times$ is the group of non-zero reals under multiplication.

<details>
<summary>Solution</summary>

*How the choice could be made.* The claim is an isomorphism with a quotient, and the groups are infinite, so nothing is to be counted. The quickest route is a surjective homomorphism out of $B$ whose kernel is $U$.

Define $\delta \colon B \to \mathbb{R}^\times \times \mathbb{R}^\times$ by sending the matrix with rows $(a, b)$ and $(0, d)$ to $(a, d)$; both entries are non-zero because the determinant $ad$ is. The product of the matrices with rows $(a, b), (0, d)$ and $(a', b'), (0, d')$ has rows $(aa', ab' + bd')$ and $(0, dd')$, so $\delta$ is a homomorphism. It is onto, since $(a, d)$ is the image of the diagonal matrix with entries $a$ and $d$. Its kernel is the set of matrices with $a = d = 1$, which is $U$. So $U$ is a normal subgroup, being a kernel, and by [[grp.homs.first-isomorphism]] $B/U$ is isomorphic to $\mathbb{R}^\times \times \mathbb{R}^\times$.

The move would add that each fibre of $\delta$, the set of matrices with given diagonal $(a, d)$ and any $b$, is a coset of $U$. That is true, but no question here asks about fibres.

**Techniques.** [[tech.identify-a-quotient-by-a-surjection]]; [[tech.show-normal-as-a-kernel]].

**Where else.** [[grp.linear.unitriangular-normal-in-triangular]]; [[grp.homs.first-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.10 form=fill-step marking=rule level=2 check=attacked -->
**Exercise 10.** The following proof, that the conjugates of a subgroup $H$ of a group $G$ correspond one to one to the left cosets of $N_G(H)$, has one step missing. Supply it.

1. $G$ acts on the set of its subgroups by $g \cdot K = g K g^{-1}$, and the orbit of $H$ is the set of conjugates of $H$.
2. The stabiliser of $H$ in this action is $N_G(H) = \lbrace g \in G : g H g^{-1} = H \rbrace$.
3. (Missing.)
4. Hence the rule $g N_G(H) \mapsto g H g^{-1}$ is well defined and injective from the left cosets of $N_G(H)$ to the conjugates of $H$, and it is onto by the definition of a conjugate.
5. So for a finite group $G$ the number of conjugates of $H$ is $[G : N_G(H)]$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Steps 1 and 2 set up an action and name a stabiliser. Step 4 needs to know exactly which elements give the same conjugate, which is the question the move answers for an orbit map.

**The missing step.** For $g, k \in G$: $k H k^{-1} = g H g^{-1}$ if and only if $g^{-1} k H k^{-1} g = H$, that is, $(g^{-1}k) H (g^{-1}k)^{-1} = H$, that is, $g^{-1} k \in N_G(H)$, that is, $k \in g N_G(H)$. So the elements carrying $H$ to $g H g^{-1}$ are exactly those of the left coset $g N_G(H)$.

The step gives both halves of step 4: "if" makes the rule well defined, and "only if" makes it injective.

**Techniques.** [[tech.fibres-are-cosets]].

**Where else.** [[grp.cosets.conjugates-of-subgroup-count]]; [[grp.sylow.counting]], where the number of Sylow subgroups is found this way; [[grp.actions.class-size]], the same step for elements.

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.11 form=order-lines marking=rule level=1 check=attacked -->
**Exercise 11.** Put lines in order to prove that a subgroup $H$ of index $2$ in a group $G$, which may be infinite, is normal. Two of the lines do not belong.

- (A) Let $g \in G$. The left coset $gH$ and the right coset $Hg$ both contain $g$, and by the previous line each is the one of $H$ and $G \setminus H$ that contains $g$; so $gH = Hg$.
- (B) So $H$ is the kernel of the quotient map $G \to G/H$, and kernels are normal.
- (C) The right cosets of $H$ also partition $G$, and there are as many right cosets as left cosets, so by the same reasoning they are $H$ and $G \setminus H$.
- (D) Multiplying $gH = Hg$ on the right by $g^{-1}$ gives $g H g^{-1} = H$ for every $g \in G$, so $H$ is normal.
- (E) The left cosets of $H$ partition $G$ and there are two of them; one is $H$ itself, so the other is the complement $G \setminus H$.
- (F) Hence the partition of $G$ into left cosets and the partition into right cosets are the same, namely $H$ and $G \setminus H$.
- (G) Every element outside $H$ has order $2$, so it is its own inverse.

<details>
<summary>Solution</summary>

*How the choice could be made.* The tempting route is a homomorphism with kernel $H$, but the natural candidate, $G \to G/H$, is a homomorphism only once $H$ is known to be normal. Without a map, the proof compares the two partitions of $G$ into cosets.

**Answer.** E, C, F, A, D. Lines B and G do not belong.

E describes the left cosets; C does the same for right cosets ([[grp.cosets.left-right-bijection]] gives equally many) and refers back to E; F combines them; A uses F to get $gH = Hg$; D finishes. Line B is circular: $G/H$ is a group, and $G \to G/H$ a homomorphism, only when $H$ is normal, which is what is to be proved. Line G is false: in $\mathbb{Z}/4$ the subgroup $\lbrace 0, 2 \rbrace$ has index $2$, and $1$ lies outside it with order $4$.

**Techniques.** None from the registry. The proof compares two partitions of $G$, into left and into right cosets, and uses no map.

**Where else.** [[grp.cosets.index-two-normal]]; [[grp.cosets.index-two-contains-squares]]; [[grp.actions.smallest-prime-index]], which generalises the statement by a different route.

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.12 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 12.** Let $v$ be the vector $(1, 1)$ in $\mathbb{F}_5^2$. How many matrices $A \in GL_2(\mathbb{F}_5)$ satisfy $Av = v$ and $\det A = 2$?

<details>
<summary>Solution</summary>

*How the choice could be made.* Two maps out of groups are in play: $A \mapsto Av$, the orbit map of the action on vectors, and the determinant. The matrices with $Av = v$ form the stabiliser of $v$; the matrices asked for are a fibre of the determinant on that stabiliser. Both sizes come from the move.

**Answer.** $5$.

*The stabiliser.* $GL_2(\mathbb{F}_5)$ acts on the $24$ non-zero vectors of $\mathbb{F}_5^2$, and transitively: every non-zero vector $w$ is the first column of an invertible matrix $M_w$ (complete $w$ to a basis), so $M_w M_v^{-1}$ carries $v$ to $w$. By the move every non-empty fibre of $A \mapsto Av$ has the size of the stabiliser $S$ of $v$, so $|S| = 480/24 = 20$, using $|GL_2(\mathbb{F}_5)| = 480$ ([[grp.linear.order-of-gl]]).

*The determinant on the stabiliser.* The determinant restricted to $S$ is a homomorphism $S \to \mathbb{F}_5^\times$. It is onto: for $d \in \mathbb{F}_5^\times$ the matrix with rows $(1, 0)$ and $(1 - d, d)$ sends $v$ to $(1, 1 - d + d) = v$ and has determinant $d$. By the move its four fibres are cosets of its kernel $S \cap SL_2(\mathbb{F}_5)$, so each has $20/4 = 5$ elements.

**Techniques.** [[tech.fibres-are-cosets]], twice: once for the orbit map and once for the determinant on the stabiliser.

**Where else.** [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]]; [[grp.linear.order-of-sl]]; [[grp.linear.regular-action-on-bases]].

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.13 form=true-false marking=rule level=2 check=attacked -->
**Exercise 13.** True or false? Whenever a group of order $25$ acts on a set of $11$ points, some point is fixed by every element of the group.

<details>
<summary>Solution</summary>

*How the choice could be made.* The question is not which elements move what, but whether some point is fixed by all of them. The group has prime power order and the set has a size that is not a multiple of $5$: the sizes of the orbits decide it.

**Answer.** True.

The size of each orbit divides $25$ ([[grp.actions.orbit-stabiliser]]), so it is $1$, $5$ or $25$. No orbit has $25$ points, since there are only $11$. If no orbit had size $1$, then $11$ would be a sum of $5$s, which it is not. So some orbit has a single point, and that point is fixed by the whole group. Put as a congruence: the number of fixed points is congruent to $11 \equiv 1$ modulo $5$ ([[grp.actions.fixed-point-congruence]]), so it is not $0$.

**Techniques.** [[tech.count-fixed-points-mod-p]], or in the first form of the argument [[tech.orbit-sizes-divide-the-order]].

**Where else.** [[grp.pgroups.centre-nontrivial]]; [[grp.sylow.counting]].

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $N$ be a normal subgroup of a finite group $G$ such that $|N|$ and $[G : N]$ are coprime. Show that $N$ is the only subgroup of $G$ of order $|N|$.

<details>
<summary>Solution</summary>

*How the choice could be made.* To show that another subgroup $K$ of the same order lies in $N$, look at its image in $G/N$ and show that the image is the identity alone. The size of that image is found from the fibres of the quotient map restricted to $K$, and then a divisibility argument squeezes it to $1$.

Let $K \le G$ with $|K| = |N|$, and let $\pi \colon G \to G/N$ be the quotient map, a homomorphism with kernel $N$. Its restriction to $K$ is a homomorphism with kernel $K \cap N$. By the move, each non-empty fibre of $\pi$ on $K$ is a coset of $K \cap N$ in $K$, so

$$|K| = |K \cap N| \cdot |\pi(K)|,$$

and $|\pi(K)|$ divides $|K| = |N|$. Also $\pi(K)$ is a subgroup of $G/N$, so $|\pi(K)|$ divides $|G/N| = [G : N]$ ([[grp.cosets.lagrange]]). As $|N|$ and $[G : N]$ are coprime, $|\pi(K)| = 1$. So $\pi(k) = N$ for every $k \in K$, that is, $K \subseteq N$, and since the two have the same order, $K = N$.

**Techniques.** [[tech.fibres-are-cosets]] for the size of $\pi(K)$; [[tech.squeeze-by-coprime-divisibility]] to make it $1$.

**Where else.** [[grp.cosets.normal-coprime-index-unique]]; [[grp.homs.second-isomorphism]], where the same count becomes an isomorphism $KN/N \cong K/(K \cap N)$; [[grp.sylow.normal-iff-unique]].

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $H$ be a subgroup of a finite group $G$ with $H \ne G$. Show that $G$ is not the union of the conjugates $g H g^{-1}$, $g \in G$.

<details>
<summary>Solution</summary>

*How the choice could be made.* A union of sets is to be shown smaller than $G$, so count it. Two numbers are needed: how many conjugates there are, which is known from the conjugation action (Exercise 10), and how many elements each contributes. The conjugates overlap, at least in $e$, so the count is a bound, not an equation.

Let $m = [G : H] \ge 2$. The number $c$ of conjugates of $H$ is $[G : N_G(H)]$ ([[grp.cosets.conjugates-of-subgroup-count]], Exercise 10). Since $H \le N_G(H)$, $[G : H] = [G : N_G(H)] \cdot [N_G(H) : H]$ ([[grp.cosets.index-multiplicative]]), so $c \le m$. Each conjugate has $|H|$ elements, one of which is $e$. So the union has at most

$$c\,(|H| - 1) + 1 \le m\,(|H| - 1) + 1 = |G| - m + 1 \le |G| - 1$$

elements, and some element of $G$ lies in no conjugate of $H$.

Finiteness is needed: every complex $2 \times 2$ matrix is conjugate to an upper triangular one, so $GL_2(\mathbb{C})$ is the union of the conjugates of its proper subgroup of invertible upper triangular matrices ([[grp.cosets.false-union-of-conjugates-infinite]]).

**Techniques.** [[tech.act-by-conjugation-on-subgroups]] for the number of conjugates, followed by a bound on the size of a union.

**Where else.** [[grp.cosets.union-of-conjugates]]; [[grp.actions.derangement-exists]], the same statement in the language of actions.

</details>

<!-- unit: kind=exercise id=x.tech.fibres-are-cosets.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** Let $p$ be a prime, and let $\pi \colon GL_2(\mathbb{F}_p) \to PGL_2(\mathbb{F}_p)$ be the quotient map by the scalar matrices.

(a) For $p = 2, 3, 5$ and $11$, find the order of $\pi(SL_2(\mathbb{F}_p))$ and its index in $PGL_2(\mathbb{F}_p)$.

(b) State the pattern and prove it.

(c) Describe, by the determinant, which elements $\pi(A)$ of $PGL_2(\mathbb{F}_p)$ lie in $\pi(SL_2(\mathbb{F}_p))$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The question is about the image of a subgroup under a homomorphism. The size of that image is the order of the subgroup divided by the size of each fibre, and the fibres of $\pi$ on $SL_2(\mathbb{F}_p)$ are cosets of $SL_2(\mathbb{F}_p) \cap \ker \pi$.

*Orders.* $|GL_2(\mathbb{F}_p)| = (p^2 - 1)(p^2 - p) = p(p - 1)(p^2 - 1)$ ([[grp.linear.order-of-gl]]). The fibres of $\det$ are the $p - 1$ cosets of $SL_2(\mathbb{F}_p)$, so $|SL_2(\mathbb{F}_p)| = p(p^2 - 1)$. The kernel of $\pi$ is the group $Z$ of the $p - 1$ scalar matrices ([[grp.linear.centre-of-gl]]), so $|PGL_2(\mathbb{F}_p)| = p(p^2 - 1)$ as well.

*The kernel on $SL_2$.* $SL_2(\mathbb{F}_p) \cap Z$ consists of the scalar matrices $aI$ with $a^2 = 1$, that is, $a = \pm 1$, because $(a - 1)(a + 1) = 0$ in a field. For $p = 2$ this is $\lbrace I \rbrace$, since $-1 = 1$; for odd $p$ it is $\lbrace I, -I \rbrace$. By the move, $|\pi(SL_2(\mathbb{F}_p))| = |SL_2(\mathbb{F}_p)| / |SL_2(\mathbb{F}_p) \cap Z|$.

**(a)**

- $p = 2$: $|SL_2| = 6$, the image has order $6$, $|PGL_2| = 6$, index $1$.
- $p = 3$: $|SL_2| = 24$, the image has order $12$, $|PGL_2| = 24$, index $2$.
- $p = 5$: $|SL_2| = 120$, the image has order $60$, $|PGL_2| = 120$, index $2$.
- $p = 11$: $|SL_2| = 1320$, the image has order $660$, $|PGL_2| = 1320$, index $2$.

**(b)** *The index of $\pi(SL_2(\mathbb{F}_p))$ in $PGL_2(\mathbb{F}_p)$ is $1$ for $p = 2$ and $2$ for every odd prime $p$.* The index is $|PGL_2(\mathbb{F}_p)| / |\pi(SL_2(\mathbb{F}_p))| = |SL_2(\mathbb{F}_p) \cap Z|$, since $|PGL_2(\mathbb{F}_p)| = |SL_2(\mathbb{F}_p)|$, and that intersection was found above.

**(c)** *$\pi(A)$ lies in $\pi(SL_2(\mathbb{F}_p))$ exactly when $\det A$ is a square in $\mathbb{F}_p^\times$.* The coset $\pi(A)$ is the set of matrices $aA$ with $a \in \mathbb{F}_p^\times$, and $\det(aA) = a^2 \det A$. So $\pi(A)$ contains a matrix of determinant $1$ exactly when $a^2 \det A = 1$ for some $a$, that is, when $\det A = (a^{-1})^2$ is a square. This depends only on $\pi(A)$, since multiplying $A$ by a scalar multiplies $\det A$ by a square.

This agrees with (b). For odd $p$ the squaring map on $\mathbb{F}_p^\times$ is a homomorphism with kernel $\lbrace 1, -1 \rbrace$, so by the move again exactly $(p - 1)/2$ elements of $\mathbb{F}_p^\times$ are squares, half of them, which matches an image of index $2$.

*What else a reader might find.* The image $\pi(SL_2(\mathbb{F}_p))$ is isomorphic to $SL_2(\mathbb{F}_p) / (SL_2(\mathbb{F}_p) \cap Z)$, which is $PSL_2(\mathbb{F}_p)$, so $PSL_2$ sits inside $PGL_2$ with index $1$ or $2$ ([[grp.linear.psl-inside-pgl]]). Over a general finite field $\mathbb{F}_q$ and in dimension $n$, the same argument gives the index $\gcd(n, q - 1)$, the number of solutions of $a^n = 1$ in $\mathbb{F}_q^\times$.

**Techniques.** [[tech.fibres-are-cosets]], for the order of the image and again for the number of squares.

**Where else.** [[grp.linear.psl-inside-pgl]]; [[grp.linear.projective-groups]]; [[grp.homs.second-isomorphism]].

</details>

## Where it lives

The move is [[tech.fibres-are-cosets]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Its two statements.** [[grp.homs.fibres-of-homomorphism]] (with its proof [[grp.homs.fibres-of-homomorphism.proof-move-to-the-identity]]) for homomorphisms, and [[grp.actions.transporter-is-coset]] for actions. [[grp.homs.homomorphism]] sets up kernels and images.
- **Counting by fibres.** [[grp.actions.orbit-stabiliser]], in both its proofs ([[grp.actions.orbit-stabiliser.proof-coset-bijection]], [[grp.actions.orbit-stabiliser.proof-count-fibres]]) and in [[grp.actions.transitive-orbit-stabiliser]]; [[grp.homs.order-of-image]] ([[grp.homs.order-of-image.proof-count-the-fibres]]); [[grp.homs.injective-iff-trivial-kernel.proof-fibre-size]]; [[grp.homs.order-of-image-element.proof-count-fibres]]; [[tech.count-two-ways.eg-orbit-stabiliser]].
- **Bijections from cosets.** [[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]] and [[grp.actions.transitive-is-coset-action]] turn the fibres into a bijection from the cosets onto the image, and then check that it respects the structure.
- **Products and double cosets.** [[grp.cosets.product-fibres]] and [[grp.cosets.product-formula]] ([[grp.cosets.product-formula.proof-fibres-of-multiplication]]); [[grp.cosets.double-coset-size]] and [[grp.actions.double-coset-size]], where the stabiliser is $H \cap gKg^{-1}$.
- **Conjugation.** [[grp.cosets.class-size-is-index]], [[grp.actions.class-size]] and [[grp.cosets.conjugates-of-subgroup-count]]: the elements conjugating one thing to another form a coset of a centraliser or a normaliser.
- **Matrix groups.** [[grp.linear.order-of-sl]] ([[grp.linear.order-of-sl.proof-index-of-the-kernel]]), [[grp.linear.projective-groups]], [[grp.linear.psl-inside-pgl]], [[grp.linear.order-of-gl.proof-orbit-stabiliser-on-non-zero-vectors]] and [[grp.linear.regular-action-on-bases]].
- **Elsewhere.** [[grp.permutations.alternating-group]] for the order of $A_n$; [[grp.cosets.normal-coprime-index-unique]] for the size of an image.
- **In this lesson.** Problems 1 to 3; the five worked instances, [[tech.fibres-are-cosets.eg-sign-halves-the-symmetric-group]], [[tech.fibres-are-cosets.eg-matrices-behind-a-projective-group]], [[tech.fibres-are-cosets.eg-three-pairings]], [[tech.fibres-are-cosets.eg-a-product-set-in-a4]] and [[tech.fibres-are-cosets.eg-commutators-with-a-fixed-element]]; the exercises [[x.tech.fibres-are-cosets.01]], [[x.tech.fibres-are-cosets.02]], [[x.tech.fibres-are-cosets.03]], [[x.tech.fibres-are-cosets.07]], [[x.tech.fibres-are-cosets.08]] (part (b)), [[x.tech.fibres-are-cosets.10]], [[x.tech.fibres-are-cosets.12]], [[x.tech.fibres-are-cosets.14]] and [[x.tech.fibres-are-cosets.16]].

## Check record

**State.** This lesson was written and scripted, then attacked on 2026-12-05 by a separate agent, given only the lesson file, who re-derived every problem, worked instance and exercise solution before reading it and confirmed every count and witness. The attacker found no false mathematics and raised $11$ objections (no errors, $1$ gap, $4$ unclear, $6$ nits); all $11$ were checked and fixed. A second attacker then reviewed the changed units on the same day, recomputed every count and witness in scope, found that fixes 1, 3, 4, 6, 7, 9, 10 and 11 hold and fixes 2, 5 and 8 only in part, and raised $9$ further objections ($1$ error, $1$ gap, $4$ unclear, $3$ nits). All $9$ were checked and fixed. Of the $20$ objections none is open, and no unit is disputed. Every unit is marked `attacked`. Nothing here has been read by a mathematician.

**First attack: objections and what was done.**

1. *Three problems first*, Problems 2 and 3. Unclear. The source labels, [[grp.actions.transporter-is-coset]] and [[grp.homs.fibres-of-homomorphism]], named the move before the attempt. **Fixed:** Problem 2 is now labelled from [[grp.permutations.conjugacy-is-cycle-type]] and Problem 3 from [[grp.foundations.units-mod-n]], so the three problems still come from three clusters (linear groups, permutations, foundations). The statement of the move is cited only inside the solution of Problem 3.
2. *The move*, "What you need". Unclear. The fourth worked instance (the product set) was credited to composing with a bijection; it is the orbit map of the larger group $H \times K$, and only the fifth (commutators) composes with a bijection. Confirmed. **Fixed** as proposed.
3. [[tech.fibres-are-cosets.eg-matrices-behind-a-projective-group]], statement. Unclear. "each element of $PSL_2(\mathbb{F}_7)$ of exactly $2$" could be read as "is the image of exactly $2$ invertible matrices", which is false for $PSL_2$ viewed inside $PGL_2$ (there it has $6$). **Fixed:** the statement now names both maps, $GL_2 \to PGL_2$ with $6$ preimages and $SL_2 \to PSL_2$ with $2$ preimages in $SL_2$. The script asserts both fibre sizes.
4. Same unit, second paragraph. Nit. The centre of $SL_2(\mathbb{F}_7)$ was stated without a reference. **Fixed:** cites [[grp.linear.centre-of-gl]] for its part on the centre of $SL_n$. The script already finds the centre of $SL_2(\mathbb{F}_7)$ directly as $\lbrace I, -I \rbrace$.
5. [[tech.fibres-are-cosets.eg-a-product-set-in-a4]]. Nit. (a) $(h, k) \mapsto hk^{-1}$ is a homomorphism when $G$ is abelian; (b) "order dividing $12$, so it is $A_4$" skipped "at least $9$". Both confirmed. **Fixed:** "not in general a homomorphism (it is one when $G$ is abelian)", and the order is now "at least $9$ and dividing $12$, so $12$".
6. *Near techniques*, the paragraph on [[tech.partition-and-compare-sizes]]. Gap. That the four elements of order $5$ in $\langle (1\,2\,3\,4\,5) \rangle$ form no coset was asserted without reason. Confirmed as a gap, and the proposed argument checked: for a left coset $X = xL$, $X^{-1}X = L$ has $|X|$ elements, while here $X^{-1}X = \langle c \rangle$ has $5$; $XX^{-1}$ does the same for right cosets. **Fixed:** that argument is now in the text. The script asserts $X^{-1}X = XX^{-1} = \langle c \rangle$ and checks every left and right coset of every subgroup of order $4$ of $S_5$.
7. Same paragraph. Nit. The registry's move for [[tech.partition-and-compare-sizes]] shows the pieces equal by bijections, while the problem counted each piece directly. Confirmed. **Fixed:** the text says the pieces are counted directly and also gives the bijection $x^k \mapsto y^k$ between the pieces of two subgroups of order $p$; the script checks that bijection for two subgroups of order $5$ in $S_5$.
8. *Near techniques*, the paragraph on [[tech.identify-a-quotient-by-a-surjection]]. Nit. "$\langle c \rangle$ has $120$ conjugates" assumed every subgroup of order $7$ in $S_7$ is conjugate to $\langle c \rangle$. Confirmed. **Fixed:** non-normality is now shown directly (conjugating $c$ by $(0\,1)$ gives $(1\,0\,2\,3\,4\,5\,6)$, which is not a power of $c$), and the count of $120$ conjugates now says why every subgroup of order $7$ is conjugate to $\langle c \rangle$ (its generators are $7$-cycles, and all $7$-cycles are conjugate). The script asserts the conjugate, that it lies outside $\langle c \rangle$, that every element of order $7$ is a $7$-cycle, and that the conjugates of $\langle c \rangle$ are exactly the $120$ subgroups of order $7$.
9. [[x.tech.fibres-are-cosets.04]]. Nit. $\det(-A) = \det A$ shows only that $A \mapsto -A$ maps $GL_2(\mathbb{F}_3)$ into itself. **Fixed:** the solution adds that the map is its own inverse, hence a bijection. The script asserts both and that it swaps traces $1$ and $2$.
10. [[x.tech.fibres-are-cosets.08]]. Unclear. The statement handed over a transitive action and the stabiliser order, leaving no choice of technique. Accepted. **Fixed:** the exercise now has part (b), how many rotations carry a vertex $v$ to a vertex $w$, which the order alone does not answer and the move does ($5$, a left coset of the stabiliser). The solution says how the choice is made for each part and tags each part with its technique; "Where it lives" now lists Exercise 8. The script asserts, for every pair of vertices, that exactly $5$ rotations carry one to the other and that they form a left coset of the stabiliser.
11. Check attributes of [[tech.fibres-are-cosets.false-squaring-has-equal-fibres]], [[tech.fibres-are-cosets.false-a-right-coset-of-the-stabiliser]] and [[x.tech.fibres-are-cosets.06]]. Nit. Each was marked `script` while a concrete claim was unasserted: the minimality of the squaring witness was checked only on cyclic groups (not $V_4$), the minimality of the right-coset witness not at all, and "the map is not a homomorphism" in Exercise 6 not at all. Confirmed. **Fixed in the script:** it now lists every group of order less than $6$ by brute force over multiplication tables on $\lbrace 0, \dots, n - 1 \rbrace$ with identity $0$ (so both groups of order $4$, $C_4$ and $V_4$, appear), asserts that each is abelian and that squaring has equal fibres in each, asserts that left and right cosets agree in each for the trivial subgroup, the whole group and every cyclic subgroup (which are all the subgroups of a group of order less than $6$), checks $V_4$ explicitly, and asserts $f(a \cdot a) \ne f(a)f(a)$ in Exercise 6. The `script` marks are now true.

**Second attack, 2026-12-05: objections and what was done.**

1. *Near techniques*, the paragraph on [[tech.partition-and-compare-sizes]]. Error. "The pieces are not the fibres of any homomorphism or orbit map out of $G$, and need not be cosets of anything" was false for $p = 2$, where each piece $\lbrace x \rbrace$ is a coset of $\lbrace e \rbrace$ (and the fibre of the identity map over $x$), and it did not match its own "need not". Confirmed. **Fixed:** the text now says that for $p \ge 3$ no piece is a fibre of a homomorphism or of an orbit map, because such fibres are cosets and a piece is not, and proves it for every $p \ge 3$: for $X = \langle x \rangle \setminus \lbrace e \rbrace$, $X^{-1}X$ and $XX^{-1}$ are all of $\langle x \rangle$, since the $2p - 3$ exponents $j - i$ cover every residue modulo $p$; the case $p = 2$ is set aside in a parenthesis, and the $S_5$ case with $c = (1\,2\,3\,4\,5)$ is kept as the instance. The script checks the residues for $p = 2, 3, 5, 7, 11, 13$, computes $X^{-1}X$ and $XX^{-1}$ for elements of order $2$, $3$, $5$ and $7$ in $S_7$, and checks directly that the piece of $\langle (1\,2\,3) \rangle$ is no left or right coset of a subgroup of order $2$ of $S_4$.
2. Same paragraph. Unclear. "The partition needs only the bijection; the move says in addition that the odd permutations are one coset of $A_n$" undersold the partition: the bijection $\sigma \mapsto (1\,2)\sigma$ is left multiplication by $(1\,2)$, so it already shows the odd permutations are $(1\,2)A_n$. Confirmed. **Fixed** as proposed: on this problem the two give the same thing; they separate on the next problem.
3. *Near techniques*, the paragraph on [[tech.compute-order-by-orbit-and-stabiliser]]. Unclear. "In Problems 1 and 3 the move runs from $|G|$ and the image to the size of a fibre" was wrong for Problem 3, where $|U| = 24$ and $|K| = 4$ gave the $6$ squares, the size of the image. Confirmed. **Fixed** as proposed: Problem 1 runs from the image to a fibre ($480/4 = 120$), Problem 3 from the kernel to the image ($24/4 = 6$).
4. *The move*, "What you need". Unclear. "Read as the orbit map of a larger group" misdescribed the fourth instance: $(h, k) \mapsto hk^{-1}$ is defined on $H \times K$ and is the orbit map of an action of that same group. Confirmed. **Fixed** as proposed, naming the action $(h, k) \cdot g = h g k^{-1}$ and the orbit map at $e$.
5. *The move*, "What it does not give". Nit. "A right coset of $G_y$, not of $G_x$" is false when $y = x$, and whenever $h$ normalises $G_x$. Confirmed. **Fixed:** "and in general not of $G_x$".
6. [[tech.fibres-are-cosets.eg-a-product-set-in-a4]]. Nit. (a) The reason given, that $(1\,2\,4)$ moves $4$ and no element of $H$ does, shows that $H \cap K$ is not $K$, while the text said "not $H$". Confirmed; the intersection has order $3$ only if it is all of $K$, so "not $K$" is the direct statement. **Fixed:** "it is not $K$, because $(1\,2\,4) \in K$ moves $4$ and no element of $H$ does"; the script asserts both halves. (b) "Respects no multiplication" contradicted "it is one when $G$ is abelian". Confirmed. **Fixed:** "need not respect any multiplication".
7. [[x.tech.fibres-are-cosets.04]]. Gap. (a) "The trace of a product is not determined by the traces of the factors" had no witness and was not asserted, so `script` was not fully true. Confirmed and the proposed witness recomputed: $I \cdot I$ has trace $2$, while $A$ with rows $(1, 1), (0, 1)$ and $B$ with rows $(1, 0), (1, 1)$ both have trace $2$ and $AB$, with rows $(2, 1), (1, 1)$, has trace $0$. **Fixed:** the witness is in the text, and the script asserts it and that over $\mathbb{F}_3$ every pair of factor traces occurs with all three product traces. (b) "Nor is it an orbit map" was unsupported. **Fixed:** it now reads "no action of the group is in sight whose orbit map the trace is", and after the count a sentence notes that the unequal fibres confirm the trace is neither a homomorphism nor an orbit map, since the fibres of either would have one size. (c) The tag [[tech.count-by-successive-choices]] did not fit: the singular matrices of trace $0$ are counted by adding cases ($5 + 2 + 2$), not by multiplying choices, and the bijection $A \mapsto -A$ was not tagged. Confirmed; no registry technique matches either step ([[tech.pair-off-with-an-involution]] is about parity). **Fixed:** "None from the registry", with one sentence on the case count and the bijection.
8. [[x.tech.fibres-are-cosets.08]]. Unclear. "The count also follows from (a) without naming the coset ... but only the move says that they are shared equally" contradicted itself. Confirmed. **Fixed** as proposed: the count does not follow from (a) alone. Nit: "Where else" listed only places about orders. **Fixed:** it now gives [[grp.actions.rotation-group-orders]] and [[grp.linear.rotation-groups-of-the-solids]] for (a) and [[grp.actions.transporter-is-coset]] for (b); [[grp.actions.dodecahedron-is-a5]] was dropped to keep to three places.
9. *Where it lives*. Nit. "In this lesson" named exercises by number, while FORMAT asks for places by id. Confirmed. **Fixed:** the five worked instances and nine exercises are listed by id; the opening problems have no ids and stay named.

**Script.** `checks/fibres-are-cosets.py` runs in about a second and prints one line for each unit it checks. It builds each group concretely (permutations as tuples, $2 \times 2$ matrices over $\mathbb{F}_p$ as quadruples, residues, and for orders below $6$ every multiplication table) and finds every fibre, coset, stabiliser and count by listing elements; it does not use the formulas the lesson derives, so it tests their conclusions.

**Units marked `script`.** Every concrete claim in the unit is asserted: [[tech.fibres-are-cosets.eg-matrices-behind-a-projective-group]], [[tech.fibres-are-cosets.eg-three-pairings]], [[tech.fibres-are-cosets.eg-a-product-set-in-a4]] (its general argument is a proof and has no concrete claim beyond the $A_4$ example), the three false statements, and Exercises 1, 2, 3, 4, 6, 8 and 12. For Exercise 8 the script builds the icosahedron from coordinates, finds its rotations as the orthogonal maps carrying one edge to another, and confirms $60$ of them, $5$ fixing each vertex, a single orbit on the vertices, and $5$ carrying any vertex to any vertex, forming a left coset of the stabiliser. The three opening problems and the comparisons under "Near techniques" are not units; their concrete claims are asserted as well, including the $120$ subgroups of order $7$ in $S_7$, all conjugate to $\langle c \rangle$, the coset test in $S_5$ (and its general form, on residues for primes up to $13$ and on elements of order $2$, $3$, $5$ and $7$ in $S_7$), and the three rotations of the tetrahedron that send vertex $1$ to vertex $2$.

**Units marked `attacked` only, for which the script checks instances only.** Each of these makes a claim for all groups or all $n$ or $p$. [[tech.fibres-are-cosets.eg-sign-halves-the-symmetric-group]]: $n = 2, \dots, 6$, and the cosets in $S_3$. [[tech.fibres-are-cosets.eg-commutators-with-a-fixed-element]]: the values in $S_4$ for $g = (1\,2)$, and the general claim for every element of $S_3$, $A_4$ and $S_4$. Exercise 5: cyclic groups of order up to $12$, $S_3$, $A_4$, $S_4$, $D_5$ and the group of order $21$. Exercise 7: $S_4$ acting on two-element subsets. Exercise 9: the homomorphism over $\mathbb{F}_5$ in place of the reals. Exercise 10: three subgroups of $S_4$ and one of $A_4$. Exercise 11: three subgroups of index $2$. Exercise 13: the arithmetic. Exercise 14: four groups with a normal subgroup of coprime order and index. Exercise 15: every proper subgroup of $S_3$, $A_4$ and $S_4$. Exercise 16: parts (a) and (c) for $p = 2, 3, 5, 11$, and the index $\gcd(2, p - 1)$ in those cases; the remark on $\gcd(n, q - 1)$ is not checked.

**Not checked by the script.** The geometric facts taken as known in Exercise 8 and in the comparison with [[tech.compute-order-by-orbit-and-stabiliser]] (the stabiliser of a vertex of the tetrahedron), which the script replaces by coordinates or by $A_4$. The remark in Exercise 15 about $GL_2(\mathbb{C})$.
