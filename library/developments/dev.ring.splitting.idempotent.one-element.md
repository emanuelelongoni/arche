---
id: dev.ring.splitting.idempotent.one-element
title: What inside a ring shows that it is a product?
status: draft
commission: issue 727; the entry "idempotent" in docs/vision/maps/ring-splitting.md (inquiry "splitting", the spine)
checks: dev.ring.splitting.idempotent.one-element/checks/
purpose: >-
  Modulo 6 the equation x² = x has four solutions. Two of them, 3 and 4, separate the ring of
  integers modulo 6 into a copy of the integers modulo 2 and a copy of the integers modulo 3.
  The reader finds out that this is how every product of two rings shows itself: a splitting into
  two-sided ideals gives one element that is its own square and commutes with everything, and one
  such element gives back the splitting. The other factor is then forced, which is not so for
  groups. Two rings show how a splitting can fail: in one the element exists and does not commute,
  and in the other a denominator is missing.
assumes:
  - {atom: ring.divisors.ring, capability: state}
  - {atom: ring.divisors.laws, capability: apply}
  - {atom: ring.split.ideals, capability: apply}
  - {atom: ring.forced.map, capability: apply}
  - {atom: ring.quotient.ring, capability: apply}
  - {atom: ring.forced.image, capability: state}
  - {atom: ring.seq.roman, capability: read}
  - {atom: ring.ideals.principal, capability: read}
  - {atom: ring.crt.preimage, capability: state}
  - {atom: ring.crt.values-at-one-and-minus-one, capability: state}
  - {atom: ring.poly.evaluation, capability: read}
  - {atom: ring.residues.all, capability: read}
  - {atom: ring.residues.division, capability: read}
  - {atom: ring.divisors.rows, capability: apply}
  - {atom: grp.products.direct-factor, capability: read}
  - {atom: grp.zoo.v4, capability: read}
  - {atom: grp.products.normal-trivial-intersection-commute, capability: state}
  - {atom: grp.cosets.centraliser, capability: read}
---

The equation $x^2 = x$ has two solutions in the integers. It says that $x(x - 1) = 0$, and a product of two integers is zero only if one of them is, so $x$ is $0$ or $1$. Modulo $6$ we can try all six classes:

$$\begin{array}{c|cccccc} x & 0 & 1 & 2 & 3 & 4 & 5 \\ \hline x^2 & 0 & 1 & 4 & 3 & 4 & 1 \end{array}$$

The solutions are $0$, $1$, $3$ and $4$. The new ones are possible because modulo $6$ a product can be zero when neither factor is: $3 \cdot 2 = 0$ and $4 \cdot 3 = 0$. That tells us why $3$ and $4$ are allowed to be solutions. It does not tell us what they do in the ring. To see that, multiply every class by $3$, and then every class by $4$:

$$\begin{array}{c|cccccc} r & 0 & 1 & 2 & 3 & 4 & 5 \\ \hline 3r & 0 & 3 & 0 & 3 & 0 & 3 \\ 4r & 0 & 4 & 2 & 0 & 4 & 2 \end{array}$$

The class $3r$ depends only on whether $r$ is even or odd. The class $4r$ depends only on the remainder of $r$ modulo $3$. So multiplication by $3$ keeps one remainder of $r$ and forgets the other, and multiplication by $4$ does the opposite. Nothing is lost if we keep both results, because $3r + 4r = 7r = r$.

Each of the two sets of results is a small ring. In $\lbrace 0, 3 \rbrace$ we have $3 + 3 = 0$ and $3 \cdot 3 = 3$. This is the arithmetic of $\mathbb{Z}/2$, with $3$ in the place of $1$. In $\lbrace 0, 4, 2 \rbrace$ the element $4$ is in the place of $1$, since $4 \cdot 4 = 4$ and $4 \cdot 2 = 2$, and $2 = 4 + 4$ is in the place of $2$. We have $4 + 2 = 0$ and $2 \cdot 2 = 4$, as $1 + 2 = 0$ and $2 \cdot 2 = 1$ in $\mathbb{Z}/3$.

You know that $\mathbb{Z}/6$ is a product, from the theorem on two remainders ([[ring.crt.preimage]]). To apply it one had to know the ideals $(2)$ and $(3)$ of $\mathbb{Z}$, which are outside $\mathbb{Z}/6$. Now the two factors have appeared inside $\mathbb{Z}/6$, and we found them by solving an equation there. Does this always happen? If a ring is a product of two rings, what inside the ring shows it?

The conventions are the ones used before. A ring has an identity $1$, its multiplication need not be commutative, and the zero ring, in which $1 = 0$, is allowed. A ring map sends $1$ to $1$. An ideal, without further words, is two-sided. If $A$ and $B$ are rings, the **product** $A \times B$ is the set of pairs $(a, b)$, added and multiplied coordinate by coordinate. Its zero is $(0, 0)$ and its identity is $(1, 1)$.

You are assumed to be able to compute with ideals and quotient rings, and to know when two remainders can be prescribed. For the comparison in section 4 you should have met direct products of groups and the group $V_4$.

## 1. What a product looks like from inside

Let $R = A \times B$, and put $e = (1, 0)$ and $f = (0, 1)$. These two pairs belong to every product, whatever $A$ and $B$ are. They satisfy

$$\begin{aligned} e^2 &= e, & f^2 &= f, \\ ef &= fe = 0, & e + f &= 1 . \end{aligned}$$

In $\mathbb{Z}/6$ the elements $3$ and $4$ satisfy the same equations. They have names.

::atom ring.split.notation

The sum $R = I \oplus J$ is defined there for additive subgroups. When we need $I$ and $J$ to be ideals we shall say so. One consequence will be used many times. If $R = I \oplus J$, then each $r$ is $x + y$ with $x \in I$ and $y \in J$ in only one way. For if $x + y = x' + y'$, then $x - x' = y' - y$ lies in both $I$ and $J$, so it is $0$.

The elements $0$ and $1$ are idempotent in every ring. If $e$ is idempotent, then so is $1 - e$, since $(1 - e)^2 = 1 - 2e + e^2 = 1 - e$, and the two are orthogonal, since $e(1 - e) = e - e^2 = 0$ and likewise on the other side. So idempotents come in pairs with sum $1$, as $3$ and $4$ do. We shall call $1 - e$ the **partner** of $e$.

::check check-01

The pair $e = (1, 0)$ has one more property. For every $(a, b)$ in $A \times B$,

$$(1, 0)(a, b) = (a, 0) = (a, b)(1, 0) .$$

So $e$ commutes with every element, although $A$ and $B$ need not be commutative.

::atom ring.split.central

What do the factors look like? The ring $A$ is not a subset of $A \times B$, but it has a copy there, the set $I = \lbrace (a, 0) : a \in A \rbrace$. In the same way $B$ has the copy $J = \lbrace (0, b) : b \in B \rbrace$. The set $I$ is closed under sums and negatives, and for every $(r, s)$ the products $(r, s)(a, 0) = (ra, 0)$ and $(a, 0)(r, s) = (ar, 0)$ lie in $I$. So $I$ is a two-sided ideal, and so is $J$. Every element is $(a, 0) + (0, b)$, and only $(0, 0)$ lies in both sets. Hence $R = I \oplus J$.

The element $e = (1, 0)$ is an identity within $I$, in the sense of part (b) of the definition. It is not the identity of $R$, unless $B$ is the zero ring. So $I$ is a ring under the operations of $R$, but in general it is not a subring of $R$, because a subring has to contain the identity of the ring around it ([[ring.seq.roman]]).

We have found two traces of a product inside the ring. One is a pair of two-sided ideals with $R = I \oplus J$. The other is a single element, a central idempotent. Neither mentions $A$ or $B$. We now ask what each of them is worth when it is all we are given.

## 2. From two ideals to one element

Let $R$ be any ring, and let $I$ and $J$ be two-sided ideals with $R = I \oplus J$. Where is the idempotent?

We know nothing about the elements of $I$ and $J$. The elements that every ring is sure to have are $0$ and $1$, and $0$ decomposes only as $0 + 0$. So decompose $1$. There are $e \in I$ and $f \in J$ with $1 = e + f$. In $\mathbb{Z}/6 = \lbrace 0, 3 \rbrace \oplus \lbrace 0, 2, 4 \rbrace$ this is the equation $1 = 3 + 4$.

::atom ring.split.outward

::atom ring.split.outward.proof

Two facts carry the proof. One is that $1 = e + f$. The other is that a product of an element of $I$ and an element of $J$ is $0$ in either order, because each of the two ideals absorbs it.

We did not ask for $e$ to be central. It is, because $er$ and $re$ are both the part of $r$ that lies in $I$. This needs the mixed products to vanish in both orders, and so it needs both ideals to be two-sided.

One of the ideals may be $\lbrace 0 \rbrace$. In $\mathbb{Z} = \lbrace 0 \rbrace \oplus \mathbb{Z}$ the decomposition of the identity is $1 = 0 + 1$, and $e = 0$.

::check check-02

So a summand can be recovered from one of its elements, as $I = Re$, and that element is easy to recognise: it is the one that acts as an identity on $I$. No other element of $I$ does, since if $e'$ does too, then $e = ee' = e'$.

::check check-03

## 3. From one element to a product

Now suppose that all we have is an element. Let $e$ be an idempotent of a ring $R$, and let $f = 1 - e$ be its partner. We do not yet ask that $e$ be central, so that we can see when we need it.

In $\mathbb{Z}/6$ we multiplied everything by $3$ and by $4$. Do the same here, and multiply on the right. Since $e + f = 1$, every $r$ is

$$r = re + rf .$$

An element $z$ of both $Re$ and $Rf$ can be written $z = ae$ and $z = bf$. Then $ze = ae^2 = ae = z$, and $ze = bfe = 0$. So $z = 0$. The set $Re$ is closed under sums and negatives, and $t(re) = (tr)e$ lies in it again, so it is a left ideal, and so is $Rf$. Finally, if we start from any $x \in Re$ and $y \in Rf$ and add them, then $xe = x$ and $ye = 0$, so the coordinates of $x + y$ are $x$ and $y$ again. This is what an idempotent gives without further hypotheses.

::atom ring.split.coordinates

We want more: the two coordinates should multiply separately. Take the first coordinates of $r$ and $s$. Their product is $(re)(se) = r\,(es)\,e$, while the first coordinate of $rs$ is $rse$. The two agree if the idempotent that stands between $r$ and $s$ can be moved past $s$, for then $r\,(es)\,e = r\,(se)\,e = rse$. This is where we ask $e$ to be central. For the first coordinate alone less can be enough: taking $r = 1$ shows that it multiplies separately exactly when $ese = se$ for every $s$. But we want both coordinates to multiply separately, and section 5 will show that this happens only if $e$ is central.

::atom ring.split.product

::atom ring.split.product.proof

Step 3 is the computation with which this section began. Two details of Step 2 are quoted from another proof, and they are short. If $e$ is central then so is $f$, since $fr = r - er = r - re = rf$. And $Re$ absorbs multiplication on the right, since $(re)s = r(es) = r(se) = (rs)e$, and the same works for $f$. So $Re$ and $Rf$ are two-sided ideals.

We have now passed in both directions, and the two proofs use different things. From the ideals to the element, the hypotheses were that $I$ and $J$ absorb on both sides and meet only in $0$, and the one tool was the decomposition of $1$. That $e$ commutes with everything was a conclusion. From the element to the ideals there is nothing to decompose, since $1 = e + (1 - e)$ is given. That $e^2 = e$ gives the splitting of the additive group. That $e$ is central is a hypothesis, and it is used twice: it makes the two summands two-sided, and it makes the coordinates multiply separately.

### The answer

Going there and back returns to the starting point. Begin with a central idempotent $e$ and form $R = Re \oplus Rf$ with $f = 1 - e$. The part of $1$ that lies in $Re$ is $e$, because $1 = e + f$ is a decomposition of the required kind and there is only one. Begin instead with two-sided ideals $R = I \oplus J$. The part $e$ of $1$ that lies in $I$ satisfies $I = Re$ and $J = R(1 - e)$. So **the ways of writing $R = I \oplus J$ with two-sided ideals $I$ and $J$, taken in this order, correspond one to one to the central idempotents of $R$.** If $R$ is not the zero ring, the idempotents $0$ and $1$ correspond to the two ways in which one summand is $\lbrace 0 \rbrace$. In the zero ring $0 = 1$, and these two ways are the same one, with both summands $\lbrace 0 \rbrace$. Every other central idempotent gives two nonzero ideals.

It follows that **a ring is isomorphic to a product of two nonzero rings if and only if it has a central idempotent other than $0$ and $1$.** If $e$ is such an idempotent, then $R$ is isomorphic to $Re \times R(1 - e)$. The identities $e$ and $1 - e$ of the two factors are not $0$, so neither factor is the zero ring. Conversely, let $\varphi : R \to A \times B$ be an isomorphism, with $A$ and $B$ nonzero, and let $e$ be the element with $\varphi(e) = (1, 0)$. Since $\varphi$ preserves products and is injective, the equations $(1, 0)^2 = (1, 0)$ and $(1, 0)\varphi(r) = \varphi(r)(1, 0)$ give $e^2 = e$ and $er = re$. And $(1, 0)$ is neither $(0, 0)$ nor $(1, 1)$, because $1 \neq 0$ in $A$ and in $B$. So $e$ is neither $0$ nor $1$.

This answers the question of the title.

In a commutative ring every element is central, and the question becomes whether $x^2 = x$ has a solution other than $0$ and $1$. For the integers modulo $n$ this can be settled by trial. Modulo $15$ trial finds two further solutions, $6$ and $10$.

::atom ring.spec.factors

Modulo $9$ there are none. More generally, let $p$ be a prime and $k \geq 1$, and suppose that $p^k$ divides $x(x - 1)$. The numbers $x$ and $x - 1$ differ by $1$, so $p$ does not divide them both. The one that $p$ does not divide contributes no factor $p$ to the product, so $p^k$ divides the other, and the class of $x$ is $0$ or $1$. So $\mathbb{Z}/p^k$ is not a product of two nonzero rings.

::check check-04

### Where such elements come from

The integers have no idempotents except $0$ and $1$, and yet $\mathbb{Z}/6$ and $\mathbb{Z}/15$ have others. They come from pairs of ideals. Let $I$ and $J$ now be two-sided ideals of a ring $R$ with $a + b = 1$ for some $a \in I$ and $b \in J$. We know that $R/(I \cap J)$ is isomorphic to $R/I \times R/J$, by the map that sends the class of $r$ to its two remainders. The element $b$ lies in $J$, and $b = 1 - a$ differs from $1$ by an element of $I$. So the class of $b$ is sent to $(1, 0)$, and the class of $a$ to $(0, 1)$. The classes of $b$ and $a$ in $R/(I \cap J)$ are therefore central idempotents, and each is the partner of the other.

The elements $a$ and $b$ themselves need not be idempotent. For $I = (2)$ and $J = (3)$ in $\mathbb{Z}$ we can take $a = 4$ and $b = -3$. Then $a^2 = 16$ is not $4$, but the difference $12$ lies in $I \cap J = (6)$. The class of $a$ in $\mathbb{Z}/6$ is $4$, and the class of $b$ is $3$. These are the two solutions we began with.

## 4. The other factor is forced

Suppose that we have found one summand $I$ of a ring. How much choice is left for the other?

For groups there can be a choice. In the abelian group $V_4 = \lbrace 1, a, b, ab \rbrace$, both $\langle b \rangle$ and $\langle ab \rangle$ meet $\langle a \rangle$ only in $1$, and both generate the group together with it. So $\langle a \rangle$ has two direct complements ([[grp.products.direct-factor]]).

In a ring, let $R = I \oplus J$ with two-sided ideals. We saw that every product of an element of $J$ and an element of $I$ is $0$. That is a condition on the elements of $J$ that mentions only $I$. It turns out that no other elements satisfy it.

::atom ring.split.complement-unique

::atom ring.split.complement-unique.proof

We can also say which ideals are summands. An ideal $I$ has a complement, that is, a two-sided ideal $J$ with $R = I \oplus J$, exactly when $I = Re$ for some central idempotent $e$. If there is a complement, section 2 gives $e$; and if $I = Re$, then $R(1 - e)$ is a complement by section 3.

In $\mathbb{Z}/12$, for example, the ideal $\lbrace 0, 4, 8 \rbrace$ consists of the multiples of the idempotent $4$, and its complement consists of the multiples of $1 - 4 = 9$, which are $0, 3, 6, 9$. The ideal $\lbrace 0, 6 \rbrace$ has no complement. The classes $r$ with $6r = 0$ are the even ones, so the only candidate is the ideal of even classes. It contains $6$, so it does not meet $\lbrace 0, 6 \rbrace$ only in $0$.

What do rings have that $V_4$ lacks? To see it, put a multiplication on the four elements of $V_4$ and follow the two halves of the proof. The last part, on groups with trivial centre, can be left out at a first reading.

::atom ring.split.complement-unique.comparison

::check check-05

## 5. An idempotent that does not commute

In the ring $M_2(\mathbb{Z})$ of $2 \times 2$ integer matrices, let $P$ be the diagonal matrix with diagonal entries $1$ and $0$, and let $Q = 1 - P$. Both are idempotent, and neither is $0$ or $1$. By section 3 the additive group splits, and here this says that a matrix is the sum of its two columns, each completed by zeros. It would be easy to believe that the ring splits as well.

::atom ring.split.two-sided

::atom ring.split.two-sided.witness

The same three matrices show that the coordinates do not multiply separately. The first coordinate of $X$ is $XP$. We have $QP = 0$ and $NP = N$, so the product of the first coordinates of $Q$ and $N$ is $0$. But $QN = N$, and its first coordinate is $NP = N$, which is not $0$.

The failure is not special to this example.

::atom ring.split.criterion

One direction is in section 3. The other follows from section 2. If $Re$ and $Rf$ are both two-sided, then $R = Re \oplus Rf$ is a decomposition into two-sided ideals. The theorem of section 2 says that the part of $1$ in the first ideal is central, and that part is $e$. The coordinates, too, multiply separately only if $e$ is central. Suppose that they do, and let $x \in Re$. Then $xf = 0$, so for every $s$ we have $(xs)f = (xf)(sf) = 0$, and $xs = (xs)e$ lies in $Re$. In the same way $Rf$ absorbs multiplication on the right. So both ideals are two-sided, and $e$ is central.

Thus an idempotent that is not central splits the additive group into two left ideals, and it does not split the ring.

::check check-06

Could some other idempotent split $M_2(\mathbb{Z})$? It would have to be central. Let $X = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ commute with $P$ and with the matrix $N$ above. From

$$XP = \begin{pmatrix} a & 0 \\ c & 0 \end{pmatrix}, \qquad PX = \begin{pmatrix} a & b \\ 0 & 0 \end{pmatrix}$$

we get $b = c = 0$. Then

$$XN = \begin{pmatrix} 0 & 0 \\ d & 0 \end{pmatrix}, \qquad NX = \begin{pmatrix} 0 & 0 \\ a & 0 \end{pmatrix}$$

gives $a = d$. So $X = a \cdot 1$, and $X^2 = X$ means $a^2 = a$, so $a$ is $0$ or $1$. The only central idempotents of $M_2(\mathbb{Z})$ are $0$ and $1$. This ring is not a product of two nonzero rings, although it has idempotents other than $0$ and $1$.

Whether an idempotent is central depends on the ring around it. The diagonal matrices in $M_2(\mathbb{Z})$ are multiplied entry by entry, so they form a commutative ring isomorphic to $\mathbb{Z} \times \mathbb{Z}$. In that ring $P$ is central, and it corresponds to $(1, 0)$.

### Two kinds of projection

If $e$ is a central idempotent, then $r \mapsto re$ is a ring map from $R$ onto $Re$, being the first coordinate of an isomorphism. It sends $e$ to the identity of $Re$. Its kernel is $Rf$: if $re = 0$ then $r = re + rf = rf$, and $(rf)e = 0$. So $Re$ is isomorphic to $R/Rf$ ([[ring.forced.image]]). In the language of quotients, the factor $Re$ is what remains of $R$ when $f$ is declared to be zero.

The map $X \mapsto XP$ on $M_2(\mathbb{Z})$ looks similar, and it is a projection of additive groups only. There is no factor behind it. Let us try to make one, by declaring $Q$ to be zero. Let $g$ be a ring map on $M_2(\mathbb{Z})$ with $g(Q) = 0$. Since

$$\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} Q\, N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} N = P ,$$

we get $g(P) = 0$ as well, and so $g(1) = g(P) + g(Q) = 0$. The target is the zero ring. In no quotient other than the zero ring does $Q$ become $0$ and $P$ become $1$.

::check check-07

## 6. An idempotent that is missing

In a commutative ring there is no question of centrality. The remaining obstacle is that there may be no idempotent to use. Sometimes one can see which element is missing.

Take $R = \mathbb{Z}[x]/(x^2 - 1)$. In this ring $x^2 = 1$, so $(1 + x)^2 = 1 + 2x + x^2 = 2(1 + x)$. The element $1 + x$ is not its own square, but it is wrong only by a factor of $2$. If we could divide by $2$, then $\tfrac12(1 + x)$ would satisfy

$$\bigl(\tfrac12(1 + x)\bigr)^2 = \tfrac14 \cdot 2(1 + x) = \tfrac12(1 + x) ,$$

and it would be an idempotent. Its partner would be $\tfrac12(1 - x)$. These have coefficients outside $\mathbb{Z}$. That alone does not show that $R$ has no other idempotents. To find them all, use what you know about the values of a polynomial at $1$ and $-1$. They are integers of equal parity, and every such pair occurs.

::atom ring.crt.values-at-one-and-minus-one

Part (c) follows from part (b). An idempotent of $R$ corresponds to a pair $(u, v)$ of integers of equal parity with $u^2 = u$ and $v^2 = v$. So $u$ and $v$ are each $0$ or $1$, and of the four pairs only $(0, 0)$ and $(1, 1)$ have equal parity. The pairs $(1, 0)$ and $(0, 1)$, which would split the ring, are the ones that parity excludes.

So $\mathbb{Z}[x]/(x^2 - 1)$ is not a product of two nonzero rings. It is isomorphic to a subring of $\mathbb{Z} \times \mathbb{Z}$, and each of its elements is known from two integers. But these integers cannot be chosen independently. To lie inside a product is less than to be one.

The missing $\tfrac12$ can also be seen in the ideals. In $\mathbb{Q}[x]$ we have

$$1 = \tfrac12(1 - x) + \tfrac12(1 + x) ,$$

where the first summand lies in $(x - 1)$ and the second in $(x + 1)$. This is an equation $a + b = 1$ as in section 3, and the class of $b = \tfrac12(1 + x)$ is the idempotent that goes to $(1, 0)$. In $\mathbb{Z}[x]$ there is no such equation. If $1 = (x - 1)g + (x + 1)h$ with integer polynomials $g$ and $h$, then putting $x = 1$ gives $1 = 2h(1)$, which is impossible.

::check check-08

::check check-09

## Looking back

The two unexpected solutions of $x^2 = x$ in $\mathbb{Z}/6$ are the pairs $(1, 0)$ and $(0, 1)$ of a product, seen from inside the ring. In any ring, a central idempotent other than $0$ and $1$ plays the same part, and without one the ring does not split.

The two summands of a ring are more closely tied than two direct factors of a group. Each is the set of elements that annihilate the other. For this the products across the two ideals had to vanish, and the identity had to be decomposed.

An idempotent can fail to split a ring because it does not commute, as in $M_2(\mathbb{Z})$. Or it can be missing, as in $\mathbb{Z}[x]/(x^2 - 1)$, where it would need a denominator that the integers do not have.

When a ring does split, its two factors are rings again, and we can ask of each of them whether it splits. For a finite ring this leads to the next question: into what pieces does a finite ring fall?

## Work

The first problem asks for both directions again, and it asks you to decide whether two proposed statements are correct as they stand. Try to give the two proofs without looking back. The second determines all the ideals of a product, with the pairs $(1, 0)$ and $(0, 1)$ as the tool. The third asks for all idempotents of the ring of real $2 \times 2$ matrices. When you have them, decide which are central; the computation in section 5 also works with real entries.

::problem x.ring.split.roman

::problem x.ring.ideals.product-ring

::problem x.ring.divisors.idempotent-matrices
