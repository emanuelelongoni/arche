---
id: grp.homs.first-isomorphism
status: draft
reading:
  - id: dev.grp.homs.first-isomorphism.dividing-out-the-kernel
    says: When a homomorphism gives a map on a quotient, and how to recognise a quotient by it.
  - id: dev.grp.homs.isomorphism-theorems.second-and-third
    says: The two other isomorphism theorems, each from one well chosen homomorphism.
  - id: dev.grp.products.goursat.matching-quotients
    says: What the subgroups of a product look like.
says: |-
  Let $f : G \to H$ be a homomorphism, let $K$ be its kernel, and let $\operatorname{im} f$ be the set of its values. Then
  $$G/K \cong \operatorname{im} f ,$$
  and the isomorphism sends the coset $aK$ to $f(a)$.
needs: 'A *homomorphism* is a map with $f(ab) = f(a)f(b)$; an *isomorphism* is one that is also one to one and onto. The *kernel* of $f$ is the set of all $a \in G$ with $f(a) = e$. It is a normal subgroup, so its cosets $aK$ form the group $G/K$, with $aK \cdot bK = abK$. The values form a subgroup of $H$, since $f(a)f(b) = f(ab)$ and $f(a)^{-1} = f(a^{-1})$. The sign $\cong$ says that there is an isomorphism, and $e$ is the identity, for addition $0$.'
techniques:
  - atom: tech.identify-a-quotient-by-a-surjection
    name: Name a quotient by a map
    says: 'To find out what $G/N$ is, look for a homomorphism out of $G$ that sends exactly the elements of $N$ to $e$. Then its values are the answer.'
  - atom: tech.check-well-definedness
    name: Ask whether the name matters
    says: 'A rule for cosets that uses a member of the coset has to give the same result for every member.'
  - atom: tech.fibres-are-cosets
    name: Look at what has the same value
    says: 'Two elements have the same value exactly when they lie in the same coset of the kernel. This is the whole theorem, except for the multiplication.'
neighbours:
  same:
    items:
      - name: Every homomorphism is a projection $G \to G/K$, then an isomorphism, then an inclusion
        says: 'The projection sends $a$ to $aK$, the isomorphism sends $aK$ to $f(a)$, and the inclusion takes the group of values into $H$.'
      - name: If $f$ is onto $H$, then $G/K \cong H$
        says: 'It looks weaker, but any homomorphism is onto the group of its own values. Apply it to that group in place of $H$.'
  stronger:
    items:
      - atom: grp.homs.quotient-universal-property
        name: Passing through a quotient
        says: 'Let $N$ be normal in $G$ and contained in the kernel of $f$. Then $aN \mapsto f(a)$ is a homomorphism on $G/N$, with the same values as $f$ and with the kernel $K/N$. For $N = K$ this is the theorem.'
  weaker:
    items:
      - atom: grp.homs.order-of-image-finite-domain
        name: 'If $G$ is finite, then $|G| = |K| \cdot |\operatorname{im} f|$'
        says: 'It counts the cosets and forgets how they are multiplied.'
      - atom: grp.homs.injective-iff-trivial-kernel
        name: A homomorphism is injective exactly when its kernel is $\lbrace e \rbrace$
        says: Then $G$ itself is a copy of the group of values.
  elsewhere:
    items:
      - atom: grp.order.canonical-factorisation
        name: Any map between sets
        how: the same without multiplication
        says: 'The sets of elements with equal value correspond to the values. For a homomorphism these sets are the cosets of the kernel.'
      - atom: grp.linear.rank-nullity
        name: Rank and nullity
        how: a consequence, for vector spaces
        says: 'For a linear map $f$ on $V$ the space $V/\ker f$ is a copy of the image. If $V$ has finite dimension, then $\dim V = \dim \ker f + \dim \operatorname{im} f$.'
      - atom: alg.structures.first
        name: Rings, modules, lattices and others
        how: the same for all of them
        says: 'In general one uses the relation “$f(a) = f(b)$” in place of a kernel. In groups, rings and modules the kernel already tells everything about this relation. In a lattice with a least element $0$, the elements sent to $0$ need not tell everything.'
  confused:
    items:
      - atom: grp.homs.false-quotient-is-codomain
        name: $G/K \cong H$ for every $f$
        says: 'False: the theorem speaks of the values. If $f$ sends all of $\mathbb{Z}$ to $0$ in $\mathbb{Z}$, then $K = \mathbb{Z}$. So $G/K$ has one element, and $H = \mathbb{Z}$ has more.'
      - atom: grp.homs.false-kernel-times-image
        name: $G \cong K \times \operatorname{im} f$
        says: 'False: doubling the remainders modulo $4$ has two elements in the kernel and two values. But in a product of two groups with two elements every element is its own inverse, and $1$ modulo $4$ is not.'
      - atom: grp.homs.false-iso-subgroups-iso-quotients
        name: If $N \cong M$, then $G/N \cong G/M$
        says: 'False: in $\mathbb{Z}$ all subgroups except $\lbrace 0 \rbrace$ are isomorphic, but the quotients by them have every finite size $n \ge 1$.'
  next:
    items:
      - atom: grp.homs.second-isomorphism
        name: The second isomorphism theorem
        says: 'Let $H$ be a subgroup and $N$ a normal subgroup of one group. Then $HN/N \cong H/(H \cap N)$. Apply the theorem to $h \mapsto hN$ on $H$.'
      - atom: grp.homs.third-isomorphism
        name: The third isomorphism theorem
        says: 'Let $N \subseteq M$ be normal subgroups of $G$. Then $(G/N)/(M/N) \cong G/M$. Apply the theorem to $aN \mapsto aM$ on $G/N$.'
---

## The score after deuce

:::note
![lead]
*Scores and leads.* Each dot is a score. All scores on one line have the same lead, and it is written at the end of the line. The dark scores have the lead $0$: they form $K$. When both players win a point, one moves along the line.
:::

In a game of tennis the umpire at first calls out the points of both players. But once both have won three points, only the lead still counts. Whoever is two points ahead has won. So from then on the umpire says only “deuce”, or “advantage” and the name of the player, and nobody misses anything.

What has been left out? That both players won a point. A score of $7:6$ and a score of $4:3$ count as the same. And now a question that sounds almost too simple. If one leaves out *just this*, that both win a point, and nothing else: is the lead then all that is left? Or is there something more to a score, which the umpire has forgotten to say?

Let us calculate. We allow all pairs of whole numbers $(a, b)$ as scores, negative ones too, so that points can be taken back. They form a group under addition. The lead is $f(a, b) = a - b$. This is a homomorphism, for leads add up when scores do. What it sends to $0$ are the scores $(k, k)$. These are what is left out, and they form a subgroup $K$.

:::write nothing-more short | Is there anything more?
Suppose two scores $(a, b)$ and $(c, d)$ have the same lead. Show that one gets from one to the other by adding some $(k, k)$. What does this say about the question?
+++ hint
Write $a - b = c - d$ in another way, with $a$ and $c$ on the same side.
+++
From $a - b = c - d$ follows $a - c = b - d$. Call this number $k$. Then $(a, b) = (c, d) + (k, k)$. So scores with the same lead differ only by points that both have won. If these do not count, there is one class of scores for each lead, and nothing more to say.
:::

Every whole number $n$ is a lead, that of $(n, 0)$. And leads add up when scores do. So the group $\mathbb{Z}^2/K$, whose elements are the lines in the picture, is a copy of $\mathbb{Z}$. We did not have to think about how lines are added. We found a map which forgets exactly what we wanted to forget, and looked at its values.

The theorem says that this always works. Here are some more places.

| The map $f$ | What goes to $e$ | The values | So |
| --- | --- | --- | --- |
| the lead, from $\mathbb{Z}^2$ to $\mathbb{Z}$ | all $(k, k)$ | $\mathbb{Z}$ | $\mathbb{Z}^2/K \cong \mathbb{Z}$ |
| the remainder modulo $n \ge 1$ of a whole number | the multiples of $n$ | all remainders | $\mathbb{Z}/n\mathbb{Z}$ is the group of remainders |
| $k \mapsto g^k$, from $\mathbb{Z}$ to any group | the multiples of the order of $g$, or only $0$ | the powers of $g$ | [every cyclic group](/atom/grp.foundations.cyclic-classification) is a copy of $\mathbb{Z}$ or of a $\mathbb{Z}/n\mathbb{Z}$ |
| $z \mapsto \lvert z \rvert$, for complex $z \ne 0$ | the circle $\lvert z \rvert = 1$ | the positive real numbers | circles round $0$ are multiplied like their radii |
| the determinant of invertible $n \times n$ matrices over a field, $n \ge 1$ | determinant $1$ | the field without $0$ | the quotient is commutative, the matrices are not for $n \ge 2$ |
| $g \mapsto (x \mapsto gxg^{-1})$, from $G$ to the isomorphisms $G \to G$ | what commutes with all of $G$, called $Z(G)$ | these conjugations, called $\operatorname{Inn}(G)$ | [$G/Z(G) \cong \operatorname{Inn}(G)$](/atom/grp.homs.inner-automorphisms) |

## How one uses it

To say what a quotient $G/N$ is, one seldom has to calculate with cosets. It is enough to find the right map.

1. *Guess what is left* when the elements of $N$ do not count. For this one asks: what do all elements of a coset have in common?
2. *Write it as a map* $f$ on $G$, and check that it is a homomorphism.
3. *Find its kernel.* It must be $N$, not only contain it.
4. *Find its values.* They are the answer.

:::note
*What if step 3 fails?* If the kernel is larger than $N$, the map forgets too much: different cosets of $N$ get the same value. Look for a second thing that the elements of a coset share. If the kernel does not contain $N$, the elements of a coset do not all have the same value, and the guess was wrong.
:::

::drills name-it

The theorem is also used in the other direction. Suppose one knows $G$, and wants to know which groups can occur as the group of values of a homomorphism on $G$. By the theorem each is a copy of a quotient of $G$. And every quotient $G/N$ occurs, for the map $a \mapsto aN$. So the answer lies in $G$ alone. If $G$ is finite, the number of values is $|G|/|K|$, a divisor of $|G|$. And if $H$ is finite, it also divides $|H|$. For the values form a subgroup of $H$, and the size of a subgroup divides the size of the group. This is [Lagrange’s theorem](/atom/grp.cosets.lagrange).

::drills sizes

## Three proofs

The first two begin with the same observation. The third finds its own way.

:::claim same-value | What has the same value
Let $f : G \to H$ be a homomorphism with kernel $K$. Then $f(a) = f(b)$ exactly when $aK = bK$.
+++
Multiply $f(a) = f(b)$ from the left by $f(b)^{-1} = f(b^{-1})$. It says the same as $f(b^{-1}a) = e$, that is, $b^{-1}a \in K$. This means that $a = bk$ with some $k \in K$. Then $aK = bkK = bK$. And if $aK = bK$, then $a = ae$ lies in $bK$, so $a = bk$ with some $k \in K$.
:::

### By checking

:::note
![threesteps]
*One map in three steps.* First the elements of a coset are put together. Then each coset is matched with its value. Then the group of values, inside the inner outline, is seen as a part of $H$.
:::

Send $aK$ to $f(a)$. If $aK = bK$, then $f(a) = f(b)$, so it does not matter by which member the coset is named. If $f(a) = f(b)$, then $aK = bK$, so different cosets have different values. Every value $f(a)$ comes from the coset $aK$. And $aK \cdot bK = abK$ goes to $f(ab) = f(a)f(b)$. So this is an isomorphism from $G/K$ to $\operatorname{im} f$.

### By carrying the multiplication back

The cosets of $K$ correspond to the values of $f$, one to one. Now the values form a group. So multiply two cosets as one multiplies their values. Then the cosets form a group, and it is a copy of $\operatorname{im} f$. There is nothing to check, one has only given the values new names. What is the product of $aK$ and $bK$? The coset with the value $f(a)f(b) = f(ab)$, and this is $abK$. So the group we have made is $G/K$.

### By asking less first

Let $N$ be any normal subgroup of $G$ with $N \subseteq K$. If $aN = bN$, then $a = bn$ with $n \in N$, and $f(a) = f(b)f(n) = f(b)$. So $aN \mapsto f(a)$ is a map on $G/N$. It is a homomorphism, for $aN \cdot bN = abN$ goes to $f(ab) = f(a)f(b)$, and it has the same values as $f$. It sends $aN$ to $e$ exactly when $a \in K$. So its kernel consists of the cosets of $N$ that lie in $K$. If $N = K$, there is only one such coset, $K$ itself. And a homomorphism that sends only the identity to $e$ is injective. So $G/K \cong \operatorname{im} f$.

|  | By checking | By carrying back | By asking less |
| --- | --- | --- | --- |
| Where does one begin? | with $G/K$ | with the values | with $G/N$, for any normal $N \subseteq K$ |
| Must one know before that $G/K$ is a group? | yes | no, it comes out | yes, for $G/N$ |
| What else does one get? | nothing, but it is the shortest | the product of cosets of a kernel makes sense, and why | a map on every $G/N$ with $N \subseteq K$, and what it still forgets |
| Where does it go on? | to be used at once | to all sorts of algebraic structures | to the third isomorphism theorem |

::proofs quotient-values

::drills limits

:::write from-memory proof | From memory
Prove the theorem without looking back. Mark the place where you use that $K$ is the whole kernel, and not only a part of it.
+++ hint
There are four things to show: the rule makes sense, it respects products, it is injective, and it reaches every value.
+++
Let $K$ be the kernel of $f$, and put $g(aK) = f(a)$.

*It makes sense.* If $aK = bK$, then $a = bk$ with $k \in K$, and $f(a) = f(b)f(k) = f(b)$.

*It respects products.* $g(aK \cdot bK) = g(abK) = f(ab) = f(a)f(b) = g(aK)g(bK)$.

*It is injective.* If $g(aK) = g(bK)$, then $f(b^{-1}a) = f(b)^{-1}f(a) = e$. So $b^{-1}a \in K$ and $aK = bK$. **This is the place.** For a smaller subgroup in place of $K$ it would not follow.

*It reaches every value.* The value $f(a)$ is $g(aK)$.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write two-swaps proof | Two exchanges are enough
Let $f(a, b, c) = 6a + 10b + 15c$ for whole numbers $a, b, c$. Let $K$ be the subgroup of $\mathbb{Z}^3$ that is generated by $(5, -3, 0)$ and $(5, 0, -2)$. Show that $\mathbb{Z}^3/K \cong \mathbb{Z}$.
+++ hint
Both triples have the value $0$. So $K$ is contained in the kernel. You need the other direction too.
+++ hint
Let $6a + 10b + 15c = 0$. Is $c$ even? Subtract a multiple of the second triple so that $c$ becomes $0$.
+++
The map $f$ is a homomorphism from $\mathbb{Z}^3$ to $\mathbb{Z}$. Its values are all whole numbers, since $f(1, 1, -1) = 1$.

Its kernel is $K$. Since $30 - 30 = 0$, both triples are in the kernel. Let $6a + 10b + 15c = 0$. Then $15c$ is even, so $c = -2m$ for some $m$. Subtract $m \cdot (5, 0, -2)$. What is left is $(a', b, 0)$ with $6a' + 10b = 0$, that is, $3a' = -5b$. So $3$ divides $b$. Write $b = -3l$, then $a' = 5l$. Altogether
$$(a, b, c) = l \cdot (5, -3, 0) + m \cdot (5, 0, -2) .$$

By the theorem $\mathbb{Z}^3/K \cong \mathbb{Z}$.
:::

:::write a-quotient-like-itself line | The same again
Find a group $G$ and a normal subgroup $N$ with more than one element, such that $G/N \cong G$.
+++ hint
By the theorem you need a homomorphism from $G$ onto $G$ that is not injective. Can $G$ be finite?
+++
Take the complex numbers except $0$, under multiplication, and $f(z) = z^2$. Every such number is a square, so $f$ is onto. The kernel is $\lbrace 1, -1 \rbrace$. So the quotient by $\lbrace 1, -1 \rbrace$ is isomorphic to the group itself. A finite group is not like this, since $G/N$ would have fewer elements.
:::

::problem x.grp.homs.first-isomorphism.13
