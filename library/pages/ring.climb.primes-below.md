---
id: ring.climb.primes-below
status: draft
reading:
  - id: dev.ring.noether.pieces.plane-and-line
    says: How one finds the theorem, cutting the solutions of equations into pieces.
  - id: dev.ring.noether.primary.thick-point
    says: What one can say about the ideal itself, and not only about its zeros.
says: |-
  Let $R$ be a commutative Noetherian ring and $I$ an ideal. Then there are finitely many prime ideals $P_1, \dots, P_n$, not necessarily different, that contain $I$ and whose product lies in $I$. Every prime ideal over $I$ contains one of them. An element has a power in $I$ **exactly if** it lies in all of them.
needs: 'Prime ideals: a product lies in $P$ only if a factor does, and $P$ is not the whole ring. And that in a Noetherian ring [every nonempty family of ideals has a member that lies in no larger one](/atom/ring.chains.maximal). The empty product, for $n = 0$, is the whole ring.'
techniques:
  - name: Take the largest exception
    says: 'To show something for all ideals of a Noetherian ring, take an ideal for which it fails and that lies in no larger one of this kind. For all larger ideals it holds.'
  - name: Cut at a product
    says: 'If $ab$ lies in $I$ and neither factor does, go on with $I + (a)$ and $I + (b)$. Both are larger, and their product lies in $I$.'
  - name: Choose one element from each
    says: 'If a prime ideal $Q$ contains no $P_i$, take an $a_i$ from each $P_i$ outside $Q$. The product $a_1 \cdots a_n$ lies in all $P_i$ and not in $Q$.'
neighbours:
  stronger:
    items:
      - atom: ring.primary.decomposition
        name: Primary decomposition
        says: 'The ideal itself is a finite intersection of simple ones, and not only its radical.'
  elsewhere:
    items:
      - atom: ring.depth.associated
        name: One partner for all
        how: only alike
        says: 'There too one gets finitely many prime ideals. They are what kills single elements of a module, and there can be more of them than minimal ones.'
  confused:
    items:
      - atom: ring.climb.false-prime-power
        name: Is a power of a prime ideal primary?
        says: 'The product of the $P_i$ lies in $I$. This does not say that $I$ is a product of prime ideals or an intersection of their powers.'
  next:
    items:
      - atom: ring.artinian.when
        name: Down and up in a commutative ring
        says: 'If all prime ideals are maximal, their product cuts the ring into finitely many layers, and each layer is a vector space.'
---

## One exponent for all

Let $N$ be an ideal of a commutative Noetherian ring in which each element $a$ has some power $a^k = 0$. The exponent $k$ may be another one for each $a$. Is there a number $n$ such that *every* product of $n$ elements of $N$ is $0$, also of different ones?

Yes. Apply the theorem to $I = 0$. There are prime ideals with $P_1 \cdots P_n = 0$. Each $a$ in $N$ has a power that is $0$, so it lies in every $P_i$. A product $a_1a_2 \cdots a_n$ of elements of $N$ therefore lies in $P_1P_2 \cdots P_n = 0$.

One sees the use of the prime ideals. They do not depend on the elements, so they give a number that does not depend on them either.

:::note
![axes]
*The third line of the table.* Where $xy = yz = zx = 0$, two of the three coordinates are $0$. These are the three axes.
:::

| Ideal $I$ | in the ring | prime ideals over $I$ with a product in $I$ |
| --- | --- | --- |
| $(72)$ | $\mathbb{Z}$ | $(2), (2), (2), (3), (3)$ |
| $(xy, xz)$ | $K[x, y, z]$ | $(x), (y, z)$ |
| $(xy, yz, zx)$ | $K[x, y, z]$ | $(x, y), (y, z), (z, x)$ |
| $(x^2, xy)$ | $K[x, y]$ | $(x), (x, y)$ |
| $(x^2y)$ | $K[x, y]$ | $(x), (x), (y)$ |

:::pause
In the fourth line, can one leave out $(x, y)$, since it contains $(x)$? Can one take $(x)$ twice instead?
+++
$(x)$ alone is not enough, since $x$ does not lie in $(x^2, xy)$. But $(x) \cdot (x) = (x^2)$ lies in the ideal. So the pair $(x), (x)$ does as well. The list is not determined. Only the smallest prime ideals over $I$ must appear in each list, here $(x)$.
:::

::drills lists

## The move it allows

- *Go to the pieces.* To show something about the zeros of $I$, or about elements with a power in $I$, it is enough to look at finitely many prime ideals. Modulo a prime ideal a product is $0$ only if a factor is.
- *Count the bottom.* Every prime ideal over $I$ contains a minimal one, and there are only finitely many minimal ones. If infinitely many prime ideals are minimal over one ideal, the ring is not Noetherian.
- *One exponent.* If each element of $J$ has a power in $I$, then a power of the whole ideal $J$ lies in $I$.

::drills use

## Two proofs

Only the first sentence of the theorem needs an idea. [The others follow](/atom/ring.climb.primes-below.proof) by choosing one element from each $P_i$.

**The largest exception.** Suppose that there are ideals without such prime ideals. Let $I$ be one that lies in no larger one. It is not the whole ring, and it is not prime, for otherwise the empty list or the list $I$ would do. So there are $a, b$ outside $I$ with $ab$ in $I$. The larger ideals $I + (a)$ and $I + (b)$ have lists. Put the two lists together. The product of all prime ideals on them lies in

$$(I + (a))(I + (b)) \subseteq I + (ab) = I ,$$

and all of them contain $I$. So $I$ has a list too, a contradiction.

**The tree of cuts.** Begin with $I$. If an ideal is prime or the whole ring, stop there. Otherwise choose $a, b$ outside it whose product is inside, and go on with the two larger ideals. Along each branch the ideals climb, so each branch ends. A tree in which each point has at most two successors and every branch ends [has only finitely many points](/read/dev.ring.noether.pieces.plane-and-line). Take the prime ideals at the ends. At each point the product of the ideals at the ends above it lies in the ideal at this point. This is clear at the ends, and going down it follows from $(J + (a))(J + (b)) \subseteq J$. At the root it is the claim.

::proofs primes-below

The cut is the same. The second proof makes all cuts, and must then show that the tree is finite. The first makes only one, at an ideal where the rest is known already. In return the second shows a way to find the list, if one can tell whether an ideal is prime and can find $a$ and $b$ if it is not. The first finds nothing.

::drills which-proof

## No condition can be spared

This is the first proof, line by line. An ideal is called *bad* if it has no finite list of prime ideals as in the theorem.

::bench ring.climb.primes-below

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write reduced-embeds proof | Inside finitely many fields
Let $R$ be a commutative Noetherian ring in which $a^k = 0$ holds only for $a = 0$, for every $k \ge 1$. Show that there are finitely many fields $F_1, \dots, F_n$ and a one-to-one map $R \to F_1 \times \cdots \times F_n$ that respects sums and products and sends $1$ to $1$.
+++ hint
Which elements lie in all $P_i$, if $P_1 \cdots P_n = 0$?
+++
Take prime ideals with $P_1 \cdots P_n = 0$. An element $a$ that lies in all of them has $a^n \in P_1 \cdots P_n$ for $n \ge 1$, so $a^n = 0$ and $a = 0$. (If $n = 0$, then $R = 0$, and the empty product of fields will do.) So the map that sends $a$ to its classes in $R/P_1, \dots, R/P_n$ is one to one. It respects sums and products. In $R/P_i$ a product is $0$ only if a factor is, and $1 \ne 0$. So $R/P_i$ lies in its field of fractions $F_i$.
:::

:::write idempotents proof | Only finitely many switches
Let $R$ be a commutative Noetherian ring. An element $e$ with $e^2 = e$ is called *idempotent*. Show that $R$ has only finitely many idempotent elements, and at most $2^n$, if $n$ is the number of minimal prime ideals.
+++ hint
What is $e$ modulo a prime ideal?
+++ hint
Let $e$ and $f$ be the same modulo each minimal prime ideal. What does the theorem say about $e - f$? Compute $(e - f)^3$.
+++
Modulo a prime ideal $P$ we have $e(e - 1) = 0$, so $e$ is $0$ or $1$ there. Let $P_1, \dots, P_n$ be the minimal prime ideals. Each idempotent element gives a row of $n$ entries $0$ or $1$, its classes modulo the $P_i$. There are at most $2^n$ rows.

Let $e$ and $f$ give the same row. Then $d = e - f$ lies in all minimal prime ideals, and hence in all prime ideals. By the theorem for $I = 0$ a power of $d$ is $0$. Now
$$d^3 = e - 3ef + 3ef - f = d .$$
So $d = d^3 = d^9 = \cdots$, and hence $d = 0$. So $e = f$, and there are at most $2^n$ idempotent elements.
:::

::problem x.ring.climb.nilpotent-family
