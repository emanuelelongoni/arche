---
id: grp.homs.simple-group
status: draft
reading:
  - id: dev.grp.series.jordan-holder.two-routes-down
    says: Finite groups consist of simple ones, and the list of the pieces is always the same.
says: 'A group $G$ is *simple* if it has more than one element and if $\lbrace e \rbrace$ and $G$ are its only normal subgroups.'
needs: 'A subgroup $N$ is *normal* if $gng^{-1}$ lies in $N$ for all $n$ in $N$ and all $g$ in $G$. What a homomorphism and a quotient $G/N$ are.'
techniques:
  - atom: tech.build-normal-subgroups-from-classes
    name: Add up class sizes
    says: A normal subgroup consists of whole classes. In a small group one adds the sizes, with $1$ for $e$, and looks whether the sum divides the number of elements.
  - atom: tech.act-on-cosets
    name: Let the group act
    says: A simple group with a subgroup of index $n \ge 2$ permutes the $n$ cosets, and different elements do different things. So it has at most $n!$ elements.
  - atom: tech.trap-a-commutator-in-two-normal-subgroups
    name: Make a commutator
    says: If $n$ lies in a normal subgroup $N$, so does $gng^{-1}n^{-1}$ for every $g$. Often this element is simpler than $n$.
neighbours:
  same:
    items:
      - atom: grp.homs.homs-from-simple
        name: Every homomorphism from $G$ forgets nothing or everything
        says: For a group with more than one element this says the same, since the normal subgroups are the kernels.
  weaker:
    items:
      - atom: grp.homs.simple-abelian
        name: No subgroups at all except $\lbrace e \rbrace$ and $G$
        says: If $G$ has more than one element, it then has a prime number of elements. These are also all the commutative simple groups.
  stronger:
    items:
      - atom: grp.series.characteristically-simple-group
        name: Only two characteristic subgroups
        says: Now only those subgroups count that every automorphism keeps. For finite groups this gives the products of copies of a single simple group.
  elsewhere:
    items:
      - name: Prime numbers
        how: only alike
        says: A finite group consists of simple pieces, as a number consists of primes. But the pieces do not determine the group.
      - name: A field, among commutative rings
        how: only alike
        says: A commutative ring with $1 \ne 0$ is a field exactly if it has only two ideals. There, too, every homomorphism to a ring with $1 \ne 0$ is injective.
  confused:
    items:
      - atom: grp.homs.false-simple-has-no-subgroups
        name: A group without subgroups
        says: $A_5$ is simple and has $59$ subgroups. Only none of them, except the two, is normal.
      - name: An easy group
        says: Simple groups are not easy. The word means that the group is in one piece.
  next:
    items:
      - atom: grp.permutations.an-simple
        name: The even permutations of five or more things
        says: The first endless family of simple groups that are not commutative.
      - atom: grp.linear.psl-simple
        name: Groups of matrices over small fields
        says: The second one. It contains the simple group with $168$ elements.
      - atom: grp.series.jordan-holder
        name: The theorem of Jordan and Hölder
        says: The simple pieces of a finite group do not depend on how one takes it apart.
---

## A coarse report

Somebody turns a solid so that it covers its old place, and tells you only a part of what was done. The report has to be such that from the reports on two turns you can work out the report on both together.

For a cube there is such a report. The cube has four long diagonals, and a turn permutes them. *Is the permutation even or odd?* One word is enough: two odd turns together are even. So the report forgets much, but not everything.

:::write guess line
A regular dodecahedron can be turned in sixty ways. Is there a report for it that tells something, but not everything?
:::

There is none. Whoever wants to forget a single one of the sixty turns, apart from doing nothing, has to forget them all.

A report is a homomorphism $f$. What it reports as "nothing" are the elements $x$ with $f(x) = e$, and they form [a normal subgroup](/atom/grp.cosets.normal-subgroup). A group without coarse reports is a group whose only normal subgroups are $\lbrace e \rbrace$ and itself. That is what the word *simple* says.

| Group | Is it simple? | Why |
| --- | --- | --- |
| a group with a prime number of elements | yes | There is no room for a subgroup. |
| the turns of a dodecahedron, a copy of $A_5$ | yes | The class sizes do not fit. |
| the turns of a cube, a copy of $S_4$ | no | The even ones form half. |
| the whole numbers | no | The even numbers. |
| the invertible real matrices with two rows | no | Those of determinant $1$. |

:::pause
Is the group with one element simple?
+++
No. It has only one normal subgroup, which is both $\lbrace e \rbrace$ and the group. The definition asks for more than one element. The reasons come below.
:::

## The move it allows

If $G$ is simple and you have a homomorphism $f$ from $G$ to any group whatever, you need to look at only *one* element $x \ne e$.

- If $f(x) = e$, then $f$ sends everything to $e$.
- If $f(x) \ne e$, then $f$ is injective, and $G$ sits inside the other group.

Here is how one uses it. Let $G$ be simple with a subgroup $H$ of index $5$. Then $G$ permutes the five cosets of $H$. This gives a homomorphism $G \to S_5$. It does not send everything to $e$, because $G$ carries $H$ to every other coset. So it is injective, and $G$ has at most $120$ elements. *One subgroup has bounded the whole group.*

::drills use-it

## Nothing or everything

Take away one of the three conditions, and see which lines fall.

::bench grp.homs.simple-group

The other direction is true as well. If $G$ has a normal subgroup $N$ that is neither $\lbrace e \rbrace$ nor $G$, then $x \mapsto xN$ is a homomorphism to $G/N$ that forgets something, but not everything.

## How one sees it

To show that a group is *not* simple, one normal subgroup is enough. To show that it is, one has to exclude all. For small groups the sizes of the classes help. In $A_5$ [they are $1, 12, 12, 15, 20$][^classes].

[^classes]: ![classes]
  The sixty elements of $A_5$ in their five classes. A normal subgroup consists of whole classes and contains $e$.

A normal subgroup is a union of classes and contains $e$. So its size is $1$ plus some of the numbers $12, 12, 15, 20$. And it divides $60$.

:::pause
Which sizes remain?
+++
If one takes at least one class but not all, one gets $13, 16, 21, 25, 28, 33, 36, 40, 45$ or $48$. None of them divides $60$. So only $1$ and $60$ remain, and $A_5$ is simple.
:::

::drills recognise

## Why *normal*, and why more than one element

*Why not "without subgroups"?* Then only the groups with a prime number of elements would remain. A subgroup that is not normal does not help to take a group apart: the cosets do not form a group. So the definition asks only for what can be used.

*Why is the group with one element excluded?* For the same reason for which $1$ is not a prime number. We want to say that a finite group has a definite number of simple pieces. If a piece could consist of one element, one could insert as many of them as one likes.

*Why not only finite groups?* The definition does not need it. [The even permutations of the natural numbers that move only finitely many](/atom/grp.permutations.finitary-alternating-group-simple) form an infinite simple group.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write two-copies proof | Two copies side by side
Let $G$ be a simple group that is not commutative.

(a) Show that $e$ is the only element that commutes with every element of $G$.

(b) Show that $G \times G$ has exactly four normal subgroups.

(c) How many has $G \times G$ if $G$ has $p$ elements, $p$ prime?
+++ hint
For (b), let $(a, b)$ lie in a normal subgroup with $a \ne e$. Conjugate with $(g, e)$.
+++ hint
For (c), count elements that are not $e$. How many lie in a subgroup with $p$ elements?
+++
(a) The elements that commute with everything form a normal subgroup. It is not $G$, because $G$ is not commutative. So it is $\lbrace e \rbrace$.

(b) Let $N$ be normal in $G \times G$, and let $(a, b)$ lie in $N$ with $a \ne e$. By (a) there is a $g$ with $ga \ne ag$. Since $N$ is normal, it contains
$$(g, e)(a, b)(g, e)^{-1}(a, b)^{-1} = (gag^{-1}a^{-1},\ e),$$
and the first entry is not $e$. The elements $x$ with $(x, e)$ in $N$ form a normal subgroup of $G$. It is not $\lbrace e \rbrace$, so it is $G$. So $N$ contains all $(x, e)$. In the same way $N$ contains all $(e, y)$ if it has an element whose second entry is not $e$.

So there are four cases. Both kinds of elements occur: then $N$ contains all $(x, e)(e, y)$ and is $G \times G$. Only the first entries vary: then $N = G \times \lbrace e \rbrace$. Only the second: $N = \lbrace e \rbrace \times G$. Neither: $N$ is trivial. All four are normal, and they are different.

(c) The group is commutative, so all subgroups are normal. Their sizes are $1$, $p$ or $p^2$. Each of the $p^2 - 1$ elements other than $e$ has order $p$ and generates a subgroup with $p$ elements. Each such subgroup contains $p - 1$ of them. So there are $\frac{p^2 - 1}{p - 1} = p + 1$ subgroups with $p$ elements, and $p + 3$ in all.
:::

:::write infinite proof | An infinite simple group
Let $G$ be an infinite simple group. Show that every subgroup $H \ne G$ has infinitely many cosets.
+++ hint
Suppose there are $n$ cosets. Where does $G$ go?
+++
Suppose that $H$ has $n$ cosets, $n \ge 2$. The group $G$ permutes them by $g \cdot xH = gxH$. This is a homomorphism from $G$ to the permutations of $n$ things. An element $g$ outside $H$ carries $H$ to $gH \ne H$, so not everything is sent to the identity. Since $G$ is simple, the homomorphism is injective. So $G$ has at most $n!$ elements, and it is not infinite.
:::

::problem x.grp.homs.simple-groups.10
