---
id: grp.permutations.a4-no-subgroup-of-order-6
status: draft
reading: dev.grp.cosets.lagrange.equal-cosets
needs: '$A_4$ is the group of the even permutations of $1, 2, 3, 4$. It has $12$ elements: $e$, the three products of two
  disjoint transpositions such as $(1\,2)(3\,4)$, and the eight 3-cycles. *Lagrange’s theorem*: the number of elements
  of a subgroup divides that of the group.'
techniques:
  - atom: tech.index-two-contains-squares
    name: Collect the squares
    says: A subgroup of index $2$ contains the square of every element. Reach for it when a group seems to have no
      subgroup of half its size.
  - atom: tech.sieve-the-orders
    name: Sieve by divisors, then look
    says: Divisibility gives the list of sizes that are possible. It never shows that a size occurs. For each number that
      is left, one must find a subgroup or find an obstacle.
neighbours:
  same:
    items:
      - name: $A_4$ has no subgroup of index $2$
        says: 'The index of a subgroup with $6$ elements would be $12/6 = 2$.'
      - name: Every homomorphism from $A_4$ to a group with two elements sends everything to $e$
        says: The kernel of any other one would have index $2$. Conversely a subgroup $H$ of index $2$ gives one, that sends
          $H$ to $e$ and the rest to the other element.
  stronger:
    items:
      - atom: grp.permutations.an-has-no-subgroup-of-index-two
        name: No $A_n$ has a subgroup of index $2$
        says: 'The first proof above carries over: $3$-cycles are squares, and they generate $A_n$.'
  elsewhere:
    items:
      - atom: fld.galois.correspondence
        name: A field extension of degree $4$ with no field in between
        how: carried over by Galois theory
        says: Let $M$ over $F$ be a Galois extension whose group is $A_4$, and let $L$ belong to the subgroup of the powers of
          $(1\,2\,3)$. Then $[L:F] = 4$. A field strictly between would belong to a subgroup with $6$ elements. So a
          number $4 = 2 \cdot 2$ does not promise two steps of degree $2$.
  confused:
    items:
      - atom: grp.permutations.false-a4-is-simple
        name: “$A_4$ is simple”
        says: 'False: $e$ and the three products of two transpositions form a normal subgroup $V$. What is missing is only
          the size $6$.'
      - atom: grp.abelian.converse-of-lagrange
        name: The same question for commutative groups
        says: There every divisor of the order is the order of a subgroup.
      - atom: grp.actions.cauchy
        name: Cauchy’s theorem
        says: promises an element, and so a subgroup, for each *prime* divisor. $6$ is not a prime.
---

## Looking for one

:::note
*Fail first.* Before one proves that something does not exist, it is worth trying to build it. How the attempt breaks is often the proof.
:::

Lagrange’s theorem allows subgroups of $A_4$ with $1, 2, 3, 4, 6$ and $12$ elements. Five of these numbers occur: $\lbrace e \rbrace$, the powers of $(1\,2)(3\,4)$, the powers of $(1\,2\,3)$, the group $V$ of $e$ and the three products of two transpositions, and $A_4$. Is there one with $6$?

:::write build short | Try to build it
A subgroup $H$ with $6$ elements has an element of order $2$ and one of order $3$, by Cauchy’s theorem. Say it contains $a = (1\,2\,3)$ and $d = (1\,2)(3\,4)$. Multiply until something goes wrong. (Products are read from right to left.)
+++ hint
Compute $ad$ and $a^2d$, and do not forget the inverses.
+++
$ad = (1\,3\,4)$ and $a^2d = (2\,3\,4)$. With their inverses these are four $3$-cycles, $a$ and $a^{-1}$ are two more, and $e$ and $d$ make eight elements. That is too many. The only divisor of $12$ that is at least $8$ is $12$ itself: $a$ and $d$ generate all of $A_4$.
:::

This was one choice of $a$ and $d$. The proofs below need no choice.

## Four proofs

### Too many squares

:::note
![room]
*Why this proof is the one to remember.* It looks at no particular subgroup. It counts what every candidate would have to contain.
:::

A subgroup $H$ with $6$ elements has index $2$, so its left cosets are $H$ and one other. Then $g^2 \in H$ for every $g \in A_4$. This is clear if $g \in H$. If $g \notin H$, the other left coset is $gH$. Now $g^2H$ is not $gH$, since otherwise $gH = H$. So $g^2H = H$, and $g^2 \in H$.

But every $3$-cycle is a square: $(a\,b\,c) = (a\,c\,b)^2$. There are eight of them, and $H$ has six elements.

### Sizes of classes

A subgroup of index $2$ is [normal](/atom/grp.cosets.index-two-normal), so it is a union of conjugacy classes. The classes of $A_4$ have $1, 3, 4$ and $4$ elements, and $\lbrace e \rbrace$ must be one of those used. The sums that contain this $1$ are $1, 4, 5, 8, 9$ and $12$. There is no $6$.

### Meeting $V$

$H$ and $V$ are both normal, and $|HV| = 6 \cdot 4 / |H \cap V|$ is at most $12$. So $H \cap V$ has at least two elements. It lies in groups with $6$ and with $4$ elements, so it has exactly two, $e$ and $d$. As an intersection of normal subgroups it is normal, so $gdg^{-1} = d$ for all $g$. But $(1\,2\,3)$ carries each of the three elements of order $2$ in $V$ to another one.

### Which group would it be?

A group with $6$ elements consists of the powers of one element, or it is a copy of $S_3$. $A_4$ has no element of order $6$. In $S_3$ there are elements of order $2$ that do not commute, and in $A_4$ all elements of order $2$ lie in $V$ and commute.

|  | Squares | Classes | Meeting $V$ | Which group? |
| --- | --- | --- | --- | --- |
| What must be known | that $3$-cycles are squares | the classes of $A_4$ | $V$, and the product formula | all groups with $6$ elements |
| What it uses of $H$ | index $2$ | that it is normal | that it is normal | its size |
| What else it proves | no finite group in which more than half of the elements are squares has a subgroup of index $2$ | which sizes a normal subgroup can have | a pattern: two normal subgroups are forced to meet in two elements, and a normal subgroup with two elements is central | no copy of $S_3$ lies in $A_4$, and none of the cyclic group with $6$ elements |

:::note
*Which would you take along?* Change the group and see what is left of each proof. That is a better test than length.
:::

### How the four are related

::proofs no-six

Three of the four begin with the same remark: $H$ would have index $2$. The first draws its conclusion from this at once. The next two go one step further, to normality, and there they use the same knowledge about the classes of $A_4$ in two ways. One adds up their sizes. The other finds an element that would have to be alone in its class. So these three are branches of one stem, and whoever has the stem can find the branches again.

The fourth has another root. It does not ask how $H$ lies in $A_4$, but what $H$ could be in itself. That is why it needs a list of all groups with $6$ elements, and why it says nothing about other subgroups of index $2$.

::drills squares

## What is true instead

:::note
*A false converse is a question.* For which divisors does it hold after all, and in which groups? Each good theorem on subgroups is one answer.
:::

One counterexample does not end the matter. [Cauchy’s theorem](/atom/grp.actions.cauchy) gives a subgroup for each prime divisor, and [Sylow’s](/atom/grp.sylow.existence) for the largest power of each prime. [Inside that one](/atom/grp.pgroups.subgroups-of-every-order) there is a subgroup for every smaller power. In [commutative groups](/atom/grp.abelian.converse-of-lagrange) every divisor occurs. So it can only go wrong for a divisor with two different primes, in a group that is not commutative. $6$ in $A_4$ is such a case.

::drills instead

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write only-a4 proof | The other direction
$S_4$ has $24$ elements, and $A_4$ is a subgroup with $12$. Show that it is the only one.
+++ hint
Such a subgroup has index $2$. Which elements must it contain?
+++ hint
$(1\,2)(3\,4)$ is a square too. Of what?
+++
A subgroup $H$ with $12$ elements has index $2$ in $S_4$, so it contains every square. The eight $3$-cycles are squares. So are the products of two disjoint transpositions: $(a\,b)(c\,d) = (a\,c\,b\,d)^2$. With $e$ these are $1 + 8 + 3 = 12$ elements, all of $A_4$. So $H = A_4$.
:::

::problem x.grp.permutations.s4-and-a4.08
