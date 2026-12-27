---
id: grp.actions.cauchy
status: draft
reading:
  - id: dev.grp.actions.cauchy.rotating-tuples
    says: How one finds the proof with rings of p elements, beginning with a group whose number of elements is even.
says: |-
  Let $G$ be a *finite* group, and let the *prime* number $p$ divide the number of its elements. Then $G$ has an element of order $p$: some $a \ne e$ with $a^p = e$. So $G$ has a subgroup with $p$ elements, namely the powers of $a$.
needs: 'What a group is, and the [order of an element](/atom/grp.foundations.order-of-element). [Lagrange’s theorem](/atom/grp.cosets.lagrange) says that this order divides the number of elements of a finite group. Two of the proofs let a group [move a set](/atom/grp.actions.action).'
techniques:
  - atom: tech.build-a-set-to-act-on
    name: Build a set for a group to move
    says: 'Neither the set nor the group that moves it has to be there at the beginning. Make them so that a point that does not move is just what you are looking for.'
  - atom: tech.count-fixed-points-mod-p
    name: Count the points that stay, modulo $p$
    says: 'If a group with $p$ elements moves a finite set, all points that move come in families of $p$. If the whole number is a multiple of $p$ and you know one point that stays, there is a second one.'
  - name: Read the primes from the orders
    says: 'You know the orders of all elements of a finite group. Then you know which primes divide the number of its elements: just those that divide some order.'
neighbours:
  stronger:
    items:
      - atom: grp.sylow.existence
        name: A subgroup for the full power of $p$
        says: 'If $p^k$ is the highest power of $p$ that divides $|G|$, there is a subgroup with $p^k$ elements. If $k \ge 1$, some power of any of its elements other than $e$ has order $p$.'
      - atom: grp.actions.solutions-of-x-to-the-p
        name: How many there are
        says: 'Let $p$ divide $|G|$. The number of solutions of $x^p = e$ is a multiple of $p$. The number of subgroups with $p$ elements is one more than a multiple of $p$.'
  weaker:
    items:
      - atom: grp.actions.cauchy-abelian
        name: Commutative groups
        says: 'Here there are shorter proofs, because the orders of two elements that commute tell something about their product.'
  elsewhere:
    items:
      - atom: grp.pgroups.centre-nontrivial
        name: In a group with $p^n$ elements, $n \ge 1$, something besides $e$ commutes with everything
        how: only alike
        says: 'Neither theorem follows from the other. But the reason is the same: a number of points that stay is a multiple of $p$, and $e$ is one of them.'
  confused:
    items:
      - atom: grp.foundations.order-divides-group-order
        name: The order of an element divides the order of the group
        says: 'This is Lagrange’s theorem, the other direction. It says which orders are *possible*. Ours says which ones *must occur*, and only for primes.'
      - atom: grp.actions.false-element-of-every-divisor-order
        name: An element of order $d$ for every divisor $d$ of $|G|$
        says: 'False. The four symmetries of a rectangle that is not a square form a group, and none of them has order $4$.'
  next:
    items:
      - atom: grp.actions.prime-power-order-by-elements
        name: Groups with $p^n$ elements are known by their elements
        says: 'The number of elements of a finite group is a power of $p$ exactly when the order of each element is a power of $p$.'
      - atom: grp.classification.order-2p
        name: The groups with $2p$ elements
        says: 'For an odd prime $p$ an element of order $p$ and one of order $2$ are enough to build the whole group.'
---

## A puzzle that comes home

:::note
![eleven-steps]
*One shift, eleven times.* Eleven edge pieces of the cube change places in a ring. No smaller number of repetitions brings them all home.
:::

The well-known cube with coloured faces, each of which can be turned, has

$$\begin{aligned} &43\,252\,003\,274\,489\,856\,000 \\ &\quad = 2^{27} \cdot 3^{14} \cdot 5^3 \cdot 7^2 \cdot 11 \end{aligned}$$

[positions that can be reached](/atom/grp.pieces.cube). Take the solved cube and any fixed sequence of turns, and do the sequence again and again. After some number of rounds the cube is solved once more. Which numbers can occur? Is there a sequence that brings the cube home after eleven rounds, and not before? Is there one for thirteen?

The sequences of turns form a group, if two of them count as the same when they have the same effect. It has as many elements as the cube has positions. Thirteen is impossible: by Lagrange’s theorem the order of an element divides the number of all elements, and $13$ does not. But that eleven *divides* this number is only a remark about a number with twenty digits. Why should it know of a sequence of turns?

It does. A prime that divides the number of elements of a finite group is the order of one of them. So there is a sequence for eleven, one for seven and one for five, and to know this nobody has to touch the cube.

| The group, and the number of its elements | Primes in it | Elements that have these orders |
| --- | --- | --- |
| the turns of the cube puzzle, the number above | $2, 3, 5, 7, 11$ | for $11$: a sequence that shifts eleven edge pieces in a ring |
| the rotations of a regular dodecahedron, $60$ | $2, 3, 5$ | rotations about an axis through the middles of two edges, through two corners, through the centres of two faces |
| the symmetries of a regular polygon with $n \ge 3$ corners, $2n$ | $2$, and the primes in $n$ | a reflection; for $p$ in $n$ the rotation by $360^\circ / p$ |
| the remainders $1, 2, \dots, 30$ modulo $31$, with multiplication, $30$ | $2, 3, 5$ | $30$, $5$ and $2$, for $30^2$, $5^3$ and $2^5$ leave the remainder $1$ |
| the permutations of $n \ge 2$ things, $n!$ | all primes up to $n$ | a cycle of $p$ things |

::drills apply

## The move it allows

A divisibility turns into an element, and with elements one can calculate.

Let $G$ have ten elements. We know nothing else. There is an element $b$ of order $5$ and an element $a$ of order $2$. The powers of $b$ form a subgroup $B$ with five elements, and $a$ is not in it, since $2$ does not divide $5$. So $B$ and $aB$ are two different cosets, and they have ten elements together. Every element of $G$ is $b^j$ or $ab^j$ with $j$ from $0$ to $4$.

Out of the number ten we have made names for all elements. What is left to find out is one thing, where $aba^{-1}$ lies. It turns out that there are only two answers, and [only two groups](/atom/grp.classification.order-2p).

The theorem can also be read from right to left. Suppose that all you know of a finite group is that $x^3 = e$ for each of its elements. Then no prime other than $3$ divides the number of its elements, for such a prime would bring an element of its own order. So $G$ has $3^n$ elements for some $n \ge 0$.

## Three proofs

Let $p$ divide $|G|$.

**Rings of $p$ elements.** Take all lists $(x_1, \dots, x_p)$ of elements of $G$ with $x_1 x_2 \cdots x_p = e$. One can choose the first $p - 1$ entries freely, and then the last is determined. So there are $|G|^{p-1}$ lists, a multiple of $p$. If one moves the first entry to the end, the product is still $e$, since $x_2 \cdots x_p = x_1^{-1}$. After $p$ such moves the list is what it was. As $p$ is prime, each list belongs to a family of $p$ lists or stays as it is. So the number of lists that stay is a multiple of $p$ too. These are the lists $(a, a, \dots, a)$ with $a^p = e$. One of them is $(e, \dots, e)$, so there is another one, and its $a$ has order $p$.

**The centre, or something smaller.** Suppose that the theorem holds for all groups with fewer elements than $G$. For $a \in G$ let $C(a)$ be the subgroup of all elements that commute with $a$. If $C(a) \ne G$ for some $a$, and $p$ divides $|C(a)|$, there is an element of order $p$ in $C(a)$, and we are done. Otherwise $p$ divides $|G| / |C(a)|$ for each $a$ that does not commute with everything. This quotient is the number of conjugates of $a$. So all [conjugacy classes](/atom/grp.actions.class-equation) with more than one element have a size that is a multiple of $p$. The elements that are left are those that commute with everything. They form the *centre*, and their number is a multiple of $p$ as well. The centre is commutative, and [for commutative groups](/atom/grp.actions.cauchy-abelian) the theorem has a proof of its own.

**Subsets of the right size.** Let $|G| = p^k m$, where $p$ does not divide $m$. The number of all subsets of $G$ with exactly $p^k$ elements is [not a multiple of $p$](/atom/grp.actions.lucas-congruence). Let $G$ move them by multiplication from the left: $g$ sends $S$ to $gS$. Then there is an orbit whose size is not a multiple of $p$. Let $S$ be in it, and let $K$ be the subgroup of all $g$ with $gS = S$. The size of the orbit times $|K|$ is $p^k m$. So $p^k$ divides $|K|$. On the other hand $S$ is made up of whole cosets $Kx$, so $|K|$ divides $p^k$. Hence $K$ has exactly $p^k$ elements. As $k \ge 1$, there is a $g \ne e$ in it. Its order is $p^j$ with $j \ge 1$, and $g^{p^{j-1}}$ has order $p$.

::proofs cauchy-three

:::note
*Who moves what?* In the first proof a group of $p$ turns moves lists. In the second $G$ moves itself. In the third $G$ moves its subsets.
:::

The three proofs have one motor. A finite set falls into orbits, and the size of each divides the number of elements of the group that moves. If one counts modulo $p$, all orbits whose size is a multiple of $p$ disappear, and something has to remain. The art lies in the choice of the set, so that what remains is what one wants.

*The rings* need least. The group that moves them has only $p$ elements, so its orbits have $1$ or $p$ elements, and nothing else has to be known. This proof also counts: the number of solutions of $x^p = e$ is a multiple of $p$.

*The centre* makes the group smaller, again and again. It needs the commutative case as a separate theorem, and it does not count. Its thought, “either a smaller group or the centre”, comes back in many proofs about groups with $p^n$ elements.

*The subsets* prove more than they were asked to. They give a subgroup with $p^k$ elements, for the full power of $p$. An element of order $p$ is only a by-product. The price is that one must know a binomial coefficient modulo $p$.

| If one asks for … | rings | centre | subsets |
| --- | --- | --- | --- |
| an element of order $p$ | yes | yes | yes |
| how many solutions $x^p = e$ has, modulo $p$ | yes | no | no |
| a subgroup for the full power of $p$ | no | not as it stands | yes |
| what else one must know | nothing | the commutative case | a binomial coefficient modulo $p$ |

::drills which-proof

## No word can be spared

This is the proof with rings, line by line. Take a condition away, and say which line falls first.

::bench grp.actions.cauchy

The word “prime” is the one that people like to forget. For other divisors there may be an element of this order, or there may be none.

| Without … | there is |
| --- | --- |
| “prime” | the group $S_3$ of all permutations of three things. It has $6$ elements, and none has order $6$. |
| “finite” | the rational numbers other than $0$ with multiplication. Only $1$ and $-1$ have a finite order, so there is no element of order $3$, although there are elements enough. |
| “divides” | nothing: if $p$ does not divide $|G|$, Lagrange’s theorem says that no element has order $p$. |

The last line is worth a thought. For a finite group and a prime $p$, the theorem and Lagrange’s together say: there is an element of order $p$ *if and only if* $p$ divides $|G|$.

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write all-alike proof | When all elements have the same order
Let $G$ be a finite group with more than one element, and let all elements other than $e$ have the same order $n$. Show that $n$ is a prime $p$, and that $|G|$ is a power of $p$.
+++ hint
Some prime divides $|G|$.
+++
Since $|G| > 1$, some prime $p$ divides $|G|$. By Cauchy’s theorem there is an element of order $p$. All elements other than $e$ have the same order, so $n = p$. If another prime $q$ divided $|G|$, there would be an element of order $q$, but all orders except that of $e$ are $p$. So $|G|$ is a power of $p$.

Such groups need not be commutative. For each odd prime $p$ there is a group with $p^3$ elements in which every element other than $e$ has order $p$, and not all elements commute.
:::

:::write power-map proof | Taking $p$-th powers
Let $G$ be a finite group and $p$ a prime. Show that the map $x \mapsto x^p$ from $G$ to itself is one to one if and only if $p$ does not divide $|G|$.
+++ hint
For one direction find two elements with the same $p$-th power. For the other write $1$ as a combination of $p$ and $|G|$.
+++
If $p$ divides $|G|$, there is an $a \ne e$ with $a^p = e = e^p$. So the map is not one to one.

If $p$ does not divide $|G|$, the numbers $p$ and $|G|$ have no common divisor except $1$ and $-1$. So there are integers $u$ and $v$ with $up + v|G| = 1$. By Lagrange’s theorem $x^{|G|} = e$ for each $x$, hence $x = x^{up + v|G|} = (x^p)^u$. So $x$ is known from $x^p$, and the map is one to one.
:::

::problem x.grp.actions.cauchy.18
