---
id: grp.cosets.lagrange
status: draft
reading: dev.grp.cosets.lagrange.equal-cosets
says: |-
  Let $H$ be a subgroup of a finite group $G$, and let $[G:H]$ be the number of left cosets of $H$. Then
  $$|G| = [G:H] \cdot |H| .$$
  In particular $|H|$ divides $|G|$.
needs: 'A *left coset* of $H$ is a set $gH = \lbrace gh : h \in H \rbrace$. $|G|$ is the number of elements of $G$.'
techniques:
  - atom: tech.count-by-fibres
    name: Count by fibres
    says: 'Used in the first two proofs, with the map $g \mapsto gH$. A divisibility to be proved is a good sign:
      look for a map with equal fibres.'
  - atom: tech.act-on-cosets
    name: Let the group move the cosets
    says: Reach for it when you have a subgroup and wish you had a group of permutations.
  - name: Squeeze an order between divisors
    says: To show that a subgroup is trivial, or is everything, collect divisibility conditions on its order until
      one number is left.
neighbours:
  same:
    items:
      - name: In a finite group, any two left cosets of a subgroup have the same number of elements, and different ones
          do not meet
        says: 'This gives the theorem, since the cosets cover $G$ and $|H|$ is one of the sizes. Back again: each coset
          has $|H|$ elements, because translation can be undone. The cosets cover $G$, and by the theorem their
          sizes add up to $|G|$. If two of them overlapped, the sum would be larger.'
  stronger:
    note: |-
      ![tower]
      Three cosets of $H$, each cut into two cosets of $K$: $6 = 3 \cdot 2$.
    items:
      - atom: grp.cosets.index-multiplicative
        name: 'The tower law: $[G:K] = [G:H][H:K]$ for $K \le H \le G$'
        says: Take $K = \lbrace e \rbrace$ to get the theorem back. The law also holds for infinite groups.
  weaker:
    items:
      - atom: grp.foundations.order-divides-group-order
        name: The order of an element divides the order of the group
        says: This is the case of the subgroup of all powers of $g$. It says nothing about subgroups that need more than
          one generator.
  elsewhere:
    items:
      - atom: fld.tower.degree
        name: $[M:K] = [M:L]\,[L:K]$ for fields $K \subseteq L \subseteq M$
        how: carried over by Galois theory, when M over K is finite and Galois
        says: Let $G$ be the Galois group of $M$ over $K$, and $H$ the one of $M$ over $L$. Then $[M:K] = |G|$, $[M:L] =
          |H|$ and $[L:K] = [G:H]$, and $H$ need not be normal. Without Galois the formula is still true and is
          proved with bases, not with cosets.
      - atom: grp.linear.rank-nullity
        name: $\dim V = \dim W + \dim V/W$
        how: carried over by counting vectors, over a finite field
        says: Let $V$ have finite dimension, over a field with $q$ elements. $V$ is a group under addition and $W$ a
          subgroup, and $|V| = q^{\dim V}$. (It is rank–nullity for the map $V \to V/W$.) Over other fields it
          is only alike.
  confused:
    note: |-
      ![room]
      Why $A_4$ has no subgroup with $6$ elements: it would have to contain all eight $3$-cycles.
    items:
      - atom: grp.cosets.false-converse-of-lagrange
        name: Its converse
        says: 'False: $A_4$ has $12$ elements and no subgroup with $6$. It is [true for commutative
          groups](/atom/grp.abelian.converse-of-lagrange), and for divisors that are powers of a prime: Sylow’s
          theorem gives a subgroup for the largest power, and [inside it there is one for each smaller
          power](/atom/grp.pgroups.subgroups-of-every-order).'
      - atom: grp.actions.cauchy
        name: Cauchy’s theorem
        says: 'goes the other way: from a prime divisor of $|G|$ it *produces* an element. Lagrange goes from an element
          to a divisor.'
      - atom: grp.cosets.false-double-coset-size-divides-order
        name: The same for double cosets
        says: 'False: in $S_3$ there is a double coset with $4$ elements.'
---

## What it does

:::note
![prime]
*Use first, proof second.* Most people come here to use the theorem. The third consequence, in a group with $7$ elements: the powers of any $g \ne e$ visit them all.
:::

It turns a question about multiplication into a question about divisors. A group with $15$ elements can only have subgroups with $1$, $3$, $5$ or $15$. Three consequences are used all the time:

- the order of an element divides the order of the group, since its powers form a subgroup;
- hence $g^{|G|} = e$ for every $g$, and for the numbers prime to $n$, multiplied modulo $n$, this is [the theorem of Fermat and Euler](/atom/grp.cosets.fermat-euler);
- if $|G|$ is a prime, then [$G$ consists of the powers of any $g \ne e$](/atom/grp.cosets.prime-order-cyclic).

::drills use

::drills limits

## Three proofs

### By equal pieces

:::note
![pieces]
:::

The left cosets of $H$ partition $G$, and $h \mapsto gh$ is a bijection from $H$ to $gH$. So $G$ is cut into $[G:H]$ pieces with $|H|$ elements each.

### By moving the cosets

:::note
![movecosets]
:::

$G$ moves its cosets: $g$ sends $xH$ to $gxH$. The orbit of $H$ is the set of all cosets, and the elements that leave $H$ where it is are those of $H$. The orbit–stabiliser formula says $|G| = |\text{orbit}| \cdot |\text{stabiliser}| = [G:H] \cdot |H|$.

### By moving the elements

:::note
![moveelements]
:::

$H$ moves the set $G$: $h$ sends $g$ to $hg$. The orbit of $g$ is the set of all $hg$, the right coset $Hg$. If $hg = h'g$ then $h = h'$, so $h \mapsto hg$ is a bijection from $H$ to the orbit, and each orbit has $|H|$ elements. Inversion pairs $gH$ with $Hg^{-1}$, so there are $[G:H]$ of these.

|  | Equal pieces | Moving the cosets | Moving the elements |
| --- | --- | --- | --- |
| Which map has these pieces as fibres? | $g \mapsto gH$ | $g \mapsto g \cdot H = gH$, the same one | $g \mapsto Hg$ |
| Why are the pieces alike? | $x \mapsto ba^{-1}x$ carries $aH$ to $bH$ | each is a coset of the stabiliser, so for the same reason | $H$ reaches each point of a piece exactly once |
| What must be known | cosets | the orbit–stabiliser formula | orbits, and that inversion exchanges the two sides |
| Which hypothesis can be changed, and what one gets | Let $G$ be infinite and keep the subgroup. Choose one element in each left coset, and call the set of them $T$: then $G$ is in bijection with $T \times H$ | Let the finite group $G$ move any set, in place of its cosets: a formula for the size of every orbit | Let the finite group $H$ move any finite set, in place of $G$, so that only $e$ leaves any point where it is: then $|H|$ divides the size of the set |

:::note
*Compare them for a reason.* Two things are at stake: a circle that is easy to walk into, and which proof to take along to the next problem.
:::

::proofs lagrange-three

The first two are one proof, if the orbit–stabiliser formula is proved by [counting fibres](/atom/grp.actions.lagrange-and-orbit-stabiliser-which-proves-which). Then the second only gives the map $g \mapsto gH$ a new name. Before one quotes that formula here, one has to ask how it was proved: many books prove it *from* Lagrange’s theorem, and then the argument runs in a circle.

The third is different. The subgroup is on the moving side, and $G$ is only a set that is moved. So it goes on to sets that are not groups. The first goes on to infinite groups, and the second to every action. Each goes further, in its own direction.

::drills carry

:::write from-memory proof | From memory
Prove the theorem without looking back. Then mark the two places where it matters that $H$ is a subgroup and not just any subset.
+++ hint
Name a map out of $G$, and ask what its fibres are.
+++ hint
The map is $\pi(g) = gH$. You need three things about it: which set the fibre over $aH$ is, how many elements that set has, and how many values $\pi$ takes.
+++
Let $\pi(g) = gH$. The fibre of $\pi$ over $aH$ is the set of $b$ with $bH = aH$.

This set is $aH$. If $bH = aH$ then $b \in bH = aH$. **Here $e \in H$ is used**, for $b = be$. If $b = ah$ with $h \in H$, then $bH = a(hH) = aH$. **Here $hH = H$ is used**: products stay in $H$, and each $k \in H$ is $h(h^{-1}k)$.

The map $h \mapsto ah$ from $H$ to $aH$ is undone by multiplying by $a^{-1}$, so the fibre has $|H|$ elements.

So $G$ is cut into $[G:H]$ fibres, one for each coset, with $|H|$ elements in each. Hence $|G| = [G:H]\cdot|H|$.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write below-six proof | The smallest group that is not commutative
Show that every group with fewer than six elements is commutative. Where does your argument stop working at six?
+++ hint
Which numbers from $2$ to $5$ are primes?
+++ hint
In a group with $4$ elements, which orders can an element have? What if no element has order $4$?
+++
One element: nothing to prove. For $2$, $3$ and $5$ elements the order is a prime, so the group consists of the powers of one element, and powers of one element commute.

Four elements: the order of each element divides $4$. If some element has order $4$, its powers are the whole group. If not, then $x^2 = e$ for every $x$, so every element is its own inverse. Then $xy = (xy)^{-1} = y^{-1}x^{-1} = yx$.

![klein]

At six the possible orders are $1, 2, 3, 6$. If no element has order $6$, one cannot conclude that all have order $2$: elements of order $2$ and $3$ can occur together, and in $S_3$ they do.
:::

::problem x.grp.cosets.index.02
