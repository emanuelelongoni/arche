---
id: grp.homs.characteristic-subgroup
status: draft
reading:
  - id: dev.grp.homs.characteristic-in-normal.without-pointing
    says: Which subgroups can be described without pointing at an element.
says: 'A subgroup $H$ of a group $G$ is *characteristic* if $f(H) \subseteq H$ for every isomorphism $f$ from $G$ to $G$.'
needs: 'An isomorphism from $G$ to $G$ is called a *symmetry* of $G$ here. The usual word is *automorphism*. A subgroup $N$ is *normal* if $gNg^{-1} = N$ for all $g$ in $G$.'
techniques:
  - atom: tech.pass-through-a-characteristic-subgroup
    name: Go through a characteristic subgroup
    says: You have a normal subgroup $K$ of $G$ and want a smaller one. Take something that can be described in $K$, its centre for example. It is normal in $G$ without any calculation.
  - atom: tech.take-a-minimal-normal-subgroup
    name: Take a smallest one
    says: If a normal subgroup contains no smaller normal subgroup of $G$ except $\lbrace e \rbrace$, then it has no characteristic subgroups between. This says almost everything about its form.
neighbours:
  same:
    items:
      - atom: grp.homs.characteristic-equivalent-forms
        name: $f(H) = H$ for every symmetry $f$
        says: It looks like more and is the same, because $f^{-1}$ is a symmetry as well.
  stronger:
    items:
      - name: A normal subgroup
        says: Only the conjugations $x \mapsto gxg^{-1}$ must keep it. They are some of the symmetries, often not all.
  weaker:
    items:
      - atom: grp.homs.fully-invariant-subgroup
        name: Kept by every homomorphism from $G$ to $G$
        says: Also by those that are not injective. The group of the turns in the group of the square is characteristic and does not have this property.
  elsewhere:
    items:
      - name: What a formula can define
        how: only alike
        says: In any structure, a set that is described without naming an element is kept by all symmetries of the structure.
  confused:
    items:
      - atom: grp.homs.false-normal-is-characteristic
        name: Normal
        says: In $V_4$ all subgroups are normal, and only two are characteristic.
      - name: The characteristic of a field, and characteristic polynomials
        says: The same word for things that have nothing to do with this.
  next:
    items:
      - atom: grp.homs.characteristic-in-normal
        name: Characteristic in normal is normal
        says: This is the reason why the notion exists.
      - atom: grp.series.characteristically-simple-group
        name: Groups without any
        says: A finite group whose only characteristic subgroups are $\lbrace e \rbrace$ and itself is a product of copies of one simple group.
      - atom: grp.solvable.derived-series-fully-invariant
        name: Commutators
        says: The subgroup that all $xyx^{-1}y^{-1}$ generate is characteristic, and so is the one made in the same way from it, and so on.
---

## A description on the telephone

You and a friend have the same group in front of you, but with different names for the elements. You want to talk about a subgroup on the telephone. You may not say any names.

"The elements that commute with all others." Your friend finds the same subgroup. "The only subgroup with four elements." Fine, if there is only one. "The subgroup with $e$ and $a$." Your friend asks: "Which one is $a$?"

:::write guess line
In $V_4 = \lbrace e, a, b, c \rbrace$, which subgroups can you describe on the telephone?
:::

Only $\lbrace e \rbrace$ and $V_4$. Every permutation of $a$, $b$, $c$ respects the products. So whatever you say about $a$ is true for $b$ and $c$ as well.

This is what the definition catches. If a subgroup can be described by products alone, then every symmetry carries it to itself. So a characteristic subgroup is one that no symmetry moves.

| Subgroup | In which group | Characteristic? | Why |
| --- | --- | --- | --- |
| the centre | any | yes | the description |
| the subgroup with $d$ elements | a finite cyclic group, $d$ a divisor | yes | the only one |
| the turns | the group of a regular polygon with $n \ge 3$ corners | yes | see the pause |
| $\lbrace e, s \rbrace$ | the group of the square, $s$ a reflection | no | a turn moves it |
| the reflections in the diagonals, with $e$ and the half turn | the group of the square | no | a turn by $45°$, from outside |
| the first factor | $C_3 \times C_3$ | no | the exchange of the factors |

:::pause
Why are the turns characteristic in the group of a polygon with $n \ge 3$ corners?
+++
The turn $r$ by one step has the order $n \ge 3$. All reflections have the order two. So every symmetry carries $r$ to a turn, and then all powers of $r$ go to turns.
:::

## The move it allows

*If $K$ is normal in $G$, then every characteristic subgroup of $K$ is normal in $G$.*

For normal in place of characteristic this is false. A normal subgroup of a normal subgroup need not be normal.

Here is how it is used. Let $K$ be a normal subgroup of $G$ that is a copy of the group of a regular pentagon. The five turns in $K$ are a characteristic subgroup of $K$. So they are normal in $G$. *Nothing about $G$ was needed*, and nothing had to be calculated.

::drills go-down

## Why it works

Take away one of the three conditions, and see which lines fall.

::bench grp.homs.characteristic-subgroup

## Two kinds of proof

To show that a subgroup *is* characteristic, give a description. These always work:

- all elements that commute with every element of $G$,
- the only subgroup with a certain property, such as its number of elements,
- the subgroup *generated by* all elements with a certain property, for example by all squares or by all elements of order three.

To show that it is *not*, give a symmetry that moves it. If conjugations do not help, look for one from outside.

:::pause
Is $\lbrace x : x^2 = e \rbrace$ always a characteristic subgroup?
+++
Every symmetry keeps this set. But it need not be a subgroup. In $S_3$ it has four elements. The subgroup that it *generates* is always characteristic. In $S_3$ this is the whole group.
:::

::drills which

## Why *every* symmetry

One could ask that only the conjugations keep $H$. That is *normal*, and it is enough for dividing by $H$. But it does not go down two steps. For if $K$ is normal in $G$, then $G$ acts on $K$ by conjugation, and from the point of view of $K$ these can be symmetries of any kind. Seen from $K$, one cannot know which of them will come. *So one asks for protection against all.*

One could also ask that every homomorphism from $G$ to $G$ keeps $H$. This is more, and it is lost easily. The centre of a group need not have this property. For going down two steps one does not need it, because conjugations are always invertible.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write intersection proof | What everybody must contain
Let $G$ be a finite group and $m$ a number. Let $D$ be the intersection of all subgroups of $G$ with $m$ elements, and let $J$ be the subgroup that they generate together. (If there are none, let $D = G$ and $J = \lbrace e \rbrace$.)

(a) Show that $D$ and $J$ are characteristic.

(b) Find both for $m = 2$ in the group of the square and in the quaternion group.

(c) Let $G$ have $m k$ elements, where $k > 1$. Let there be a subgroup with $m$ elements, and let $D = \lbrace e \rbrace$. Show that $G$ is a copy of a group of permutations of $k t$ things, where $t$ is the number of subgroups with $m$ elements.
+++ hint
For (c): let $G$ act on the cosets of each of these subgroups.
+++
(a) A symmetry $f$ carries a subgroup with $m$ elements to a subgroup with $m$ elements. Since $f^{-1}$ does the same, $f$ permutes these subgroups. So it carries their intersection to their intersection, and the subgroup that they generate to the same subgroup. If there are none, nothing has to be shown.

(b) In the group of the square there are five elements of order two, the half turn $r^2$ and four reflections. So $D = \lbrace e \rbrace$. The reflections generate everything, so $J = G$. In the quaternion group $-1$ is the only element of order two. So $D = J = \lbrace 1, -1 \rbrace$.

(c) Let $H_1, \dots, H_t$ be the subgroups with $m$ elements. Each has $k$ cosets. $G$ permutes the $kt$ cosets of all of them by $g \cdot xH_i = gxH_i$. If $g$ leaves every coset alone, it leaves $H_i$ alone, so $g$ lies in $H_i$ for every $i$. So $g$ lies in $D$, and $g = e$. So different elements of $G$ give different permutations.
:::

:::write quotient proof | Up again
Let $H$ be characteristic in $G$, and let $K$ be a subgroup that contains $H$. Let $K/H$ be characteristic in $G/H$. Show that $K$ is characteristic in $G$. Where does one use that $H$ is characteristic and not only normal?
+++ hint
A symmetry of $G$ gives a symmetry of $G/H$. Why?
+++
Let $f$ be a symmetry of $G$. Then $f(H) = H$. So $f(gH) = f(g)H$, and $gH \mapsto f(g)H$ is a well-defined map from $G/H$ to itself. It respects products, and the map made from $f^{-1}$ undoes it. So it is a symmetry of $G/H$. It keeps $K/H$. So for $k$ in $K$ the coset $f(k)H$ lies in $K/H$. Since $K$ contains $H$, this says that $f(k)$ lies in $K$. So $f(K) \subseteq K$.

If $H$ were only normal, $f(H)$ could be another subgroup, and $f$ would give no map on $G/H$. In $V_4$ let $H = K = \lbrace e, a \rbrace$. Then $K/H$ is the trivial subgroup of $G/H$ and characteristic there, but $K$ is not characteristic in $V_4$.
:::

::problem x.grp.homs.characteristic-subgroups.12
