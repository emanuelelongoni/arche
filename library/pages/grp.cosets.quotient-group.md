---
id: grp.cosets.quotient-group
status: draft
reading:
  - id: dev.grp.cosets.quotient-group.cosets-form-a-group
    says: How the cosets come to be a group, what passes down to it, and why the way back is not determined.
  - id: dev.grp.homs.first-isomorphism.dividing-out-the-kernel
    says: How to recognise a quotient as a group one knows.
  - id: dev.grp.homs.correspondence.subgroups-of-a-quotient
    says: Which subgroups a quotient has.
  - id: dev.grp.cosets.lifting-from-quotient.way-back
    says: When something found in the quotient can be carried up again.
says: |-
  Let $N$ be a normal subgroup of a group $G$. The *quotient group* $G/N$ has as its elements the cosets $aN$, and they are multiplied by
  $$(aN)(bN) = abN .$$
  Two elements $a$ and $b$ of $G$ give the same element of $G/N$ exactly when $a^{-1}b \in N$. The identity is $N$ itself, and the inverse of $aN$ is $a^{-1}N$.
needs: 'What a *coset* $aN = \lbrace an : n \in N \rbrace$, a *normal* subgroup and a *homomorphism* are. The *kernel* of a homomorphism consists of the elements that it sends to $e$.'
techniques:
  - atom: tech.identify-a-quotient-by-a-surjection
    name: Ask a question that sees only the coset
    says: 'To find out which group $G/N$ is, look for a homomorphism from $G$ *onto* a group you know that sends exactly $N$ to $e$. Then you never touch a coset.'
  - atom: tech.factor-through-the-quotient
    name: Define on members, then check $N$
    says: 'To define a homomorphism on $G/N$, define one on $G$ and check that it sends all of $N$ to $e$.'
  - atom: tech.work-in-a-quotient
    name: Make the nuisance invisible
    says: 'If a statement holds only up to elements of $N$, pass to $G/N$. There it is an equation.'
neighbours:
  same:
    items:
      - atom: grp.homs.first-isomorphism
        name: The image of a homomorphism that starts at $G$
        says: The image of $f$ is a copy of $G/\ker f$. And every quotient is an image, under $g \mapsto gN$.
      - atom: grp.order.congruence-on-group
        name: $G$ modulo a relation that multiplication respects
        says: 'Call $a$ and $b$ alike if they lie in one coset of $N$. Every equivalence relation for which products of alike elements are alike arises in this way from one $N$.'
  stronger:
    items:
      - atom: grp.cosets.coset-space
        name: The set of left cosets of any subgroup
        says: 'It is there also when the subgroup is not normal. Then it is no group under this rule, only a set that $G$ moves about.'
  weaker:
    items:
      - atom: grp.foundations.eg-residues-under-addition
        name: The remainders modulo $n$
        says: 'The group $\mathbb{Z}/n\mathbb{Z}$, from which the notation comes. The whole numbers are commutative, so there every subgroup may be divided out.'
      - atom: grp.solvable.abelianisation
        name: The abelianisation of $G$
        says: 'The quotient by the smallest normal subgroup that leaves something commutative.'
  elsewhere:
    items:
      - atom: ring.quotient.ring
        name: A quotient ring
        how: a case of this, with more structure
        says: 'Under addition it is $R/I$ in our sense. For the products to be well defined too, $I$ has to be an ideal.'
      - atom: lin.spaces.quotient
        name: A quotient of vector spaces
        how: a case of this, with more structure
        says: The vectors under addition, modulo a subspace. Multiples of cosets come along.
      - atom: top.built.quotient
        name: A space in which points are glued together
        how: only alike
        says: 'There one may glue whatever one likes, and the pieces need not look alike. In a group the piece at $e$ determines all the others.'
  confused:
    note: |-
      ![wheretheyland]
      *Where the double lands.* In both groups $N$ is dark and has two elements, and so has the quotient. An arrow leads from each element outside $N$ to its double.
    items:
      - atom: grp.cosets.false-quotient-is-a-subgroup
        name: A subgroup of $G$
        says: 'The elements of $G/N$ are not elements of $G$. There may be no copy of $G/N$ in $G$: in $\mathbb{Z}$ no subgroup has two elements, but $\mathbb{Z}/2\mathbb{Z}$ has.'
      - atom: grp.cosets.false-same-pieces-same-group
        name: A part from which one can rebuild $G$
        says: '$N$ and $G/N$ do not determine $G$. For both $\mathbb{Z}/4$ and $\mathbb{Z}/2 \times \mathbb{Z}/2$ they can be two groups of two elements.'
      - atom: grp.cosets.order-in-quotient
        name: 'The order of $gN$, and the order of $g$'
        says: The first is the least $k \ge 1$ with $g^k \in N$. If $g$ has finite order it divides the order of $g$, and it may be smaller.
  next:
    items:
      - atom: grp.homs.quotient-universal-property
        name: Maps out of a quotient
        says: They are the maps out of $G$ that send $N$ to $e$.
      - atom: grp.homs.correspondence
        name: Subgroups of a quotient
        says: They are the subgroups of $G$ that contain $N$.
      - atom: grp.homs.third-isomorphism
        name: A quotient of a quotient
        says: Forgetting in two steps is forgetting once.
---

## Two photographs of a wheel

:::note
![wheel]
*Before and after.* The dot is the valve. Did it go a quarter round, or a quarter and a whole turn, or three quarters backwards?
:::

You take a photograph of a wheel, and a little later another one. In the first the valve is at the top, in the second at the right. How far has the wheel turned?

Nobody can tell. It may have been a quarter of a turn clockwise, or one and a quarter, or three quarters the other way. But something can be said, and it is not “I do not know”. It was a quarter turn, *if whole turns do not count*.

Such an answer is as good as a number, for one can calculate with it. If the wheel has made a half turn, and then three quarters, whole turns not counted, then together it has made a quarter. Whichever of the possible turns they were, the sum comes out the same up to whole turns.

It is not quite as good as a number, though.

:::write halve short | Half of it
Between two photographs the wheel has made a quarter turn, whole turns not counted. In a third picture, taken after exactly twice that turn, where is the valve? And where was it when exactly half the turn had been made?
+++ hint
Try the answers $\tfrac14$ and $1\tfrac14$ for the turn. Double them, and halve them.
+++
Twice the turn is $\tfrac12$ or $2\tfrac12$ or $-1\tfrac12$. All these leave the valve at the bottom. Half the turn is $\tfrac18$ or $\tfrac58$. These differ by half a turn, and so there are two possible places, opposite each other. The question about the double has an answer, and the question about the half has none.
:::

The turns are real numbers, and they form a group $G = \mathbb{R}$ under addition. What does not count is the subgroup $N = \mathbb{Z}$. “A quarter, whole turns not counted” is the coset $\tfrac14 + \mathbb{Z}$, the set of all the turns that it may have been. These cosets are the elements of the quotient group $\mathbb{R}/\mathbb{Z}$, one for each position of the wheel. So $G/N$ is what is left of $G$ when the elements of $N$ count as nothing.

| The group $G$ | What counts as nothing | What one can still see | $G/N$ is a copy of |
| --- | --- | --- | --- |
| turns, $\mathbb{R}$ | whole turns, $\mathbb{Z}$ | the position of the wheel | the points of the circle, added by their angles |
| hours, $\mathbb{Z}$ | half days, $12\mathbb{Z}$ | what the clock shows | the remainders modulo $12$ |
| invertible real $n \times n$ matrices, $n \ge 1$ | those with determinant $1$ | the determinant | the real numbers except $0$, multiplied |
| functions on $\mathbb{R}$ with a continuous derivative, added | the constants | the derivative | the continuous functions, added |
| permutations of $n \ge 2$ things | the even ones | even or odd | $\lbrace 1, -1 \rbrace$, multiplied |
| the eight moves that bring a square tile back to its place | the four turns | which side is up | $\lbrace 1, -1 \rbrace$, multiplied |

::drills askable

## How one works with it

:::note
![helix]
*The line above the circle.* The turns that lead to one position stand above each other. They are one coset of $\mathbb{Z}$, and one point of $\mathbb{R}/\mathbb{Z}$.
:::

There are three moves.

*Calculate with members.* To multiply two cosets take a member of each. At the end ask one question: does the result lie in $N$? So a statement about $G/N$ is a statement about $G$ in which “$= e$” has become “$\in N$”. That $aN$ and $bN$ commute, for example, says that $aba^{-1}b^{-1} \in N$.

*Say what is left.* Which group is $G/N$? Look for a question about the elements of $G$ to which all members of a coset give the same answer, members of different cosets give different answers, and the answers multiply. In the table it stands in the third column: the determinant, the derivative, the side that is up. In other words, one looks for a homomorphism $f$ on $G$ with kernel $N$. Then $G/N$ is a copy of [the image of $f$](/atom/grp.homs.first-isomorphism).

*Leave the quotient.* A rule for elements of $G$ gives a rule for cosets only if it gives the same result for all members of a coset. For a homomorphism $f$ on $G$ this is easy to check: it suffices that $f$ sends every element of $N$ to $e$. For then $f(an) = f(a)f(n) = f(a)$. Doubling a turn passes this test, since twice a whole turn is a whole turn. Halving does not.

::drills compute

::drills identify

## Why this is the right definition

:::write find-it line
You have a group $G$ and some elements that you would like to count as nothing. What do you want from the new group? Say it without the word *coset*.
:::

One wants a group $Q$ and a homomorphism $\pi : G \to Q$ that sends the elements of $N$ to $e$, and no others. For what one does not want is to lose more than one asked for. And $Q$ should have no elements besides those that come from $G$. These wishes leave no choice.

:::claim forced | Whoever forgets just $N$ gets $G/N$
Let $\pi : G \to Q$ be a homomorphism onto a group $Q$, with kernel $N$. Then $N$ is normal, and there is exactly one map $\varphi : G/N \to Q$ with $\varphi(gN) = \pi(g)$ for all $g \in G$. It is an isomorphism.
+++
If $n \in N$, then $\pi(gng^{-1}) = \pi(g)\,\pi(g)^{-1} = e$, so $N$ is normal. Next,
$$\pi(a) = \pi(b) \iff \pi(a^{-1}b) = e \iff a^{-1}b \in N \iff aN = bN .$$
Read from right to left, this says that $\varphi(gN) = \pi(g)$ does not depend on the member $g$. Read from left to right, it says that $\varphi$ takes different cosets to different elements. It reaches all of $Q$, because $\pi$ does. And $\varphi(aN \cdot bN) = \pi(ab) = \pi(a)\pi(b)$. There is no other such map, since every coset is some $gN$.
:::

:::note
![forced]
Going down first and then across is the same as going straight to $Q$.
:::

So one need not believe in cosets to believe in $G/N$. They are one way to build it, and any other way leads to a copy. Here is what comes of some others.

| What one might try | What happens |
| --- | --- |
| Take a subgroup $H$ that is not normal, and multiply its left cosets in the same way | The result [depends on the members one takes](/atom/grp.cosets.coset-multiplication-well-defined), so there is no such rule |
| Take any subgroup $H$ and *insist* that its elements count as nothing | Then the conjugates $ghg^{-1}$ count as nothing too. One gets the quotient by the [smallest normal subgroup that contains $H$](/atom/grp.cosets.normal-closure). In $S_3$, if $(1\,2)$ is nothing, then so is everything |
| Choose one member in each coset, and work with these | For turns one may take the numbers $x$ with $0 \le x < 1$. But $\tfrac12 + \tfrac34$ is not among them, so $1$ has to be taken off again. This is the same group, with an extra step in the calculation |
| Look for the quotient inside $G$ | It may not be there. In $\mathbb{R}$ no element except $0$ gives $0$ when doubled. In $\mathbb{R}/\mathbb{Z}$ half a turn does |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write no-half proof | No rule for halving
For a position of the wheel there are always two positions that give it when doubled. Could one agree once and for all which of the two to take, so that sums are respected? In other words: is there a homomorphism $h : \mathbb{R}/\mathbb{Z} \to \mathbb{R}/\mathbb{Z}$ with $h(x) + h(x) = x$ for every $x$?
+++ hint
What is $h$ of half a turn? There are two candidates.
+++ hint
Half a turn and half a turn make nothing. What does $h$ say to that?
+++
No. Let $x = \tfrac12 + \mathbb{Z}$. Then $x + x = 0$ in $\mathbb{R}/\mathbb{Z}$. If $h$ is a homomorphism, then $h(x) + h(x) = h(x + x) = h(0) = 0$. But $h(x) + h(x)$ should be $x$, and $x$ is not $0$.
:::

:::write fractions proof | When there is nothing left to forget
(a) Which elements of $\mathbb{R}/\mathbb{Z}$ have finite order? Show that they form a subgroup $T$. (b) Now let the elements of $T$ count as nothing as well. Which elements of $(\mathbb{R}/\mathbb{Z})/T$ have finite order?
+++ hint
That $x + \mathbb{Z}$ has finite order says something about $kx$ for some $k \ge 1$.
+++ hint
For (b): what lies in $T$ has finite order itself.
+++
(a) The element $x + \mathbb{Z}$ has finite order exactly when $kx \in \mathbb{Z}$ for some $k \ge 1$, that is, when $x$ is a fraction. Sums and differences of fractions are fractions. So $T = \mathbb{Q}/\mathbb{Z}$ is a subgroup.

(b) Only the identity. Let $y$ be in $\mathbb{R}/\mathbb{Z}$, and suppose that the coset of $y$ has finite order. Then $ky \in T$ for some $k \ge 1$. So $m(ky) = 0$ for some $m \ge 1$, that is, $(mk)y = 0$. So $y$ itself has finite order. It lies in $T$, and its coset is the identity.

The second step used only that the group is abelian, which makes the elements of finite order a subgroup. So in every abelian group one such step is enough.
:::

::problem x.grp.cosets.quotient-group.09

::problem x.grp.cosets.quotient-group.15
