---
id: dev.grp.actions.orbit-map.fibres-are-cosets
title: How many elements of a group carry one point to another?
status: draft
commission: reading 3 in docs/vision/maps/iteration-1.md
checks: dev.grp.actions.orbit-map.fibres-are-cosets/checks/
mathematics: dev.grp.actions.orbit-map.fibres-are-cosets/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.lagrange, capability: state}
  - {atom: grp.homs.fibres-of-homomorphism, capability: read}
---

Take the six permutations of $1, 2, 3$, and ask each of them one thing only: where does it send $1$?

::drills sort

[Three piles of two][^piles]. The pile over $1$ is a subgroup: it consists of $e$ and $(2\,3)$, the permutations that leave $1$ where it is. The other two are not subgroups, since neither contains $e$. And yet they are as large as the first.

[^piles]: ![piles]
  The six permutations, each above the point to which it sends $1$.

:::write guess line | Is this an accident?
Let any group move the points of a set about, and fix a point $x$. Must every place be reached from $x$ by equally many elements of the group? What is your guess?
:::

## One solution gives them all

Let $G$ be a group that [acts][^acts] on a set $X$. Take two points $x$ and $y$, and look for the elements $g$ with $g \cdot x = y$. There may be none. Suppose that we have two of them, $g$ and $h$. Both carry $x$ to $y$. What have they to do with each other?

[^acts]: Every element $g$ of $G$ moves each point $x$ to a point $g \cdot x$, so that $e \cdot x = x$ and $(gh) \cdot x = g \cdot (h \cdot x)$: the factor on the right moves first. Nothing more is asked of $X$. It is only a set.

::drills undo

Go to $y$ by $g$ and come back by $h^{-1}$: the element $h^{-1}g$ leaves $x$ where it is. Elements that do so deserve a name.

:::atom grp.actions.stabiliser | The elements that leave a point alone
Let $x$ be a point of $X$. The *stabiliser* of $x$ is

$$G_x = \lbrace k \in G : k \cdot x = x \rbrace .$$

It is [a subgroup][^sub] of $G$.
:::

:::aloud
$g \cdot x$ | g acting on x
$G_x$ | G sub x, or the stabiliser of x
$\lbrace k \in G : k \cdot x = x \rbrace$ | the set of all k in G such that k acting on x is x
:::

[^sub]: Do nothing, or make two such moves one after the other, or undo one of them: $x$ is still where it was.

So put $k = h^{-1}g$. Then $g = hk$ with $k$ in $G_x$: [first make a move that leaves $x$ alone, then go by $h$][^detour]. This can be done with every $k$ in $G_x$, for $k$ does not move $x$, and $h$ then takes it to $y$. We have found all the solutions.

[^detour]: ![detour]
  To go from $x$ to $y$: once round at $x$, and then by $h$.

:::atom grp.actions.transporter-is-coset | One solution gives them all
Let $h \cdot x = y$. Then

$$\lbrace g \in G : g \cdot x = y \rbrace = h\,G_x .$$
:::

If you have solved [linear equations][^linear], you know this habit: find one solution, and then ask what may be added to it.

[^linear]: If $Av_0 = b$, the solutions of $Av = b$ are [the vectors $v_0 + k$ with $Ak = 0$](/atom/grp.actions.eg-linear-equation-as-a-torsor). This is not only a likeness. Let each $v$ in $K^n$ move the vectors $w$ of $K^m$, by $v \cdot w = Av + w$. This is an action of the additive group $K^n$. The solutions of $Av = b$ are what carries $0$ to $b$, and the $k$ with $Ak = 0$ are what leaves $0$ alone.

How many solutions are there? The map $k \mapsto hk$ from $G_x$ to $hG_x$ is undone by $h^{-1}$, so there are as many as there are elements in $G_x$. This does not depend on $y$ any more. The number of elements that carry $x$ to a given place is either zero, or the number of those that leave $x$ alone.

::live grp-actions/carry

:::recall guess
This is what you guessed when you had seen only six permutations.
:::

::drills from-one-count

## Before going, or after arriving

The permutations that send $1$ to $2$ are $(1\,2)$ and $(1\,2\,3)$. Let us describe them once more.

::drills which-side

These permutations form a right coset too, of the stabiliser of $2$. This is worth a thought. Instead of making a move that leaves $x$ alone and then going to $y$, one can go to $y$ first and then make a move that leaves $y$ alone. This gives every solution as well: if $g$ carries $x$ to $y$, then $gh^{-1}$ takes $y$ back to $x$ and on to $y$, and $g = (gh^{-1})\,h$.

:::atom grp.actions.transporter-is-right-coset | Two descriptions of one set
Let $h \cdot x = y$. The elements that carry $x$ to $y$ are

$$h\,G_x = G_y\,h .$$
:::

So what leaves $y$ alone is found from what leaves $x$ alone: [go back to $x$, make a move there, and return][^conjugate]. In a formula, $G_y = h\,G_x\,h^{-1}$. In particular two points have equally large stabilisers whenever one can be carried to the other.

[^conjugate]: One says that these [two stabilisers are conjugate](/atom/grp.actions.stabilisers-conjugate). In $S_3$ take $h = (1\,2)$. From $G_1 = \lbrace e, (2\,3) \rbrace$ it makes $G_2 = \lbrace e, (1\,3) \rbrace$.

## No homomorphism in sight

There is a well-known theorem of the same form. If $f$ is a homomorphism, then the elements at which $f$ takes one value form [a coset of its kernel](/atom/grp.homs.fibres-of-homomorphism). Did we only prove this again? (The *kernel* of $f$ consists of the elements that $f$ sends to $e$.)

The usual proof turns $f(a) = f(b)$ into $f(a^{-1}b) = e$. For this it has to multiply the values of $f$. Our values are points, and points cannot be multiplied. We multiplied in $G$ alone.

In fact the theorem on homomorphisms is a case of ours.

:::atom grp.actions.homomorphism-as-orbit-map | A homomorphism seen as an action
Let $f : G \to H$ be a homomorphism. Let $G$ act on the set $H$ by $g \cdot y = f(g)\,y$. Take as the point $x$ the identity $e$ of $H$. Then $g$ carries it to $f(g)$, and its stabiliser is the kernel of $f$.
:::

That this is an action is just what a homomorphism promises: $f(gh)\,y = f(g)\,f(h)\,y$. And the elements $g$ with $f(g) = y$ are those that carry $e$ to $y$. There are none, or they form a coset of the kernel.

:::pause no
Does it go the other way as well? Fix a point $x$ and look at the map $g \mapsto g \cdot x$. Is it always a homomorphism, if the points are multiplied in a suitable way?
+++
A kernel is a normal subgroup, and the stabiliser of a point need not be one. In $S_3$ the stabiliser of $1$ contains $(2\,3)$ but not $(1\,2)(2\,3)(1\,2)^{-1} = (1\,3)$. So no multiplication of the points $1, 2, 3$ makes $g \mapsto g \cdot 1$ a homomorphism.
:::

It can even happen that the points are elements of a group and the map pays no attention to its multiplication.

::drills no-homomorphism

## A place for each coset

So far we have looked at one place $y$. Now take all of them together. Each element of $G$ lies in exactly one pile, the one over the place to which it carries $x$. There is one pile for each place that $x$ can reach. These places form the [*orbit*](/atom/grp.actions.orbit) of $x$, written $G \cdot x$. (If it is all of $X$, the action is called [*transitive*](/atom/grp.actions.transitive-action).) And the piles are the cosets of $G_x$: all of them, because the coset $gG_x$ is the pile over $g \cdot x$.

So there should be a map that sends each coset to a place. To define it, we take an element $g$ of the coset and go to $g \cdot x$. But a coset may have many elements, and each of them must lead to the same place.

::drills one-place-each

We know all three. Two elements $g$ and $h$ carry $x$ to the same place exactly when $g$ lies in $hG_x$, that is, when they lie in one coset. So the coset determines the place, and different cosets have different places. Every place in the orbit is $g \cdot x$ for some $g$, because that is what the orbit is.

:::atom grp.actions.orbit-stabiliser-bijection | A place for each coset
The rule

$$g\,G_x \longmapsto g \cdot x$$

is a bijection from the cosets of $G_x$ to the orbit of $x$.
:::

Nothing has been counted, and nothing need be finite. Let every real number $t$ turn a circle, by $t$ full turns. Every point can be carried to every other. The turn by $t$ leaves a point where it is exactly when $t$ is a whole number. So, once a point $x$ is chosen, the points of the circle correspond to the cosets of $\mathbb{Z}$: to the coset $t + \mathbb{Z}$ belongs the point $t \cdot x$.

If $G$ is finite, we may count. Its $|G|$ elements lie in $|G \cdot x|$ piles, and each pile has $|G_x|$ elements.

:::atom grp.actions.orbit-stabiliser-finite-count | The count
Let $G$ be finite. Then

$$|G| = |G \cdot x| \cdot |G_x| .$$
:::

::live grp-actions/carry show=all

::drills count-orbits

The formula is just as useful in the other direction. Often a group is given by what it does, and one does not know how many elements it has. But one can see where a point goes, and what leaves it alone.

::problem x.grp.actions.orbit-stabiliser.03

One warning. In all this the point $x$ was fixed. Take [a square of nine cells and turn it by quarter turns][^grid]. The cell in the middle is left alone by all four turns, and a cell in a corner only by $e$. If one of two points cannot be carried to the other, nothing makes their stabilisers equally large.

[^grid]: ![grid]
  Three orbits. The middle is one place, left alone by four turns: $4 = 1 \cdot 4$. The corners are four places, each left alone by one turn: $4 = 4 \cdot 1$. So are the other four cells. This is [the grid under quarter turns](/atom/grp.actions.eg-grid-under-quarter-turns).

## An old count

Now start with a subgroup $H$ of $G$, where no action is given. Is there one that $H$ belongs to? Here are two.

::drills two-actions

In the first action the elements that carry the point $H$ to the point $gH$ form the coset $gH$. And for a finite group the count says

$$|G| = [G : H] \cdot |H| .$$

This is Lagrange's theorem. It counts a single orbit.

Did we go round in a circle? Our count went by piles: all of them are as large as $G_x$, because $k \mapsto hk$ can be undone. How many cosets there are, we did not ask. So Lagrange's theorem may be proved in this way.

There is another proof of the count. By the bijection there are as many places as cosets, and Lagrange's theorem says how many cosets there are. It is just as short. But whoever counts like this has used Lagrange's theorem, and cannot get it back from the count.

::proofs two-ways

## What did we use?

That the piles are equally large rests on inverses, at two places: when we went from two solutions $g$ and $h$ to $h^{-1}g$, and when we undid $k \mapsto hk$. What becomes of the piles if a move cannot be undone?

Take the points $p, q, r$ and three maps: the identity, the map $c_q$ that sends every point to $q$, and the map $c_r$ that sends every point to $r$. Two of these maps, one after the other, always make one of the three again. (A set of maps that contains the identity and has this property is called a *monoid*.)

::drills no-way-back

[Two maps leave $q$ alone, and only one carries it to $r$][^monoid]. The evenness is gone.

[^monoid]: ![monoid]
  Three maps, each above the point to which it sends $q$.

Where did the argument break? Take its assertions one at a time.

::drills what-is-left

:::atom grp.actions.false-monoid-orbit-stabiliser.witness | Moves that cannot be undone
Let $M$ consist of the identity of $\lbrace p, q, r \rbrace$ and the constant maps $c_q$ and $c_r$. Both parts of the argument fail at $q$.

- From one solution one no longer gets all: the identity carries $q$ to $q$ as $c_q$ does, but it is not $c_q$ after some element of $M$ that leaves $q$ alone.
- Different $k$ may give the same solution: $c_r$ after the identity and $c_r$ after $c_q$ are both $c_r$.
:::

What is still true needs no way back: if $k$ leaves $x$ alone, then $hk$ carries $x$ to the same place as $h$.

## What to take with you

- To find all elements that carry $x$ to $y$, find one, and then find those that leave $x$ alone. Ask first whether there is any.
- Cosets correspond to places in every group, finite or not. Only the count asks that the group be finite.
- To count by cosets one needs a group that acts. One does not need a homomorphism.
- To find the order of a group, let it act, and count one orbit and one stabiliser.

:::write whole-proof proof | All the ways from x to y, with nothing in front of you
Let a group $G$ act on a set, let $h \cdot x = y$, and let $G_x$ be the stabiliser of $x$. Prove that the elements that carry $x$ to $y$ are exactly those of $hG_x$, and that there are as many of them as there are elements in $G_x$. Say where you use an inverse.
+++ hint
If $g$ carries $x$ to $y$ as well, what does $h^{-1}g$ do to $x$?
+++
Let $g \cdot x = y$. Then $(h^{-1}g) \cdot x = h^{-1} \cdot y = x$, so $k = h^{-1}g$ lies in $G_x$, and $g = hk$. **Here an inverse is used**, to come back from $y$.

Conversely let $k \in G_x$. Then $(hk) \cdot x = h \cdot (k \cdot x) = h \cdot x = y$. For this no inverse is needed.

The map $k \mapsto hk$ from $G_x$ to $hG_x$ reaches everything. If $hk = hk'$, then $k = k'$. **Here an inverse is used again**, to cancel $h$. So the two sets have equally many elements.
:::

## Problems

In the second problem no action is named, and to find one is the point. (If $g$ is a permutation, then $ghg^{-1}$ is found by [replacing each entry in the cycles of $h$](/atom/grp.permutations.conjugation-relabels) by its image under $g$.) In the last the group is abelian: ask at each line where this is used.

::problem x.grp.actions.orbit-stabiliser.01

::problem x.grp.actions.orbit-stabiliser.13

::problem x.grp.actions.orbit-stabiliser.14

::problem x.grp.actions.orbit-stabiliser.15
