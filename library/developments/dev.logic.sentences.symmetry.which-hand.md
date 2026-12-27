---
id: dev.logic.sentences.symmetry.which-hand
title: What can a language say about the elements of a structure?
status: draft
commission: the reading "what-is-seen" of the inquiry "sentences" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.sentences.symmetry.which-hand/checks/
mathematics: dev.logic.sentences.symmetry.which-hand/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The telephone rings. It is somebody from a planet far away. You get on well, and after some months you have told each other everything about numbers, triangles and spheres. Then the voice asks: "You often speak of your *left* hand. Which one is that?"

No pictures can be sent, and there is nothing that you have both seen.

"The one on the side of the heart." They have no heart. "If you look north, it is in the west." And which way is west? "Where the sun goes down, if the planet turns …" to the left.

:::write guess line
Is there anything that you could say? Or can you be *certain* that there is nothing, whatever you may still think of?
:::

To show that something can be said, one says it. But how does one show that something can *not* be said? There are infinitely many sentences, and nobody can try them all. For the left hand we need geometry. Let us first take a question of the same kind about numbers.

## Two numbers with the same life

The voice knows the complex numbers too, with $0$, $1$, sums and products. "There is one whose square is $-1$", it says. "There are two", you say, "and one of them we call $i$." "Which one?"

"The one with $i \cdot i = -1$." The other has this property too. "The one that is not $-i$." But the other one could say the same of itself. Whatever you try, it seems to be true of both. The reason is a map. Let $h$ send $a + b i$ to $a - b i$. It is [the reflection in the horizontal line][^mirror], and it exchanges $i$ and $-i$.

[^mirror]: ![mirror]
  Each number and its mirror image. The numbers on the line stay where they are.

:::pause
Show that $h(z + w) = h(z) + h(w)$ and $h(z \cdot w) = h(z) \cdot h(w)$.
+++
Let $z = a + b i$ and $w = c + d i$. Sums: both sides are $(a + c) - (b + d) i$.

Products: $z w = (a c - b d) + (a d + b c) i$, so $h(z w) = (a c - b d) - (a d + b c) i$. And $(a - b i)(c - d i) = (a c - b d) - (a d + b c) i$. The two minus signs give $b d \cdot i \cdot i = - b d$, as before.
:::

So whoever calculates with the mirror images gets the mirror image of the result. The mirror world has the same sums and products as ours. This is the idea that we need, and it deserves a name.

:::atom logic.sentences.isomorphism | The same but for the names
Let $M$ and $N$ be structures for one language. An *isomorphism* from $M$ to $N$ is a bijective map $h: M \to N$ that respects all signs: if the function symbol $f$ has $k$ places, then for all $m_1, \dots, m_k$ in $M$

$$h(f(m_1, \dots, m_k)) = f(h(m_1), \dots, h(m_k)) ,$$

where $f$ on the left means the map of $M$ and on the right that of $N$. Constants go to the constants with the same sign. And for a relation symbol $R$, $R(m_1, \dots, m_k)$ is true in $M$ exactly if $R(h(m_1), \dots, h(m_k))$ is true in $N$.

If $h$ is an isomorphism, then for any elements $m_1, \dots, m_k$ of $M$: **a formula is true in $M$ for them exactly if it is true in $N$ for their images $h(m_1), \dots, h(m_k)$.** In particular the same sentences are true in $M$ and in $N$.
:::

An isomorphism from $M$ to $M$ itself is called an *automorphism*, or a *symmetry*. The reflection $h$ is a symmetry of the complex numbers. So what is true of $i$ is true of $-i$, for *every* formula with $x$ as its only free variable, also for those that nobody has thought of.

*Proof.* As in [the proof that only the free variables count](/read/dev.logic.sentences.truth.square-is-two), we go from the parts of a formula to the whole. If the variables have been given elements of $M$, we give them the images in $N$, and compare.

*Terms.* The value in $N$ is the image of the value in $M$. For variables and constants this is so by definition, and it passes from $t_1, \dots, t_k$ to $f(t_1, \dots, t_k)$, because $h$ respects $f$.

*Equations.* $s = t$ is true in $M$ if $s$ and $t$ have the same value. Then their images are the same. Conversely, if the images are the same, the values were the same, because $h$ is *injective*. For $R(t_1, \dots, t_k)$ use that $h$ respects $R$.

*Not, and, or, if.* The tables see only the values of the parts.

*Quantifiers.* Let the claim be true for $\varphi$. If $\varphi$ is true in $M$ for some $m$ given to $x$, it is true in $N$ for $h(m)$ given to $x$. Conversely, if it is true in $N$ for some $n$ given to $x$, then $n = h(m)$ for some $m$, because $h$ is *surjective*, and so $\varphi$ is true in $M$ for this $m$. This is the claim for $\exists x \, \varphi$. And $\forall x \, \varphi$ says the same as $\neg \, \exists x \, \neg \, \varphi$. $\blacksquare$

:::pause
The map $x \mapsto 2x$ from the integers to the integers respects $+$. Find a formula that is false for $1$ and true for its image $2$. Where does the proof break?
+++
$\exists y \; y + y = x$ is false for $1$ and true for its image $2$. The proof breaks at the quantifier: the $y$ that is needed for $2$ is $1$, and $1$ is not an image. The map is injective, but not surjective.
:::

So one sentence that is true in only one of them is enough to show that two structures are *not* isomorphic. The integers and the fractions both have an order, and both can be written in a list. But "between any two different elements there is a third" is true in $\mathbb{Q}$ and false in $\mathbb{Z}$. So no bijection, however clever, respects the order. (Such a sentence need not exist. $\mathbb{Q}$ and $\mathbb{R}$ with $<$ satisfy the same sentences, which we do not show, and there is no bijection between them at all.)

::drills apart

## What can be pointed at

Whoever talks by telephone can point at things only with words. What can be pointed at in this way?

:::atom logic.sentences.definable | Definable
Let $M$ be a structure. A subset $D$ of $M$ is *definable* if there is a formula $\varphi$ with the one free variable $x$ such that $D$ consists of those elements $m$ of $M$ for which $\varphi$ is true when $x$ is given $m$. An element $m$ is definable if the set $\lbrace m \rbrace$ is.
:::

In the natural numbers with their order $<$, the number $0$ is definable, by $\neg \, \exists y \; y < x$. So is $1$, as the number that comes next. And so on: each single number can be named, though the formulas get longer.

:::aloud
$\neg\,\exists y\;y<x$ | there is no y with y less than x
$\lbrace i,-i\rbrace$ | the set of i and minus i
:::

A sign that is missing can sometimes be made from others. Take the real numbers with $+$ and $\cdot$, and nothing more. Is their order lost? No: $x \le y$ holds exactly if $\exists z \; y = x + z \cdot z$. The voice on the telephone may never have heard of an order, and you can explain it.

And in the complex numbers the *set* $\lbrace i, -i \rbrace$ is definable, by $x \cdot x + 1 = 0$. One can point at the pair, but not at one of the two.

::drills naming

## One symmetry is enough

:::atom logic.sentences.invariant | A symmetry says no
Let $D$ be a definable subset of a structure $M$, and let $h$ be a symmetry of $M$. Then for every $m$ in $M$: $m$ is in $D$ exactly if $h(m)$ is in $D$.
:::

*Proof.* Let $\varphi$ define $D$. By the theorem $\varphi$ is true for $m$ exactly if it is true for $h(m)$. $\blacksquare$

The proof is one line, and it does what seemed impossible. It speaks about all formulas at once, and one need not look at a single one.

Imagine [a street without end in both directions][^street], all houses alike. You are lost, and you telephone. What can you say to be found? The houses are the integers, and all that you see is which house comes after which: the order $<$. Now each shift $x \mapsto x + n$ is a symmetry. If a set $D$ of houses is definable and contains one house $m$, it contains all $m + n$, that is, all houses. *So only the empty set and the whole street are definable,* by $\neg \, x = x$ and by $x = x$. You will not be found. In a street with a beginning you would say "the fifth house".

[^street]: ![street]
  Above: a shift by one moves every house, and nobody would notice. Below: with a beginning only the shift by $0$ is a symmetry. Any other would leave the first houses without a place to go, or miss them. The filled house is "the fifth house".

:::pause
Now somebody has painted one house of the endless street red, and there is a sign for it in the language. Which houses can you point at now?
+++
All of them: "the third house after the red one", "the second before it". A symmetry has to respect the red house too, and the only shift that does is the one by $0$. On this street one marked house is enough to give a name to every other. (Compare [what an origin does](/read/dev.grp.actions.torsor.points-without-origin) for the points of a plane.)
:::

::drills symmetry

::live log-sentences/look-alike

## Is it always a symmetry?

Up to now, whenever a set could not be defined, some symmetry moved it. Is this always the reason?

:::atom logic.sentences.false-invariant | If no symmetry objects, can it be said?
Let $D$ be a subset of a structure $M$ that every symmetry of $M$ carries to itself. Then $D$ is definable.
:::

Take the street with a beginning, the natural numbers with $<$. It has [no symmetry except the one that moves nothing][^rigid]. So no set of numbers is moved. Is each of them definable?

[^rigid]: If a symmetry $h$ moves some number, let $n$ be [the least one](/read/dev.set.numbers.least.nobody-in-the-middle). The smaller ones stay where they are, so $h(n) > n$, and $n = h(m)$ for some $m > n$. But then $h(m) > h(n) > n$, which is a contradiction.

A formula is a finite row of signs. So one can write all formulas with the free variable $x$ in a list $\varphi_0, \varphi_1, \varphi_2, \dots$: first the few that are short and use only the first signs, then longer ones. Now let

$$D = \lbrace n : \varphi_n \text{ is false for } n \rbrace .$$

:::pause
Why does no formula define $D$?
+++
A formula that defines $D$ would stand somewhere in the list, say as $\varphi_k$. Is $k$ in $D$? If so, $\varphi_k$ is true for $k$, since it defines $D$. But then, by the definition of $D$, $k$ is not in it. And if $k$ is not in $D$, then $\varphi_k$ is false for $k$, and so $k$ is in $D$. Both are impossible.
:::

This is the argument by which Cantor showed that there are more sets of numbers than numbers. There are too many sets, and too few words. So a symmetry is not the only reason why something cannot be said. Here there are simply not enough formulas. In a finite structure this cannot happen. There the claim is true, though we do not show it.

::drills too-many

## To name is to break a symmetry

Look at the integers once more, and change the language.

| signs | symmetries | numbers with a name |
|:-:|:-:|:-:|
| none but $=$ | all bijections | none |
| $<$ | the shifts | none |
| $+$ | $x \mapsto x$ and $x \mapsto -x$ | only $0$ |
| $+$ and $<$ | only $x \mapsto x$ | all |

If signs are added, symmetries can only be lost, never gained, and whatever could be said can still be said. If signs are taken away, it is the other way round. One can go through the table in both directions. Give me a language, and I look for the symmetries. Or give me the symmetries, and I ask: *what do they leave alone?*

:::pause
Check the third line: why does $+$ allow only two symmetries, and why has $1$ no name although $0$ has one?
+++
$h(0) = 0$, since $0$ is the only $x$ with $x + x = x$. Let $h(1) = c$. For $n > 0$ the number $n$ is a sum of ones, so $h(n) = c \cdot n$. And $h(-n) + h(n) = h(0) = 0$, so this holds for negative numbers too. This is surjective only for $c = 1$ and $c = -1$. The second one moves $1$ to $-1$, so $1$ has no name.
:::

This second way of asking has become one of the great ways to do mathematics. What do all motions of the plane, reflections included, leave alone? Lengths and angles, and this is what geometry speaks about. The roots of an equation with rational coefficients: [which permutations keep every equation with rational coefficients between them?](/read/dev.fld.symmetry.relations.which-permutations) Galois saw that they decide which expressions in the roots have a rational value. And [why there is no preferred square root of minus one](/read/dev.fld.embeddings.splitting-unique.no-preferred-root) belongs here too.

And the left hand? All that you have told each other about triangles and spheres can be said in terms of points and distances. A mirror changes no distance. So it is a symmetry of all this, and it exchanges left hands and right hands. *In terms of points and distances there is nothing that you could say*, and of this you can be certain. You can describe the pair, two gloves of which each is the mirror image of the other. You cannot say which is which.

Two ways are left. You can send a glove. This is the red house: one thing at which you can both point. Or you talk about something that [is not symmetric under the mirror][^wu].

[^wu]: For a long time physicists believed that no law of nature distinguishes left from right. In 1956 and 1957 it was found, [by Chien-Shiung Wu and others](https://www.nist.gov/pml/fall-parity/reversal-parity-law-nuclear-physics), that certain radioactive decays do. So you could describe the experiment by telephone. (If your friend is made of antimatter, they may well get it the wrong way round.)

:::recall guess
You can be certain, as long as you know of what the talk may be. What can be said in terms of distances is the same for a thing and for its mirror image, whatever you may still think of.
:::

:::write whole-proof proof | A symmetry says no, with nothing in front of you
Let $M$ be a structure whose language has only one sign, a relation symbol $<$ with two places. Let $h: M \to M$ be bijective, and let $m < m'$ hold exactly if $h(m) < h(m')$, for all $m$ and $m'$.

1. Show that for any elements a formula is true for them exactly if it is true for their images. (For "not", "and", "or" and "if" a word is enough.)
2. Conclude that a definable subset of $M$ contains $m$ exactly if it contains $h(m)$.
3. Which properties of $h$ did you use for $x = y$, and which for $\exists x \, \varphi$?
+++ hint
In this language the only terms are variables. So the simplest formulas are $x = y$ and $x < y$.
+++ hint
For $\exists x \, \varphi$: whoever has found a suitable $m$ gets a suitable image. And back?
+++
1. We go from the parts to the whole. *Simplest formulas.* $m = m'$ holds exactly if $h(m) = h(m')$, since $h$ is injective. And $m < m'$ holds exactly if $h(m) < h(m')$ by assumption. *Not, and, or, if.* The value of the whole depends only on the values of the parts. *Quantifiers.* Let the claim be true for $\varphi$, and let the free variables of $\exists x \, \varphi$ have been given elements. If there is an $m$ for $x$ for which $\varphi$ is true, then $\varphi$ is true for the images with $h(m)$ for $x$. Conversely, let there be an $n$ for $x$ for which $\varphi$ is true with the images. As $h$ is surjective, $n = h(m)$ for some $m$, and $\varphi$ is true for the original elements with $m$ for $x$. The formula $\forall x \, \varphi$ says the same as $\neg \, \exists x \, \neg \, \varphi$, so nothing more is to be shown.

2. Let $\varphi$ define $D$. Then $m$ is in $D$ exactly if $\varphi$ is true for $m$, so exactly if it is true for $h(m)$, so exactly if $h(m)$ is in $D$.

3. For $x = y$ that $h$ is injective, and for $\exists x \, \varphi$ that it is surjective.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An isomorphism changes the names and nothing else. Every sentence is true on both sides or on neither.
- One sentence that is true in only one of them is enough to show that two structures are different. One map is enough to show that they are the same.
- To show that something can be defined, give a formula. To show that it cannot, give a symmetry that moves it.
- That no symmetry moves a set does not yet mean that it can be defined. There may be too few formulas for all sets.
- If you are asked for "the" root, "the" origin, "the" left side, look for the symmetry that exchanges the candidates.
:::

## Problems

:::write same-or-not proof | The same or not?
Decide for each pair whether the two structures are isomorphic. Give an isomorphism, or a sentence that is true in only one of them.

1. The natural numbers and the integers, with $<$.
2. The integers and the fractions, with $+$.
3. The real numbers with $+$, and the positive real numbers with $\cdot$, where both maps belong to one sign $*$.
4. The integers with $+$, and the pairs of integers with $(a, b) + (c, d) = (a + c, b + d)$.
+++ hint
For the second ask which elements are twice something.
+++ hint
For the fourth take several elements, and ask which of them differ by twice something. How many can one have in the integers, such that no two do?
+++
1. Not isomorphic: $\exists x \, \forall y \; (x = y \lor x < y)$, "there is a least element", is true only in the natural numbers.

2. Not isomorphic: $\forall x \, \exists y \; y + y = x$ is true for the fractions and false for the integers, as $x = 1$ shows.

3. Isomorphic: $x \mapsto 2^x$ is bijective from the real numbers to the positive ones, and $2^{x + y} = 2^x \cdot 2^y$. Whoever used a slide rule used this isomorphism.

4. Not isomorphic. Among any three integers there are two that are both even or both odd, and these differ by twice something. So this is true in the integers:
   $$\begin{aligned} \forall x \, \forall y \, \forall z \, \exists w \; ( \; & x = y + (w + w) \\ {} \lor {} \; & y = z + (w + w) \\ {} \lor {} \; & x = z + (w + w) \; ) . \end{aligned}$$

   For the pairs it is false: take $(0, 0)$, $(1, 0)$ and $(0, 1)$. The differences are $(1, 0)$, $(0, 1)$ and $(1, -1)$ up to the sign, and none of them is twice a pair.
:::

:::write eight-hours proof | A clock with eight hours
Take the clock with the hours $0, 1, \dots, 7$ and only one sign, $+$, for adding and taking the remainder on division by $8$.

1. Show that $x \mapsto 3x$, $x \mapsto 5x$ and $x \mapsto 7x$, with remainders on division by $8$, are symmetries.
2. Which hours can be carried to $1$ by a symmetry? Which to $2$?
3. How many subsets are definable?
+++ hint
$3 \cdot 3$, $5 \cdot 5$ and $7 \cdot 7$ leave the remainder $1$.
+++ hint
For the third part find formulas for the smallest sets that no symmetry splits.
+++
1. $k(x + y) = k x + k y$, also for remainders. And for $k = 3, 5, 7$ the remainder of $k \cdot k$ is $1$, so doing the map twice leads back. So it is bijective.

2. $3 \cdot 3$, $5 \cdot 5$ and $7 \cdot 7$ leave the remainder $1$. So $1, 3, 5, 7$ are all carried to $1$. The others are not: each of them satisfies $\exists y \; y + y = x$, and $1$ does not. To $2$ are carried $2$ and $6$, since $3 \cdot 6 = 18$ leaves $2$. The odd hours are not twice something, and $2$ is. The hours $0$ and $4$ satisfy $(x + x) + (x + x) = x + x$, and $2$ does not.

3. By the first two parts a definable set contains all of $1, 3, 5, 7$ or none, and both of $2, 6$ or none. So the definable sets are put together from $\lbrace 0 \rbrace$, $\lbrace 4 \rbrace$, $\lbrace 2, 6 \rbrace$ and $\lbrace 1, 3, 5, 7 \rbrace$. These four are definable:

   - $\lbrace 0 \rbrace$ by $x + x = x$;
   - $\lbrace 4 \rbrace$ by $(x + x) + (x + x) = x + x$ and $\neg \, x + x = x$;
   - $\lbrace 1, 3, 5, 7 \rbrace$ by $\neg \, \exists y \; y + y = x$;
   - $\lbrace 2, 6 \rbrace$ by the denials of the three others.

   With $\lor$ one gets each union, and the empty set by $\neg \, x = x$. So there are $2^4 = 16$ definable subsets, of $2^8 = 256$. Here the symmetries were the only obstacle.
:::
