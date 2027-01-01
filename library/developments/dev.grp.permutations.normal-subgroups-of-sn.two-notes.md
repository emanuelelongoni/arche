---
id: dev.grp.permutations.normal-subgroups-of-sn.two-notes
title: What can one note about a permutation if the notes are to be multiplied?
status: draft
commission: the reading "which-normal-subgroups-has-symmetric" of the inquiry "alternating" in docs/proposals/levels
mathematics: dev.grp.permutations.normal-subgroups-of-sn.two-notes/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Five cards are shuffled twice. Anna sees only the first shuffle and Ben only the second. Each writes a short note. Then Clara, who has seen nothing, must say from the two notes *what the note about both shuffles together would be*.

If Anna and Ben write "even" or "odd", Clara can do it. She can also do it if they write down the whole shuffle, but such a note is not short.

What about the number of cards that stay in their places? Suppose that both write "three". Perhaps both have seen the exchange of the first two cards. Then together nothing has happened, and Clara should say "five". Or Anna has seen $(1\,2)$ and Ben $(3\,4)$. Then she should say "one". The notes are the same, and the right answers are different. So this note is no good.

:::write guess line
Is there a kind of note that says more than "even" or "odd", and less than the whole shuffle, and with which Clara succeeds? What would you try?
:::

## Notes that can be multiplied

Let $f(\sigma)$ be the note about the shuffle $\sigma$. Clara can do her work if $f(\sigma\tau)$ depends only on $f(\sigma)$ and $f(\tau)$. Then we may call it their product:

$$f(\sigma)\cdot f(\tau) = f(\sigma\tau) .$$

With this product [the notes themselves form a group][^notes], and $f$ is a homomorphism from $S_5$ onto it. So we are asking for the homomorphisms from $S_5$, and a homomorphism is known, up to the names of the notes, if we know [what it sends to the identity](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel).

[^notes]: The note about "nothing done" is the identity, and the note about $\sigma^{-1}$ is the inverse of the note about $\sigma$. The product is associative, because it is so for the shuffles.

Say it in three languages, for they will all be used:

| As a note | As a homomorphism $f$ | As a normal subgroup |
| --- | --- | --- |
| Which shuffles look as if nothing had been done? | What does $f$ send to $e$? | the kernel $N$ |
| Nothing is noted | $f$ is trivial | $N = S_5$ |
| "even" or "odd" | $f$ is the sign | $N = A_5$ |
| Everything is noted | $f$ is injective | $N = \lbrace e \rbrace$ |

Two shuffles get the same note exactly if they lie in the same coset of $N$. And [every normal subgroup occurs](/read/dev.grp.homs.kernel.which-subgroups): for the note about $\sigma$ take the coset $\sigma N$.

:::pause no
Anna and Ben each write down where the first card has gone. Can Clara say where the first card is after both shuffles?
+++
If Anna writes that the first card has gone to place $3$, Clara must know what Ben's shuffle does with the card at place $3$. But Ben has only noted what it does with the card at place $1$. The shuffles that leave the first card where it is form a subgroup, but not a normal one. After a renaming they are those that leave another card.
:::

::drills test-notes

## As soon as it forgets something

Suppose that a note takes two different shuffles $\sigma$ and $\tau$ for the same. Then it takes $x = \sigma^{-1}\tau$ for "nothing done", and $x \ne e$. So $N$ contains more than $e$. How much more?

Let there be $n \ge 5$ cards. We know [what follows from a single even $x \ne e$](/read/dev.grp.renaming.three-cycle.hundred-cards): with $x$ also its renamed copies and their products lie in $N$, and these are all even shuffles. So if the note forgets the smallest difference between two shuffles of the same sign, it forgets everything except the sign.

And if $N$ contains no even permutation besides $e$? Take two odd ones in it, $s$ and $t$. The products $st$ and $s\cdot s$ are even and lie in $N$, so both are $e$, and $s = t$. So $N$ contains at most one odd $s$, and then $N = \lbrace e, s \rbrace$.

:::pause
Why can $\lbrace e, s \rbrace$ with $s \ne e$ not be a normal subgroup, if there are at least three cards?
+++
All renamed copies of $s$ would lie in it, and they are not $e$. So each would be $s$. But nothing except $e$ looks the same under all names. If $s$ sends $a$ to $b \ne a$, take a third point $c$ and rename $b$ into $c$ by $(b\,c)$. The new permutation sends $a$ to $c$.
:::

:::atom grp.permutations.normal-subgroups-of-sn | Three normal subgroups
Let $n \ge 5$. The normal subgroups of $S_n$ are exactly $\lbrace e \rbrace$, $A_n$ and $S_n$.
:::

So for five cards or more [there is nothing between the sign and the whole shuffle][^towers]. Whoever wants to write a shorter note that Clara can use is left with one word.

[^towers]: ![towers]
  All normal subgroups, each lying in the one above it. On the left for five or more points, on the right for four.

:::atom grp.permutations.homomorphic-images-of-sn | All homomorphisms from $S_n$
Let $n \ge 5$, let $G$ be any group, and let $f$ be a homomorphism from $S_n$ to $G$. Then exactly one of these holds.

- $f$ is injective.
- There is a $t \ne e$ in $G$ with $t^2 = e$, and $f$ sends all odd permutations to $t$ and all even ones to $e$.
- $f$ sends everything to $e$.

Conversely, every $t \ne e$ in $G$ with $t^2 = e$ belongs to one homomorphism of the second kind.
:::

To find all homomorphisms from $S_7$ to a group in which there is no room for $S_7$, one only has to look for the $t$ with $t^2 = e$. The group may be as complicated as it likes.

::drills all-homomorphisms

## Four teams

Why did we ask for at least five cards? Let us look for a note about four things.

Four teams, $1$ to $4$, play each against each, on three days with two matches a day:

$$12\,|\,34 \qquad 13\,|\,24 \qquad 14\,|\,23 .$$

If the names of the teams are shuffled, [two matches of one day become two matches of one day][^days]. So the days are shuffled too. Let the note say only what happens to the days.

[^days]: ![days]
  The three days, drawn on four points. A shuffle of the points shuffles the three pictures.

For example $(1\,2)$ leaves the first day where it is, for $12\,|\,34$ becomes $21\,|\,43$, which is the same. The other two days it exchanges. And $(1\,2\,3)$ sends the days round in a circle.

Can Clara work with this note? Yes: if she knows what the first shuffle does with the days, and what the second does, she knows what both do. And it says more than the sign. There are six ways to shuffle three days, and all of them occur. So there are six notes for $24$ shuffles. [Four of these look as if nothing had been done][^kernel].

[^kernel]: These four were found as the [kernel of an action](/read/dev.grp.actions.coset-spaces.kernel-is-the-core). Here we need them for what they do to the notes.

:::atom grp.permutations.s4-modulo-v4 | Six notes for twenty-four shuffles
To each permutation of four points belongs a permutation of the three ways to divide the points into two pairs. This is a homomorphism from $S_4$ onto the group of all permutations of three things. Its kernel is
$$V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace .$$
So $S_4/V$ is isomorphic to $S_3$.
:::

::live grp-renaming/notes

Is this the only exception? For four points let us ask [once more what a single element forces][^sizes], now in $S_4$. Let $N$ be a normal subgroup.

[^sizes]: One can also add up the sizes of the classes, $1, 3, 6, 6, 8$, and see [which sums divide $24$](/read/dev.grp.actions.class-equation.conjugating-itself).

- If $N$ contains an exchange, it contains all exchanges, and these give all of $S_4$.
- If it contains a cycle of length four, it contains all of them, and also $(1\,2\,3\,4)(1\,2\,4\,3) = (1\,3\,2)$. So it contains all cycles of length three and with them all of $A_4$. And it contains something odd besides. So it is $S_4$.
- If it contains neither, everything in it is even. If there is a cycle of length three, all eight are there, and $N = A_4$.
- If there is none, only the double exchanges are left. They are renamed copies of each other, so $N$ contains all three or none.

:::atom grp.permutations.normal-subgroups-of-s4 | Four normal subgroups
The normal subgroups of $S_4$ are exactly $\lbrace e \rbrace$, $V$, $A_4$ and $S_4$.
:::

::drills forced

## Does it go on like this?

From four things we have made three. From three one can make two, by the sign: the two are "even" and "odd". So one hopes to make four out of five.

:::atom grp.permutations.false-sn-maps-onto-s-n-minus-1 | Five to four?
"As $S_4$ has a homomorphism onto $S_3$, so $S_5$ has one onto $S_4$."

No. For $n \ge 5$ the image of $S_n$ under a homomorphism has $n!$, $2$ or $1$ elements, and $24$ is none of these for $n = 5$.
:::

Where does the idea with the teams fail? Among five teams two disjoint matches leave one team out. There are fifteen such pairs of matches, and not four. One can note how they are shuffled. But then one has noted everything: a note about $S_5$ that sees more than the sign sees all.

:::recall guess
Whatever you tried: if Clara succeeds with it, it says nothing at all, or it is the sign in disguise, or it contains the whole shuffle.
:::

One should not conclude that the sign is behind every homomorphism that forgets something.

:::atom grp.permutations.false-every-hom-from-sn-factors-through-the-sign | Only through the sign?
"Every homomorphism from $S_n$ to a group depends only on the sign."

No. The identity map of $S_3$ gives different values to $e$ and $(1\,2\,3)$, which are both even. It is true if the values lie in a commutative group.
:::

In the case of four teams the note was worth a great deal. Let $\alpha_1, \alpha_2, \alpha_3, \alpha_4$ be the unknown solutions of an equation of degree four. Whoever shuffles them, shuffles the three numbers

$$\alpha_1\alpha_2 + \alpha_3\alpha_4, \quad \alpha_1\alpha_3 + \alpha_2\alpha_4, \quad \alpha_1\alpha_4 + \alpha_2\alpha_3$$

exactly as the days. So these are [the solutions of an equation of degree three](/atom/fld.inverse-galois.resolvent), which one can write down without knowing the $\alpha_i$. In this way degree four is brought back to degree three. For degree five there is no such note.

:::write whole-proof proof | Nothing in between, from memory
Let $n \ge 5$. You may use that the only normal subgroups of $A_n$ are $\lbrace e \rbrace$ and $A_n$. Prove that a normal subgroup $N$ of $S_n$ is $\lbrace e \rbrace$, $A_n$ or $S_n$.
+++ hint
Look at $N \cap A_n$.
+++ hint
If $N \cap A_n = \lbrace e \rbrace$, what is the product of two odd elements of $N$?
+++
If $g$ is in $A_n$ and $x$ in $N \cap A_n$, then $gxg^{-1}$ is in $N$, because $N$ is normal, and it is even. So $N \cap A_n$ is a normal subgroup of $A_n$. So it is $A_n$ or $\lbrace e \rbrace$.

Let $N \cap A_n = A_n$. If $N$ contains no odd permutation, then $N = A_n$. If it contains an odd $s$, then it contains $sA_n$, which are all odd permutations, since $s^{-1}t$ is even for every odd $t$. So $N = S_n$.

Let $N \cap A_n = \lbrace e \rbrace$, and suppose that $N$ contains some $s \ne e$. It is odd. For every $g$ the element $gsg^{-1}$ is in $N$ and odd too. So $s\cdot gsg^{-1}$ is an even element of $N$, that is, $e$. The same holds for $s \cdot s$. So $gsg^{-1} = s$ for all $g$. Now let $s$ send $a$ to $b \ne a$, take $c$ different from both, and let $g = (b\,c)$. Then $gsg^{-1}$ sends $a$ to $c$, and $s$ sends $a$ to $b$. This is a contradiction. So $N = \lbrace e \rbrace$.
:::

## What to take with you

- A quantity respects products exactly if one can calculate with it alone. Then it is a homomorphism, and what it forgets is a normal subgroup.
- To see whether something respects products, look for two pairs with the same notes and different results.
- To know all homomorphisms from a group, list its normal subgroups first.
- To find a subgroup of $S_n$, meet it with $A_n$. What is outside has at most the size of what is inside.
- A pattern that has worked for two, three and four may have come to its end.

## Problems

:::write into-s4 proof | Ten and ten
Show that there are exactly ten homomorphisms from $S_5$ to $S_4$. Then show that there are also exactly ten from $S_4$ to $S_3$. In which of the two cases are there some that are onto?
+++ hint
In the first case only the elements $t$ with $t^2 = e$ matter.
+++ hint
In the second there are three possible kernels. If the kernel is $V$, any two such homomorphisms differ by an automorphism of $S_3$.
+++
From $S_5$ to $S_4$ none is injective, because $120 > 24$. So the homomorphisms correspond to the $t$ in $S_4$ with $t^2 = e$. These are $e$, the six exchanges and the three double exchanges, ten in all. An image has one or two elements, so none is onto.

From $S_4$ to $S_3$ none is injective either. The kernel is $S_4$, $A_4$ or $V$. For $S_4$ there is one homomorphism. For $A_4$ there is one for each element of order $2$ in $S_3$, so there are three. If the kernel is $V$, the image has six elements, so it is all of $S_3$. Let $f$ be the homomorphism of the three days, with the days numbered. Every other $h$ with the kernel $V$ has $h = \alpha f$ with exactly one automorphism $\alpha$ of $S_3$, since $f$ and $h$ take equal values at the same places. And $S_3$ has six automorphisms: an automorphism is known by what it does to the three exchanges, because these generate $S_3$, and the six renamings give six different ones. So there are $1 + 3 + 6 = 10$, and the last six are onto.
:::

:::write matrices proof | A linear note
Let $n \ge 5$. To every $\sigma$ in $S_n$ let there belong an invertible real matrix $M_\sigma$ with $d$ rows, so that $M_{\sigma\tau} = M_\sigma M_\tau$. Suppose that $M_x = I$ for a single $x \ne e$. Show that $\mathbb{R}^d$ is the direct sum of two subspaces such that every $M_\sigma$ is the identity on the first, and multiplication by the sign of $\sigma$ on the second.
+++ hint
How many different matrices are there at most?
+++ hint
If $T^2 = I$, then $v = \tfrac12(v + Tv) + \tfrac12(v - Tv)$.
+++
The map $\sigma \mapsto M_\sigma$ is a homomorphism to the group of invertible matrices, and it is not injective. So there is a matrix $T$ with $T^2 = I$, perhaps $T = I$, such that $M_\sigma = I$ for even $\sigma$ and $M_\sigma = T$ for odd $\sigma$.

Let $U = \lbrace v : Tv = v \rbrace$ and $W = \lbrace v : Tv = -v \rbrace$. Only $0$ lies in both. And every $v$ is the sum of $\tfrac12(v + Tv)$, which lies in $U$, and $\tfrac12(v - Tv)$, which lies in $W$, since $T(v \pm Tv) = Tv \pm v$. So $\mathbb{R}^d = U \oplus W$. On $U$ every $M_\sigma$ is the identity. On $W$ it is the identity for even $\sigma$ and $-1$ for odd ones.
:::

::problem x.grp.permutations.s4-and-a4.11
