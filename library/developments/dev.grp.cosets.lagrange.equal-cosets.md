---
id: dev.grp.cosets.lagrange.equal-cosets
title: Why do all the cosets of a subgroup have the same size?
status: draft
commission: the entry "lagrange" in docs/vision/level-2-map.md (level-2 unit "uniform fibres", wave 1, the spine)
checks: dev.grp.cosets.lagrange.equal-cosets/checks/
mathematics: dev.grp.cosets.lagrange.equal-cosets/mathematics.yaml
proof_structure: dev.grp.cosets.lagrange.equal-cosets/proof-structure.yaml
raised: 2026-12-27
assumes:
  - {atom: grp.foundations.subgroup, capability: apply}
  - {atom: grp.order.equivalence-and-partition, capability: apply}
---

Take the multiples of three and slide them along the number line. [Slide them by one, by two, by three][^shifts]: after three steps they are back where they began. However many steps you take, only three sets ever appear. Between them they use up every integer, no two of them overlap, and each is a perfect copy of the first.

The integers are a very orderly group, so perhaps this is no surprise. Let us try somewhere less tidy. In $S_3$, take $H = \lbrace e, (1\,2) \rbrace$ and multiply it on the left by each of the six permutations in turn, [composing from right to left][^compose]:

- $e$ and $(1\,2)$ give $\lbrace e, (1\,2) \rbrace$;
- $(1\,3)$ and $(1\,2\,3)$ give $\lbrace (1\,3), (1\,2\,3) \rbrace$;
- $(2\,3)$ and $(1\,3\,2)$ give $\lbrace (2\,3), (1\,3\,2) \rbrace$.

Six multiplications, and again only three sets. Again they use up the whole group, never overlap, and are all of one size. Something general is going on.

[^shifts]: ![shifts]
  The multiples of three, moved by $0$, by $1$ and by $2$. Moved by $3$ they would be the first row again.

[^compose]: ![strands]
  So $(1\,3)(1\,2)$ means: first swap $1$ and $2$, then swap $1$ and $3$. The result is $(1\,2\,3)$.

:::atom grp.cosets.coset | The sets we are looking at
Let $H$ be a subgroup of a group $G$, and let $g \in G$. The [left coset][^right] of $H$ by $g$ is

$$gH = \lbrace gh : h \in H \rbrace .$$

It contains $g$ itself, because $H$ contains $e$.
:::

:::aloud
$S_3$ | S three
$gH$ | g H
$\lbrace gh : h \in H \rbrace$ | the set of all g h, with h in H
:::

[^right]: ![sides]
  Multiplying on the other side gives the *right cosets* $Hg$. All we do here can be done on the right as well, but the two families need not be the same sets: in $S_3$, with this $H$, they are not.

::drills cosets

What we have noticed is really two things, and it pays to hold them apart:

- the cosets cut the group into pieces: nothing is left over, and no two pieces overlap;
- the pieces all have the same size.

:::note
*Write it down.* A guess that is only thought is soon forgotten, and then the answer seems to have been obvious. This one will come back, after the proofs, and show you what you have learned.
:::

:::write guess line
Before going on, guess: which of the two is the harder one? And which of them is guaranteed even when $H$ is any old subset, and not a subgroup? One line is enough.
:::

## The sizes are the easy half

To show that two sets have the same size without counting them, pair their elements off. Between $H$ and $gH$ there is an obvious way to try: send $h$ to $gh$. And whatever multiplying by $g$ does, [multiplying by $g^{-1}$ undoes][^undo]:

$$g^{-1}(gh) = h, \qquad g\,(g^{-1}x) = x .$$

:::atom grp.cosets.cosets-same-size | Every coset is a copy of $H$
The map $h \mapsto gh$ is a bijection from $H$ to $gH$.
:::

[^undo]: ![undo]
  Each element of $H$ is carried to one element of $gH$, and carried back.

That answers the question in the title, and in one line, so it is worth asking whether we have been given something for nothing. [What did we use?][^habit] That $g$ has an inverse. And what about $H$?

[^habit]: When a proof ends, look for the hypothesis it never touched. Either the theorem is more general than it looked, or the real work is somewhere else.

::drills any-subset

About $H$ we used nothing at all: the same line works for the translates $gS$ of any subset $S$. So equal sizes, alone, do not make a tidy cut. In $\mathbb{Z}/4$ the set $S = \lbrace 0, 1, 2 \rbrace$ has four translates, all with three elements, and [they overlap][^overlap].

[^overlap]: ![overlap]
  $S$ is the inner band and $1 + S$ the outer one. They share $1$ and $2$, and yet they are different.

Choose a set of your own, and see where it goes when it is moved.

::live grp-cosets/own-set

::drills tiles

Whatever is special about subgroups must be in the other half: that the pieces do not overlap.

## When are two cosets the same?

:::note
![names]
Which name one uses does not matter. What matters is to notice when two of them mean the same.
:::

The trouble with cosets is that one coset can have many names. In $S_3$ we found that $(2\,3)H$ and $(1\,3\,2)H$ are the same set. If two cosets can be equal without looking equal, we had better learn to tell.

Suppose $aH = bH$. Then $b$, which lies in $bH$, lies in $aH$. So $b = ah$ for some $h$ in $H$. Is that enough? If $b = ah$, then

$$bH = a\,(hH),$$

and everything depends on what $hH$ is. It is $H$ again:

- products of elements of $H$ stay in $H$, so $hH$ is contained in $H$;
- each $k \in H$ is $h\,(h^{-1}k)$, and $h^{-1}k$ is in $H$ because $H$ contains inverses, so nothing of $H$ is missed.

So $bH = aH$, and the condition is enough.

:::atom grp.cosets.coset-equality | The criterion for equal cosets
For $a, b \in G$,

$$aH = bH \quad\text{exactly when}\quad b \in aH .$$

In other words, a coset can be named by any one of its elements, and by nothing else. To test it, compute one product: $b \in aH$ says that $a^{-1}b \in H$.
:::

Until now all we had asked of $H$ was that it contain $e$. Here, for the first time, it had to be closed under products and inverses.

::drills criterion

::live grp-cosets/own-set show=names

:::note
![circles]
*See, do not only compare.* A test for two given cosets is useful. Whoever knows the subject sees more in it: at once, what all the cosets are.
:::

The criterion does more than compare. It says what a coset *is*. Take the non-zero complex numbers under multiplication, and for $H$ the circle of numbers with $|z| = 1$. When do $z$ and $w$ give the same coset? When $z^{-1}w$ is on the circle. Absolute values multiply, so $|z^{-1}w| = |w|/|z|$, and the condition is $|z| = |w|$. So a coset is all the numbers at one distance from $0$: a circle. We found every coset without multiplying out a single one.

And look at the form of the answer. Two elements are in the same coset when they give the same answer to a question: how far from $0$ are you? Try to find the question in each of these.

::drills share

:::recall guess
This is what you guessed before the proofs. Would you still say so?
:::

:::pause yes
Could some other set do as well? Let $G$ be a group and $e \in S \subseteq G$, and suppose that no two different translates $gS$ overlap. Must $S$ be a subgroup?
+++
It must. Let $s \in S$. The translate $s^{-1}S$ contains $s^{-1}s = e$, and so does $S$. They overlap, so they are the same set: $s^{-1}S = S$. This says that $s^{-1}t \in S$ for all $s$ and $t$ in $S$, which is enough for a subgroup.

And a subgroup does have this property: if $x$ lies in $aH$ and in $bH$, the criterion gives $aH = xH = bH$. So the subgroups are exactly the sets containing $e$ whose different translates never overlap.
:::

## Two ways to see the cut

The cut now follows at once. An element $x$ lies in the coset $xH$, and if it also lies in $aH$, then $aH = xH$ by the criterion. So $x$ lies in exactly one coset.

That is a proof, and a short one. But it does not say where one would get the idea, or what else the idea is good for. There are two natural places to get it from.

### From a map

Send each element to its coset:

$$\pi : G \to G/H, \qquad \pi(g) = gH,$$

where $G/H$ is the set of all left cosets. Now forget groups for a moment. *Any* map cuts the set it starts from into pieces, by [collecting the points that go to the same place][^fibres]. Every point goes somewhere, so none is left out; no point goes to two places, so none is in two pieces. The pieces are called the *fibres* of the map: one for each value that it takes.

:::aloud
$G/H$ | G modulo H, or G over H
$a \sim b$ | a is related to b
:::

[^fibres]: ![fibres]
  Three fibres of $\pi$, each above the point it is sent to.

So the cutting comes for free, and what remains is to recognise the pieces. The fibre over $aH$ consists of the $g$ with $gH = aH$. By the criterion, those are the elements of $aH$.

### From a relation

Or say that $a \sim b$ when $aH = bH$. This is reflexive, symmetric and transitive for a reason that takes no work at all: equality is. And the classes of an equivalence relation always cut a set into pieces. So the cosets cut $G$ into pieces.

:::pause
Is that too quick? Look for the place where it uses that $H$ is a subgroup. Then try the same argument on $S = \lbrace 0, 1, 2 \rbrace$ in $\mathbb{Z}/4$, whose translates overlap.
+++
There is no such place. Say that $a \sim b$ when $a + S = b + S$, and every sentence still holds, except the last, which is false. So the argument has a hole.

The relation is fine, and so are its classes. What nobody has said is that *the classes are the cosets*. The class of $a$ consists of the $b$ with $bH = aH$; that this set is $aH$ is the criterion again. For $S$ it fails: the four translates are all different, so each class is a single point.
:::

The short proof is a good one once it says what its classes are. And then the two proofs meet: the fibre over $aH$ and the class of $a$ are both the set of $g$ with $gH = aH$, and both need the criterion to become $aH$. Even the free part is the same.

::drills fault

:::note
*The one question in words* before the end. This is the finest point of the reading, and the easiest to read past. Saying it yourself is the only way to know that it has arrived.
:::

:::write no-escape short | Why neither telling avoids the criterion
The map gives a cut for nothing, and so does the relation. In two or three sentences: why is the criterion for equal cosets still needed in both?
+++ hint
What does the free part give you: some cut, or the cut into cosets?
+++
Every map cuts $G$ into its non-empty fibres, and every equivalence relation cuts it into classes, but neither says what the pieces are. The piece containing $a$ is described as the set of $g$ with $gH = aH$. That this is the set $aH$, the thing we wanted to have cut $G$ into, is exactly the criterion.
:::

:::atom grp.order.equivalence-and-partition | Relations and partitions are the same thing
To give an equivalence relation on a set $X$ is to give a partition of $X$. From a relation, take the classes. From a partition, call two points related when they lie in the same piece.
:::

A map out of $X$ gives both at once: the pieces are its fibres, and two points are related when they [have the same value][^kernel].

[^kernel]: Every partition comes from a map in this way: send each point to the piece it lies in. (Other maps may give the same partition: only which values agree matters, not what they are.) See [[grp.order.kernel-of-a-map]].

::proofs two-proofs

So we have one reason, [told twice][^told]. We are about to count, and for counting the map is the better telling.

[^told]: When two proofs look alike, try to translate one into the other, line by line. Where it can be done, you learn what the proof is really about.

### The relation you will usually meet

Most often the relation is given as: $a \sim b$ when $a^{-1}b \in H$. Now the class of $a$ is visibly $aH$, so there is no hole to fall into. But the three properties are no longer free:

- $a \sim a$ says that $e \in H$;
- from $a \sim b$ to $b \sim a$ we pass to the inverse, $(a^{-1}b)^{-1} = b^{-1}a$;
- from $a \sim b$ and $b \sim c$ to $a \sim c$ we take a product, $(a^{-1}b)(b^{-1}c) = a^{-1}c$.

[The work has not gone away; it has moved][^moved]. Each property of the relation now uses one condition for a subgroup, so we can say what breaks when a condition is dropped.

[^moved]: ![properties]
  With $aH = bH$, the properties are free and the classes cost something. With $a^{-1}b \in H$, the classes are free and the properties cost something.

::drills conditions

The translates of $\lbrace 0, 1, 2, \dots \rbrace$ are [nested, each strictly inside the one before][^nested]. Cosets of a subgroup can never do that.

[^nested]: ![nested]
  The translates by $0$, $1$ and $2$ of the non-negative integers.

## Counting

Put the two halves together. The map $\pi$ cuts $G$ into fibres, and each fibre has as many elements as $H$. To count $G$, count the fibres and multiply. Nothing in that depends on groups.

:::atom grp.order.uniform-fibres | Counting by uniform fibres
Let $f : X \to Y$ be a map from a finite set, and suppose that every fibre that is not empty has $m$ elements. Then

$$|X| = m \cdot |f(X)| .$$
:::

:::note
![missed]
It counts the points that are reached. About the others it says nothing.
:::

::drills fibres

For $\pi$ the fibres have $|H|$ elements, and every coset is a value of $\pi$. The number of cosets is called the *index* of $H$ in $G$ and written $[G:H]$. So $G$ has $[G:H] \cdot |H|$ elements, and we have proved a theorem that has a name.

:::aloud
$[G:H]$ | the index of H in G
$|G|$ | the order of G
:::

:::atom grp.cosets.lagrange | Lagrange’s theorem
Let $H$ be a subgroup of a finite group $G$. Then

$$|G| = [G:H] \cdot |H| .$$

In particular, the order of $H$ divides the order of $G$.
:::

:::note
![prime]
*First see it do something.* What a theorem forbids comes later. In a group with $7$ elements the powers of any $g \ne e$ visit every element before they return.
:::

Here is what it gives at once. Let $G$ have a prime number $p$ of elements, and take any $g \ne e$ in it. The powers of $g$ form a subgroup with more than one element, and its order divides $p$. So its order is $p$, and it is all of $G$. A group of prime order consists of the powers of any one of its elements except $e$, and we know this without having seen the group.

::drills squeeze

This is a strong restriction from very little. A group of order $12$ has no subgroup of order $5$, whatever the group is.

[It is tempting to read it backwards](/atom/grp.cosets.false-converse-of-lagrange): $6$ divides $12$, so surely a group of order $12$ has a subgroup of order $6$. Not so.

The group $A_4$, of the even permutations of four things, has order $12$. Suppose it had a subgroup $H$ of order $6$. Then $H$ would have only two cosets: $H$ itself and one other.

Take an element $g$ outside $H$. The other coset is $gH$. Where is $g^2H$? It is not $gH$, for that would put $g^{-1}g^2 = g$ into $H$. So it is $H$, and $g^2$ lies in $H$. If $g$ lies in $H$ to begin with, so does $g^2$. We see that $H$ contains the square of every element.

:::note
![room]
:::

Now let $c$ be a $3$-cycle. Since $c^3 = e$, we have $c = c^4 = (c^2)^2$. So every $3$-cycle is a square and lies in $H$. But there are eight of them, and $H$ has room for six elements.

:::atom grp.permutations.a4-no-subgroup-of-order-6 | A divisor without a subgroup
The group $A_4$ has order $12$ and no subgroup of order $6$.
:::

What was behind this? Let a group $G$, of any size, have a subgroup $H$ of index $2$, and let $g \notin H$. Then $g^2H \ne gH$, because $g^{-1}g^2 = g$ is not in $H$. There are only two cosets, so $g^2H = H$, and $g^2 \in H$. If $g \in H$ this is clear. [A subgroup of index $2$ contains the square of every element](/atom/grp.cosets.index-two-contains-squares), and each $3$-cycle is the square of another: $c = (c^2)^2$.

::drills index-two

Lagrange’s theorem starts from a subgroup and counts. Nothing in it builds a subgroup from a number.

## When the group is infinite

The cosets of $3\mathbb{Z}$ in $\mathbb{Z}$ are three infinite sets, and their sizes are not whole numbers that one could multiply or divide. But we never needed to count in order to cut, or to pair $H$ with $gH$. What do those two facts say before anyone counts?

They say that an element can be found by two pieces of information: which coset it is in, and where in that coset. To say *where*, choose one element $t$ in each coset, to measure from. A set $T$ of such choices, one from each left coset, is called a [left transversal][^choice].

[^choice]: ![transversal]
  Nothing singles out one $T$. For $3\mathbb{Z}$ one can take $\lbrace 0, 1, 2 \rbrace$, or just as well $\lbrace 0, 1, -1 \rbrace$. With infinitely many cosets and no rule for choosing, that some $T$ exists is an instance of the axiom of choice.

Now take any $g$. It lies in the coset $gH$, and $T$ has exactly one element $t$ there, so $g = th$ for some $h$ in $H$. Was there another way? No, for $g$ leaves no choice: $t$ has to be the element of $T$ in the coset $gH$, and then $h$ has to be $t^{-1}g$.

:::atom grp.cosets.transversal-unique-factorisation | Coordinates on a group
Let $T$ contain exactly one element of each left coset of $H$. Then every $g \in G$ can be written as

$$g = th, \qquad t \in T,\ h \in H,$$

in one way only. So $G$ is in bijection with $T \times H$.
:::

With $T = \lbrace 0, 1, 2 \rbrace$ and $H = 3\mathbb{Z}$ this is [division with remainder][^division]. For a finite group, counting both sides gives Lagrange’s theorem.

[^division]: ![division]
  Each integer has a column, its remainder, and a row, a multiple of three: $7 = 1 + 6$.

::drills place

For a finite group we may also divide, and find $[G:H] = |G| / |H|$. Can the sizes of $G$ and $H$ still tell us the index when both are infinite?

::drills infinite

:::note
![half]
Each integer above its double: $\mathbb{Z}$ and $2\mathbb{Z}$ matched one to one, although one is part of the other.
:::

They cannot. The subgroups $2\mathbb{Z}$ and $3\mathbb{Z}$ have the same size, and so has $\mathbb{Z}$ itself, but one has index $2$ and the other index $3$.

## Cutting the pieces again

Suppose there is a smaller subgroup inside $H$, say $K \le H \le G$. The cosets of $H$ cut $G$ into pieces, and the cosets of $K$ cut it more finely. How are the two cuts related?

Inside $H$, the cosets of $K$ make $[H:K]$ pieces. Any other coset $gH$ is a copy of $H$, and multiplying by $g$ carries the cut along with it: the piece $hK$ of $H$ goes to the piece $ghK$ of $gH$. So [each large piece is cut into the same number of small ones][^tower].

This works for infinitely many pieces too. Choose one element $t_C$ in each coset $C$ of $H$, as before. Then every coset of $K$ in $G$ is $t_C hK$ for exactly one pair of a coset $C$ and a coset $hK$ in $H$.

[^tower]: ![tower]
  Three cosets of $H$, each cut into two cosets of $K$: six in all.

:::atom grp.cosets.index-multiplicative | The tower law
If $K \le H \le G$, then

$$[G:K] = [G:H]\,[H:K] .$$

The group need not be finite. If an index is infinite, the product is the size of a set of pairs.
:::

With $K = \lbrace e \rbrace$ this gives back $|G| = [G:H] \cdot |H|$.

::drills tower

:::note
![pieces]
*Nothing in front of you.* To put given lines in order one needs grammar, not the idea. Writing the proof is the real test.
:::

:::write whole-proof proof | Lagrange’s theorem, with nothing in front of you
Let $H$ be a subgroup of a finite group $G$. Prove that $|G| = [G:H]\cdot|H|$, from the definition of a coset. Then mark the two places where it matters that $H$ is a subgroup and not just any subset.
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

## What to take with you

:::note
*Yours first.* One agrees with a list of lessons, and forgets it.
:::

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A coset can be named by any of its elements, and by nothing else. This is what a subgroup has and other subsets lack, and it is why cosets do not overlap.
- That the pieces have the same size is a separate fact, and an easier one: multiplication can be undone.
- To show that some sets cut a larger one into pieces, look for a map of which they are the fibres. The cutting is then free, and what is left is to recognise the fibres.
- When a proof seems too short, try it on a case where the conclusion is false. The step that breaks is the step that matters.
:::

## Problems

Some of these are about right cosets, $Hg = \lbrace hg : h \in H \rbrace$. For them the criterion reads: $Ha = Hb$ exactly when $ab^{-1} \in H$. A *right transversal* has one element in each right coset. The last problem is harder than the others.

::problem x.grp.cosets.cosets.03

::problem x.grp.cosets.cosets.07

::problem x.grp.cosets.index.02

::problem x.grp.cosets.index.14

::problem x.grp.cosets.cosets.19
