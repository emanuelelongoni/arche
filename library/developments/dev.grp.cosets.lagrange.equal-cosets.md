---
id: dev.grp.cosets.lagrange.equal-cosets
title: Why do all the cosets of a subgroup have the same size?
status: draft
commission: the entry "lagrange" in docs/vision/level-2-map.md (level-2 unit "uniform fibres", wave 1, the spine)
checks: dev.grp.cosets.lagrange.equal-cosets/checks/
mathematics: dev.grp.cosets.lagrange.equal-cosets/mathematics.yaml
proof_structure: dev.grp.cosets.lagrange.equal-cosets/proof-structure.yaml
raised: 2027-01-02
mathematics-changed: yes
assumes:
  - {atom: grp.foundations.subgroup, capability: apply}
  - {atom: grp.order.equivalence-and-partition, capability: apply}
---

Twelve places stand in a ring, and [two flat pieces][^pieces] can be laid on them. Each piece has four marks. The *square* has them at $0, 3, 6, 9$, and the *rectangle* at $0, 1, 6, 7$. You point at a free place. I turn the piece until its first mark, the $0$, comes to your place, and lay it down. Then you point again.

If you point at $2$, the rectangle comes to lie on $2, 3, 8, 9$. If a mark falls on a place that is already taken, the piece clashes, and you win. If all twelve places are filled, I win. Both pieces *can* fill the ring: lay the square at $0, 1, 2$, or the rectangle at $0, 2, 4$. But the places are chosen by you. One piece lies already.

[^pieces]: ![two-pieces]
  The places are numbered like the hours of a clock, with $0$ at the top.

::live grp-cosets/room

:::write guess line
What does the square have that the rectangle has not? One line is enough.
:::

## The sizes are the easy half

It is not the number of marks. Both pieces have four, and however one turns them, they have four again. This is so in every group. Let $S$ be a subset of a group $G$, the piece, and let $g$ be an element of $G$, the place. The copy of $S$ at $g$ is the set

$$gS = \lbrace gs : s \in S \rbrace .$$

(On the ring one adds, and the copy is $g + S$.) If $S$ contains $e$, then the copy at $g$ covers $g$. Moving loses nothing, for [it can be undone][^undo]: $g^{-1}(gs) = s$. So $s \mapsto gs$ pairs the elements of $S$ with those of $gS$.

[^undo]: ![carried]
  Each element of $S$ is carried to one element of $gS$, and carried back.

If the piece is a subgroup, its copies have a name.

:::atom grp.cosets.coset | Cosets
Let $H$ be a subgroup of a group $G$, and let $g \in G$. The [left coset][^right] of $H$ by $g$ is

$$gH = \lbrace gh : h \in H \rbrace .$$

It contains $g$ itself, because $H$ contains $e$.
:::

[^right]: ![sides]
  Multiplying on the other side gives the *right cosets* $Hg$. All we do here can be done on the right as well, but the two families need not be the same sets: in $S_3$, with $H = \lbrace e, (1\,2) \rbrace$, they are not.

Here are the copies of $H = \lbrace e, (1\,2) \rbrace$ in the group $S_3$ of the permutations of three things, [read from right to left][^compose]:

- at $e$ and at $(1\,2)$ lies $\lbrace e, (1\,2) \rbrace$;
- at $(1\,3)$ and at $(1\,2\,3)$ lies $\lbrace (1\,3), (1\,2\,3) \rbrace$;
- at $(2\,3)$ and at $(1\,3\,2)$ lies $\lbrace (2\,3), (1\,3\,2) \rbrace$.

Six places, and only three sets. Again there is no clash, and here nothing is turned in a ring.

[^compose]: ![strands]
  So $(1\,3)(1\,2)$ means: first swap $1$ and $2$, then swap $1$ and $3$. The result is $(1\,2\,3)$.

::drills cosets

:::atom grp.cosets.cosets-same-size | Every coset is a copy of $H$
The map $h \mapsto gh$ is a bijection from $H$ to $gH$. So all left cosets of $H$ have [as many elements as $H$][^gap].
:::

[^gap]: *It is easily forgotten.* B. L. van der Waerden's *Moderne Algebra* of 1930 proved by cosets that the order of a subgroup divides the order of the group, and did not say that the cosets have the same size. The edition of 1937 states and proves it. (R. L. Roth, [A history of Lagrange's theorem on groups](https://www.math.univ-toulouse.fr/~bauval/Roth.pdf), 2001, page 107.)

This answers the question in the title, in one line. And it does not explain the game at all. Look for what the proof used: that $g$ has an inverse. About $H$ it used nothing. The copies of the rectangle have the same size too, for the same reason, and yet the copy at $5$ meets the piece at $0$ and $6$, although $5$ was free.

::drills any-subset

## Room for one, room for all

The square is a subgroup of $\mathbb{Z}/12$. The rectangle is not, because $1 + 1 = 2$ is missing. Does this matter? Take any subgroup $H$ of any group $G$. Some copies of $H$ lie already, and you point at a free place $g$. Suppose that the new copy $gH$ clashes with an old one, $aH$.

:::pause
So some element lies in both: $gh = ah'$ with $h$ and $h'$ in $H$. What does this say about the place $g$ itself?
:::

Solve for $g$:

$$g = a\,(h'h^{-1}) .$$

With $h'$ and $h$ also $h'h^{-1}$ lies in $H$. So $g$ lies in $aH$, and [the place was not free][^back]. *If two copies of a subgroup meet anywhere, then each of them covers the place at which the other was laid.* So one free place is enough. Where there is room for the first mark, there is room for all of them.

[^back]: ![back]
  The element $x$ lies in both copies. From there the step $h^{-1}$ leads back to $g$. It is a step of $H$, and no step of $H$ leads out of $aH$.

What if you point at a place that is taken, say at $g = ak$ with $k$ in $H$? Then $gH = a(kH)$, and $kH$ is $H$ again:

- products of elements of $H$ stay in $H$, so $kH$ is contained in $H$;
- each $h$ in $H$ is $k\,(k^{-1}h)$, and $k^{-1}h$ is in $H$ because $H$ contains inverses, so nothing of $H$ is missed.

So $gH = aH$. The new copy lies exactly on the old one. A copy of a subgroup lies beside an old one or exactly on it.

:::atom grp.cosets.left-cosets-partition | The cosets cut the group
Let $H$ be a subgroup of a group $G$. Two left cosets of $H$ are equal or have no element in common, and each element of $G$ lies in [exactly one of them][^bells].
:::

[^bells]: *Somebody needs this.* Bell ringers go through the orders of their bells and may not ring one of them twice. Rules that ring coset after coset [keep them from it](/treatise/bells).

One coset can have many names. The set $\lbrace (1\,3), (1\,2\,3) \rbrace$ was laid at $(1\,3)$ and at $(1\,2\,3)$. We know now which names are good. If $aH = bH$, then $b = be$ lies in $bH$, so in $aH$. And if $b$ lies in $aH$, we have just seen that $bH = aH$.

:::atom grp.cosets.coset-equality | The criterion for equal cosets
Let $H$ be a subgroup of $G$, and let $a, b \in G$. Then

$$aH = bH \quad\text{if and only if}\quad b \in aH .$$

In other words, a coset can be named by any one of its elements, and by nothing else. To test it, compute one product: $b \in aH$ says that $a^{-1}b \in H$.
:::

::drills criterion

## Who can promise it?

A subgroup keeps a promise: *as long as a place is free, there is room for the whole piece there.* Can another piece keep it too? Every piece shall contain $e$, so that the copy at $g$ covers $g$. Yours lies at $e$. Mend it until it clashes nowhere, and then look for others.

::live grp-cosets/room show=own

:::pause yes
Could some other set do as well? Let $G$ be a group and $e \in S \subseteq G$, and suppose that $gS$ and $S$ have no element in common whenever $g$ is not in $S$. Must $S$ be a subgroup?
+++
It must. For each two marks there is a place at which the piece carries the one mark onto the other. There it clashes, so this place has to belong to the piece.
:::

Take $s$ and $t$ in $S$. The element $g = st^{-1}$ carries $t$ to $s$, since $st^{-1}t = s$. So the copy at $st^{-1}$ meets $S$ in $s$. If $S$ keeps the promise, this place was not free: $st^{-1}$ lies in $S$. For $s = e$ this says that $S$ contains the inverse $t^{-1}$ of each $t$ in it. Then $S$ contains also $s(t^{-1})^{-1} = st$, so all products. It is a subgroup.

*So only subgroups can promise it.* In other words, among the sets that contain $e$, the subgroups are exactly those whose copies are always equal or apart.

It also says what mending does. Each clashing place $st^{-1}$ lies in every subgroup that contains the piece. So if one puts in one after another, in a finite group, one arrives at the smallest subgroup that contains the first marks. On the ring $0$ and $3$ grow [to the square][^even].

[^even]: *Every subgroup of the ring is evenly spaced.* Count the places from $1$ to $12$, where $12$ is the place $0$, and let $d$ be the first one that is marked. Divide any marked number by $d$. The remainder is marked too, and it is smaller than $d$, so it is $0$. So the marks are the multiples of $d$, and $d$ divides $12$.

:::recall guess
This is what you wrote before the proofs. If you said that the marks of the square are evenly spaced, you were right about the ring: its subgroups are the pieces through $0$ whose marks are evenly spaced all the way round. But $S_3$ comes without a ring on which marks could be evenly spaced. What remains is that the steps of the piece can be put together and taken back, and never lead out of it.
:::

Products and inverses are both needed. In $\mathbb{Z}$ the sums of numbers from $N = \lbrace 0, 1, 2, \dots \rbrace$ stay in $N$, but they cannot be taken back. Point at the free place $-1$, and the copy clashes [everywhere but there][^nested]. The piece $\lbrace -1, 0, 1 \rbrace$ contains every step back, but not $1 + 1$. Point at $2$, and it clashes at $1$.

[^nested]: ![nested]
  The copies of $N$ at $0$, $1$ and $2$. They lie inside one another, which two different cosets of a subgroup never do.

Books often say all this with a relation: $a \sim b$ if $a^{-1}b \in H$. The elements related to $a$ are those of $aH$. That $a \sim a$ needs $e \in H$. To pass from $a \sim b$ to $b \sim a$ one takes the inverse, $(a^{-1}b)^{-1} = b^{-1}a$. And from $a \sim b$ and $b \sim c$ one gets $a \sim c$ by a product, $(a^{-1}b)(b^{-1}c) = a^{-1}c$. So each of the three properties of an equivalence relation comes from one of the three conditions for a subgroup.

::drills conditions

To fill the ring is less than to promise it. The rectangle fills it, if nobody disturbs.

::drills tiles

## One question for all elements

To know all cosets, one need not lay them one after the other. Take the non-zero complex numbers under multiplication, and for $H$ the circle of numbers with $|z| = 1$. When do $z$ and $w$ lie in the same coset? If and only if $z^{-1}w$ is on the circle, that is, if $|z| = |w|$. So [the cosets are the circles around $0$][^circles].

[^circles]: ![circles]
  Each circle is a coset of the one with radius $1$. To multiply by $z$ turns that circle and gives it the radius $|z|$.

Look at the form of this answer. Two numbers are in the same coset if and only if they answer one question alike: how far from $0$ are you? Find the question in each of these.

::drills share

A question with an answer for every element is a map. And *any* map cuts the set from which it starts into pieces: points with the same value come together. No point is left out, and none is in two pieces, for each has one value. These pieces are the [*fibres*][^fibres] of the map. (Over a point that is not reached the fibre is empty.) For a subgroup there is always such a question: in which coset are you? Write $G/H$ for the set of the left cosets. Then the map is

$$\pi : G \to G/H, \qquad \pi(g) = gH .$$

:::aloud
$G/H$ | G modulo H, or G over H
:::

The fibre over $aH$ consists of all $g$ with $gH = aH$. By the criterion these are the elements of $aH$. *The fibres of $\pi$ are the cosets themselves.*

[^fibres]: ![fibres]
  Three fibres of $\pi$, each above the point to which it is sent.

:::write no-escape short | Why the criterion is still needed
Every map cuts its source into fibres, for nothing, and every equivalence relation cuts it into classes. Now take a subset $S$ of $G$, and the map $g \mapsto gS$, or the relation $gS = g'S$. In two or three sentences: why does neither of them show that the copies of $S$ cut $G$ into pieces? What does the criterion add if $S$ is a subgroup?
+++
Both do cut $G$, and in the same way. But the piece that contains $a$ is the set of all $g$ with $gS = aS$, and nobody has said that this is the copy $aS$. For the rectangle $R$ it is not: $g + R = R$ holds only for $g = 0$ and $g = 6$, so each piece has two elements, and each copy has four. For a subgroup the criterion says that $gH = aH$ if and only if $g \in aH$. So here the piece is the copy.
:::

For the rectangle $R$ the fibres are not the copies. The map $g \mapsto g + R$ has fibres with two elements, $g$ and $g + 6$. The copies of $R$ have four, and some of them overlap.

::drills fault

## Counting

Now let $G$ be finite. Lay copies of $H$ as long as a place is free. Each time there is room, and $|H|$ new places are taken. So it comes to an end, and at the end nothing is free. The number of copies is the number of left cosets of $H$. In every group, finite or not, this number is called the *index* of $H$ in $G$, written $[G:H]$.

:::atom grp.cosets.lagrange | Lagrange’s theorem
Let $H$ be a subgroup of a finite group $G$. Then

$$|G| = [G:H] \cdot |H| .$$

In particular, the order of $H$ [divides][^lagrange] the order of $G$.
:::

[^lagrange]: *Before there were groups.* In 1770 and 1771 Lagrange asked how many values an expression can take when its letters change places. The expression $x_1x_2 + x_3x_4$ takes three values under the $24$ permutations of its letters, each of them from eight permutations. These three sets of eight are the cosets of a subgroup. Roth tells the story, from page 100 on.

One can count once more, without laying anything. The fibres of $\pi$ are the cosets, and each of them has $|H|$ elements. The rule behind this count needs no group, only a map whose fibres are equally large.

:::atom grp.order.uniform-fibres | Counting by uniform fibres
Let $f : X \to Y$ be a map from a finite set, and suppose that every fibre that is not empty has $m$ elements. Then

$$|X| = m \cdot |f(X)| .$$
:::

:::note
![missed]
It counts the points that are reached. About the others it says nothing.
:::

::drills fibres

Lagrange's theorem knows something about groups that one has never seen. Let $G$ have a prime number $p$ of elements, and take any $g \ne e$ in it. The powers of $g$ form a subgroup with more than one element, and its order divides $p$. So its order is $p$, and it is all of $G$. A group of prime order consists of the powers of any one of its elements except $e$.

:::note
![prime]
In a group with $7$ elements the powers of any $g \ne e$ visit every element before they return.
:::

::drills squeeze

## When the group is infinite

Before the count we proved for every group, finite or not, that the left cosets of a subgroup have one size and are equal or apart. In $\mathbb{Z}$ the cosets of $3\mathbb{Z}$ are three infinite sets. [Each integer lies in exactly one of them][^transversal].

[^transversal]: Choose one place in each coset, as you did in the game. With $0, 1, 2$ for $3\mathbb{Z}$, every integer is one of these three numbers plus a multiple of $3$, in one way only. Such a choice gives every group [coordinates](/read/dev.grp.cosets.transversals.coordinates).

For a finite group we may also divide, and find $[G:H] = |G| / |H|$. Can the sizes of $G$ and $H$ still tell us the index when both are infinite?

::drills infinite

:::note
![half]
Each integer above its double: $\mathbb{Z}$ and $2\mathbb{Z}$ matched one to one, although one is part of the other.
:::

They cannot. The subgroups $2\mathbb{Z}$ and $3\mathbb{Z}$ have the same size, and so has $\mathbb{Z}$ itself, but one has index $2$ and the other index $3$. What still can be counted is pieces.

## Cutting the pieces again

Suppose there is a smaller subgroup inside $H$, say $K \le H \le G$. Inside $H$, the cosets of $K$ make $[H:K]$ pieces. Any other coset $gH$ is a copy of $H$, and multiplying by $g$ carries the cut along with it: the piece $hK$ of $H$ goes to the piece $ghK$ of $gH$. So [each large piece is cut into the same number of small ones][^tower].

This works for infinitely many pieces too. Choose one element $t_C$ in each coset $C$ of $H$. Then every coset of $K$ in $G$ is $t_C hK$ for exactly one pair of a coset $C$ and a coset $hK$ in $H$.

[^tower]: ![tower]
  Three cosets of $H$, each cut into two cosets of $K$: six in all.

:::atom grp.cosets.index-multiplicative | The tower law
If $K \le H \le G$, then

$$[G:K] = [G:H]\,[H:K] .$$

The group need not be finite. If an index is infinite, the product is the size of a set of pairs.
:::

With $K = \lbrace e \rbrace$ this gives back $|G| = [G:H] \cdot |H|$.

::drills tower

## Twelve notes

Lagrange's theorem can be heard. Let the twelve places be the twelve notes of an octave, with C at $0$, and count a note and its octave as the same. Then a piece is a chord, and to lay a copy at a place is to begin the same chord on another note. There are twelve notes on which to begin. For the square the theorem promises only three different chords. What do others give?

::live grp-cosets/room show=chords

:::pause
Every chord of four notes that contains C gives at least three different ones. Why? And when does it give no more than three?
:::

Each note lies in some copy, namely in the one that begins on it. So the different copies together contain all twelve notes, and with four notes in each one needs at least three. Three are enough only if no two of them share a note, and among the chords with C only a subgroup can promise this. In the same way for every finite group $G$ and every subset $S$ that contains $e$: there are at least $|G| / |S|$ different copies of $S$, and *only a subgroup has so few.*

The ring has six subgroups, one for each divisor of $12$, and musicians have a name for every one of them:

- $0$ is a single note, and $0, 6$ a tritone;
- $0, 4, 8$ is an augmented triad, and $0, 3, 6, 9$, our square, a diminished seventh chord;
- $0, 2, 4, 6, 8, 10$ is the whole-tone scale, and all twelve are the chromatic scale.

A major chord, $0, 4, 7$, has twelve different copies. Going round the ring, its marks are $4$, $3$ and $5$ places apart. These steps are all different, so no turn but the full one brings the chord back onto itself. So its notes tell on which of them it was begun. The notes of our square cannot tell this. It is a coset, and [each of its four notes names it equally well][^dim].

[^dim]: *A door with four exits.* Composers use just this. They reach a diminished seventh chord in one key, take another of its notes for the first, and go on in a distant key. (*Open Music Theory*, [Reinterpreting diminished seventh chords](https://human.libretexts.org/Bookshelves/Music/Music_Theory/Open_Music_Theory_2e_%28Gotham_et_al.%29/05%3A_Chromaticism/5.07%3A_Reinterpreting_Diminished_Seventh_Chords).)

## A piece that clashes

Go back to the rectangle. Nobody points any more. You lay copies wherever one fits, until none fits. How many will lie?

::live grp-cosets/room show=stuck

It depends on [how one lays them][^ends]. The rectangle can end with two copies or with three. Why not earlier, and why not later?

[^ends]: ![ends]
  On the left $2, 5, 8$ and $11$ are free, and no copy fits. On the right the ring is full.

Say that a copy *blocks* a place $g$ if the copy at $g$ would meet it. We know already which places $S$ blocks when it lies at $e$: $gs = s'$ means $g = s's^{-1}$. Write $SS^{-1}$ for the set of all these products $s's^{-1}$ with $s$ and $s'$ in $S$. A copy at $t$ covers $tS$ and blocks $tSS^{-1}$. The rectangle covers $4$ places and blocks $6$: also $5$ and $11$.

Now let $G$ be finite, and let $n$ copies of a non-empty set $S$, with or without $e$, lie without a clash, so that no further copy fits. *Then every place is blocked.* So the $n$ copies of $SS^{-1}$ cover $G$, and the $n$ copies of $S$ lie in $G$ side by side:

$$\frac{|G|}{|SS^{-1}|} \;\le\; n \;\le\; \frac{|G|}{|S|} .$$

For the rectangle this says $2 \le n \le 3$. And for a subgroup? There $HH^{-1} = H$. *A subgroup blocks only what it covers.* Both ends of the line are the same number, and $n$ has no choice: it is $|G| / |H|$. The copies cover $G$ and do not meet, so they are all the cosets, and $n = [G:H]$. This is a third proof of Lagrange's theorem.

::proofs three-counts

In the first count the game goes on until the group is full, because every free place has room. The second needs no game, and its rule needs no group, only equal fibres. So the rule serves far from here as well. The third says something about every piece, and it shows what the other pieces lose: for each set that contains $e$ and is not a subgroup, a copy [blocks more than it covers][^more].

[^more]: If $e \in S$, then each $s = se^{-1}$ lies in $SS^{-1}$. If nothing else lies there, then $S$ contains every $st^{-1}$, and is a subgroup.

The two bounds for $n$ hold for every non-empty set, however disorderly, and together they give something that one would not expect.

:::pause
Mark any $37$ of the $365$ days of a year, and think of the year as a ring. Write down all distances between two marked days, forwards and backwards, and also $0$. Show that there are nine days from which every day of the year can be reached by one of these distances.
+++
Let $S$ be the set of the marked days in $\mathbb{Z}/365$. Lay copies of $S$ until none fits. They do not meet, so there are at most $365/37$ of them, which is less than $10$. Let them lie at $t_1, \dots, t_n$ with $n \le 9$. Each day is blocked by one of them, so it is $t_i + s' - s$ with $s$ and $s'$ in $S$. If there are fewer than nine $t_i$, add any other days.
:::

Nobody has looked at the $37$ days. Any choice will do. This way of turning *no room* into *everything is covered* is known as [Ruzsa's covering lemma][^ruzsa].

[^ruzsa]: Here in the special case in which the whole group is to be covered. For subsets of a group it is Lemma 3.6 in T. Tao, [Product set estimates for non-commutative groups](https://arxiv.org/abs/math/0601431).

So there are three things that a piece $S$ with $e \in S$ may do in a finite group, and each asks more than the one before.

| The piece | What follows | It does not suffice for the next |
|---|---|---|
| is any set | all its copies have $\lvert S\rvert$ elements | $\lbrace 0, 1, 3 \rbrace$ in $\mathbb{Z}/6$: no second copy fits |
| can fill $G$ with copies side by side | $\lvert S\rvert$ divides $\lvert G\rvert$ | the rectangle |
| has room at every free place | it is a subgroup | |

## Six out of twelve

$6$ divides $12$, and $\mathbb{Z}/12$ has a subgroup with six elements, the even numbers. The group $A_4$ of the even permutations of four things has twelve elements too: $e$, three like $(1\,2)(3\,4)$, and eight $3$-cycles. Has it a subgroup $H$ with six?

Then two copies fill the group: $H$, and $gH$ for any $g$ that is not in $H$.

:::pause
Where does $g^2$ lie then, in $H$ or in $gH$?
:::

If $g^2$ were in $gH$, we could cancel a $g$, and $g$ would be in $H$. So $g^2$ lies in $H$. For the elements of $H$ this is clear anyway. So [a subgroup of index $2$ contains the square of every element](/atom/grp.cosets.index-two-contains-squares), in every group.

Now let $c$ be a $3$-cycle. Since $c^3 = e$, we have $c = c^4 = (c^2)^2$. So every $3$-cycle is a square and lies in $H$. But $A_4$ has eight of them, since any one of the four things can stay, and the others go round one way or the other. And $H$ has room for six elements.

:::note
![room]
:::

:::atom grp.permutations.a4-no-subgroup-of-order-6 | A divisor without a subgroup
The group $A_4$ has order $12$ and no subgroup of order $6$.
:::

::drills index-two

So [Lagrange's theorem cannot be read backwards](/atom/grp.cosets.false-converse-of-lagrange). It starts from a subgroup and counts. It builds no subgroup from a number.

Ask for less, then. Six elements that *promise* room do not exist in $A_4$. Are there six with which one can *fill* it, if one may choose the place for the second copy?

::live grp-cosets/room show=six

There are, and one can find them without luck. Take $g = (1\,2)(3\,4)$. Since $g^2 = e$, multiplication by $g$ exchanges $x$ with $gx$, and cuts $A_4$ into [six pairs][^pairs]. Take one element from each pair, as you like, and call the set $S$. Then $gS$ consists of the six others. Of the $462$ sets of six elements that contain $e$, $84$ fill $A_4$ with two copies. A computer has counted them.

[^pairs]: ![six-pairs]
  Multiplication by $g$ exchanges the two in each pair. So it carries the chosen six to the other six.

Counting does not forbid the six, and neither does filling. Only the promise does. Is this always so? *Does every finite group have, for each divisor $d$ of its order, a set of $d$ elements whose copies can fill it?* For groups with at most $10000$ elements the answer is yes, and also for all solvable groups, [as M. H. Hooshmand reports](https://arxiv.org/abs/2304.01750). In general nobody knows. In the edition of December 2026 the question still stands in the [Kourovka Notebook](https://arxiv.org/abs/1401.0300), a collection of open problems about groups, under the number 20.37.

## What to take with you

:::write whole-proof proof | Lagrange’s theorem, with nothing in front of you
Let $H$ be a subgroup of a finite group $G$. Prove that $|G| = [G:H]\cdot|H|$, from the definition of a coset. Then mark the two places where it matters that $H$ is a subgroup and not just any subset.
+++
Each $g$ in $G$ lies in the left coset $gH$. **Here $e \in H$ is used**, for $g = ge$.

Suppose that $gH$ and $aH$ have an element in common, $gh = ah'$ with $h, h' \in H$. Then $g = ak$ with $k = h'h^{-1}$, and $gH = a(kH) = aH$. **Here products and inverses are used**: $k$ lies in $H$, and $kH = H$, since products stay in $H$ and each $h$ in $H$ is $k(k^{-1}h)$. So different left cosets have no element in common.

The map $h \mapsto ah$ from $H$ to $aH$ is undone by multiplying by $a^{-1}$, so each left coset has $|H|$ elements.

So $G$ is cut into $[G:H]$ left cosets with $|H|$ elements in each. Hence $|G| = [G:H]\cdot|H|$.
:::

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Copies have the same size because a move can be undone. This needs no subgroup.
- Two copies of a subgroup that meet anywhere are the same. So one free place has room for the whole piece, and among the sets with $e$ only subgroups can promise this.
- A coset can be named by any of its elements, and by nothing else.
- Each copy of $S$ covers $|S|$ places and blocks $|SS^{-1}|$. For a subgroup the two are the same set, and the count comes out even.
- When a proof seems too short, try it on a case where the conclusion is false. The rectangle showed that the sizes alone explain nothing.
:::

*Where it goes on.* [Which elements carry one point to another?](/read/dev.grp.actions.orbit-map.fibres-are-cosets) If there are any, they are a coset as well, and so each point that is reached at all is reached equally often.

## Problems

A right coset is $Hg = \lbrace hg : h \in H \rbrace$. For these the criterion reads: $Ha = Hb$ if and only if $ab^{-1} \in H$. For two subsets $S$ and $T$ of a group, $ST$ is the set of all products $st$ with $s \in S$ and $t \in T$.

::problem x.grp.cosets.cosets.03

::problem x.grp.cosets.index.03

::problem x.grp.cosets.lagrange.15

::problem x.grp.cosets.product-of-subgroups.11

:::write five-of-twelve proof | Five out of twelve
Let $G$ be a group with $12$ elements, and let $S$ be a set of five of them. How many different sets are there among the copies $gS$?
+++
*How one comes to it.* One would like to compare two copies element by element, but nothing is known about $S$ except its size. So ask when two copies are the same. $gS = g'S$ says that $g^{-1}g'$ carries $S$ to itself. This turns the question towards the moves that leave $S$ where it is. They are a subgroup, although $S$ is none.

Let $N$ be the set of all $x$ in $G$ with $xS = S$. It contains $e$. If $xS = S$ and $yS = S$, then $xyS = xS = S$, and $x^{-1}S = x^{-1}(xS) = S$. So $N$ is a subgroup, and by Lagrange's theorem $|N|$ divides $12$.

If $s$ lies in $S$, then so does $xs$ for each $x$ in $N$. So $S$ contains with $s$ the whole right coset $Ns$. So $S$ is made up of right cosets of $N$. They do not meet, and each has $|N|$ elements. So $|N|$ divides $5$ as well.

No number but $1$ divides both $12$ and $5$. So $N = \lbrace e \rbrace$, and $gS = g'S$ only if $g = g'$. There are $12$ different copies, whatever the group and whatever the five elements are.

No number but $1$ divides both $12$ and $7$ either. So the major scale, with seven of the twelve notes, has twelve different copies, one for each major key.
:::
