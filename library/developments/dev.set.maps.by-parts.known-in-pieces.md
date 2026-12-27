---
id: dev.set.maps.by-parts.known-in-pieces
title: How is a map known by its parts?
status: draft
commission: the reading "parts" of the inquiry "maps" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.maps.by-parts.known-in-pieces/checks/
mathematics: dev.set.maps.by-parts.known-in-pieces/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

One newspaper prints today's temperatures for the north of a country. Another prints those for the south. The towns in a strip across the middle [appear in both][^papers].

[^papers]: ![papers]
  Six towns from north to south. The paper $N$ prints the upper four, the paper $S$ the lower four. The dark towns stand in both.

You want one list for the whole country. When can the two be joined? Clearly the papers must not contradict each other: a town in the strip has to have the same temperature in both. If this is so, then every town has exactly one temperature, and the list is complete. And no two different lists for the country can lead to the same two pages, because each town stands on at least one of them.

:::pause yes
Now let there be a hundred papers, each for its own region, and let the regions together cover the country. You compare every *two* of the papers, in the towns that both of them print, and you never find a contradiction. Some towns stand in three papers or more. Is it enough to have compared two at a time?
+++
Yes. Take a town, and one of the papers in which it stands. Every other paper with this town has been compared with that one, and says the same. So the town has one temperature.
:::

Each town has its own temperature, and nothing else about the country matters for it. So a list of temperatures can be cut into parts and put together again. In how many ways can a map be cut?

:::write guess line
A map $f : X \to Y$ has a source and a target. Into which parts could one cut it, so that the parts tell everything? Guess in one line.
:::

## Pieces that overlap

If $f : X \to Y$ is a map and $A \subseteq X$, then the *restriction* of $f$ to $A$ is the map $A \to Y$ with the same values. A hundred papers are a [family][^family] of maps, one for each piece of $X$.

[^family]: A *family* $(X_i)_{i \in I}$ gives one object $X_i$ to every element $i$ of a set $I$, the set of *indices*. So a family is a map, written with an index instead of brackets. The set $I$ may be infinite, and it may be empty. Different indices may have the same object.

:::aloud
$(X_i)_{i \in I}$ | the family of the X i, for i in I
:::

:::atom set.maps.gluing | Gluing
Let $(X_i)_{i \in I}$ be a family of subsets of $X$, and let every element of $X$ lie in at least one of them. For each $i$ let $f_i : X_i \to Y$ be a map. There is a map $f : X \to Y$ whose restriction to $X_i$ is $f_i$, for every $i$, exactly if

$$f_i(x) = f_j(x) \quad\text{for all } x \in X_i \cap X_j$$

holds for all $i$ and $j$.

Then there is only one such $f$.
:::

The proof is what we said about the towns. The value $f(x)$ has to be $f_i(x)$, for any $i$ with $x \in X_i$. There is such an $i$, and it does not matter which one is taken.

So a map is known if it is known on the pieces. Is then everything about the map known if it is known on the pieces?

:::pause no
Let $f : X \to Y$ be injective on each of the pieces. Must $f$ be injective?
+++
No. Let the pieces be $\lbrace 1 \rbrace$ and $\lbrace 2 \rbrace$. A map from $\lbrace 1, 2 \rbrace$ is injective on each piece, whatever it does. It may still send $1$ and $2$ to the same value.

"Injective" is a statement about *two* points. If no piece contains both, then no piece can compare them.
:::

::live set-maps/papers

So we have to ask how many points a property speaks of. If a property of a map is a condition on *each single point*, such as "no value is $0$", then it may be checked on the pieces. If it speaks of several points at once, the pieces are enough when all such points, however one takes them, lie together in one piece. Otherwise it may fail on the whole, as here, or one needs a further argument. The most interesting properties lie in between. [Continuity][^continuity] is a condition on each point *and its neighbours*, and it may be checked on the pieces if the pieces are chosen with care.

[^continuity]: See [What does a part of a space inherit?](/read/dev.top.built.patching.cut-and-join) Cut the line into $x < 0$ and $x \ge 0$. A function may be continuous on both pieces and jump at $0$. If the pieces are open intervals, this cannot happen.

::drills pieces

## Pieces that know nothing of each other

If no two of the pieces have a common element, there is nothing to compare. Any maps on the pieces fit together, and we may choose each without looking at the others.

We can always bring this about. Let the two newspapers send their pages to an archive, and let the archive keep both, each entry marked with the name of the paper. A town in the strip now has two entries. They do not disturb each other, even if they contradict.

:::atom set.maps.disjoint-union | Side by side
Let $(X_i)_{i \in I}$ be a family of sets. Its *disjoint union* is the set of all pairs $(i, x)$ with $i \in I$ and $x \in X_i$,

$$\coprod_{i \in I} X_i .$$

For [two sets][^side] one writes $X_1 \sqcup X_2$.
:::

[^side]: ![side]
  Above, two sets that share two elements. Below, their disjoint union: each element keeps the mark of its set, and so the shared ones occur twice.

:::aloud
$\coprod_{i \in I} X_i$ | the disjoint union of the X i, for i in I
$X_1 \sqcup X_2$ | the disjoint union of X one and X two
:::

To give a map $\coprod_i X_i \to S$ is to give one map $X_i \to S$ for each $i$, and there is no condition.

What have the two constructions to do with each other? Let the $X_i$ again be subsets that cover $X$. Then $X$ is what remains of the disjoint union if one forgets the marks. The map $(i, x) \mapsto x$ from $\coprod_i X_i$ to $X$ is surjective, and it sends two entries to the same place exactly if they are entries of the same town. And a map *out of* $X$ is then [a map out of the disjoint union that has equal values on such entries][^forget]. This is the condition on the overlaps. So gluing is done in two steps: first put everything side by side, where nothing can go wrong, and then declare some points to be the same.

[^forget]: If $q : E \to X$ is surjective, then the maps $f$ from $X$ to a set $Y$ correspond to those maps $g : E \to Y$ for which $q(e) = q(e')$ implies $g(e) = g(e')$. The correspondence is $g = f \circ q$. [What does a map forget?](/read/dev.set.maps.quotient.what-a-map-forgets)

## Turn the arrows round

We have cut the source. Now let us cut the target.

A weather station writes down, each hour, the temperature and the pressure. We can see this as one map, from the hours to pairs of numbers. Or we can see it as two maps, two curves on two sheets of paper. Nothing is lost, and nothing has to fit. This is true for any number of instruments.

:::atom grp.order.cartesian-product | One element from each
Let $(X_i)_{i \in I}$ be a family of sets. Its *product* $\prod_{i \in I} X_i$ is the set of all families $(x_i)_{i \in I}$ with $x_i \in X_i$ for every $i$.

If $I = \lbrace 1, \dots, n \rbrace$, these are the lists $(x_1, \dots, x_n)$, and one writes $X_1 \times \cdots \times X_n$.
:::

:::aloud
$\prod_{i \in I} X_i$ | the product of the X i, for i in I
:::

The disjoint union has maps $\iota_j : X_j \to \coprod_i X_i$, $x \mapsto (j, x)$, that lead *in*. The product has maps $\pi_j : \prod_i X_i \to X_j$ that lead *out*. Each $\pi_j$ reads off the entry at $j$.

:::atom set.maps.by-parts | Known by parts
Let $(X_i)_{i \in I}$ be a family of sets, and let $S$ be a set.

- For all maps $a_i : S \to X_i$, one for each $i$, there is exactly one map $a : S \to \prod_i X_i$ with $\pi_i \circ a = a_i$ for every $i$.
- For all maps $b_i : X_i \to S$, one for each $i$, there is exactly one map $b : \coprod_i X_i \to S$ with $b \circ \iota_i = b_i$ for every $i$.
:::

For the first, $a(s)$ has to be the family $(a_i(s))_{i \in I}$. For the second, $b(i, x)$ has to be $b_i(x)$. In both cases this is a map, and it does what it should.

The two sentences are one sentence, with [all arrows turned round][^dual]. This is called *duality*. We did not look for it, and it is not a play with words. Suppose that a proof about products uses nothing but the first sentence and the way in which maps are composed. Turn the arrows round, and it is a proof about disjoint unions. [In this way one gets two theorems for one proof][^two].

[^dual]: ![dual]
  Left, maps to $X_1$ and $X_2$ and the one map to the product. Right, maps from $X_1$ and $X_2$ and the one map from the disjoint union. All arrows are reversed.

[^two]: For example, if two sets with maps to all the $X_i$ both have the first property, then exactly one bijection between them respects the maps. The proof is the same as [for two factors](/read/dev.cat.products.comparison.known-by-arrows), and it uses nothing else.

But the two sets do not look alike at all. This is clearest if there are no sets $X_i$ at all.

:::pause
Let $I$ be empty, so that there are no sets $X_i$. How many elements has the disjoint union, and how many has the product?
+++
An element of the disjoint union is a pair $(i, x)$ with $i \in I$. There is no $i$, so there is *no* element.

An element of the product is a family that picks an element of $X_i$ for every $i \in I$. Nothing has to be picked, and there is exactly one way to do nothing. So the product has *one* element.

The statement agrees. For every set $S$ there is exactly one map from $S$ to a set with one element, and exactly one map from the empty set to $S$.
:::

::drills both

## A family is a map, read backwards

A family $(X_i)$ is a map that gives a set to every index. There is another way to draw it. [Put the sets as columns above the points of $I$][^columns], and let $p$ be the map that sends everything in a column to the point below. This is $p : \coprod_i X_i \to I$, $p(i, x) = i$.

[^columns]: ![columns]
  A set $E$ above a set $I$. The column over $i$ is the fibre $E_i$. The line picks one element from every column: it is a section.

Conversely, take any map $p : E \to I$. For each $i$ it has a fibre $E_i$, the set of the $e \in E$ with $p(e) = i$. So every map into $I$ is a family of sets with the indices in $I$. The map and the family tell the same.

:::atom set.maps.families-are-maps | Columns and sections
Let $p : E \to I$ be a map with the fibres $E_i$. The map $(i, e) \mapsto e$ is a bijection from $\coprod_i E_i$ to $E$.

A *section* of $p$ is a map $s : I \to E$ with $p \circ s = \mathrm{id}_I$. Sending $s$ to the family $(s(i))_{i \in I}$ is a bijection from the set of sections of $p$ to the product $\prod_i E_i$.
:::

The first sentence is true because every $e$ lies in exactly one column. For the second, $p(s(i)) = i$ says that $s(i)$ lies in the column over $i$. So a section is a choice of one element from every column, and that is an element of the product.

A section is also a way to [undo $p$ beforehand](/read/dev.set.maps.composite.the-way-back). If some column is empty, there is none, and the product is empty.

::live set-maps/columns

::drills columns

## A table is a list of lists

There is a third way to cut. Let $f$ be a map of two variables, say the temperature $f(a, b)$ at the place $a$ and the hour $b$. It fills [a table][^table], with a row for each place and a column for each hour. Now read the table row by row. In the row of $a$ stands a whole map: the course of the temperature at this place. So the table gives to each place a map from the hours to the temperatures.

[^table]: ![table]
  The table of $f(a, b) = ab$ for the numbers from $0$ to $3$. The shaded row is the map $b \mapsto 2b$.

:::atom cat.exponentials.set | A map whose values are maps
Let $A$, $B$, $C$ be sets, and let $C^B$ be the set of all maps from $B$ to $C$. For every map $f : A \times B \to C$ there is exactly one map $g : A \to C^B$ with

$$g(a)(b) = f(a, b) \quad\text{for all } a \in A,\ b \in B .$$

So the maps $A \times B \to C$ correspond to the maps $A \to C^B$, and this is a bijection.
:::

:::aloud
$C^B$ | C to the B
$g(a)(b)$ | g of a, of b
:::

There is nothing to prove but that both sides give one element of $C$ for each pair $(a, b)$. And yet the change of view is large. In $f$ the two variables have equal rights. In $g$ the first one has become *something that acts*. For $f(a, b) = a + b$ on the integers, $g(3)$ is the map "add three". The number has turned into [a deed][^act].

[^act]: This step is taken whenever something is said to *act*: numbers on vectors, or [a ring on a group](/read/dev.mod.first.action.what-a-ring-does). "$r$ times $a$" is first a table, and then a map for every $r$.

::drills tables

## You have known this for a long time

Count. If $B$ has $b$ elements and $C$ has $c$, then there are $c$ possible values for each element of $B$. So there are $c^b$ maps from $B$ to $C$, and that is why one writes $C^B$ for the set of these maps. A disjoint union of sets with $a$ and $b$ elements has $a + b$ elements, and a product has $ab$.

Now let the finite sets $A$, $B$, $C$, $D$ have $a$, $b$, $c$, $d$ elements. Read the three ways of cutting once more, and count both sides:

| to give a map | is to give | and so |
|---|---|---|
| $A \sqcup B \to C$ | a map $A \to C$ and a map $B \to C$ | $c^{a+b} = c^a \cdot c^b$ |
| $A \to C \times D$ | a map $A \to C$ and a map $A \to D$ | $(cd)^a = c^a \cdot d^a$ |
| $A \times B \to C$ | a map $A \to C^B$ | $c^{ab} = (c^b)^a$ |

These are the laws of powers from school. There they are laws for numbers. Here we see what they are about: a power counts maps, and each law is a way to cut a map.

:::pause
What is $c^0$? What is $0^0$? Do not remember a rule. Count maps.
+++
$c^0$ is the number of maps from the empty set to a set with $c$ elements. There is exactly one, since no value has to be chosen. This is also true if $c = 0$. So $0^0 = 1$. For $c \ge 1$ the first law leaves no other possibility for $c^0$, since $c^a = c^{a+0} = c^a \cdot c^0$. For $c = 0$ the laws would not decide it. The count does.

But for $b \ge 1$ we have $0^b = 0$, since an element of $B$ needs a value and there is none.
:::

And the sets need not be finite. The bijections are there in any case, and they say something where counting has nothing to say. Let $\mathbb{N}$ be the set of the numbers $0, 1, 2, \dots$. A map $\mathbb{N} \to \lbrace 0, 1 \rbrace$ is an endless sequence of zeros and ones.

:::pause
Somebody has *two* endless sequences of zeros and ones and wants to write them down as a single one, so that both can be found again. How can it be done, and which law of powers is this?
+++
Write them alternately: the first sequence at the even places, the second at the odd ones. The set $\mathbb{N}$ consists of the even and the odd numbers, and each part can be matched with $\mathbb{N}$. So a sequence is the same as a pair of sequences. It is the law $c^{a+b} = c^a \cdot c^b$, with $\mathbb{N}$ in the place of $a$, of $b$ and of $a + b$. One may also see two sequences as a table with two rows, and read the third law with $a = 2$.
:::

:::recall guess
This is what you guessed. One can cut the source into pieces, and one can cut the target into factors. And if the source consists of pairs, one can deal with one variable after the other.
:::

:::write whole-proof proof | Gluing, with nothing in front of you
Let $(X_i)_{i \in I}$ be a family of subsets of a set $X$ such that every element of $X$ lies in at least one of them, and let $f_i : X_i \to Y$ be maps. Prove that there is a map $f : X \to Y$ whose restriction to every $X_i$ is $f_i$ if and only if $f_i(x) = f_j(x)$ for all $i, j$ and all $x \in X_i \cap X_j$. Prove also that there is never more than one.
+++ hint
Let $x \in X$. What must $f(x)$ be, and could two indices make different demands?
+++
Let there be such an $f$. If $x \in X_i \cap X_j$, then $f_i(x) = f(x) = f_j(x)$.

Conversely, let the $f_i$ agree on the overlaps, and let $x \in X$. There is an $i$ with $x \in X_i$, and for any other $j$ with $x \in X_j$ we have $f_j(x) = f_i(x)$. So exactly one element of $Y$ is a value $f_i(x)$ with $x \in X_i$. Let $f(x)$ be this element. Then the restriction of $f$ to $X_i$ is $f_i$.

If $f$ and $f'$ both have these restrictions, let $x \in X$ and $x \in X_i$. Then $f(x) = f_i(x) = f'(x)$. So $f = f'$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To define a map on a whole, define it on parts, and compare the parts two at a time.
- Before you check a property on pieces, ask how many points it speaks of at once.
- If things get in each other's way, first put them side by side. Then say what is to be the same.
- If a proof uses only how maps are composed, turn all the arrows round and see what you have proved.
- If there are two variables, hold one of them fixed. What is left is a map, and it can be the value of another map.
:::

## Problems

The sign $\bigcup_{i \in I} X_i$ in the first problem stands for the *union* of all the sets $X_i$: the set of everything that lies in at least one of them.

::problem x.set.maps.constant-on-pieces

:::write near-and-everywhere proof | From near to everywhere
Somebody looks at a function $f : \mathbb{R} \to \mathbb{R}$ through a window. They can move the window, but they never see more than an interval $(n - 1, n + 1)$ at once, where $n$ is an integer.

1. In every window $f$ is increasing: if $x < y$ lie in the window, then $f(x) < f(y)$. Show that $f$ is increasing on the whole line.
2. In every window $f$ is injective. Show by an example that $f$ need not be injective.
3. In every window $f$ is bounded: there is a number $M$, which may depend on the window, with $|f(x)| \le M$ for all $x$ in the window. Must $f$ be bounded on the whole line?
4. What is the difference between "increasing" and "injective", which both speak of two points?
+++ hint
For the first part, let $x < y$ be far from each other. Which points could you put between them?
+++ hint
For the second, let the values repeat after a distance that no window contains.
+++
1. Let $u < v$ with $v - u < 1$. Let $n$ be the smallest integer with $u \le n$. Then $n - 1 < u$ and $v < u + 1 \le n + 1$, so both lie in the window at $n$, and $f(u) < f(v)$. For any $x < y$ choose points $x = x_0 < x_1 < \cdots < x_m = y$ whose neighbours are less than $1$ apart. Then $f(x) = f(x_0) < f(x_1) < \cdots < f(x_m) = f(y)$.

2. Let $f(x) = x - 4k$, where $k$ is the integer with $4k \le x < 4k + 4$. Then $f(x) = f(y)$ exactly if $x - y$ is a multiple of $4$. Two different points of a window are less than $2$ apart, so they have different values. But $f(0) = f(4)$.

3. No. The function $f(x) = x$ is bounded in every window, with $M = |n| + 1$, and not on the line.

4. The comparison $f(x) < f(y)$ can be passed on from point to point, because $<$ is transitive. From $f(x) \ne f(y)$ and $f(y) \ne f(z)$ nothing follows for $f(x)$ and $f(z)$. So a property of two points can go from near to everywhere if it can be put together from small steps.
:::
