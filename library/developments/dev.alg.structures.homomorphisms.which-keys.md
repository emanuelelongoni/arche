---
id: dev.alg.structures.homomorphisms.which-keys
title: What does one have to name before one can speak of a part?
status: draft
commission: the reading "named-operations" of the inquiry "structures" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.structures.homomorphisms.which-keys/checks/
mathematics: dev.alg.structures.homomorphisms.which-keys/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The numbers $6$ and $10$ stand on a sheet of paper. Your calculator has a single key, $+$. It adds two numbers that stand on the sheet, or one of them to itself, and you write the result on the sheet. Then you go on with what stands there now.

:::pause
Which even positive numbers will never stand on the sheet?
+++
Only $2$, $4$, $8$ and $14$. One number alone gives $6$ or $10$, two together give $12$, $16$ or $20$, and three or more give at least $18$. So the four never occur. And from $16$, $18 = 6 + 6 + 6$ and $20$ on it is enough to add sixes. If you have [paid with coins of $3$ and $5$](/read/dev.nt.division.linear-equation.reached-from-two), you know these gaps: there they were $1$, $2$, $4$ and $7$.
:::

Now the calculator gets a second key, which subtracts one number on the sheet from another, or from itself. You press $10 - 6 = 4$, then $6 - 4 = 2$, then $2 - 2 = 0$ and $0 - 2 = -2$. Soon there is [no even number left that you cannot write down][^sheet].

[^sheet]: ![sheet]
  What can stand on the sheet, from $-6$ to $20$: above with the key $+$ alone, below with $+$ and $-$. The hollow numbers never do.

And a third key, which asks for nothing and writes $1$ whenever it is pressed? Then every integer can stand there.

Nothing has happened to the integers, and nothing to $6$ and $10$. Only the keys have changed.

::live alg-structures/sheet

:::write guess line
The numbers $0, 1, 2, 3, \dots$ lie among the integers. Are they a *part* of the integers, in the sense in which a subgroup is a part of a group? What would you ask before you answer? One line.
:::

## Keys

What can be a key? It takes some elements of a set, in a certain order, and gives back one element of the same set. It does so whatever elements it is given. The key $+$ takes two numbers. The key that changes the sign takes one. And the key that writes $1$ takes none: it only [puts a name on one element][^places].

[^places]: ![places]
  Keys with two places, with one and with none. Something always comes out below.

:::atom alg.universal.variety | Algebras
A *signature* is a set of symbols, each with a number $n \ge 0$ of places. An *algebra* $A$ of this signature is a set, also called $A$, together with an operation $s_A : A^n \to A$ for each symbol $s$ with $n$ places. For $n = 0$ this is an element of $A$.
:::

So a signature is the list of keys, before anybody has said which set they belong to and what they do there. We go on calling the operations keys. A group has three: the product with two places, the inverse with one, and the neutral element with none. A ring with $1$ has five: $+$, $-$, $0$, $\cdot$ and $1$, where $-$ now changes the sign of one number. A [vector space](/read/dev.lin.spaces.laws.adding-and-scaling) over the real numbers has infinitely many. Besides $+$, $-$ and $0$ there is one key with one place for each real number $r$, which sends $v$ to $rv$.

Orders bring keys too, though not at once. A *partial order* on a set is a relation $\le$ such that always $x \le x$, such that $x \le y$ and $y \le x$ together give $x = y$, and such that $x \le y$ and $y \le z$ give $x \le z$. For positive whole numbers "$x$ divides $y$" is one. That $x \le y$ is a yes or a no, and not an element. But often any two elements $x$ and $y$ have a *greatest lower bound* $x \wedge y$: it is an element with $x \wedge y \le x$ and $x \wedge y \le y$, and every $z$ with $z \le x$ and $z \le y$ has $z \le x \wedge y$. There is at most one, since two of them would lie below each other. Turn all this round, and you have the *least upper bound* $x \vee y$.

:::aloud
$x\wedge y$ | x meet y
$x\vee y$ | x join y
:::

:::atom grp.order.lattice | Lattices
A *lattice* is a set with a partial order in which any two elements $x$ and $y$ have a greatest lower bound $x \wedge y$ and a least upper bound $x \vee y$. So a lattice is an algebra with two keys. And the keys give back the order: $x \le y$ exactly when $x \wedge y = x$.
:::

For if $x \le y$, then $x$ itself lies below both, and whatever lies below both lies below $x$. And $x \wedge y$ always lies below $y$.

For the usual order of numbers $x \wedge y$ is the smaller one and $x \vee y$ the larger one. For [divisibility][^twelve] they are the greatest common divisor and the least common multiple.

[^twelve]: ![twelve]
  The divisors of $12$. A number divides those to which a path leads up. For the dark ones $4 \wedge 6 = 2$ and $4 \vee 6 = 12$.

::drills keys

What about fields? Division has two places, but nothing comes out of $1 : 0$. So division is not a key, and neither is $x \mapsto x^{-1}$. So for now a field is a ring that happens to have inverses. Then $\mathbb{Z}$ will count as a part of $\mathbb{Q}$, although it is no field. One of the problems at the end tries a way out.

## What is a part?

Are $0, 1, 2, \dots$ a part of the integers? Now the answer writes itself. A part is a set of elements that one does not leave by pressing keys.

:::atom alg.universal.variety | Subalgebras
A *subalgebra* of an algebra $A$ is a subset of $A$ that is closed under all operations: if $a_1, \dots, a_n$ lie in it, so does $s_A(a_1, \dots, a_n)$, for every symbol $s$. For a symbol without places this says that the named element lies in it.
:::

For groups these are the subgroups, for vector spaces the subspaces, for rings with $1$ the subrings that contain the same $1$. And nobody can say which sets of integers are parts before it is said which algebra they are.

:::atom alg.structures.eg-signatures | One set, three algebras
| Keys on $\mathbb{Z}$ | Subalgebras |
|---|---|
| $+$, $0$ | $\{0, 1, 2, \dots\}$, $\{0, 3, 5, 6, 8, 9, \dots\}$, and many more |
| $+$, $-$, $0$ | the multiples of $n$, for $n = 0, 1, 2, \dots$, and [no others][^noothers] |
| $+$, $-$, $0$, $\cdot$, $1$ | only $\mathbb{Z}$ itself |
:::

[^noothers]: If there is no positive number in the part, there is no negative one either, because one may change signs. Then the part is $\{0\}$, and $n = 0$. Otherwise let $n$ be the smallest positive number in it. Divide any other element by $n$. The remainder lies in the part too, and it is smaller than $n$. So it is $0$.

So the numbers $0, 1, 2, \dots$ are a part of $\mathbb{Z}$ if one may add, and are not if one may also change signs.

:::recall guess
This is what you wanted to ask. Is it the question about the keys?
:::

Each new key is a new demand. So a longer list of keys can only take parts away, and never adds one. It need not take any away. A new key that [can be composed from the old ones][^composed] changes nothing. And in a finite group almost nothing changes if one names the product alone.

[^composed]: The subtraction $x - y$ is such a key if $+$ and the change of sign are there: it is $x + (-y)$. A set that is closed under the two is closed under it. But the name $e$ is not composed from the product and the inverse in this sense: $x \cdot x^{-1}$ still needs an $x$.

:::pause
Let $G$ be a finite group, and let $S$ be a non-empty subset that is closed under the product. Why is $S$ closed under the inverse, too?
+++
Take $x$ in $S$. The powers $x, x^2, x^3, \dots$ all lie in $S$, and they cannot all be different. If $x^i = x^j$ with $i < j$, then $x^k = e$ for $k = j - i$. So $e$ lies in $S$. If $k = 1$, then $x = e$ is its own inverse. Otherwise the inverse is $x^{k-1}$, which lies in $S$.
:::

In the group of the integers this fails, as we saw. No power of $1$, that is, none of the sums $1, 1 + 1, \dots$, comes back to $0$.

### Nothing at all

Why did we have to say "non-empty"? Look at the definition once more. The empty set contains no $a_1$ and no $a_2$ with which one could leave it by pressing $+$. So it is closed under $+$. It is a subalgebra of every algebra in which no key has zero places. As soon as one element has a name, every part must contain it, and the empty set is out.

This looks like a slip in the definition, and one is tempted to forbid it. But then a useful fact would be lost.

:::atom alg.structures.homomorphisms | Parts meet in parts
Whatever subalgebras of $A$ one takes, two or infinitely many, the elements that lie in all of them form a subalgebra.
:::

If the arguments lie in every one of the parts, then the result does too. That is the whole proof. Two parts may have nothing in common, and then this common part is empty. For example, take for the only key on $\mathbb{Z}$ [the step][^step] that sends $x$ to $x + 2$ if $x$ is even, and leaves $x$ alone if $x$ is odd. Then $\{1\}$ and $\{3\}$ are parts.

[^step]: ![step]
  A key with one place is a set of arrows, one from every point. A part is a set of points that no arrow leaves. Each light point is one.

In particular, for every set $S$ of elements there is a smallest part that contains $S$: the common part of all parts around $S$, of which $A$ itself is one. The keys $+$, $-$ and $0$ of the integers make the multiples of $2$ out of $6$ and $10$. One says that $S$ *generates* this part.

::drills parts

## Maps that do not mind when you press

Two calculators have the same list of keys, but they work with different sets. A map $f$ carries the elements of one to the other. When does it carry the calculations too?

:::aloud
$s_A(a_1,\dots,a_n)$ | s in A, of a one up to a n
:::

It should not matter [whether one presses first and sends the result, or sends first and presses there][^square].

[^square]: ![square]
  Two ways from two elements of $A$ to one element of $B$.

:::atom alg.universal.variety | Homomorphisms
Let $A$ and $B$ be algebras of the same signature. A *homomorphism* $f : A \to B$ is a map with

$$f(s_A(a_1, \dots, a_n)) = s_B(f(a_1), \dots, f(a_n))$$

for every symbol $s$ and all $a_1, \dots, a_n$ in $A$. For a symbol without places this says that $f$ sends the named element of $A$ to the named element of $B$. One also says that $f$ *respects* the operations.
:::

Again everything depends on the keys. Let $f(x) = 2x$ on the integers. It respects $+$, the change of sign and $0$. It does not respect the product: $f(1 \cdot 1) = 2$, but $f(1) \cdot f(1) = 4$. The map $x \mapsto |x|$ respects the product, and not the sum, as $1$ and $-1$ show.

And the same symbol may mean something different on each side. Take the real numbers with $+$, sign change and $0$, and the positive real numbers with $\cdot$, $x \mapsto \frac1x$ and $1$. Both are algebras with three keys that have two places, one place and none. Then $x \mapsto 2^x$ is a homomorphism: $2^{x + y} = 2^x \cdot 2^y$, $2^{-x} = \frac{1}{2^x}$ and $2^0 = 1$. This is why [one could once multiply by adding lengths on a slide rule][^rule].

[^rule]: ![rule]
  The mark $2^x$ stands at the distance $x$ from the mark $1$. Put the length up to $4$ behind the length up to $2$, and you are at $8$.

::drills maps

What is such a map good for? It carries parts to parts, in both directions.

:::atom alg.structures.homomorphisms | Images and inverse images
Let $f : A \to B$ be a homomorphism.

- If $U$ is a subalgebra of $A$, then its image $f(U)$ is a subalgebra of $B$.
- If $V$ is a subalgebra of $B$, then the elements of $A$ that $f$ sends into $V$ form a subalgebra of $A$.
:::

Take elements of $f(U)$. They are $f(u_1), \dots, f(u_n)$ for some $u_i$ in $U$. Press a key there: $s_B(f(u_1), \dots, f(u_n)) = f(s_A(u_1, \dots, u_n))$. This is the image of an element of $U$. For the second claim read the same equation from right to left. If all $f(a_i)$ lie in $V$, then $f(s_A(a_1, \dots, a_n)) = s_B(f(a_1), \dots, f(a_n))$ lies in $V$.

:::note
*One proof for many subjects.* The image of a subgroup, of a subspace and of a subring were three little theorems. We used no law, such as $x + y = y + x$, and so they are one.
:::

### How little one has to know

Suppose that somebody shows you two homomorphisms $f$ and $g$ from $A$ to $B$, and that you want to know whether they are the same. Do you have to compare them everywhere?

Collect the elements on which they agree. If $f(a_i) = g(a_i)$ for all $i$, then

$$\begin{aligned} f(s_A(a_1, \dots, a_n)) &= s_B(f(a_1), \dots, f(a_n)) \\ &= s_B(g(a_1), \dots, g(a_n)) \\ &= g(s_A(a_1, \dots, a_n)) . \end{aligned}$$

So this set is closed under the keys. It is a part! If it contains a set that generates $A$, it is all of $A$.

:::atom alg.structures.homomorphisms | Agreeing on a few elements
Let $f, g : A \to B$ be homomorphisms. The elements $a$ with $f(a) = g(a)$ form a subalgebra of $A$. So if $f$ and $g$ agree on a set that generates $A$, they are equal.
:::

You know this from linear algebra. [Two linear maps that agree on a basis are equal](/read/dev.lin.bases.maps.any-values). What does not carry over is the other half of that theorem. On a basis one may prescribe any values. In general one may not.

:::pause
The group $\mathbb{Z}/4$ of the remainders modulo $4$ is generated by $1$. So a homomorphism $f$ from it to the group $\mathbb{Z}/6$ is known as soon as $f(1)$ is known. Which values can $f(1)$ have?
+++
$1 + 1 + 1 + 1 = 0$ in $\mathbb{Z}/4$, so $4f(1) = 0$ in $\mathbb{Z}/6$. This leaves $f(1) = 0$ and $f(1) = 3$. Both occur: $f(x) = 0$ for all $x$, and $f(x) = 3x$, which is $0$ for even $x$ and $3$ for odd $x$.
:::

::drills few

## Going back

Doing one homomorphism after another gives a homomorphism, for one uses the equation twice: $g(f(s_A(a))) = g(s_B(f(a))) = s_C(g(f(a)))$, and in the same way with more places. The map that leaves everything in its place is one. And undoing?

:::atom alg.structures.homomorphisms | A bijective homomorphism can be undone
If a homomorphism $f : A \to B$ is a bijection, then its inverse $B \to A$ is a homomorphism too. Then $f$ is called an *isomorphism*, and $A$ and $B$ are *isomorphic*.
:::

:::write whole-proof proof | Undo it yourself
Let $f : A \to B$ be a homomorphism between two algebras of the same signature, and let it be a bijection. Prove that its inverse is a homomorphism. Then mark the place where it matters that keys give *elements*.
+++ hint
Give the elements of $B$ that you start with names from $A$.
+++
Let $g$ be the inverse of $f$. Let $s$ be a symbol with $n$ places, and let $b_1, \dots, b_n$ be elements of $B$. Put $a_i = g(b_i)$, so that $f(a_i) = b_i$. Since $f$ is a homomorphism,
$$f(s_A(a_1, \dots, a_n)) = s_B(b_1, \dots, b_n) .$$
Apply $g$ to both sides. **Here it matters that both sides are elements.** On the left $g$ undoes $f$, and we get
$$s_A(g(b_1), \dots, g(b_n)) = g(s_B(b_1, \dots, b_n)) .$$
For $n = 0$ this says that $g$ sends the named element of $B$ to that of $A$.
:::

One gets used to this, and expects it everywhere. So here is a test. Take the numbers $1, 2, 3, 6$ in two orders. First let $x \le y$ mean that $x$ divides $y$. Then let it have its usual meaning. [Leave every number where it is][^two].

[^two]: ![two]
  The same four numbers in two orders. What lies below another number on the left does so on the right.

If $x$ divides $y$, then $x$ is at most $y$. So this map *respects the order*: from $x \le y$ on the left follows $f(x) \le f(y)$ on the right. And it is a bijection. But the way back does not respect it: $2$ is less than $3$, and $2$ does not divide $3$.

:::atom grp.order.false-monotone-bijection-is-isomorphism | Too much to hope for
*"If a bijection between two ordered sets respects the order, then so does its inverse."*

Already two elements $p$ and $q$ refute this. First let neither lie below the other, and then put $p$ below $q$. The map that leaves both where they are respects the order, and its inverse does not.
:::

Which line of the proof breaks?

::drills undo

A comparison is a question, and [a question has no output][^lamp] that one could send back. We only asked that a yes remains a yes. A no may become a yes, as it does here for $2$ and $3$.

[^lamp]: ![lamp]
  In the usual order: a key gives an element, a relation only a yes or a no.

And yet both orders on $1, 2, 3, 6$ are lattices. If we name $\wedge$ and $\vee$, they are algebras, and the theorem holds again. Where does our map fail then? It is no homomorphism of lattices. On the left $2 \wedge 3 = 1$, the greatest common divisor. On the right $2 \wedge 3 = 2$, the smaller number. So "it respects the order" and "it respects $\wedge$" are not the same demand, although the order and $\wedge$ determine each other.

:::pause yes
Let $f$ be a map between two lattices with $f(x \wedge y) = f(x) \wedge f(y)$ for all $x$ and $y$. Does $f$ respect the order?
+++
It does. If $x \le y$, then $x \wedge y = x$. So $f(x) \wedge f(y) = f(x)$, and this says $f(x) \le f(y)$.
:::

The same trap waits [among spaces](/read/dev.top.nearness.homeomorphism-tests.the-same-space), if you have met them. An open set is not the output of a key either, and there a continuous bijection can have an inverse that is not continuous.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Which subsets are parts, and which maps are homomorphisms, depends on the keys. First say what the keys are.
- More keys mean more demands: no new parts and no new homomorphisms, and perhaps some are lost.
- To show that two homomorphisms are equal, look at the set where they agree. It is a part.
- A theorem whose proof uses no law holds for groups, rings, vector spaces and lattices at once.
- If a structure is given by a relation and not by keys, undoing is a demand of its own.
:::

## Problems

:::write fractions proof | A key that parts notice and maps do not
Take the rational vector space $\mathbb{Q}^2$, whose keys are $+$, $-$, $0$ and one for each rational number $r$, which multiplies by $r$. Now forget the keys that multiply, and keep only $+$, $-$ and $0$.

1. Find a subset that has become a part, and was none before.
2. Show that no map $\mathbb{Q}^2 \to \mathbb{Q}^2$ has become a homomorphism that was none before.
+++ hint
For the second, compare $f(v)$ with $f\bigl(\tfrac1n v\bigr)$.
+++
1. The pairs of integers: they are closed under $+$, $-$ and $0$, but half of $(1, 0)$ is not a pair of integers.
2. Let $f$ respect $+$, $-$ and $0$. Then $f(mw) = m\,f(w)$ for every vector $w$ and every integer $m$: add up for positive $m$, and change the sign for negative $m$. Let $r = \frac mn$ with integers $m$ and $n > 0$, and let $w = \frac1n v$. Then $n\,f(w) = f(nw) = f(v)$, so $f(w) = \frac1n f(v)$. And $f(rv) = f(mw) = m\,f(w) = r\,f(v)$.

So new keys can take parts away and leave all homomorphisms as they were.
:::

:::write rubber proof | Keys for geometry
Give the plane one key with two places for each real number $t$ with $0 \le t \le 1$. It sends the points $P$ and $Q$ to the point $(1 - t)P + tQ$ on the segment from $P$ to $Q$, calculated in each coordinate.

1. Which subsets of the plane are the subalgebras?
2. A map of the form $f(x, y) = (ax + by + c,\ dx + ey + k)$ is a homomorphism. Why?
3. What do the theorems of this page now say about these subsets, without any further proof?
+++ hint
For the first: when $t$ runs from $0$ to $1$, which points does one get from $P$ and $Q$?
+++
1. The sets that contain, with any two points, the whole segment between them. These are the [convex sets](/read/dev.geo.between.hull.the-dog-is-home), and the empty set is one of them.
2. Let $P = (x, y)$ and $Q = (u, v)$. The first coordinates are mixed to $(1 - t)(ax + by + c) + t(au + bv + c)$. This is $a\bigl((1-t)x + tu\bigr) + b\bigl((1-t)y + tv\bigr) + c$, because $(1 - t)c + tc = c$. So the first coordinate is right, and with $d, e, k$ in place of $a, b, c$ so is the second.
3. Any number of convex sets have a convex common part. The image of a convex set under such a map is convex, and so is the set of all points that the map sends into a convex set. Around every set of points there is a smallest convex set. The points at which two such maps agree form a convex set. And if such a map is a bijection, its inverse is a homomorphism as well.
:::

:::write cheat proof | May one cheat with a field?
Let $K$ be a field. Give it the keys of a ring with $1$ and one more, $j$, with one place: $j(x) = x^{-1}$ for $x \ne 0$, and $j(0) = 0$.

1. What are the subalgebras?
2. Let $f : K \to L$ be a map between two fields that respects the keys of a ring with $1$. Show that it respects $j$.
3. In the algebra of the pairs $(x, y)$ from $K$, let every key act in both entries. Is $u \cdot j(u) = (1, 1)$ for every pair $u$ other than $(0, 0)$?
+++ hint
For the second: if $x \ne 0$, then $x \cdot x^{-1} = 1$. What does $f$ make of this equation?
+++
1. The subsets that are closed under $+$, $-$, $\cdot$ and inverses of elements other than $0$, and that contain $0$ and $1$. These are the subfields.
2. For $x = 0$ both $f(j(0))$ and $j(f(0))$ are $0$. If $x \ne 0$, then $f(x) \cdot f(x^{-1}) = f(1) = 1$. So $f(x) \ne 0$, because $0 \ne 1$ in $L$, and $f(x^{-1})$ is its inverse.
3. No. For $u = (1, 0)$ we have $j(u) = (1, 0)$, and $u \cdot j(u) = (1, 0)$, which is not $(1, 1)$.

So with this key we can speak of the parts of a field. But with keys that act in each entry the pairs do not form a field, and no choice of $j(0)$ will help.
:::
