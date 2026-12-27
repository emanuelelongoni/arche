---
id: dev.alg.structures.first.once-for-all
title: Why need the isomorphism theorems be proved only once?
status: draft
commission: the reading "once-for-all" of the inquiry "structures" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.structures.first.once-for-all/checks/
mathematics: dev.alg.structures.first.once-for-all/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Multiply the twelve hours of a clock by three. One o'clock becomes three, two becomes six, and five becomes fifteen, which is three again. Only the values $0, 3, 6, 9$ occur, and [each of them three times][^two].

An exam gives between $0$ and $20$ points. From $10$ points on one has passed, and from $15$ on the result is good. So the $21$ possible results become three grades. "Failed" stands for ten of them, "passed" for five, and "good" for six.

[^two]: ![two]
  Left the hours, right the points of the exam, each in a heap over its value.

The first map respects the sum of two hours. The second respects [the better of two results][^better]. Otherwise they have little in common. One comes from a group, the other from an order. In one the heaps are equally large, in the other they are not.

[^better]: The grade of the better of two results is the better of their two grades. The same is true of the worse one. So this is a homomorphism of lattices, with the keys $\wedge$ (the smaller) and $\vee$ (the larger). [What a homomorphism is](/read/dev.alg.structures.homomorphisms.which-keys).

:::write guess line
Whoever divides a group by the kernel of a homomorphism gets a copy of the image. Which part of this do you expect for the exam? One line.
:::

## As many heaps as values

Let $f : A \to B$ be a homomorphism between two algebras with the same keys. Put two elements of $A$ into one heap if $f$ gives them the same value. This relation is the [kernel][^kernel] of $f$. So there is one heap for each value that occurs, and no other. Send the heap of $a$ to the value $f(a)$. This matches the heaps with the values, one to one.

:::aloud
$\ker f$ | the kernel of f
$A/{\ker f}$ | A modulo the kernel of f
$\bar f$ | f bar
:::

[^kernel]: The *kernel* of $f$ is the relation $f(a) = f(b)$. It is a *congruence*: if the arguments of a key are exchanged for related ones, the result is exchanged for a related one. So one can calculate with its classes. In a group the class of $e$ is what one usually calls the kernel, and it knows all other classes. [More about congruences](/read/dev.alg.structures.quotient.what-one-may-forget).

So far this is true of any map between two sets. But now both sides can calculate: the heaps, because the kernel is a congruence, and the values, because the image of a homomorphism is a subalgebra. Do they calculate in the same way?

:::pause
Let $\bar f$ send the class $[a]$ to $f(a)$. Show that $\bar f$ respects a key $s$ with two places.
+++
$$\begin{aligned} \bar f(s([a], [b])) &= \bar f([s(a, b)]) \\ &= f(s(a, b)) \\ &= s(f(a), f(b)) \\ &= s(\bar f([a]), \bar f([b])) . \end{aligned}$$
First comes how classes calculate, then the definition of $\bar f$, then that $f$ is a homomorphism, and at last the definition of $\bar f$ again. With any other number of places the line is the same.
:::

And [a bijective homomorphism can be undone](/read/dev.alg.structures.homomorphisms.which-keys): its inverse respects the keys too.

:::atom alg.structures.first | The homomorphism theorem
Let $f : A \to B$ be a homomorphism of algebras with the same keys. Then $[a] \mapsto f(a)$ is an isomorphism

$$A/{\ker f} \;\cong\; f(A) .$$
:::

For the clock this says that the four heaps $\{0, 4, 8\}, \{1, 5, 9\}, \dots$ are added like $0, 3, 6, 9$. For the exam it says that the three heaps of results are compared like the three grades.

Look back at the proof and search for a law. Did we need brackets that can be moved, or an inverse, or $x + y = y + x$? None of these. We did not even ask how many keys there are. This is why the theorem did not need one proof for groups, another for rings and a third for vector spaces.

:::note
*Read a proof for what it does not use.* A hypothesis that never occurs can be deleted, and often the theorem has grown.
:::

::drills over

::live alg-structures/by-value

## Maps out of a quotient

Often one has a congruence first, and only then looks for a map. Let $\alpha$ be a congruence on $A$. Which homomorphisms $f : A \to B$ can be read as maps on the classes?

If $[a] \mapsto f(a)$ is to make sense, related elements must have the same value. In other words, each pair that is related by $\alpha$ must be related by $\ker f$.

From here on it helps to see a relation as the set of its pairs. Then one congruence can be *contained* in another. We write $\alpha \subseteq \beta$ if $a \mathrel\alpha b$ always gives $a \mathrel\beta b$. The larger relation tells less apart, and each of its classes is made of whole classes of the smaller one. "Same hour modulo $4$" is contained in "both even or both odd".

:::atom alg.structures.first | Passing to the classes
Let $\alpha$ be a congruence on $A$, let $\pi(a) = [a]$ be the projection to its classes, and let $f : A \to B$ be a homomorphism. There is a homomorphism $\bar f : A/\alpha \to B$ with [$\bar f(\pi(a)) = f(a)$ for all $a$][^triangle] exactly when $\alpha \subseteq \ker f$.

Then there is only one, and it has the same image as $f$. It is injective exactly when $\alpha = \ker f$.
:::

[^triangle]: ![triangle]
  One may go directly or by way of the classes.

That $\bar f$ is a homomorphism is the calculation from above. There is only one, and it has the same image as $f$, because every class is $\pi(a)$ for some $a$, and there the value must be $f(a)$. At last, $\bar f$ is injective if $f(a) = f(b)$ gives $[a] = [b]$, and this says $\ker f \subseteq \alpha$.

So we know all homomorphisms out of $A/\alpha$ without looking into it. *They are the homomorphisms out of $A$ that do not separate what $\alpha$ relates.* You have met this sentence in other clothes: for [groups](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel), for [rings](/read/dev.ring.quotient.kill.maps-out), and for [spaces that are glued](/read/dev.top.built.quotient-map.the-superfluous-point). It is called the *universal property* of the quotient. It describes the quotient by what one can do with it, as [a product](/read/dev.cat.products.comparison.known-by-arrows) is described by the maps that lead into it.

::drills pass

There is a practical side to it. Nobody likes to calculate with classes. *To find out what $A/\alpha$ is, look for a homomorphism that is defined on $A$, reaches everything in some algebra that you know, and has the kernel $\alpha$.* Then the quotient is that algebra.

:::pause
Relate two results of the exam if both have passed or both have failed. Which algebra $B$ and which $f$ tell you what the quotient is?
+++
Take the chain with two elements, "no" below "yes", and send each result to the answer to "is it at least $10$?" This reaches both, and it respects the better and the worse of two results. The kernel has two classes, $0, \dots, 9$ and $10, \dots, 20$. So the quotient is the chain with two elements.
:::

### Where the theorem ends

For spaces and continuous maps the sentence about maps out of a quotient is true, but the first theorem is not. [Wind the interval][^wind] of all $t$ with $0 \le t < 1$ once round a circle. This map is continuous and one to one, and it reaches the whole circle. So its kernel is equality, and dividing by it changes nothing. If the first theorem held for spaces, the interval would be the same space as the circle. [It is not](/read/dev.top.built.quotient-map.the-superfluous-point).

[^wind]: ![wind]
  Close to the starting point on the circle lie late numbers (small dots), which are far from $0$ in the interval.

:::pause
Which step of the proof breaks?
+++
"A bijective homomorphism can be undone." This was proved for keys, whose results are elements and can be sent back. But a space also says which points are near each other, and no key says this. So the inverse of a continuous bijection need not be continuous. The step looked like a formality, and it is the one that does not carry over.
:::

## A part, seen through the heaps

There are two more isomorphism theorems. In each the isomorphism comes from the first one, applied to a map that one has to find.

Let $\alpha$ be a congruence on $A$, and let $B$ be only a part of $A$, a subalgebra. Which heaps does $B$ touch? Let us ask this on the clock. Put hours into one heap if they agree modulo $3$, and let $B$ consist of the even hours.

[^touch]: ![touch]
  The hours modulo $3$, one heap in each row. The dark ones are even.

[Each of the three heaps][^touch] contains even hours. Inside $B$ the heaps have become smaller, $\{0, 6\}$, $\{4, 10\}$ and $\{2, 8\}$, but there are still three, and they add in the same way.

In general let $B^\alpha$ be the union of all heaps that $B$ touches. It is a subalgebra too, as we shall see. Restrict the projection $\pi$, which sends each $a$ to its heap, once to $B$ and once to $B^\alpha$. Both have the same image: the touched heaps. The first theorem says that $B$, divided by the relation $\alpha$ inside $B$, is this image, and that $B^\alpha$, divided in the same way, is this image too.

:::aloud
$B^\alpha$ | B upper alpha
$\alpha|_B$ | alpha restricted to B
:::

:::atom alg.structures.second | A subalgebra and a congruence
Let $B$ be a subalgebra of $A$ and $\alpha$ a congruence on $A$. The union $B^\alpha$ of all classes that meet $B$ is a subalgebra. Write $\alpha|_B$ and $\alpha|_{B^\alpha}$ for the relation $\alpha$ between elements of $B$ and of $B^\alpha$. Then

$$B/\alpha|_B \;\cong\; B^\alpha/\alpha|_{B^\alpha} ,$$

where the class of $b$ goes to the class of $b$.
:::

:::pause
Why is $B^\alpha$ a subalgebra?
+++
The image $\pi(B)$ is a subalgebra of $A/\alpha$. And $B^\alpha$ consists of all elements that $\pi$ sends into $\pi(B)$. Inverse images of subalgebras are subalgebras.
:::

For groups let $\alpha$ relate the elements of the same coset of a normal subgroup $N$, and let $B$ be a subgroup $H$. The touched heaps are the cosets $hN$, and together they make up the set $HN$ of all products. Inside $H$ the class of $e$ is $H \cap N$. So we read [the second theorem for groups](/read/dev.grp.homs.isomorphism-theorems.second-and-third): $H/(H \cap N) \cong HN/N$. The strange group $HN$ is the union of the touched heaps, no more.

::drills part

::live alg-structures/touched

## Dividing twice

Three grades are too many for somebody who only wants to know: passed or not? One can glue "passed" and "good". [So one has divided twice][^twice], first the points into grades, and then the grades into two answers. One could have had it at once.

[^twice]: ![twice]
  The points, the grades, and the two answers. Whoever goes straight from the points to the answers ends in the same place.

Whenever $\alpha \subseteq \beta$, the larger relation $\beta$ can be read on the classes of $\alpha$: relate $[a]$ to $[b]$ if $a \mathrel\beta b$. Other members of the classes give the same answer, for $\beta$ relates them to $a$ and $b$. Call this relation $\beta/\alpha$.

:::atom alg.structures.third | The congruences of a quotient
Let $\alpha$ be a congruence on $A$. Then $\beta \mapsto \beta/\alpha$ matches the congruences $\beta$ on $A$ that contain $\alpha$ with *all* congruences on $A/\alpha$, one to one, and it keeps inclusions in both directions. And

$$(A/\alpha)\big/(\beta/\alpha) \;\cong\; A/\beta .$$
:::

Again we have only to find the map. The projection $A \to A/\beta$ does not separate what $\alpha$ relates. So it passes to the classes and becomes a homomorphism $q : A/\alpha \to A/\beta$. It reaches everything. When do $[a]$ and $[b]$ have the same value? When $a \mathrel\beta b$. So its kernel is $\beta/\alpha$, and the first theorem gives the isomorphism.

And why does every congruence on $A/\alpha$ arise in this way? Let $\gamma$ be one. Go from $A$ to $A/\alpha$, and from there to the classes of $\gamma$. This is a homomorphism on $A$. Its kernel $\beta$ contains $\alpha$, and $\beta/\alpha$ is $\gamma$, for $a \mathrel\beta b$ says that $\gamma$ relates $[a]$ to $[b]$. In the same way $\beta/\alpha$ gives $\beta$ back. So different $\beta$ give different relations, and inclusions are kept.

The three hours modulo $3$ are a quotient of the clock. A congruence on the clock is known from [the heap of $0$](/read/dev.alg.structures.quotient.what-one-may-forget), which is a subgroup. If it contains $3$, it is $\{0, 3, 6, 9\}$ or everything. So the group of the three classes has two congruences, and we have found them without calculating in it.

:::recall guess
For the exam there is one class for each grade, and the classes are compared like the grades. What does not hold is that one class knows the others, and that all are equally large.
:::

::drills twice

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The classes of the kernel are the values, under other names.
- A homomorphism out of a quotient is one out of the whole that does not separate what has been glued.
- To identify a quotient, find a homomorphism that reaches everything and has the right kernel.
- The second theorem is the first one for the projection, restricted to a part. The isomorphism in the third is the first one for the projection to a coarser quotient.
- Search a proof for what it does not use. This one used no law, but it used that a bijective homomorphism can be undone.
:::

:::write whole-proof proof | Dividing twice, from memory
Let $\alpha \subseteq \beta$ be congruences on an algebra $A$. Prove that $(A/\alpha)/(\beta/\alpha) \cong A/\beta$. You may use the homomorphism theorem.
+++ hint
You want a homomorphism that starts at $A/\alpha$. Where should it end?
+++ hint
Send the class of $a$ for $\alpha$ to the class of $a$ for $\beta$. What has to be checked?
+++
Let $q$ send the $\alpha$-class of $a$ to the $\beta$-class of $a$. This makes sense: if $a \mathrel\alpha b$, then $a \mathrel\beta b$, so both have the same $\beta$-class. It is a homomorphism, for on both sides one calculates with members: $q(s([a_1], \dots, [a_n]))$ is the $\beta$-class of $s(a_1, \dots, a_n)$, and this is the result of $s$ on the $\beta$-classes of $a_1, \dots, a_n$. It is onto, since every $\beta$-class is the class of some $a$. The elements $[a]$ and $[b]$ have the same value exactly when $a \mathrel\beta b$, and this says $[a] \mathrel{(\beta/\alpha)} [b]$. So the kernel is $\beta/\alpha$. By the homomorphism theorem $(A/\alpha)/(\beta/\alpha)$ is isomorphic to the image, which is $A/\beta$.
:::

## Problems

:::write no-keys short | No keys at all
A set is an algebra without any keys. Every subset is then a subalgebra, every map a homomorphism, and every equivalence relation a congruence.

1. What does the homomorphism theorem say about a map between two sets?
2. A set is cut into three classes by an equivalence relation $\alpha$. How many equivalence relations on the set contain $\alpha$?
+++ hint
For the second, use the theorem on the congruences of a quotient. What is the quotient here?
+++
1. Let $f : X \to Y$ be a map. The classes of the relation $f(x) = f(x')$ correspond to the values of $f$, one to one. So every map is first a gathering into classes, then a bijection, and then the inclusion of its image in $Y$.
2. They correspond to the equivalence relations on a set with three elements. There are five: all apart, three ways to glue two of them, and all together.
:::

:::write vanish proof | Polynomials that vanish at two places
Let $V$ be the vector space of all polynomials with real coefficients, and let $U$ consist of those with $p(1) = 0$ and $p(2) = 0$. What is $V/U$? Find a basis of it. Then do the same for the polynomials with $p(1) = 0$ and $p'(1) = 0$, where $p'$ is the derivative.
+++ hint
Which linear map is $0$ exactly on $U$? Into which space does it go?
+++
Let $f(p) = (p(1), p(2))$. This is a linear map from $V$ to $\mathbb{R}^2$. Two polynomials have the same image exactly when their difference lies in $U$. It is onto, for $p = 2 - x$ goes to $(1, 0)$ and $p = x - 1$ to $(0, 1)$. So $V/U \cong \mathbb{R}^2$, and the classes of $2 - x$ and $x - 1$ form a basis. To know a class is to know two values.

For the second question take $f(p) = (p(1), p'(1))$. Here $1$ goes to $(1, 0)$ and $x - 1$ to $(0, 1)$. So the quotient is $\mathbb{R}^2$ again, with the classes of $1$ and $x - 1$ as a basis. The two questions belong together. In the first, $U$ consists of the multiples of $(x - 1)(x - 2)$, and in the second of the multiples of $(x - 1)^2$. So both times a class is known from a remainder. [More about values as remainders](/read/dev.ring.interpolation.crt.three-theorems).
:::

:::write absolute proof | Find the quotient
Let $\mathbb{C}^\times$ be the group of the complex numbers other than $0$, with multiplication. Find a simple description of the quotient by each congruence.

1. $z \sim w$ if $|z| = |w|$.
2. $z \sim w$ if $z = rw$ for some real $r > 0$.
3. $z \sim w$ if $z = w$ or $z = -w$.
+++ hint
In each case name a homomorphism on $\mathbb{C}^\times$ that has the same value at $z$ and $w$ exactly when they are related. For the third, what do $z$ and $-z$ have in common?
+++
1. $f(z) = |z|$ respects products, and reaches exactly the positive real numbers. So the quotient is the group of the positive real numbers.
2. $f(z) = \frac{z}{|z|}$ respects products and reaches exactly the circle $|z| = 1$. If $z = rw$ with $r > 0$, the values agree. If the values agree, then $z = \frac{|z|}{|w|}\,w$. So the quotient is the circle.
3. $f(z) = z^2$ respects products, and $z^2 = w^2$ says $(z - w)(z + w) = 0$. It reaches everything, since every complex number has a square root. So the quotient is $\mathbb{C}^\times$ again, although different numbers have been glued.
:::
