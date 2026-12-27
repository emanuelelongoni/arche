---
id: dev.cat.universal.initial.write-it-once
title: Where is the best solution simply the first one?
status: draft
commission: the reading "category-of-solutions" of the inquiry "best-solution" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.universal.initial.write-it-once/checks/
mathematics: dev.cat.universal.initial.write-it-once/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here is a proof with a hole in it.

> Let $X$ and $Y$ both be best. Then there is exactly one $\square$ from $X$ to $Y$, call it $k$, and exactly one $\square$ from $Y$ to $X$, call it $l$. Now $l \circ k$ is a $\square$ from $X$ to $X$, and the identity is one too. There is only one. So $l \circ k$ is the identity, and in the same way $k \circ l$ is.

For the hole take "homomorphism that sends the marked element to the marked element". Then the proof is about [the best group with one marked element](/read/dev.cat.universal.unique.whole-euros). Take "map that fits with the two projections". Then it is about [products](/read/dev.cat.products.comparison.known-by-arrows). Take "map that respects the start and the rule". Then it is about [the numbers $0, 1, 2, \dots$](/read/dev.cat.quotients.initial-iso.counting-through-everything). The proof does not notice. It never asks what is in the hole.

So it should be written only once. But where? What are $X$ and $Y$ in it, and what kind of thing goes into the hole?

:::write hole line
What must one know about the word in the hole, so that the proof is correct? Look at each sentence.
:::

## Make the solutions into objects

What goes into the hole leads from one thing to another. Two of them, one after the other, are again one, and brackets do not matter. And the identity is one, and changes nothing. We have a name for this: the things are the objects of a category, and in the hole stands the word *arrow*.

::live cat-universal/hole

And what does "best" mean? From $X$ there is exactly one arrow to every object. This is what we call an [initial object][^initial]. (For products the arrows run the other way. We come to this at the end.)

[^initial]: An object is *initial* if exactly one arrow leads from it to each object. It is *terminal* if exactly one arrow leads from each object to it. [More about them](/read/dev.cat.quotients.initial-iso.counting-through-everything).

So we have to find the right category for each task. Its objects are not just groups or sets. *Its objects are the solutions.*

:::atom cat.universal.comma | The category of solutions
Let $F : \mathcal D \to \mathcal C$ be a functor and $A$ an object of $\mathcal C$. The task is to find an object $B$ of $\mathcal D$ with an arrow $A \to F(B)$. The [category of solutions][^cloud], written $A \downarrow F$, has

- as objects the pairs of an object $B$ of $\mathcal D$ and an arrow $f : A \to F(B)$,
- as arrows from $(B, f)$ to $(B', f')$ those arrows $h : B \to B'$ of $\mathcal D$ with $F(h) \circ f = f'$.
:::

[^cloud]: ![cloud]
  Each dot is a solution. If the full one is the best, exactly one arrow leads from it to each of the others, drawn in red. The other arrows drawn here lead from one solution to another.

:::aloud
$A \downarrow F$ | the category of solutions of A to F
$F(h) \circ f = f'$ | F of h, after f, is f prime
:::

:::pause
Let $h : (B, f) \to (B', f')$ and $h' : (B', f') \to (B'', f'')$ be arrows of this kind. Why is $h' \circ h$ one too?
+++
$F(h' \circ h) \circ f = F(h') \circ F(h) \circ f = F(h') \circ f' = f''$. And $F(1_B) \circ f = f$, so the identities belong to it as well.
:::

For example let $F$ send each group to the set of its elements, and let $A$ be a set with two elements. Then the objects are the groups with two marked elements, a first and a second one, which may be equal. The arrows are the homomorphisms that send the first to the first and the second to the second.

::drills arrows

:::atom cat.universal.initial | The best one is the first one
$X$ with $u : A \to F(X)$ is a universal arrow from $A$ to $F$ exactly if $(X, u)$ is an initial object of the category of solutions.

Moreover, the initial objects of any category are universal arrows, for a suitable functor.
:::

For the first sentence one has only to read both definitions. For each $(B, f)$ there is exactly one $h : X \to B$ with $F(h) \circ u = f$: this is what both say. For the second one take the functor from $\mathcal D$ to the category with one object and one arrow. Then there is nothing to solve, every object is a solution, and every arrow of $\mathcal D$ is an arrow between solutions.

So all proofs that a best solution is unique, up to exactly one isomorphism, are one proof.

:::atom cat.quotients.initial-iso | Written once
From one initial object of a category to another there is exactly one arrow, and it is an isomorphism.
:::

You know the proof already. Put "arrow" into the hole.

One small thing remains. This gives an isomorphism in the category of *solutions*. What is that?

:::pause
Let $k : (X, u) \to (Y, v)$ be an arrow of the category of solutions, and let $k : X \to Y$ have an inverse in $\mathcal D$. Is $k^{-1}$ an arrow of the category of solutions?
+++
Yes. From $F(k) \circ u = v$ it follows that $F(k^{-1}) \circ v = F(k^{-1}) \circ F(k) \circ u = u$. Conversely, an inverse among the solutions is also an inverse in $\mathcal D$. So an isomorphism between two solutions is an isomorphism between their objects that respects the arrows from $A$.
:::

## Which category is it?

Now a new construction needs no new proof of uniqueness. One names the category in which it is initial. But one has to say exactly what the arrows are.

:::pause
Take the groups with one marked element as objects, but as arrows *all* homomorphisms, whether they respect the marks or not. Is $\mathbb{Z}$ with $1$ initial there?
+++
No. To the group $\mathbb{Z}/2$, with any mark, there are two homomorphisms from $\mathbb{Z}$. The arrows must respect the marks, or else the task is forgotten.
:::

Here is an old construction in this light. Let $\sim$ be an equivalence relation on a set $A$. We want to forget the difference between related elements, and nothing else. Which are the solutions? The maps $f : A \to B$ with $f(a) = f(b)$ whenever $a \sim b$. And an arrow from $f : A \to B$ to $f' : A \to B'$ is a map $h : B \to B'$ with $h \circ f = f'$.

:::atom cat.quotients.class-law | The set of classes
Among the maps from $A$ that agree on related elements the map $a \mapsto [a]$ to the set of the classes is initial.
:::

The map $a \mapsto [a]$ is a solution, since related elements have the same class. An $f$ that agrees on related elements gives each class one value, and so there is a map $h$ with $h([a]) = f(a)$. There is only one, because every class is the class of some $a$.

::drills classes

## The last one

If one turns all arrows round, an initial object becomes a terminal one. So terminal objects are unique in the same way, and by the same proof.

Let $X$ and $Y$ be any two objects of a category $\mathcal D$, and let us look for their product. Take as objects all triples of an object $B$ and two arrows $f : B \to X$ and $g : B \to Y$. An arrow from $(B, f, g)$ to $(B', f', g')$ is an arrow $h : B \to B'$ with $f' \circ h = f$ and $g' \circ h = g$. What is a terminal object here? It is an object $P$ with two arrows $p : P \to X$ and $q : P \to Y$, such that for all $B$ and all $f : B \to X$ and $g : B \to Y$ there is exactly one $h : B \to P$ with $p \circ h = f$ and $q \circ h = g$. *This is a product of $X$ and $Y$.*

In an order all this becomes smaller still. Take the positive integers, with one arrow $a \to b$ if $a$ divides $b$, and none otherwise. The triples are then the common divisors of $x$ and $y$, and the terminal one is the greatest common divisor $d$. It is not only the largest of them. All the others divide it, since $d = mx + ny$ for some integers $m$ and $n$.

::drills ends

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Make the solutions of a task into the objects of a category. The arrows are the maps that turn one solution into another.
- A best solution, if there is one, is an initial object. If the arrows of the task go the other way, it is a terminal one.
- That it is unique up to exactly one isomorphism is proved once, for initial objects. That there is one must be shown each time.
- For a new construction one has to say what the solutions are, and what the arrows between them are.
:::

## Problems

:::write kernel proof | The kernel, seen through maps
Let $f : H \to K$ be a homomorphism of groups. Its [kernel](/read/dev.grp.homs.kernel.which-subgroups) is the subgroup $N$ of all $x$ in $H$ with $f(x) = e$. Describe a category of homomorphisms to $H$ in which the inclusion $i : N \to H$ of the kernel is terminal, and prove it. What follows for a group $M$ with a homomorphism $j : M \to H$ that has the same property?
+++ hint
What is special about $f \circ i$? Which other homomorphisms to $H$ have this in common with $i$?
+++
The objects are the homomorphisms $g : B \to H$ from any group $B$, for which $f \circ g$ is the trivial homomorphism, the one that sends everything to the neutral element. An arrow from $g : B \to H$ to $g' : B' \to H$ is a homomorphism $h : B \to B'$ with $g' \circ h = g$.

The inclusion $i$ is an object. It is terminal. For if $g : B \to H$ is an object, then $f(g(b)) = e$ for all $b$, so $g(b)$ lies in $N$. Hence $h(b) = g(b)$ is a homomorphism from $B$ to $N$ with $i \circ h = g$. It is the only one, because $i$ is injective.

If $j : M \to H$ is terminal too, there is exactly one isomorphism $k : M \to N$ with $i \circ k = j$. So $j$ is injective, and its image is $N$. So the property determines $M$ up to isomorphism, and as a part of $H$ it determines the kernel completely.
:::

:::write chain proof | One best solution after another
Let $H$ be a group. First take [the best commutative group](/read/dev.cat.universal.unique.whole-euros): a commutative group $H^{\mathrm{ab}}$ with a homomorphism $\pi : H \to H^{\mathrm{ab}}$, such that every homomorphism from $H$ to a commutative group is $h \circ \pi$ for exactly one $h$. Then divide $H^{\mathrm{ab}}$ by the subgroup of all $x^2$. (In a commutative group $x^2 y^2 = (xy)^2$.) Let $q$ be the projection onto this quotient.

Show that $q \circ \pi$ is the best solution of a single task for $H$, and name the category. Could one also begin with the squares, and divide $H$ by the subgroup that all $x^2$ generate?
+++ hint
In a group in which $x^2 = e$ for all $x$, any two elements commute: $xy = (xy)^{-1} = y^{-1} x^{-1} = yx$.
+++ hint
Which homomorphisms from $H^{\mathrm{ab}}$ are $q$, followed by another one?
+++
The task is: a homomorphism from $H$ to a group in which $x^2 = e$ for all $x$. The solutions are the objects of the category, and the arrows are the homomorphisms between these groups that respect the homomorphisms from $H$.

$q \circ \pi$ is a solution, since in the last group every $x^2$ has become neutral. Let $f : H \to B$ be any solution. By the hint $B$ is commutative. So $f = h \circ \pi$ for exactly one $h : H^{\mathrm{ab}} \to B$. This $h$ sends each $x^2$ to $h(x)^2 = e$, so $h = h' \circ q$ for exactly one $h'$. Together $f = h' \circ q \circ \pi$. And there is only one such $h'$. For $h' \circ q$ is the only homomorphism from $H^{\mathrm{ab}}$ that gives $f$, and $q$ is surjective.

One can also begin with the squares. The subgroup that all $x^2$ generate is normal, since $g x^2 g^{-1} = (g x g^{-1})^2$. In the quotient every square is neutral. And each solution $f : H \to B$ sends all $x^2$ to $e$, so it is the projection to this quotient, followed by exactly one homomorphism. So this is a best solution of the same task. By the hint the quotient is already commutative, and nothing is left for the other step to do. Both ways end at initial objects of one category. So between the two results there is exactly one isomorphism that respects the homomorphisms from $H$, and one need not calculate it.
:::
