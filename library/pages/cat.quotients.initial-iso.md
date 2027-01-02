---
id: cat.quotients.initial-iso
status: draft
reading:
  - id: dev.cat.quotients.initial-iso.counting-through-everything
    says: What one knows of a thing if one knows only that it has exactly one arrow to everything.
  - id: dev.cat.universal.unique.whole-euros
    says: What makes a solution the best one, and in what sense it is the only one.
  - id: dev.cat.universal.initial.write-it-once
    says: How one argument serves for products, quotients and free groups at once.
says: |-
  An object $P$ of a category is *initial* if for every object $X$ there is **exactly one** arrow from $P$ to $X$.

  Let $P$ and $Q$ be initial objects of a category. Then there is exactly one arrow from $P$ to $Q$, and it is an isomorphism.
needs: 'A *category* has objects, and arrows between them that can be composed: $v \circ u$ is first $u$, then $v$. Each object $X$ has an
  arrow $1_X$ that changes nothing. An *isomorphism* is an arrow $u : P \to Q$ for which there is $v : Q \to P$ with $v \circ u = 1_P$ and
  $u \circ v = 1_Q$. If this is new, read “set” for object and “map” for arrow.'
techniques:
  - atom: tech.universal-property-uniqueness
    name: Go there and back
    says: 'To show that two arrows from $P$ to the same object are equal, it is enough that $P$ is initial. Use it for the way
      there and back and for the arrow that changes nothing.'
  - name: Put the data into the object
    says: 'If a property speaks of a thing *with* something, a group with an element or a set with two maps, take the thing together with
      these data as one object. Often the property then says that this object is initial, or, with all arrows turned round, terminal.'
  - name: Never check that it is one to one
    says: 'If two constructions have the same universal property, the only arrow between them that respects the data is an isomorphism. One need not
      look at a single element.'
neighbours:
  same:
    items:
      - atom: cat.universal.initial
        name: Universal arrows
        says: 'A best solution of a problem is an initial object among all solutions. So the theorem holds for each of them.'
  stronger:
    items:
      - atom: cat.maps.isomorphisms-torsor
        name: The isomorphisms between two objects
        says: 'If there is one at all, there are exactly as many as ways to map $P$ to itself by an isomorphism. For an initial object that is one.'
  weaker:
    items:
      - atom: cat.products.comparison
        name: Two products of the same factors
        says: 'Exactly one isomorphism respects the projections. Here the arrows are turned round: a product is terminal.'
      - atom: cat.recursion.nno
        name: The counting numbers
        says: 'Among the things with a start and a step they are initial. So they are determined without a word about what a number is.'
  confused:
    items:
      - atom: cat.universal.false-rigid
        name: The object has no symmetry
        says: 'False, if one forgets the data. The group $\mathbb{Z}$ has the symmetry $n \mapsto -n$. It moves the element $1$, which belongs to the
          data.'
      - name: '$P$ and $Q$ are isomorphic'
        says: 'This says less. Two sets with three elements are isomorphic in six ways, and none of them is better than the others.'
      - name: Every kind of thing has an initial object
        says: 'False. There is no [free field](/atom/cat.universal.false-free-field) on one element, and not even an initial field, since no field has an arrow both to a field in which $1 + 1 = 0$ and to one in which $1 + 1 + 1 = 0$.'
  next:
    items:
      - atom: cat.limits.limit
        name: Limits
        says: 'Products and solution sets of equations under one definition. Each is terminal among its competitors, and so unique in the
          sense of this page.'
      - atom: cat.adjoint.unit-counit
        name: Adjunctions
        says: 'When there is a best solution for each object. Then these fit together by themselves.'
      - atom: cat.yoneda.core
        name: Yoneda’s lemma
        says: 'It follows from it that the arrows out of an object, with their composition, determine the object. If those out of $A$ and
          out of $B$ correspond in this way, exactly one isomorphism gives the correspondence.'
---

## Are your numbers the same as mine?

:::note
![two-counts]
*Two ways to count.* The first goes to the first and the next to the next. Nothing is left to decide.
:::

I count *zero, one, two, three*. You count *zero, uno, due, tre*. Do we have the same numbers?

They are not the same words. But there is a translation, and nobody has to agree on it first. The first goes to the first. What comes next goes to what comes next. So *one* must go to *uno*, *two* to *due*, and so on for ever.

Now I have three apples, and you have three pears. Here too one can match them. But there are six ways to do it, and none is better than the others. Before we can say “the pear that belongs to this apple”, somebody has to choose.

The numbers and the fruit differ in one point. One often reads that something is *unique up to isomorphism*. That is said of both. For the numbers more is true: they are unique up to **one** isomorphism. That is why one can say *the* number three, whatever words are used, and not *the* first apple.

Where does this come from? Let a *system* be a set $X$ with a first element $x_0$ and a map $s$ from $X$ to $X$, the step. An arrow to a second system, with the step $t$, is a map $f$ that sends the first to the first and the next to the next: $f(s(x)) = t(f(x))$. From the counting numbers there is exactly one arrow to every system. For $0$ must go to the first element, and as soon as one knows where $n$ goes, $n + 1$ must go one step further. So $n$ goes to where one is after $n$ steps. That is all one needs to know.

| The objects, and the arrows | An initial object | The only arrow from it |
| --- | --- | --- |
| systems, as above | $0, 1, 2, \dots$ with the step $n \mapsto n + 1$ | $n \mapsto$ the $n$-th step from the start |
| sets, and maps | the empty set | the empty map |
| groups, and homomorphisms | the group with one element | $e \mapsto e$ |
| groups with a chosen element, and homomorphisms that respect it | $\mathbb{Z}$ with the element $1$ | $n \mapsto g^n$ |
| rings with $1$, and homomorphisms with $1 \mapsto 1$ | $\mathbb{Z}$ | $n \mapsto n \cdot 1$ |
| the numbers $1, 2, 3, \dots$, with one arrow from $a$ to $b$ if $a$ divides $b$ | $1$ | the one that is there |
| fields, and homomorphisms with $1 \mapsto 1$ | none | |

Here $g$ is the chosen element, and $n \cdot 1$ is a sum of $n$ ones in the ring, or for negative $n$ the opposite of such a sum.

::drills first

## There and back

:::note
![there-and-back]
*The proof.* Going there and back is an arrow from $P$ to $P$. To stay is another. But there is only one.
:::

:::claim there-and-back | The proof
Let $P$ and $Q$ be initial. Then the only arrow $u : P \to Q$ is an isomorphism, and its inverse is the only arrow $v : Q \to P$.
+++
The composite $v \circ u$ is an arrow from $P$ to $P$. So is $1_P$. As $P$ is initial, there is only one arrow from $P$ to $P$, and so $v \circ u = 1_P$. In the same way $u \circ v$ and $1_Q$ are arrows from $Q$ to $Q$, and so $u \circ v = 1_Q$.
:::

Look at what was used. That there is *at least one* arrow gave $u$ and $v$. That there is *at most one* gave the two equations. And the definition was used for the object itself, at a place where one easily forgets to look: from $P$ to $P$.

The converse holds as well: [every copy of an initial object is initial](/atom/cat.terminal.closed-under-iso). So the initial objects of a category are one object and its copies, or there are none.

:::pause
Let $P$ be initial and let $f : X \to P$ be any arrow. Let $i : P \to X$ be the only arrow. What is $f \circ i$?
+++
It is an arrow from $P$ to $P$, so it is $1_P$. For example, let $f$ be a homomorphism from a ring $X$ to $\mathbb{Z}$, with $1 \mapsto 1$. Then $n \mapsto n \cdot 1 \mapsto n$. So the multiples of $1$ in $X$ are all different, and $X$ contains a copy of $\mathbb{Z}$.
:::

::drills only-way

## What has to be carried along

:::write which-one line
The group $\mathbb{Z}$ has two isomorphisms to itself, $n \mapsto n$ and $n \mapsto -n$. Yet it is in the table above. How do the two go together?
:::

In the table stands $\mathbb{Z}$ *with the element $1$*. An arrow between groups with a chosen element has to send the chosen one to the chosen one. The map $n \mapsto -n$ sends $1$ to $-1$. So it is an isomorphism of groups, and no arrow of this category from $(\mathbb{Z}, 1)$ to itself.

This is how the theorem is meant nearly everywhere. The product of two sets is not only a set. It is a set *with two maps*, the projections. A quotient of a group is not only a group, it is a group *with a map onto it*. If one forgets the maps, there can be other isomorphisms. The one that respects them is the only one.

:::claim chosen-element | As many copies as chosen elements that fit
Let $G$ be a group and $g \in G$. The group $G$ with the chosen element $g$ is initial among the groups with a chosen element exactly when $G$ is infinite and $g$ generates it. For $G = \mathbb{Z}$ this is so for $g = 1$ and $g = -1$, and the only arrow from $(\mathbb{Z}, 1)$ to $(\mathbb{Z}, -1)$ is $n \mapsto -n$.
+++
$(\mathbb{Z}, 1)$ is initial: a homomorphism with $1 \mapsto h$ must send $n$ to $h^n$, and this is a homomorphism. So by the theorem, and since copies of initial objects are initial, $(G, g)$ is initial exactly when $n \mapsto g^n$ is an isomorphism from $\mathbb{Z}$ to $G$. It is onto exactly when $g$ generates $G$. If it is one to one, $G$ is infinite. If it is onto and not one to one, then $g^k = e$ for some $k > 0$, and $G$ has at most $k$ elements. And in $\mathbb{Z}$ only $1$ and $-1$ generate.
:::

So the symmetry $n \mapsto -n$ has not disappeared. It is the only isomorphism between two *different* initial objects with the same group.

| What if one asks … | What one gets |
| --- | --- |
| only for *at least one* arrow from $P$ to each object | Too little. Among the *non-empty* sets every object has an arrow to every object. But they are not all copies of each other. |
| only for *at most one* arrow from $P$ to each object | Too little. From the field with $2$ elements there is at most one homomorphism to any field, and the same holds for the field with $3$ elements. But there is no arrow between these two. |
| that the only arrow from $P$ to $P$ is $1_P$ | Too little. The field $\mathbb{Q}$ has this property among the rings with $1$. But it has no arrow to $\mathbb{Z}$, so it is not initial. |
| for exactly one arrow from every object *to* $P$ | The same theorem, with all arrows turned round. Such an object is called *terminal*. Among sets these are the sets with one element. |

::drills data

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write product-by-initial proof | The theorem for products
Let $A$ and $B$ be sets. Take as objects all $(S, a, b)$ with a set $S$ and maps $a : S \to A$, $b : S \to B$. An arrow from $(S, a, b)$ to $(T, c, d)$ is a map $u : S \to T$ with $c \circ u = a$ and $d \circ u = b$. Show that the set of pairs $A \times B$, with its two projections, is terminal. What does the theorem say about it?
+++ hint
Where must $u$ send an element $s$ of $S$?
+++
Let $u : S \to A \times B$ be an arrow and $s \in S$. The first entry of $u(s)$ must be $a(s)$ and the second $b(s)$. So $u(s) = (a(s), b(s))$, and there is at most one arrow. And this map is an arrow: followed by the first projection it gives $a$, followed by the second $b$.

The theorem, with all arrows turned round, says: if $(T, c, d)$ is terminal as well, there is exactly one map $u : T \to A \times B$ that respects the maps to $A$ and $B$, and it is a bijection. It is $t \mapsto (c(t), d(t))$. As a set alone, $A \times B$ can have many more bijections to $T$.
:::

For the next problem: a *pointed set* is a set with a chosen element, and a pointed map sends the chosen element to the chosen element. An arrow $m$ is *monic* if $m \circ f = m \circ g$ implies $f = g$.

::problem x.cat.terminal.arrows-to-initial
