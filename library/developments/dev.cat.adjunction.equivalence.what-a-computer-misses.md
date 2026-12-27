---
id: dev.cat.adjunction.equivalence.what-a-computer-misses
title: When are two categories the same?
status: draft
commission: the reading "when-categories-same" of the inquiry "same-everywhere" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.adjunction.equivalence.what-a-computer-misses/checks/
mathematics: dev.cat.adjunction.equivalence.what-a-computer-misses/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

There are very many real vector spaces of finite dimension. The polynomials of degree at most $2$ form one, the arrows in the plane form one, and so do the solutions of a system of linear equations with zeros on the right. For the dimension $3$ alone there are more of them than [fit into any set][^large].

A computer knows nothing of all this. It knows the numbers $0, 1, 2, 3, \dots$, and tables. For it a map from $n$ to $m$ is a table of real numbers with $m$ rows and $n$ columns, and to do one map after another is to multiply the tables.

On the one side a sea, on the other a list. And yet in a course on linear algebra one passes from one to the other and back all the time. What does the computer miss?

[^large]: For each set $M$ one can take the triples of real numbers and attach the label $M$ to each of them. This is a vector space of dimension $3$, and different sets give different spaces. There is no set of all sets.

:::write misses line
What do you think? Is there a true sentence about vector spaces and linear maps that is false for the numbers and the tables?
:::

## Not the same number of things

Both sides are categories. Call the first one $\mathcal V$, with the linear maps as arrows, and the second one $\mathcal M$, with the tables. There is a [functor][^functor] $F : \mathcal M \to \mathcal V$. It sends the number $n$ to the space $\mathbb{R}^n$ and a table to the linear map that it describes.

[^functor]: It sends objects to objects and arrows to arrows, and keeps identities and composites. [More about it](/read/dev.cat.natural.preserves.through-and-back).

One could call two categories the same if there is a functor that matches the objects one to one, and the arrows too. But this is not true here. In $\mathcal M$ two different numbers are never isomorphic, since a table that can be undone has as many rows as columns. In $\mathcal V$ there are many different spaces of dimension $3$, and all of them are isomorphic.

And should it be true? Whether there are one or a thousand copies of the same thing is not what we want to know. So let us not ask that the way there and back leads to the *same* object. It is enough if it leads to an isomorphic one. But the isomorphisms have to [fit together][^natural].

:::atom cat.bidual.equivalence | Equivalence
Two categories $\mathcal C$ and $\mathcal D$ are *equivalent* if there are functors $F : \mathcal C \to \mathcal D$ and $G : \mathcal D \to \mathcal C$ and natural isomorphisms

$$G \circ F \cong 1_{\mathcal C} , \qquad F \circ G \cong 1_{\mathcal D} .$$

Then $F$ is called an *equivalence*.
:::

[^natural]: A *natural isomorphism* between functors $S$ and $T$ gives an isomorphism $\alpha_X : S(X) \to T(X)$ for each object, with $T(f) \circ \alpha_X = \alpha_Y \circ S(f)$ for each arrow $f : X \to Y$. [More about it](/read/dev.cat.natural.power-maps.a-rule-for-everyone).

:::aloud
$G \circ F \cong 1_{\mathcal C}$ | G after F is isomorphic to the identity of C
:::

A small example shows how far this can go. Let $\mathcal I$ have two objects, and from each object to each object exactly one arrow. Let $\mathcal E$ have a single object and a single arrow.

:::atom cat.adjunction.false-isomorphic | Is an equivalence a matching of the objects?
*"If two categories are equivalent, there is a functor between them that matches the objects one to one, and the arrows too."*

This is false. $\mathcal I$ and $\mathcal E$ are equivalent, but they do not have equally many objects.
:::

Send the object of $\mathcal E$ to one of the two objects of $\mathcal I$, and send everything in $\mathcal I$ to the only object of $\mathcal E$. In $\mathcal I$ the way there and back moves one of the objects to the other. But the two are isomorphic, and since there is only one arrow in each place, all equations hold.

## A test with one functor

To find a functor $G$ back is hard work. Fortunately one can see from $F$ alone whether there is one.

:::atom cat.adjunction.equivalence | Three properties
A functor $F : \mathcal C \to \mathcal D$ is an equivalence exactly if

- it is *faithful*: for all $A$ and $A'$, different arrows from $A$ to $A'$ become different arrows,
- it is *full*: for all $A$ and $A'$, every arrow from $F(A)$ to $F(A')$ comes from an arrow from $A$ to $A'$,
- it *reaches everything up to isomorphism*: every object of $\mathcal D$ is isomorphic to some $F(A)$.
:::

An equivalence has the three properties. $B$ is isomorphic to $F(G(B))$, so everything is reached. If $F(f) = F(f')$, then $G(F(f)) = G(F(f'))$, and because $G \circ F \cong 1$ this gives $f = f'$. So $F$ is faithful, and for the same reason $G$ is. [With this one shows that $F$ is full][^full].

The other direction is the interesting one. How does one find the way back?

Choose for each object $B$ of $\mathcal D$ an object $G(B)$ of $\mathcal C$ and an isomorphism $t_B : F(G(B)) \to B$. The third property says that for each $B$ there is such a pair. That one can [choose for all $B$ at once][^choice] is an axiom. Now let $g : B \to B'$ be an arrow. It has to become an arrow from $G(B)$ to $G(B')$. Go round:

$$F(G(B)) \xrightarrow{\ t_B\ } B \xrightarrow{\ g\ } B' \xrightarrow{\ t_{B'}^{-1}\ } F(G(B')) .$$

Since $F$ is full and faithful, this arrow is $F(h)$ for exactly one $h$. Let $G(g)$ be this $h$. "Exactly one" makes $G$ a functor, and the way in which $G(g)$ was found says that the $t_B$ are natural.

[^full]: Let $k : F(A) \to F(A')$. Since $G \circ F \cong 1$, there is $f : A \to A'$ with $G(F(f)) = G(k)$: carry $G(k)$ along the isomorphisms $G(F(A)) \cong A$ and $G(F(A')) \cong A'$. Since $G$ is faithful, $F(f) = k$.

[^choice]: The axiom of choice. For $\mathcal V$ one needs it even for a collection that is no set.

:::pause
What about $G(F(A))$? How does one find an isomorphism from it to $A$?
+++
For $B = F(A)$ we have chosen an isomorphism $t_B : F(G(F(A))) \to F(A)$. Since $F$ is full and faithful, it comes from exactly one arrow $G(F(A)) \to A$. The inverse of $t_B$ comes from an arrow too, and the two undo each other, because their images do.

Call it $s_A$. Is it natural? For $f : A \to A'$ compare $s_{A'} \circ G(F(f))$ with $f \circ s_A$. Under $F$ they become the two ways round the square of $t$ for the arrow $F(f)$. These are equal, and $F$ is faithful.
:::

:::atom cat.adjunction.eg-matrices | Tables and spaces
The functor $F : \mathcal M \to \mathcal V$, from the numbers and the tables to the real vector spaces of finite dimension, is an equivalence.
:::

[Every linear map from $\mathbb{R}^n$ to $\mathbb{R}^m$ is described by exactly one table](/read/dev.lin.bases.matrix.two-tables). If $n$ or $m$ is $0$, there is one map and one table, without entries. So $F$ is full and faithful. And each space of dimension $n$ is isomorphic to $\mathbb{R}^n$.

To choose $t_B$ is to choose a basis of $B$. So here is the difference. The way from the tables to the spaces needs no choice. The way back needs a basis for each space, and in general none of its bases is marked. But whatever one chooses, one gets an equivalence.

::drills test

## One object of each kind

If copies do not matter, one can leave them out.

:::atom cat.adjunction.skeleton | Skeletons
Keep from each class of isomorphic objects exactly one object, and between the objects that are kept keep all arrows. The [smaller category][^islands] is equivalent to the whole. It is called a *skeleton*.
:::

[^islands]: ![islands]
  Two islands of isomorphic objects, and what is left if one object is kept from each. The red arrow stands for all arrows from the upper island to the lower one. The sign $\simeq$ means "equivalent".

For the inclusion is full and faithful, and every object is isomorphic to one that was kept. To keep one from each class is again a choice, unless, as with the spaces $\mathbb{R}^n$, there is a rule for it. If one keeps the spaces $\mathbb{R}^n$, one gets $\mathcal M$ under another name. For the finite sets keep $\emptyset$, $\{1\}$, $\{1, 2\}$ and so on, [with all maps between them](/read/dev.cat.product-examples.slice.twelve-places).

The most drastic case is a groupoid, a category in which every arrow is an isomorphism, if there is an arrow between any two objects. Then *all* objects are copies of each other.

:::atom cat.natural.connected-groupoid | A group with many names
In a groupoid in which there is an arrow between any two objects let $a$ be an object. The group of the arrows from $a$ to $a$, as a category with one object, is equivalent to the whole groupoid.
:::

[We have seen this before](/read/dev.cat.maps.isomorphisms-torsor.which-does-nothing), without the word. To go back one has to choose an arrow from $a$ to every object $x$. So such a groupoid, if it has an object at all, is a group, and many names for its one object.

::drills skeleton

::live cat-adjunction/islands

## What the computer knows

Now to the question from the beginning. What is the same on both sides of an equivalence?

:::atom cat.natural.equivalence-keeps | What can be carried over
Let $F : \mathcal C \to \mathcal D$ be an equivalence, let $A$ and $B$ be objects of $\mathcal C$, and let $f$ be an arrow of $\mathcal C$.

- $A$ and $B$ are isomorphic exactly if $F(A)$ and $F(B)$ are.
- $f$ can be [cancelled on the left][^cancelled] exactly if $F(f)$ can. The same holds on the right.
- $A$ is [initial][^initial] exactly if $F(A)$ is, and the same holds for terminal.
:::

[^cancelled]: From $f \circ g = f \circ h$ always follows $g = h$. On the right: from $g \circ f = h \circ f$ always follows $g = h$. [More about it](/read/dev.cat.cancel.iso-criteria.what-decides)

[^initial]: An object is *initial* if exactly one arrow leads from it to each object. It is *terminal* if exactly one arrow leads from each object to it. [More about them](/read/dev.cat.quotients.initial-iso.counting-through-everything)

Let us look at the last line. Let $A$ be initial, and let $Y$ be any object on the other side. It is isomorphic to some $F(X)$. From $F(A)$ to $F(X)$ there are as many arrows as from $A$ to $X$, so exactly one. So there is also exactly one from $F(A)$ to $Y$. Conversely, if $F(A)$ is initial, there is exactly one arrow from $F(A)$ to $F(X)$ for each $X$, and so exactly one from $A$ to $X$.

The same method works for each sentence of the following kind. It speaks of objects, of arrows between them, and of composites. It asks whether two arrows are equal only if both go from the same object to the same object. And it never asks whether two *objects* are equal. Let us call this a sentence *about arrows*. We do not prove here that all of them can be carried over, but in each case one can do it as above.

::drills carried

So what does the computer miss? "There are two different spaces that are isomorphic" is true in the sea and false in the list. But this sentence asks if objects are different. Whether a sentence about arrows, in this sense, is true, the computer knows.

## In the mirror

This gives a way to show that two categories are *not* equivalent. Find a sentence about arrows, in this sense, that is true on one side and false on the other. "Any two arrows are equal" is no such sentence, because it compares arrows between different objects. It is true in $\mathcal E$ and false in $\mathcal I$.

If one turns all arrows of a category $\mathcal C$ round, one gets [its mirror image](/atom/cat.square.opposite), written $\mathcal C^{\mathrm{op}}$. An arrow from $A$ to $B$ there is an arrow from $B$ to $A$ in $\mathcal C$, and composites are taken in the other order.

:::aloud
$\mathcal C^{\mathrm{op}}$ | C op
:::

For the tables the mirror shows nothing new. If one exchanges the rows and the columns, a table from $n$ to $m$ becomes one from $m$ to $n$. A product becomes a product in the other order, $(ST)^{\mathsf T} = T^{\mathsf T} S^{\mathsf T}$. So $\mathcal M$ is equivalent to $\mathcal M^{\mathrm{op}}$. One can do one equivalence after another, and so $\mathcal V$ is equivalent to $\mathcal V^{\mathrm{op}}$ too.

:::atom cat.natural.false-opposite | Is every category like its mirror image?
*"Every theorem about categories has a mirror image. So every category is equivalent to its mirror image."*

This is false. The category of sets is not equivalent to its mirror image.
:::

What is true of *all* categories is true in the mirror as well. But a sentence that is true in one category may be false in its mirror image.

:::write mirror proof | Sets in the mirror
Consider this sentence: *every arrow that ends at an initial object is an isomorphism.* Is it true for the sets? Is it true for the sets in the mirror? Prove with it that the sets are not equivalent to their mirror image.
+++ hint
An initial object in the mirror is a terminal object in the category itself.
+++
Among the sets only the empty set is initial. A map $X \to \emptyset$ exists only if $X$ is empty, and then it is the identity. So the sentence is true.

In the mirror the initial objects are the terminal objects of the sets, that is, the sets with one element. An arrow that ends there in the mirror is a map from a set $T$ with one element to some set $X$. If $X$ has two elements, this is no isomorphism. So the sentence is false.

An equivalence would carry the sentence over. For let $F$ be one, and let the sentence be true on the first side. Let $u : Y \to J$ end at an initial object on the second side. $Y$ is isomorphic to some $F(X)$, and $J$ to some $F(A)$. Composing $u$ with isomorphisms does not change whether it is one. So we may suppose that $u : F(X) \to F(A)$. Then $A$ is initial, $u = F(k)$ for some $k : X \to A$, and $k$ is an isomorphism. So $u$ is one too. Hence the sets are not equivalent to their mirror image.
:::

::drills mirror

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two categories are equivalent if one can go there and back, and arrives, in a natural way, at something isomorphic.
- One functor is enough for the test: full, faithful, and everything is reached up to isomorphism. To go back one has to choose, in general.
- Copies do not matter. One object of each kind is enough.
- A sentence about arrows, which never asks whether two objects are equal and compares two arrows only if both go from the same object to the same object, is the same on both sides. We have proved this for some sentences, not for all. One such sentence that is true here and false there shows that two categories are not equivalent.
:::

## Problems

:::write partial proof | Maps that are not defined everywhere
A *partial map* from $X$ to $Y$ is a map from a part of $X$ to $Y$. The composite $g \circ f$ is defined at $x$ if $f$ is defined at $x$ and $g$ is defined at $f(x)$. A *pointed set* is a set with a chosen element, and the arrows between pointed sets are the maps that send the chosen element to the chosen one.

Show that the category of sets and partial maps is equivalent to the category of pointed sets. Which sets are initial for partial maps, and which are terminal?
+++ hint
Add a new element to $X$. What could it be good for?
+++
Send $X$ to the set $X_\ast$ that has one more element $\ast$, which is the chosen one. Send a partial map $f$ to the map $f_\ast$ that has the value $f(x)$ where $f$ is defined, and the value $\ast$ everywhere else. This is a functor. The identity of $X$ becomes the identity of $X_\ast$, and $(g \circ f)_\ast$ and $g_\ast \circ f_\ast$ both have the value $g(f(x))$ where this is defined, and $\ast$ elsewhere.

It is full and faithful. A map $h : X_\ast \to Y_\ast$ with $h(\ast) = \ast$ is $f_\ast$ for exactly one $f$, namely the one that is defined where $h(x) \ne \ast$ and has the value $h(x)$ there. And each pointed set is isomorphic to some $X_\ast$: let $X$ be the set without its chosen element, and send this element to $\ast$.

Among the pointed sets those with a single element are initial and also terminal, and no others are. So for partial maps the empty set is initial and terminal, and no other set is either. "Not defined" is just one more value.
:::

:::write conjugation proof | When are two homomorphisms the same?
Let $f, f' : G \to H$ be homomorphisms of groups, read as functors between categories with one object. What is a natural isomorphism from $f$ to $f'$?
+++ hint
There is one object, so there is one component. In which group does it lie?
+++
The only component is an arrow of $H$, so it is an element $c$ of $H$. Every element of $H$ is an isomorphism. The square for $g$ in $G$ says $f'(g)\,c = c\,f(g)$, that is, $f'(g) = c\, f(g)\, c^{-1}$ for all $g$.

So two homomorphisms are naturally isomorphic exactly if they differ by conjugation with one element of $H$. If $H$ is commutative, this means that they are equal.
:::
