---
id: dev.logic.objects.universes.bound-into-itself
title: Is there a type of all types?
status: draft
commission: the reading "universes" of the inquiry "proof-objects" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.objects.universes.bound-into-itself/checks/
mathematics: dev.logic.objects.universes.bound-into-itself/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A catalogue lists books. It may also list other catalogues, for they are books too. May it list itself? Nothing is easier. One prints its own title on one of its pages.

Now somebody wants to be thorough. They want a catalogue in which the books are not just named, but *bound in*: each book that it speaks of is really there, between its covers. May such a catalogue contain itself?

:::write guess line
Can a book be bound into itself? Say in one sentence why, or why not.
:::

One would have to finish it before one could bind it in, and to bind it in before it is finished. So it does not work, one thinks. But in mathematics "before" and "finished" are only pictures, and one has to look closely at what they stand for. We shall do this, and it will decide a question that has been waiting for some time.

## What one would like to have

[To prove that $0 \ne 1$](/read/dev.logic.objects.constructors.a-world-of-points) we needed a type whose elements are types. We used it without saying what it is. Let us say more exactly what it is to be able to do.

:::atom logic.typed.universes | A type whose elements are types
A *universe* is a type $\mathsf{U}$ whose elements stand for types: for each $a : \mathsf{U}$ there is a type $\operatorname{El}(a)$. It is to be closed under the ways of forming types. If $a$ stands for $A$, and for each $x : A$ some $b(x) : \mathsf{U}$ stands for $B(x)$, then there are elements of $\mathsf{U}$ that stand for
$$\prod_{x : A} B(x), \qquad \sum_{x : A} B(x), \qquad x = y \; \text{ for } x, y : A .$$
And there are elements for $\mathbf{0}$, $\mathbf{1}$, $\mathbf{2}$, $\mathsf{N}$, and for the types of trees that are formed from types in $\mathsf{U}$.
:::

One may think of $a$ as a *name*, and of $\operatorname{El}(a)$, "the elements of $a$", as the type with this name. (Functions $A \to B$ and pairs $A \times B$ are the cases of $\prod$ and $\sum$ in which $B(x)$ is always $B$.) Mostly one writes the name and the type in the same way, and so shall we, as long as nothing depends on it.

:::aloud
$\operatorname{El}(a)$ | the elements of a
$a : \mathsf{U}$ | a in U
:::

With a universe, two things become possible. A family over $A$ of types in $\mathsf{U}$ is now simply a function $A \to \mathsf{U}$, and one can define it by recursion. And one can speak of *all* types in $\mathsf{U}$ at once. What is, for example, an element of
$$\sum_{A : \mathsf{U}} (A \times A \to A) \; ?$$
A type, together with a way to make one element from any two. So this is the type of all types in $\mathsf{U}$ with an operation.

:::pause
What is an element of $\displaystyle\prod_{A : \mathsf{U}} (A \to A)$? Can you name one?
+++
A function that takes a type $A$ in $\mathsf{U}$ and returns a function from $A$ to $A$. One is $\lambda A. \, \lambda x. \, x$: whatever type you bring, I give you the function that does nothing.
:::

This is so useful that one wants to have it for *all* types, once and for ever. And is $\mathsf{U}$ not a type itself? Then it should have a name too. *So let there be an element of $\mathsf{U}$ that stands for $\mathsf{U}$.* A catalogue of all books lists itself. What could be wrong with this?

## Bound in

From $\mathsf{U}$ we make a type of trees. Read "books" if you like. A tree is made by the constructor
$$\operatorname{node}(a, f), \qquad a : \mathsf{U}, \quad f : \operatorname{El}(a) \to T .$$
So one chooses a name $a$, and for each element $e$ of the type with this name one gives a tree $f(e)$ that has been made already. These are [its branches][^book], the books that are bound in. (If $a$ is a name for $\mathbf{0}$, there is nothing to give, and one has a tree without branches. So one can begin.) The type of all these trees is $T$.

[^book]: ![book]
  A tree with three branches. The root is at the bottom, and the branches begin at the three green dots. The first branch has no branches itself, the second has one, and the third two.

When is a tree $x$ a branch of $\operatorname{node}(a, f)$? If there is an $e$ with $f(e) = x$. We write $x \in \operatorname{node}(a, f)$ for this. It is the type
$$ \sum_{e : \operatorname{El}(a)} \bigl( f(e) = x \bigr) .$$

Now to the question about the book in itself. *No tree is one of its own branches.* It looks obvious in the picture. But the picture shows a small tree, and a tree may have infinitely many branches, and these may again have infinitely many.

:::pause
We have [one rule](/read/dev.logic.objects.constructors.a-world-of-points) for proving something about all trees: prove it for $\operatorname{node}(a, f)$, where you may use it for every $f(e)$. Prove $\neg (y \in y)$ for all trees $y$.
+++
Let $y = \operatorname{node}(a, f)$. We may use that no $f(e)$ is a branch of itself. Suppose that $y \in y$. This means that there is an $e$ with $f(e) = y$. But $f(e)$ is not a branch of itself, and since equals may be put for equals, $y$ is not a branch of itself. This contradicts what we have supposed.
:::

This is what "before" and "finished" stand for: *whoever wants to show something about all trees may assume it, at each tree, for its branches.* In sets one has the same with $\in$, if one builds sets only from sets that are there already.

::drills branches

## The book of all books

Now let us be thorough. We bind all books together into one.

For this we need a node with a branch for *every* tree. So we need a name $t$ in $\mathsf{U}$ for the type $T$ of all trees. Is there one?

:::atom logic.typed.no-type-of-types | No name for all trees
Let $\mathsf{U}$ be a type with a type $\operatorname{El}(a)$ for each $a : \mathsf{U}$, and let $T$ be the type of the trees $\operatorname{node}(a, f)$ with $a : \mathsf{U}$ and $f : \operatorname{El}(a) \to T$. (Types may be defined by recursion on trees, as we did with $x \in y$.) Suppose that there are $t : \mathsf{U}$ and functions
$$i : \operatorname{El}(t) \to T, \qquad j : T \to \operatorname{El}(t)$$
such that $i(j \, x) = x$ for all $x : T$. Then $\mathbf{0}$ has an element.
:::

(It is not even demanded that $\operatorname{El}(t)$ *is* the type $T$. It is enough that to each tree $x$ belongs an element $j \, x$ of $\operatorname{El}(t)$ from which $i$ gives $x$ back.)

:::pause
Prove it. Which tree do you look at?
+++
At $R = \operatorname{node}(t, i)$, the book of all books. Every tree $x$ is a branch of $R$: take $e = j \, x$, then $i(e) = x$. But $R$ is a tree too. So $R$ is a branch of $R$. And no tree is a branch of itself. This gives an element of $\mathbf{0}$.
:::

::live log-objects/bookbinder

And now the type of all types? Suppose that $\mathsf{U}$ had a name in $\mathsf{U}$. The type $T$ is formed from $\mathsf{U}$ and the types $\operatorname{El}(a)$, which would all have names, and $\mathsf{U}$ is closed under forming types of trees. So $T$ would have a name in $\mathsf{U}$, too. This is impossible. *There is no type of all types. Every universe leaves out at least itself.*

### Who does not belong to himself

You will have been reminded of something. [The barber](/read/dev.logic.sentences.rules.every-number-is-zero) shaves exactly those who do not shave themselves, and so he can neither shave himself nor leave it. And [the forbidden type $D$](/read/dev.logic.objects.constructors.a-world-of-points) had an element that was at the same time a function, and that was fed with itself. Bertrand Russell asked for the set of all sets that do not belong to themselves. Here nobody has said a word about "those who do not". Are these different ideas?

:::pause
Which trees would be collected in Russell's book, the one in which exactly those trees are bound that are not bound into themselves?
+++
All of them! We have shown that no tree is a branch of itself. So the same books are bound into Russell's book and into the book of all books.
:::

So it is the same thought in two parts. Russell asks: *does the collection of all that do not belong to themselves belong to itself?* If it does, it is not one of those that it collects. If it does not, it is one of them. The proof with trees first shows that nothing belongs to itself, and then that the whole would have to. (The thought goes back to [Dmitry Mirimanoff](https://doi.org/10.5169/seals-17315), 1917, who collected all sets from which one cannot go down for ever from element to element.) In the first form one sees more quickly *that* something is wrong. In the second one sees *what*: the whole is not finished as long as it is to be one of its own parts.

## A staircase

If a universe leaves out itself, one assumes a larger one in which it lies. Then a larger one again:
$$\mathsf{U}_0 : \mathsf{U}_1, \qquad \mathsf{U}_1 : \mathsf{U}_2, \qquad \mathsf{U}_2 : \mathsf{U}_3, \qquad \dots$$
And every type in $\mathsf{U}_i$ is also in $\mathsf{U}_{i+1}$.

The rule for finding one's place is simple. $\mathbf{0}$, $\mathbf{1}$, $\mathbf{2}$ and $\mathsf{N}$ lie on the lowest step, the step $0$. The type $\mathsf{U}_i$ lies on the step $i + 1$. And a type that is formed from others lies on every step on which these others lie.

:::pause
On which step does $\displaystyle\sum_{A : \mathsf{U}_0} (A \times A \to A)$ lie, the type of all types in $\mathsf{U}_0$ with an operation? May one take this type itself for $A$?
+++
It is formed from $\mathsf{U}_0$, which lies in $\mathsf{U}_1$, and from the types $A \times A \to A$, which lie in $\mathsf{U}_0$ and so also in $\mathsf{U}_1$. Hence it lies in $\mathsf{U}_1$. For $A$ one may take only types in $\mathsf{U}_0$, and the rules do not give us this type there. *Whoever speaks about all things on one step stands at least one step higher.*
:::

In other parts of mathematics one meets the same staircase with two steps, "small" and "large". The collection of all groups is not a group, and not a set either. Like the collection of all sets, it is too large for that.

(Must it be trees? From [a theorem of Jean-Yves Girard of 1972](https://www.cs.cmu.edu/~kw/scans/hurkens95tlca.pdf) it follows that a type of types that contains itself and $\mathbf{0}$ is impossible already if one can form only the types of functions $\prod$ in it. The proof gives an element of every type in it, so also one of $\mathbf{0}$, and it is much longer. We only quote this.)

::drills steps

:::recall guess
A tree cannot be one of its own branches, as one proves by the rule for trees. A list of names may contain its own name. But as soon as there is a name for the type of all trees, one can make the tree of all trees, and it would be bound into itself.
:::

:::write whole-proof proof | Tell it again
Without looking back. Let $\mathsf{U}$ be a type whose elements $a$ are names of types $\operatorname{El}(a)$, and $T$ the type of the trees $\operatorname{node}(a, f)$ with $f : \operatorname{El}(a) \to T$.

1. Say what it means that $x$ is a branch of $\operatorname{node}(a, f)$, and show that no tree is a branch of itself.
2. Suppose that $t : \mathsf{U}$ is a name of $T$. Derive a contradiction.
3. Why does it follow that a universe has no name for itself?
+++ hint
In the first part you may use the claim for every $f(e)$.
+++
1. There is an $e : \operatorname{El}(a)$ with $f(e) = x$. Let $y = \operatorname{node}(a, f)$, and assume the claim for all $f(e)$. If $y$ were a branch of $y$, then $f(e) = y$ for some $e$. But $f(e)$ is not a branch of itself, and hence $y$ is not either.

2. Let $R = \operatorname{node}(t, f)$, where $f$ returns each tree as it is. Every tree is a branch of $R$, so also $R$. This contradicts the first part.

3. A universe is closed under forming types of trees. If it had a name for itself, it would also have one for $T$, which is formed from it.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A universe is a type whose elements are names of types. With it families of its types become functions, and one can speak of all its types at once.
- What is made from parts that are there already is not one of its own parts. The proof uses the rule for trees.
- If there were a name for the type of all trees, one could bind them all together, and the result would have to be its own part.
- So no universe has a name for itself. Instead there is a staircase, and what speaks about a whole step lies at least one step higher.
:::

## Problems

:::write more-than-numbers proof | More than there are numbers
The proof can do more than forbid something. In this problem all types are sets.

1. Take for $\mathsf{U}$ names of the finite sets $\{1, \dots, n\}$, one for each $n = 0, 1, 2, \dots$ Then $T$ consists of the trees in which each node has finitely many branches, in a fixed order. Use the proof above to show that there are infinitely many of them. (This can be seen more simply. But see what the proof says.)
2. Take in addition a name for the set $\mathsf{N}$. Now a node may also have a first, a second, a third branch, and so on without end. Show that these trees cannot be numbered: there is no sequence $x_0, x_1, x_2, \dots$ in which every one of them occurs.
3. Perhaps you have seen the proof that the sequences of noughts and ones cannot be numbered either: one changes the $n$-th member of the $n$-th sequence. Which tree takes the place of the changed sequence here?
+++ hint
In the first part: if there were only finitely many trees, one could bind them all together.
+++
1. Suppose that there were only finitely many, $x_1, \dots, x_n$. Then $R = \operatorname{node}(n, f)$ with $f(k) = x_k$ is one of these trees, and each of them is a branch of it, also $R$. But no tree is a branch of itself.

2. Suppose that there were such a sequence. Then $R$, the node with the branches $x_0, x_1, x_2, \dots$, is a tree of this kind, and every one of them is a branch of it, also $R$. This is impossible.

3. The tree $R$. It is made from the whole sequence and is different from each $x_n$, since $x_n$ is a branch of $R$ and not a branch of $x_n$. With sequences one has to be different in the right place from each sequence. Here one only binds everything together.
:::

:::write names-of-families proof | A list of all families
Let $\mathsf{U}$ be a universe and $A$ a type. Somebody claims to have numbered all families over $A$ with the elements of $A$: a function $f : A \to (A \to \mathsf{U})$ such that for each $P : A \to \mathsf{U}$ there is an $a : A$ with $f \, a = P$.

1. Find a $P$ that is not on the list, and derive an element of $\mathbf{0}$.
2. Compare with the barber: who are the people, and what does "shaves" mean?
3. Take $\mathsf{N}$ for $A$, and "property of numbers" for "family over $\mathsf{N}$". Say in words what you have shown.
+++ hint
$f \, a \, a$ is a type. Do the opposite.
+++
1. Let $P(x) = \neg (f \, x \, x)$. (This is in $\mathsf{U}$, since $\mathbf{0}$ is, and types of functions are.) And let $f \, a = P$. Then $f \, a \, a = \neg (f \, a \, a)$. Write $X$ for $f \, a \, a$. By transport there are functions $X \to \neg X$ and $\neg X \to X$. From the first one gets an element of $\neg X$: for $x : X$ feed the function with $x$, and the result with $x$ again. By the second one gets an element of $X$ from it. The two together give an element of $\mathbf{0}$.

2. The people are the elements of $A$. "$a$ shaves $x$" means that $f \, a \, x$ has an element. The barber is an $a$ with $f \, a = P$.

3. However one numbers properties of numbers, there is always one that is not on the list: "the property with the number $n$ does not hold for $n$".
:::
