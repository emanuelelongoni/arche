---
id: dev.logic.objects.univalence.strokes-and-digits
title: What if equivalent types were equal?
status: draft
commission: the reading "univalence" of the inquiry "proof-objects" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.objects.univalence.strokes-and-digits/checks/
mathematics: dev.logic.objects.univalence.strokes-and-digits/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You write numbers with strokes. Five is $|||||$, three is $|||$, and to add two numbers you push their strokes together. So it is plain that ${(a + b) + c} = {a + (b + c)}$. Three rows of strokes are pushed together, and in the end nobody can see which two came first.

A friend writes numbers with noughts and ones, as a computer does, and adds them in columns. They, too, want to know whether the brackets matter, and try it with five, three and six:

$$\begin{aligned} (101 + 11) + 110 &= 1000 + 110 = 1110 , \\ 101 + (11 + 110) &= 101 + 1001 = 1110 . \end{aligned}$$

The result is the same. But on the way everything was different, the numbers between and what had to be carried. Why should it always come out right?

::live log-objects/strokes

"But I have proved it," you say.

:::write guess line
You have proved it for strokes. Does your proof hold for your friend? If yes, which theorem says so? If no, what is left to be done?
:::

"Of course it holds, they are the same numbers!" So one speaks in mathematics all the time. Two groups are isomorphic, and one treats them as one. Two descriptions of a space fit together, and one takes now this one, now the other. It works very well. But is it a theorem, or a habit?

## A dictionary

The two kinds of writing are two types: $A$, the rows of strokes, the empty one included, and $B$, the rows of noughts and ones that have at least one digit and do not begin with a needless $0$. Zero is the empty row in $A$, and $0$ in $B$. The elements look quite different. But there is a dictionary, and it can be read in both directions.

:::atom logic.typed.equivalence | Equivalent, and equal
A function $f : A \to B$ is an *equivalence* if there are functions $g, h : B \to A$ and proofs of
$$g(f \, a) = a \; \text{ for all } a : A, \qquad f(h \, b) = b \; \text{ for all } b : B .$$
$A \simeq B$ is the type of all equivalences with these data. $A$ and $B$ are *equivalent* if it has an element.

*From equal to equivalent.* Let $\mathsf{U}$ be a universe, and $A, B : \mathsf{U}$. To each proof $p : A = B$ belongs an equivalence $\operatorname{eqv}(p) : A \simeq B$. By the rule J it is enough to say which one belongs to $\operatorname{refl}_A$: the function that does nothing. As a function, $\operatorname{eqv}(p)$ is the transport $p_*$ from $A$ to $B$.

*Univalent.* The universe $\mathsf{U}$ is *univalent* if for all $A, B : \mathsf{U}$ this function
$$\operatorname{eqv} : (A = B) \to (A \simeq B)$$
is itself an equivalence.
:::

:::aloud
$A\simeq B$ | A equivalent to B
$\operatorname{eqv}(p)$ | e q v of p
:::

Let us take this one piece at a time. The first piece is the dictionary. (Why two functions $g$ and $h$? They agree anyhow, for $g \, b = g(f(h \, b)) = h \, b$. But if one asks for one function with both properties, there can be several proofs that the same $f$ is an equivalence, and the third piece would go wrong. With two there is essentially one, if functions with the same values are equal. We only quote this.)

The second piece is new. In [a universe](/read/dev.logic.objects.universes.bound-into-itself) types are elements, and so one can write $A = B$ and ask for proofs. Whoever has such a proof has a dictionary for nothing. If $A$ is equal to $B$, one can carry each element of $A$ over to $B$, and back.

And the other way round? You have a dictionary. *Does it give you an equation?* The third piece gives a name to the universes in which the answer is yes in the best way: each dictionary comes from an equation, and from essentially only one. But for a while let us do without.

## By hand

What does the friend want? An addition for their numbers, and the law for it. You can make one for them with the dictionary $f$. To add $b$ and $b'$, translate both into strokes, push the strokes together, and translate the result back:
$$m'(f \, a, f \, a') = f \bigl( m(a, a') \bigr) .$$

Here $m$ is your addition.

:::pause
Show that the brackets do not matter for $m'$, if they do not matter for $m$.
+++
Each element of $B$ is $f \, a$ for some $a$. So take $f \, a$, $f \, a'$ and $f \, a''$.
$$\begin{aligned} m'\bigl( m'(f a, f a'), f a'' \bigr) &= m'\bigl( f(m(a, a')), f a'' \bigr) \\ &= f\bigl( m(m(a, a'), a'') \bigr) \\ &= f\bigl( m(a, m(a', a'')) \bigr) , \end{aligned}$$
and from there one goes back on the other side in the same way.
:::

That was easy. But it was a proof about *one* law. If you prove tomorrow that $a + a'$ and $a' + a$ are the same, it begins again: translate, use, translate back. Then for multiplication, for "divides", for prime numbers. One feels that one is always doing the same thing, and would like to do it once.

(For everything that can be said with formulas about elements it has been done once: [isomorphic structures satisfy the same sentences](/read/dev.logic.sentences.symmetry.which-hand). But here one can also speak about types, and about functions on them, and about proofs.)

## Once for all

Now let the universe be univalent. Then from the dictionary $f$ one gets a proof $p : A = B$, and it is one that knows what it came from: the transport along it is $f$.

:::atom logic.typed.univalence | What a dictionary is worth
Let $\mathsf{U}$ be a univalent universe.

1. For each equivalence between $A, B : \mathsf{U}$, with the function $f : A \to B$, there is a $p : A = B$ with $p_* a = f \, a$ for all $a : A$.
2. Let $m : A \times A \to A$ be an operation. The transport along $p$ carries it to an operation $m'$ on $B$ with $m'(f \, a, f \, a') = f(m(a, a'))$. If the brackets do not matter for $m$, or if the order does not matter, then it is the same for $m'$.
3. If $\mathbf{2}$ is in $\mathsf{U}$, there is a $p : \mathbf{2} = \mathbf{2}$ such that $p = \operatorname{refl}_{\mathbf{2}}$ leads to an element of $\mathbf{0}$.
:::

The first part is what "univalent" says: $\operatorname{eqv}$ is an equivalence, so to $f$ with its data there is a $p$ with $\operatorname{eqv}(p)$ equal to it. And if two equivalences are equal, so are their functions. That of $\operatorname{eqv}(p)$ is $p_*$, and so $p_* a = f \, a$.

:::pause
Prove the second part for every $p : A = B$, with $p_*$ in the place of $f$, first the formula and then the law about the brackets. (You have [one rule](/read/dev.logic.objects.identity.finger-on-the-corner) for equations.)
+++
By the rule J it is enough to look at $\operatorname{refl}_A$. There $B$ is $A$, nothing is carried anywhere, $p_*$ does nothing, and $m'$ is $m$. So the formula says $m(a, a') = m(a, a')$. And the law for $m'$ is the law for $m$.
:::

Compare this with what we did by hand. There we translated, step by step, and each law needed its own calculation. Here *there is nothing to translate*, since one only has to look at $\operatorname{refl}_A$, where both types are the same and nothing moves. And we have not used which law it was! In the place of "the brackets do not matter" there could stand *anything* that can be said about a type with an operation:

> **Theorem.** Let $\mathsf{U}$ be univalent, and let $C(X, m)$ be a type for each $X : \mathsf{U}$ and each operation $m$ on $X$. If $f : A \to B$ is an equivalence, $p$ the equation that belongs to it, and $m$ is carried to $m'$ along $p$, then from an element of $C(A, m)$ one gets one of $C(B, m')$.

The proof is the same line again: look at $\operatorname{refl}_A$. This is the theorem that we asked for at the start. *All* the translating has moved into one place, into the assumption that $\mathsf{U}$ is univalent.

:::pause
And your friend? They do not add by translating into strokes and back. They add in columns. What is left for them to prove?
+++
One single thing: that adding in columns gives the same results as $m'$. In other words, that strokes, pushed together and then translated, give what one gets by translating first and then adding in columns.

After this one proof every theorem on strokes that speaks only of the type and its addition holds for adding in columns. If a theorem names an element, like "the empty row changes nothing", then the element has to be translated as well.

(That two operations with the same results are *equal*, so that the one may be put for the other everywhere, also follows from univalence. We only quote it.)
:::

::drills carry

::live log-objects/carry-over

## Two ways from two to two

This sounds as if from now on one could forget the dictionaries. Let us look at a small type that has more than one dictionary to itself. The type $\mathbf{2}$ has the elements $\mathsf{tt}$ and $\mathsf{ff}$, "true" and "false". One dictionary from $\mathbf{2}$ to $\mathbf{2}$ does nothing. The other one, call it $n$, exchanges the two.

So there are proofs $p : \mathbf{2} = \mathbf{2}$ along which things are carried by exchanging. On $\mathbf{2}$ there is an operation that everybody knows: "and". It gives $\mathsf{tt}$ if both are $\mathsf{tt}$, and otherwise $\mathsf{ff}$.

:::pause
Carry "and" along $p$. Which operation comes out?
+++
$m'(n \, a, n \, b) = n(a \text{ and } b)$. So $m'$ gives $\mathsf{ff}$ if both arguments are $\mathsf{ff}$, and otherwise $\mathsf{tt}$. This is "or".
:::

The type $\mathbf{2}$ is equal to itself. Nothing could be more certain. And along a proof of this equation ["and" becomes "or"][^swap]! So from each law for "and" one gets one for "or", for nothing. ([The laws of De Morgan](/read/dev.logic.sentences.values.four-cards) say the same in another way.) But nobody will say that "and" *is* "or".

[^swap]: ![swap]
  Left, "and": only in one of the four squares there is a $\mathsf{tt}$ (green). Everywhere exchange $\mathsf{tt}$ and $\mathsf{ff}$, at the edges and in the squares, and put rows and columns back in the old order. This is the table on the right.

Can this $p$ be $\operatorname{refl}$?

:::pause
Prove the third part of the statement with this: from $p = \operatorname{refl}_{\mathbf{2}}$ make an element of $\mathbf{0}$.
+++
If $p = \operatorname{refl}_{\mathbf{2}}$, then both carry $\mathsf{tt}$ to the same place. But $p_* \mathsf{tt} = n \, \mathsf{tt} = \mathsf{ff}$, and along $\operatorname{refl}$ it stays $\mathsf{tt}$. So $\mathsf{ff} = \mathsf{tt}$, and [this leads to $\mathbf{0}$](/read/dev.logic.objects.constructors.a-world-of-points).
:::

It is the square sheet once more, which lay in its place in four ways. There one *could* read the rules in such a way that an equation has several proofs. In a univalent universe that contains $\mathbf{2}$ one *must*. This is the price: whoever says "$A$ and $B$ are equal, so I carry it over" has to say *along which proof*.

:::pause
[There was a theorem](/read/dev.logic.objects.identity.finger-on-the-corner): where a function decides equality, each equation has at most one proof. What follows from it for a univalent universe that contains $\mathbf{2}$?
+++
There is no function that decides for any two types in $\mathsf{U}$ whether they are equal. For $\mathbf{2} = \mathbf{2}$ has two different proofs.

No wonder. In such a universe, to find out whether two types are equal is to find out whether there is a dictionary between them. This is not one question, but half of mathematics.
:::

## What kind of sentence is this?

Is it *true* that universes are univalent? One has to be careful to keep three things apart.

- *What "univalent" means* is a definition. It costs nothing.
- *That the universes are univalent* is an axiom, due to Vladimir Voevodsky. It does not follow from the rules that we have. Here one has to add it.
- *That one may add it* without getting a contradiction is [a theorem of Voevodsky](https://arxiv.org/abs/1211.2851). (We only quote it. It assumes that set theory with certain very large sets is free of contradiction.)

Why does the axiom not follow? Because there is a reading of the rules in which it is false, and it is the most usual one.

:::atom logic.typed.false-sets-univalent | Sets are all we need?
"If one reads types as sets, and $\mathsf{U}$ as a set of sets that is closed under the ways of forming types, then $\mathsf{U}$ is univalent."
:::

:::pause
Among sets, $a = a'$ is read as a set with exactly one element if $a$ and $a'$ are the same, and otherwise it is empty. Why is the claim false? Take a set with two elements.
+++
Let $A$ be a set in $\mathsf{U}$ with exactly two elements. Then $A = A$ has one element. But there are two bijections from $A$ to $A$. So the function from $A = A$ to $A \simeq A$ cannot reach them all.
:::

Sets have room for "equal" and "not equal", and none for "equal in this way". (Even simpler: the numbers $n$ with $n = 0$ and the numbers $n$ with $n = 1$ form two equivalent types, and as sets they are different.) Some programs that check proofs have the rule that any two proofs of an equation are equal. To them, too, one must not add the axiom.

But a small world that shows the idea is easily built. As in the world of the sheet, read "equal" as "there is an arrow". Let the things be the sets of natural numbers, and *let the arrows from $X$ to $Y$ be all bijections from $X$ to $Y$*. In this world $\{0\} = \{1\}$ in one way, $\{0, 1\} = \{0, 1\}$ in two, and $\{0\} = \{0, 1\}$ in none. The proofs of an equation are exactly the dictionaries. (To be a universe this world is too small. There are more maps from $\mathbb{N}$ to $\mathbb{N}$ than numbers, so the type of functions from $\mathbb{N}$ to $\mathbb{N}$ has no place in it. We only quote this.)

::drills ways

:::recall guess
In a univalent universe the dictionary gives an equation, and along it every theorem on adding strokes is carried over. What is left is to prove that adding in columns is the addition that was carried over. Without univalence the rules do not give this once for all.
:::

:::write whole-proof proof | Along a dictionary
Let $\mathsf{U}$ be a univalent universe.

1. Say in your own words what it means that $\mathsf{U}$ is univalent. Which equivalence belongs to $\operatorname{refl}_A$?
2. Let $m$ be an operation on $A : \mathsf{U}$ and $p : A = B$. Let $m'$ be the operation on $B$ to which $m$ is carried along $p$. Suppose that there is an $e : A$ with $m(e, a) = a$ for all $a : A$. Show that there is an $e' : B$ with $m'(e', b) = b$ for all $b : B$, and name one.
3. Assume in addition that any two proofs of an equation are equal, and that $\mathbf{2}$ is in $\mathsf{U}$. Derive a contradiction.
+++ hint
In the second part: what is there to show for $\operatorname{refl}_A$?
+++
1. For all $A$ and $B$ in $\mathsf{U}$ the function that makes an equivalence from each proof of $A = B$ is itself an equivalence. So the proofs of $A = B$ correspond exactly to the equivalences from $A$ to $B$. To $\operatorname{refl}_A$ belongs the function that does nothing.

2. Take $e' = p_* e$. By the rule J it is enough to show for $\operatorname{refl}_A$ that $m'(p_* e, b) = b$ for all $b$. There $m'$ is $m$ and $p_* e$ is $e$, and it is the assumption.

3. The function that exchanges $\mathsf{tt}$ and $\mathsf{ff}$ is an equivalence. So there is a $p : \mathbf{2} = \mathbf{2}$ with $p_* \mathsf{tt} = \mathsf{ff}$. By assumption $p = \operatorname{refl}_{\mathbf{2}}$, and hence $p_* \mathsf{tt} = \mathsf{tt}$. So $\mathsf{tt} = \mathsf{ff}$, which leads to an element of $\mathbf{0}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- From equal follows equivalent, and this is a use of J. That each equivalence comes from an equation, and from essentially one, is the axiom of univalence.
- With the axiom one carries over whatever can be said about a type and its operations. One proves it for $\operatorname{refl}$, where nothing moves.
- What is not done for you: to show that the operation you know is the one that was carried over.
- "Equal" then means "equal in this way". Along one proof of $\mathbf{2} = \mathbf{2}$ "and" stays "and", along another it becomes "or".
- The definition is free, the axiom is an addition, and among sets it is false.
:::

## Problems

:::write ways-to-be-equal proof | How many ways?
In the small world the things are the sets of natural numbers, and the proofs of $X = Y$ are the bijections from $X$ to $Y$.

1. How many proofs are there of $\{1, 2, 3\} = \{4, 5, 6\}$, of $\{1, 2\} = \{1, 2, 3\}$, and of $\varnothing = \varnothing$?
2. Let $q$ be a proof of $\{1, 2, 3\} = \{4, 5, 6\}$. Show that each proof of this equation is $p \cdot q$ (first $p$, then $q$) for exactly one proof $p$ of $\{1, 2, 3\} = \{1, 2, 3\}$.
3. Find proofs $p$ and $p'$ of $\{1, 2, 3\} = \{1, 2, 3\}$ with $p \cdot p' \ne p' \cdot p$.
4. Say what the second part has to do with [arrows of which none does nothing](/read/dev.cat.maps.isomorphisms-torsor.which-does-nothing).
+++ hint
In the second part solve $p \cdot q = r$ for $p$.
+++
1. $6$, $0$ and $1$. The empty map is a bijection from the empty set to itself.

2. If $r$ is a proof, then $p = r \cdot q^{-1}$ is one with $p \cdot q = r$. And if $p \cdot q = r$, then $p = p \cdot q \cdot q^{-1} = r \cdot q^{-1}$.

3. Let $p$ exchange $1$ and $2$, and $p'$ exchange $2$ and $3$. First $p$ and then $p'$ takes $1$ to $3$. First $p'$ and then $p$ takes $1$ to $2$.

4. The proofs of $X = X$ form a group, and one of them, $\operatorname{refl}$, does nothing. The proofs of $X = Y$ for different $X$ and $Y$ are as many, if there are any, but none of them does nothing. As soon as one is chosen, all the others can be described by elements of the group.
:::

:::write what-becomes-of-if proof | What becomes of "if"?
Let $n$ exchange $\mathsf{tt}$ and $\mathsf{ff}$. An operation $m$ on $\mathbf{2}$ is carried to $m'$ with $m'(a, b) = n \bigl( m(n \, a, n \, b) \bigr)$.

1. What becomes of "or"? What becomes of "if $a$, then $b$"?
2. What becomes of "$a$ is equal to $b$"?
3. "And" satisfies: $a \text{ and } (b \text{ or } c)$ is $(a \text{ and } b) \text{ or } (a \text{ and } c)$. Which law do you get from it without any calculation?
4. Is there an operation $m : \mathbf{2} \times \mathbf{2} \to \mathbf{2}$ that stays as it is? How many are there?
+++ hint
In the fourth part: how does $m(\mathsf{ff}, \mathsf{ff})$ have to be related to $m(\mathsf{tt}, \mathsf{tt})$?
+++
1. "Or" becomes "and", since $n$ undoes itself. "If $a$, then $b$" is $\mathsf{ff}$ only for $a = \mathsf{tt}$, $b = \mathsf{ff}$. So $m'$ is $\mathsf{tt}$ only for $a = \mathsf{ff}$, $b = \mathsf{tt}$: it is "$b$ and not $a$".

2. $n \, a$ and $n \, b$ are equal exactly if $a$ and $b$ are. So $m'$ is $\mathsf{tt}$ exactly if $a$ and $b$ are different: "$a$ or $b$, but not both".

3. $a \text{ or } (b \text{ and } c)$ is $(a \text{ or } b) \text{ and } (a \text{ or } c)$. One has to carry both operations along the same proof.

4. The condition is $m(n \, a, n \, b) = n(m(a, b))$. So $m(\mathsf{ff}, \mathsf{ff})$ is determined by $m(\mathsf{tt}, \mathsf{tt})$, and $m(\mathsf{ff}, \mathsf{tt})$ by $m(\mathsf{tt}, \mathsf{ff})$. The other two values are free. So there are four: "$a$", "$b$", "not $a$" and "not $b$". None of them looks at both.
:::
