---
id: dev.logic.objects.dependent.each-its-own
title: How does one prove something for every x, and what does it mean to have an example?
status: draft
commission: the reading "dependent" of the inquiry "proof-objects" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.objects.dependent.each-its-own/checks/
mathematics: dev.logic.objects.dependent.each-its-own/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Ask a register for the birthday of a person, and it answers with a date. This is a function from the set of persons to the set of dates.

Now ask another function for a natural number $n$, and it answers with a list of exactly $n$ names: for $2$ perhaps *Ada, Emmy*, for $3$ *Ada, Emmy, Sofia*, and for $0$ the empty list.

:::write guess line
In which set do the answers of the second function lie? Is there more than one honest way to say it?
:::

"In the set of all lists of names", one may say. This is not false. But something gets lost. The function has promised more: that its answer for $7$ is not just *some* list, but one with seven names. The promise is different for each $n$. We want to write it down.

## Each answer in its own type

[We have seen](/read/dev.logic.objects.evidence.name-the-numbers) that a statement can be read as the type of its proofs, and that a proof of "if" is a function. "For every" and "there is" were still missing. The two functions above show the way.

:::atom logic.typed.families | Types that change
Let $A$ be a type, and for every $a : A$ let $B(a)$ be a type. This is a *family* of types.

- $\displaystyle\prod_{x : A} B(x)$ is the type of functions $f$ with $f \, a : B(a)$ for every $a : A$.
- $\displaystyle\sum_{x : A} B(x)$ is the type of pairs $(a, b)$ with $a : A$ and $b : B(a)$.

They are made and used as before, with $\lambda x. \, b(x)$, where $b(x) : B(x)$, and $f \, a$, with $(a, b)$ and $\pi_1 p : A$, $\pi_2 p : B(\pi_1 p)$.
:::

:::aloud
$\prod_{x : A} B(x)$ | the product over x in A of B of x
$\sum_{x : A} B(x)$ | the sum over x in A of B of x
:::

So let $L(n)$ be the type of lists of exactly $n$ names. The second function lies in $\prod_{n} L(n)$, and each of its answers in its own type. If somebody still wants *one* type in which all these lists lie together, it is $\sum_n L(n)$: a list, and before it the number that tells how long it is.

If $B(x)$ is the same type $B$ for all $x$, then the product is the old $A \to B$, and the sum is the old $A \times B$. (For sets [we know both](/read/dev.set.maps.by-parts.known-in-pieces): the elements of the sum are the points of a picture that stands over $A$, and the elements of the product choose one point in every column.)

And now read $B(x)$ as a *statement* about $x$.

:::pause
What is then an element of $\prod_{x : A} B(x)$, and what is an element of $\sum_{x : A} B(x)$?
+++
An element of the product gives for every $a$ a proof of $B(a)$. It is a proof of "for every $x$, $B(x)$".

An element of the sum is an $a$ together with a proof of $B(a)$. It is a proof of "there is an $x$ with $B(x)$", and one that puts the example into your hand.
:::

For natural numbers there is one more rule. To make a function $r$ in $\prod_n C(n)$ it is enough to have an element $c$ of $C(0)$, and for each $n$ a way from $C(n)$ to $C(n + 1)$. Then $r \, 0$ is $c$, and $r \, (n + 1)$ is made from $r \, n$. If the $C(n)$ are types of data, this is [recursion](/read/dev.set.numbers.recursion.postman). If they are statements, it is induction. *A proof by induction is a function that is defined by recursion*, and its value at $n$ is a proof for $n$.

## A proof that can be run

Take a sentence that everybody knows: *for every number $n$ there is a prime number that is larger.* As a type:

$$\prod_{n} \; \sum_{p} \; (n < p) \times \operatorname{Prime}(p) .$$

(Here and below, $n$, $p$ and $q$ run over the natural numbers.) What is an element $h$ of this type? A function. Feed it with $n$. It returns a pair, and the first member of this pair is a number $p$. The rest is a proof that $p$ is prime and larger than $n$. So whoever has proved the sentence in this way has written a program that finds large primes.

And [Euclid's proof](https://mathcs.clarku.edu/~djoyce/java/elements/bookIX/propIX20.html), slightly changed, can be read in this way. (Euclid adds $1$ to the least common multiple of some given primes.) *Given $n$, let $p$ be the smallest divisor of $1 \cdot 2 \cdots n + 1$ that is larger than $1$.* Such a divisor is prime, for a divisor of $p$ between $1$ and $p$ would also divide the number, and be smaller. And it is not one of the numbers $2, \dots, n$, for these leave the remainder $1$. Run it:

| $n$ | $1 \cdot 2 \cdots n + 1$ | $p$ |
|:-:|:-:|:-:|
| $1$ | $2$ | $2$ |
| $2$ | $3$ | $3$ |
| $3$ | $7$ | $7$ |
| $4$ | $25$ | $5$ |
| $5$ | $121$ | $11$ |
| $6$ | $721 = 7 \cdot 103$ | $7$ |

:::pause
The proof does not say that $p$ is the *next* prime after $n$. Where do you see it in the table? Which type would a function have whose values are always the next prime?
+++
For $n = 3$ it returns $7$, and $5$ is nearer. For $n = 5$ it returns $11$, and $7$ is nearer. The type would have to promise more. To the product of $(n < p)$ and $\operatorname{Prime}(p)$ a third factor would be added, that no prime lies between:
$$\prod_{q} \bigl( (n < q) \times (q < p) \to \neg \operatorname{Prime}(q) \bigr) .$$
A type can promise as much as one likes. The more it promises, the more its element has to contain.
:::

::drills families

::live log-objects/run-the-proof

## Moving things about

Laws for "every" and "some" are now functions that one can write down. Nothing more is needed than to look at what one has and at what is wanted.

:::atom logic.typed.quantifiers | Four laws
Let $B(x)$ be a type for each $x : A$, and $D$ a type. There are functions in both directions between the two types in each line:

1. $\displaystyle\prod_{p} C(\pi_1 p, \pi_2 p)$, with $p$ in $\sum_{x} B(x)$, and $\displaystyle\prod_{x} \prod_{y : B(x)} C(x, y)$;
2. $\displaystyle\prod_{x} \sum_{y : D} R(x, y)$ and $\displaystyle\sum_{f : A \to D} \; \prod_{x} R(x, f \, x)$;
3. $\neg \displaystyle\sum_{x} B(x)$ and $\displaystyle\prod_{x} \neg B(x)$.

And in one direction there is a function

4. from $\displaystyle\sum_{x} \neg B(x)$ to $\neg \displaystyle\prod_{x} B(x)$.

Here $C(x, y)$ and $R(x, y)$ are types for the $x$ and $y$ in question, and $\neg X$ is $X \to \mathbf{0}$.
:::

The first law says that a function of a pair is [a function whose values are functions](/read/dev.set.maps.by-parts.known-in-pieces): $f$ becomes $\lambda x. \, \lambda y. \, f(x, y)$, and $g$ becomes $\lambda p. \, g \, (\pi_1 p) \, (\pi_2 p)$. The third is the same law once more, with $\mathbf{0}$ for every $C(x, y)$. *There is no example* and *every candidate is refuted*: this is one function, fed in two ways.

:::pause
The fourth: given an example against $B$, and somebody who claims to have a proof of $B(x)$ for every $x$. Write down the function.
+++
Let $q$ be the example: $\pi_1 q$ is an $a : A$, and $\pi_2 q$ takes a proof of $B(a)$ and makes something impossible. Let $f$ be the claimed proof. It gives $f(\pi_1 q)$, and this is a proof of $B(a)$. So
$$\lambda q. \; \lambda f. \; (\pi_2 q) \bigl( f (\pi_1 q) \bigr) .$$
:::

### Choice for nothing

The second law deserves a stop. *If for every $x$ there is a $y$, then there is a function that gives the $y$.*

:::pause
Prove it. You have an $h$ in $\prod_x \sum_y R(x, y)$. What are the function $f$ and the proofs?
+++
For each $x$ the value $h \, x$ is a pair. Its first member is a $y$, and its second a proof of $R(x, y)$. So separate them:
$$\bigl( \lambda x. \, \pi_1 (h \, x), \; \; \lambda x. \, \pi_2 (h \, x) \bigr) .$$
The first member is $f$. The second gives for each $x$ a proof of $R(x, f \, x)$. (The way back puts them together again: from $q$ one gets $\lambda x. \, \bigl( (\pi_1 q) \, x, \; (\pi_2 q) \, x \bigr)$.)
:::

But this is the axiom of choice! [With the hats](/read/dev.set.maps.choice.hats-in-a-line) it was an axiom, and one with strange consequences. How can it suddenly have a proof of one line?

Because more is being assumed. For sets, "for every $x$ there is a $y$" says only that no set of candidates is empty. Nobody has to have a candidate. Here the same words say that for every $x$ somebody *hands over* a $y$. The assumption has become so strong that there is nothing left to choose. The choice was made when $h$ was made. Whoever knows only that each class of hat sequences has *some* member gets nothing from this law.

## An answer for each

The fourth law had only one direction. What about the other one? *Not every $x$ has the property $B$. So there is an $x$ that does not have it.* In everyday mathematics we use this without thinking. Here one would have to make an example $x$. But out of what? What we have is a function that turns a proof for all $x$ into something impossible. In it there is no $x$ to be found.

Is this only a lack of imagination? Suppose that there were such a function for all types. Take the empty type $\mathbf{0}$ for every $B(x)$. Then "not every $x$ has the property" is just $\neg\neg A$, and an example is an element of $A$. So we would have a way from $\neg\neg A$ to $A$ for every type $A$. But $\neg\neg(P + \neg P)$ [has an element](/read/dev.logic.objects.evidence.name-the-numbers): it was the merchant's trick. We would get one of $P + \neg P$ for every $P$, and for a basic type there is none. (We saw this for terms without $\prod$ and $\sum$. It stays true with them, but this we only quote.)

So everything hangs on "this or not this". Let us look at a case of it in which one can see what is asked.

Let $s = s_1, s_2, s_3, \dots$ be an endless sequence of noughts and ones, and look at the sentence

> *Every sequence $s$ either consists of noughts only, or has a $1$ somewhere.*

Usually this is hardly worth a word. In the new reading its proof would be a function that takes a sequence and hands back one of two things: either a proof that all members are $0$, or a place where a $1$ stands. Think of a machine into which the sequence runs [on an endless tape][^tape].

[^tape]: ![tape]
  The machine has read the underlined part of the tape and gives its answer. Of the rest it knows nothing.

:::pause
Suppose that for each sequence the machine gives its answer after it has read finitely many members, and that the answer depends only on these. Show that it is wrong at least once.
+++
Feed it with $0, 0, 0, \dots$ It must answer "noughts only", or it is wrong already. It does so after it has read, say, the first $N$ members. Now feed it with the sequence that has a $1$ at the place $N + 1$, and noughts otherwise. On the first $N$ places it sees the same. So it does the same, and answers "noughts only". This is wrong.
:::

So there are two readings of "for every $s$, this or that". One says that each $s$ is on one of two sides. The other says that *the side can be found*. The first is about the sequences. The second is about us. That "this or not this" has no term we had seen by calculating with three values. The argument with [the machine][^machine] tells us more: *why* it cannot be done. Whoever can only read the tape would have to read all of it to find out that there is no $1$.

[^machine]: The machine shows that no function that reads only finitely much can do it. That each function from sequences to noughts and ones which one can write down in this language is of this kind is a theorem too. It needs a longer proof, and we only quote it.

Not all sentences of this form are lost. For every number $n$ one can find out whether it is prime: try the divisors. For every sequence one can find out whether there is a $1$ among the first thousand members. *This* is what an element of $\prod_x (B(x) + \neg B(x))$ is: a procedure that decides $B$.

::drills answers

::live log-objects/reading-machine

:::recall guess
Each answer lies in its own type $L(n)$, and the function in $\prod_n L(n)$. All the lists together, each with its length, form $\sum_n L(n)$.
:::

:::write whole-proof proof | Six programs and a machine
1. Write down functions between $\prod_{p} C(\pi_1 p, \pi_2 p)$, with $p$ in $\sum_x B(x)$, and $\prod_x \prod_{y : B(x)} C(x, y)$, in both directions.
2. Write down functions between $\prod_{x} \sum_{y : D} R(x, y)$ and $\sum_{f : A \to D} \prod_x R(x, f \, x)$, in both directions.
3. Write down functions between $\neg \sum_x B(x)$ and $\prod_x \neg B(x)$, in both directions.
4. A machine takes endless sequences of noughts and ones and answers "infinitely many ones" or "only finitely many", each time after it has read finitely many members, and depending only on these. Show that it is wrong for some sequence.
+++ hint
In the first three parts give a name to everything that you are given, and write down its type.
+++ hint
In the last part let the machine first read noughts only. What can still come after the members that it has read?
+++
1. $f \mapsto \lambda x. \, \lambda y. \, f(x, y)$, and back $g \mapsto \lambda p. \, g \, (\pi_1 p) \, (\pi_2 p)$.

2. $h \mapsto \bigl( \lambda x. \, \pi_1(h \, x), \; \lambda x. \, \pi_2(h \, x) \bigr)$. For each $x$ the element $\pi_2(h \, x)$ is a proof of $R(x, \pi_1(h \, x))$, and this is $R(x, f \, x)$. Back: $q \mapsto \lambda x. \, \bigl( (\pi_1 q) \, x, \; (\pi_2 q) \, x \bigr)$.

3. $k \mapsto \lambda x. \, \lambda b. \, k(x, b)$, and back $g \mapsto \lambda p. \, g \, (\pi_1 p) \, (\pi_2 p)$. It is the first part, with $\mathbf{0}$ for every $C(x, y)$.

4. If the answer for $0, 0, 0, \dots$ is "infinitely many ones", it is wrong. Otherwise the machine has given the answer "only finitely many" after reading some first $N$ members. For the sequence with noughts at the first $N$ places, and ones from then on, it reads the same and gives the same answer, and this is wrong.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
Where statements are read as types:

- A proof for every $x$ is a function whose value at $x$ lies in a type of its own, $B(x)$.
- A proof of existence is a pair: the example, and the proof that it is one.
- A proof of "for every $x$ there is a $y$" can be run. It is a program that finds $y$.
- Choice becomes provable, since the assumption now contains what was to be chosen.
- That each thing is on one of two sides is one claim. That one can find out on which side is another.
:::

## Problems

:::write change-places proof | May "every" and "some" change places?
Let $R(x, y)$ be a type for $x : A$ and $y : D$.

1. Write down a function from $\sum_{y} \prod_{x} R(x, y)$ to $\prod_{x} \sum_{y} R(x, y)$.
2. Let $A$ and $D$ both be the type with exactly two elements $0$ and $1$, and let $R(x, y)$ be the statement that $x$ and $y$ are equal. Show that the second type has an element and the first has none. So there is no function back that would work for all $A$, $D$ and $R$.
3. [In the rota](/read/dev.logic.sentences.quantifiers.always-awake) the same difference was between "at every hour somebody is awake" and "there is one person who is awake at every hour". Say in one sentence, with the word *function*, what one has in the first case and what one would need for the second.
+++ hint
In the second part: a $y$ that is equal to $0$ and also equal to $1$?
+++
1. $\lambda q. \, \lambda x. \, (\pi_1 q, \, (\pi_2 q) \, x)$. The same $y$ is returned for every $x$.

2. In the second type lies $\lambda x. \, (x, e_x)$, where $e_x$ is the proof that $x$ is equal to itself. An element of the first type would be a $y$ with proofs that $0$ is equal to $y$ and that $1$ is equal to $y$. Then $0$ and $1$ would be equal, and they are two elements. A function from the second type to the first would give such an element.

3. In the first case one has a function that names for each hour a person who is awake then. For the second one would need a function of this kind that is constant.
:::

:::write one-bound proof | How far must the machine read?
A machine takes endless sequences of noughts and ones and answers each one with a natural number. For each sequence it answers after it has read finitely many members. Two sequences that agree in all members that it has read for the one get the same answer.

1. For different sequences it may read differently far. Show nevertheless that there is *one* number $N$ such that for all sequences the answer depends only on the first $N$ members.
2. Conclude that the machine gives only finitely many different answers.
3. Now let the members be arbitrary natural numbers instead of $0$ and $1$. Find a machine for which there is no such $N$.
+++ hint
Call a finite beginning *bad* if there is no such $N$ for the sequences that begin with it. If a beginning is bad, what about the two beginnings that are one member longer?
+++ hint
If the empty beginning is bad, one can go on for ever, always through bad beginnings. What does the machine do with the sequence that arises?
+++
1. Call a finite beginning $u$ *good* if there is an $N$ such that for all sequences that begin with $u$ the answer depends only on the first $N$ members. If $u0$ and $u1$ are good, with $N_0$ and $N_1$, then $u$ is good. Take the largest of $N_0$, $N_1$ and the length of $u0$. So a bad $u$ has a bad one among $u0$ and $u1$.

    Suppose that the empty beginning is bad. Then one can go on from bad to bad without end, and gets a sequence $s$ all of whose beginnings are bad. The machine answers $s$ after it has read some members, all of them among the first $k$. Each sequence that agrees with $s$ in the first $k$ members gets the same answer. So the beginning of $s$ of length $k$ is good, with $N = k$. This is a contradiction. So the empty beginning is good, and this is the claim. (The proof is one of the old kind: it does not hand over the $N$.)

2. There are $2^N$ beginnings of length $N$, and for each there is one answer.

3. Read the first member, $n$. Then answer with the member at the place $n + 2$. The answer does not depend only on the first $N$ members, for any $N$: take $n = N$, and change the member at the place $N + 2$.

(The same way of going on for ever through bad pieces shows that [if infinitely many open sets cover an interval with both its ends, finitely many of them are enough](/read/dev.ana.line.equivalent-forms.six-promises). It is the same idea in other clothes.)
:::
