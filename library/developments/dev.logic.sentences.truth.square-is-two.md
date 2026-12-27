---
id: dev.logic.sentences.truth.square-is-two
title: When is a sentence true?
status: draft
commission: the reading "language" of the inquiry "sentences" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.sentences.truth.square-is-two/checks/
mathematics: dev.logic.sentences.truth.square-is-two/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

*There is a number whose square is two.*

True or false?

The Greeks found that no fraction has the square $2$. Yet the diagonal of a square with side $1$ has a length, and its square is $2$. And on [a clock with seven hours][^clock], $3$ times $3$ is $9$, and that is $2$ o'clock.

[^clock]: ![clock]
  The hours are $0, 1, \dots, 6$, and after $6$ comes $0$ again. An arrow goes from each of the numbers $2$ to $6$ to its square. ($0$ and $1$ are their own squares.) Two arrows arrive at $2$.

:::write guess line
So who is right? Say in one line what one would have to know in order to answer.
:::

"True or false?" is the wrong question. The sentence is a row of signs, and by itself it is neither true nor false. This is easily said. It will take us the whole page to say it so exactly that something can be *proved* about it, and in the end we shall have a better question.

## Marks on paper

Let us write the sentence in signs:

$$\exists y \; y \cdot y = 1 + 1 .$$

It is read "there is a $y$ with $y \cdot y = 1 + 1$". What is allowed in such a row of signs?

:::aloud
$\varphi\land\psi$ | phi and psi
$\varphi\to\psi$ | if phi, then psi
:::

:::atom logic.sentences.language | A language
A *language* consists of *function symbols* and *relation symbols*, each with a number of places. A function symbol without places is called a *constant*. Besides there are *variables* $x, y, z, \dots$

*Terms* are names for things. Variables and constants are terms, and if $f$ is a function symbol with $k$ places and $t_1, \dots, t_k$ are terms, then $f(t_1, \dots, t_k)$ is a term.

*Formulas* are statements. The simplest are the equations $s = t$ between terms, and $R(t_1, \dots, t_k)$ for a relation symbol $R$ with $k$ places. If $\varphi$ and $\psi$ are formulas and $x$ is a variable, then these are formulas too:

$$\neg \varphi , \quad \varphi \land \psi , \quad \varphi \lor \psi , \quad \varphi \to \psi , \quad \forall x \, \varphi , \quad \exists x \, \varphi .$$

$\forall$ is read "for every", and $\exists$ "there is".
:::

Our language here has the constants $0$ and $1$ and the function symbols $+$ and $\cdot$ with two places. Let us call it the *language of calculating*. One writes $x + 1$ and not $+(x, 1)$, and sets brackets, in terms and in formulas, so that nobody can misunderstand. The sign $\neg$ belongs to the whole equation that follows it: $\neg \, y = x$ says that $y$ and $x$ are different.

Be careful with the sign $+$. In a formula it is a mark on paper, like the letter E. On the real numbers there is a map which is also called $+$, and it takes two numbers to a third. The mark and the map are as different as the word "dog" and a dog. We shall soon tie them together. But they can be tied in more than one way, and this is the point of it all.

Every formula has been put together step by step, and one can draw how. This is [the tree of our sentence][^tree].

[^tree]: ![tree]
  At the leaves stand variables and constants. Above them the terms that are put together from them, then the equation, and at the root the quantifier.

In $\exists y \; y \cdot y = x$ the letters $x$ and $y$ have different parts to play. The formula says something about $x$, namely that it is a square. It says nothing about $y$. One could as well write $\exists z \; z \cdot z = x$. The letter $y$ only marks a place. An occurrence of $y$ is called *bound* if it lies in a part of the form $\forall y \, \varphi$ or $\exists y \, \varphi$, and *free* if not. **A formula without free occurrences is a *sentence*.**

:::pause
Which variables occur free in $x = y \land \exists y \; y \cdot y = x$? (The quantifier belongs to what follows it, up to the end.)
+++
$x$ and $y$. The first $y$ is free, because it does not lie in the part with $\exists y$. The others are bound. The same letter can be both in one formula. It is allowed, as two people may have the same name, and it is just as inconvenient.
:::

::drills marks

## A world for the marks

Now we tie the marks to things. What is needed for this is called a *structure*. We shall also say: a world.

:::atom logic.sentences.truth | Structures and truth
A *structure* $M$ for a language is a non-empty set, also called $M$, with a map $M^k \to M$ for each function symbol with $k$ places, an element of $M$ for each constant, and for each relation symbol with $k$ places the set of those lists of $k$ elements of which it is to be true.

An *assignment* gives each variable an element of $M$. Then *every term has a value* in $M$: a variable has the element that it was given, a constant has its element, and the value of $f(t_1, \dots, t_k)$ is found by applying the map that belongs to $f$ to the values of $t_1, \dots, t_k$.

And *every formula is true or false* in $M$ for the assignment:

- $s = t$ is true if $s$ and $t$ have the same value, and $R(t_1, \dots, t_k)$ if the list of the values belongs to the set of $R$;
- $\neg \varphi$, $\varphi \land \psi$, $\varphi \lor \psi$ and $\varphi \to \psi$ are found from $\varphi$ and $\psi$ by [the tables][^tables];
- $\forall x \, \varphi$ is true if $\varphi$ is true whatever element is given to $x$, while the others keep theirs. $\exists x \, \varphi$ is true if $\varphi$ is true for at least one element given to $x$.
:::

[^tables]: The value of "if … then" and of its companions depends only on [the values of the parts](/read/dev.logic.sentences.values.four-cards).

So the truth of a sentence is found from the leaves of the tree to its root. In a finite structure one can simply *compute* it. Take the clock with seven hours. This is the structure with the elements $0, \dots, 6$, in which $+$ and $\cdot$ mean: add or multiply, and take the remainder on division by $7$. The value of $1 + 1$ is $2$. For $y$ we try one element after the other, and in the last line we write $1$ for "true" and $0$ for "false":

| $y$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|:-:|:-:|:-:|:-:|:-:|:-:|:-:|:-:|
| $y \cdot y$ | 0 | 1 | 4 | 2 | 2 | 4 | 1 |
| $y \cdot y = 1 + 1$ | 0 | 0 | 0 | 1 | 1 | 0 | 0 |

There is a $1$ in the last line, so the sentence is true on this clock. In the structure $\mathbb{Q}$ of the fractions the last line would be endless. Nobody can compute it to the end, and yet it is certain that it has only zeros. For this one needs a proof. In $\mathbb{R}$ there are two ones.

:::pause
Is the sentence true on a clock with five hours? With two?
+++
With five hours the squares are $0, 1, 4, 4, 1$, and $2$ is not among them. So it is false.

With two hours $1 + 1$ has the value $0$, and $0 \cdot 0 = 0$. So it is true. The formula does not speak of the number two. It speaks of the value of $1 + 1$.
:::

The same sentence, and three clocks: true, false, true. If a sentence $\varphi$ is true in $M$, one writes $M \models \varphi$, and says that $M$ is a *model* of $\varphi$. So

:::aloud
$M\models\varphi$ | M is a model of phi
:::

$$\mathbb{R} \models \exists y \; y \cdot y = 1 + 1 , \qquad \text{but not} \qquad \mathbb{Q} \models \exists y \; y \cdot y = 1 + 1 .$$

::drills worlds

::live log-sentences/own-clock

## Has this said anything at all?

"$\varphi \land \psi$ is true if $\varphi$ is true and $\psi$ is true." Whoever did not know what "and" means will not learn it here. The definition seems to run in a circle.

It does not, because the two "and"s live in different places. The first is a mark in a formula. The second belongs to the language in which we talk *about* formulas. And we did not want to learn what "and" means. We wanted sentences to become *things*, like numbers and maps, about which one can prove theorems. Here is the first.

:::atom logic.sentences.free-variables | Only what is free counts
Let $\varphi$ be a formula and $M$ a structure for its language. If two assignments give the same elements to all variables that occur free in $\varphi$, then $\varphi$ is true for both or for neither.

In particular a sentence is true or false in $M$, without any assignment.
:::

We have just used this, when we wrote $M \models \varphi$ without saying what is given to the variables. Everybody believes it. But how can one prove a statement about *all* formulas? There are infinitely many, and they may be as long as one likes.

Each of them has been built in finitely many steps, from parts that were there before. So we use [induction, where "below" means: a part of][^below]. One has to show that the claim is true for the simplest formulas, and that it passes from the parts to the whole.

[^below]: A proof by induction can use [everything that lies below](/read/dev.set.numbers.least.nobody-in-the-middle), as long as nobody can go down for ever. From a formula to a part of it one can go only finitely often.

*Proof.* We prove the claim for all pairs of assignments at once. Let $a$ and $b$ be such a pair.

*Terms.* If $a$ and $b$ agree at all variables of a term, the term has the same value for both. For a variable or a constant this is clear. If it is true for $t_1, \dots, t_k$, it is true for $f(t_1, \dots, t_k)$, because the same map is applied to the same elements.

*The simplest formulas.* In $s = t$ and in $R(t_1, \dots, t_k)$ all variables are free. So the terms have the same values for $a$ and for $b$, and the formula is true for both or for neither.

*Not, and, or, if.* A variable that is free in a part is free in the whole. So $a$ and $b$ agree at all free variables of the parts. The claim is true for the parts, and the tables do the rest.

*Quantifiers.* This is the only place where something happens. Let $a$ and $b$ agree at the free variables of $\forall x \, \varphi$. These are the free variables of $\varphi$ except $x$. **At $x$ they may differ.** But the definition tells us to give $x$ one element $m$ after the other, and the *same* $m$ in both. After this the two agree at $x$ as well, so at all free variables of $\varphi$. The claim is true for $\varphi$ and for this new pair, and so $\varphi$ is true for both or for neither. This holds for every $m$. So it holds for $\forall x \, \varphi$ and for $\exists x \, \varphi$. $\blacksquare$

The proof shows what a quantifier does. *It overwrites.* Whatever was given to $x$ outside is forgotten inside.

## What may be put in place of a letter?

The formula $\exists y \; y \cdot y = x$ says of $x$ that it is a square. To say this of $z + 1$, put $z + 1$ in place of $x$: $\exists y \; y \cdot y = z + 1$. One writes $\varphi[t / x]$ for the formula that arises from $\varphi$ if each *free* occurrence of $x$ is replaced by the term $t$. What could go wrong?

:::atom logic.sentences.false-substitution | What holds for all holds for each?
If $\forall x \, \varphi$ is true in $M$ for every assignment, then $\varphi[t / x]$ is true in $M$ for every term $t$ and every assignment.
:::

It seems to be nothing but common sense. If something holds for all elements, it holds for the element that $t$ names. But let $M$ have the two elements $0$ and $1$, and let $\varphi$ be $\exists y \; \neg \, y = x$, "there is something other than $x$". Then $\forall x \, \varphi$ is true. Now insert the term $y$.

:::aloud
$\varphi[t/x]$ | phi, with t for x
:::

:::pause
What is $\varphi[y / x]$, and is it true?
+++
It is $\exists y \; \neg \, y = y$, "there is something that is different from itself". This is false.

We wanted to say "there is something other than $y$". But the $y$ that we inserted came into the region of $\exists y$, and there the letter is overwritten. It has been *caught*.
:::

You have perhaps met this accident before. Let $S(n) = (n + 1) + (n + 2) + (n + 3)$, or shorter

$$S(n) = \sum_{k = 1}^{3} (n + k) = 3 n + 6 .$$

What is $S(k)$? It is $3k + 6$, and not $\sum_{k = 1}^{3} (k + k) = 12$. The letter under the sum sign is bound, and so is the $y$ in $\int_0^1 (x + y) \, dy$. In each of these cases one first gives the bound letter another name, one that occurs nowhere else, and then nothing happens: $S(k) = \sum_{j = 1}^{3} (k + j)$.

:::atom logic.sentences.substitution | When it goes well
Let $\varphi$ be a formula, $x$ a variable and $t$ a term. Suppose that no free occurrence of $x$ in $\varphi$ lies in a part $\forall y \, \psi$ or $\exists y \, \psi$ for which $y$ is a variable of $t$. Then for every structure and every assignment: $\varphi[t / x]$ is true exactly if $\varphi$ is true after $x$ was given the value of $t$.
:::

So one may do either of two things: *insert the name, or give the thing.* The proof goes the same way as the last one, through terms, simplest formulas, tables and quantifiers. Again only the quantifier is of interest. If $x$ does not occur free in the formula, nothing is replaced, and by the last theorem it does not matter what $x$ is given. So let $\varphi$ be $\forall y \, \psi$, where $y$ is not $x$, and let $x$ occur free in it. The definition gives $y$ one element $m$ after the other. We need that the value of $t$ does not change by this, for on the other side $x$ was given the value that $t$ had *before*. It does not change if $y$ does not occur in $t$. This is just the condition.

::drills insert

::live log-sentences/caught

## A better question

Back to the beginning. "There is a number whose square is two" is neither true nor false. What is true or false is "$\mathbb{Q}$ is a model of it". A sentence is a question that is put to a whole world, and each world answers with yes or no.

So one can turn the matter round. We have held the sentence fast and changed the world. Now let us hold some sentences fast and ask: *[in which worlds are they all true?][^worlds]* Take a language with one constant $e$ and one function symbol $\cdot$ with two places, and the three sentences

$$\begin{aligned} &\forall x \, \forall y \, \forall z \; (x \cdot y) \cdot z = x \cdot (y \cdot z) , \\ &\forall x \; (x \cdot e = x \land e \cdot x = x) , \\ &\forall x \, \exists y \; (x \cdot y = e \land y \cdot x = e) . \end{aligned}$$

[^worlds]: [A subset is a question](/read/dev.set.maps.there-and-back.questions-at-a-distance) that is put to each element. Here the sentence is the question, and the elements are whole structures.

A world in which they are true is called a *group*. The integers are one, if $e$ means $0$ and $\cdot$ means $+$. The turns of a cube are one, with "one after the other" for $\cdot$. Many definitions in algebra are of this kind: some sentences, and all the worlds that say yes.

:::pause
Somebody wants to prove $\forall x \, \forall y \; x \cdot y = y \cdot x$ from the three sentences alone. How can you show that this is hopeless, without looking at a single attempt?
+++
Show a world in which the three sentences are true and this one is false. The shuffles of three cards will do, with "one after the other" for $\cdot$. It matters in which order one exchanges the first two cards and the last two.

Each step of a proof leads from what is true in a world to something that is true in it. So whatever is proved from the three sentences is true in every world in which they are true, and in this one too.
:::

And so our first sentence, too, has something to tell. The rules by which one adds, subtracts, multiplies and divides are true in $\mathbb{Q}$ and in $\mathbb{R}$. The sentence $\exists y \; y \cdot y = 1 + 1$ is false in the one and true in the other. So whoever knows only those rules can neither prove nor refute it. To get a number whose square is two one needs something that the rules of calculating do not contain.

When is a sentence true? *When the structure in which it is read makes it true.* It was the wrong question to ask of a sentence alone. It is the right one to ask of a sentence and a world.

:::recall guess
Everybody was right, each in a world of their own. What one has to know is which things "number" is to mean, and what the marks $\cdot$, $+$ and $1$ are to do with them.
:::

:::write whole-proof proof | Only what is free counts, with nothing in front of you
Suppose that the following is known for the formulas $\varphi$ and $\psi$: whether they are true for an assignment depends only on the elements that are given to their free variables. Prove the same for $\varphi \land \psi$ and for $\exists x \, \varphi$.
+++ hint
Take two assignments $a$ and $b$ that agree at the free variables of the whole formula. At which free variables of the part may they differ?
+++
*And.* The free variables of $\varphi \land \psi$ are those of $\varphi$ and those of $\psi$. If $a$ and $b$ agree at all of them, then $\varphi$ is true for both or for neither, and so is $\psi$. The value of $\varphi \land \psi$ is found from these two values, so it is the same for $a$ and $b$.

*There is.* Let $a$ and $b$ agree at the free variables of $\exists x \, \varphi$. These are the free variables of $\varphi$ except $x$. For an element $m$ let $a'$ and $b'$ be the assignments that arise if $x$ is given $m$ instead. They agree at all free variables of $\varphi$: at $x$ both give $m$, and at the others $a$ and $b$ agree. So $\varphi$ is true for $a'$ exactly if it is true for $b'$. This holds for every $m$. So there is an $m$ of the one kind exactly if there is one of the other kind, and $\exists x \, \varphi$ is true for both or for neither.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sentence is true *in a structure*. If somebody says "true", ask: where?
- The marks in a formula and the things that they stand for are different. The same marks can be tied to other things.
- To prove something about all formulas, go from the parts to the whole. The work is done at the quantifiers.
- Before you insert, look whether a letter would be caught. If so, give the bound letter a new name first, one that occurs neither in the formula nor in what you insert.
- To show that something does not follow, look for a world in which it is false and all that was assumed is true.
:::

## Problems

:::write three-sentences proof | Which laws hold where?
Take the three sentences for a group, and a fourth: $\forall x \, \forall y \; x \cdot y = y \cdot x$. In each of the following structures $e$ and $\cdot$ have the given meaning. Which of the four sentences are true?

1. The natural numbers, $e$ means $0$ and $\cdot$ means $+$.
2. The integers, $e$ means $0$ and $\cdot$ means $-$, the difference.
3. All maps from the set $\lbrace 1, 2 \rbrace$ to itself, $e$ means the map that changes nothing, and $\cdot$ means $\circ$.
4. The two numbers $0$ and $1$, where $e$ means $0$, and $p \cdot q$ is $1$ if exactly one of $p$ and $q$ is $1$, and otherwise $0$.
+++ hint
To refute a sentence with $\forall$ one example is enough. To prove it, all have to be considered.
+++
1. The first, the second and the fourth are true. The third is false: for $x = 1$ there is no $y$ with $1 + y = 0$.

2. Only the third is true: $x - x = 0$. The first is false, since $(0 - 0) - 1 = -1$ and $0 - (0 - 1) = 1$. The second is false, since $0 - 1 \ne 1$. The fourth is false, since $1 - 0 \ne 0 - 1$.

3. The first and the second are true: whether one reads $x \circ y \circ z$ with one pair of brackets or the other, an element goes first through $z$, then through $y$, then through $x$. The third is false: let $x$ send both elements to $1$. Whatever $y$ is, $x \circ y$ sends both to $1$, and it is not $e$. The fourth is false: if $x$ sends both to $1$ and $y$ sends both to $2$, then $x \circ y = x$ and $y \circ x = y$.

4. All four are true. For $p \cdot q$ is the remainder of $p + q$ on division by $2$. So this is the clock with two hours, with $+$. Each element is its own $y$ in the third sentence.
:::

:::write sizes proof | Sentences that can count
Let the language have one function symbol $f$ with one place.

1. Show that the sentence $\forall x \; (f(f(x)) = x \land \neg \, f(x) = x)$ has, for $n \ge 1$, a model with $n$ elements exactly if $n$ is even.
2. Find a sentence that has, for $n \ge 1$, a model with $n$ elements exactly if $n$ is divisible by $3$.
3. Find a sentence that has a model, but no finite one.
+++ hint
For the first part let every element hold hands with $f(x)$.
+++ hint
For the third part think of the natural numbers and of what comes next.
+++
1. Let $M$ be a finite model. Put $x$ and $f(x)$ together. Since $f(f(x)) = x$, the partner of $f(x)$ is $x$ again, and since $f(x) \ne x$, nobody is alone. So $M$ falls into pairs, and $n$ is even. Conversely, if $n$ is even and not $0$, divide a set with $n$ elements into pairs, and let $f$ exchange the two in each pair.

2. $\forall x \; (f(f(f(x))) = x \land \neg \, f(x) = x)$. In a model each $x$ belongs to a circle $x, f(x), f(f(x))$. These three are different: $f(x) \ne x$, and so also $f(f(x)) \ne f(x)$, and if $f(f(x)) = x$, then $f(x) = f(f(f(x))) = x$. The circle of $f(x)$ is the same as that of $x$, so two circles with a common element are equal, and $M$ falls into circles of three. Conversely such circles give a model.

3. Say that $f$ is injective and misses something:
   $$\begin{aligned} & \bigl( \forall x \, \forall y \; (f(x) = f(y) \to x = y) \bigr) \\ {} \land {} &\exists z \, \forall x \; \neg \, f(x) = z . \end{aligned}$$
   In the natural numbers with $f(n) = n + 1$ this is true. In a finite set [an injective map to itself misses nothing](/read/dev.set.maps.composite.the-way-back), so there it is false. So a single sentence can force all its models to be infinite.
:::
