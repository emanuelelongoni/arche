---
id: dev.phil.absent.stand-in.root-of-one
title: What if we simply put something in its place?
status: draft
commission: the reading "stand-in" of the inquiry "absent" in docs/proposals/levels (tree philosophy), a first sample outside mathematics; see docs/proposals/philosophy/README.md
checks: dev.phil.absent.stand-in.root-of-one/checks/
mathematics: dev.phil.absent.stand-in.root-of-one/mathematics.yaml
assumes: []
---

There are computer programs that check mathematical proofs, line by line, and accept nothing that does not follow. Ask one of them, it is called Lean, what one divided by nought is. [It does not complain][^lean]. It answers

> $1/0 = 0$,

and if you ask for a proof, it has one.

[^lean]: *Tried.* For the rational numbers in Lean 4 with its library Mathlib: `example : (1 / 0 : ℚ) = 0 := by norm_num` is accepted. This is a line of Lean: it states the claim, and `norm_num` names a way to prove it. *Tried* means that we ran it. Accepted are also $2 - 3 = 0$ for the natural numbers and $\sqrt{-4} = 0$ for the real root.

:::write trust line
You have been taught that one cannot divide by nought. Has the program made a mistake? And would you still trust it with a proof in which something is divided?
:::

"One divided by nought" is a phrase like "the present king of France". It means *the number $x$ with $x \cdot 0 = 1$*, and there is no such number. One can call a sentence about it [false](/read/dev.phil.absent.denial.two-ways-not-bald), or [neither true nor false](/read/dev.phil.absent.gap.thirty-three-people). Frege, who saw a gap in our everyday language, did not allow one in his own language for proofs. There he did a third thing, and so has somebody here. The chair was empty, and they have put something on it.

## An agreement

We want to do the same with every description at once, whatever it describes.

:::atom logic.descriptions.stand-in | Stand-ins
Let $M$ be a set. *A choice of stand-ins* on $M$ is a map $e$ that gives every property $F$ of elements of $M$ an element $e(F) \in M$, such that this holds: if exactly one element is $F$, then $e(F)$ is this element.

For the other properties, those that no element has and those that several have, nothing is demanded. There $e(F)$ is called a *stand-in*.
:::

One reads $e(F)$ as "the $F$". [The simplest way][^agreement] is to choose one $d \in M$, if $M$ is not empty, and to let it stand in whenever there is not exactly one. For numbers one often takes $d = 0$. With "$x \cdot 0 = 1$" for $F$, this gives the answer of the machine.

[^agreement]: ![agreement]
  Three properties of whole numbers, negative ones included. Shaded are the numbers that have the property. The hollow circle is a stand-in. If exactly one number has the property, there is nothing to agree on. If none has it, or several, something stands in, here the number $0$.

:::pause
Let $M$ contain everybody and everything in France, and agree that the Eiffel Tower stands in where there is not exactly one. Is the present king of France bald? Is he made of iron?
+++
There is no king, so "the king of France" now stands for the Eiffel Tower. It has no hair, so if that is enough for being bald, he is bald. And he is made of iron. These are odd answers, but they *are* answers. Every sentence about the king has become true or false. With another agreement the answers could be others.
:::

What has been won, and what has been paid?

:::atom logic.descriptions.stand-ins | What a stand-in changes and what it does not
Let $e$ be a choice of stand-ins on $M$, and let $F$ and $G$ be properties of the elements of $M$. *In Russell's reading*, "the $F$ is $G$" means that exactly one element is $F$, and that it is $G$.

(a) If exactly one element is $F$, then $G(e(F))$ is true if and only if "the $F$ is $G$" is true in Russell's reading.

(b) One of the sentences $G(e(F))$ and $\neg G(e(F))$ is true, and only one, however many elements are $F$.

(c) If "the $F$ is $G$" is true in Russell's reading, then $G(e(F))$ is true. The converse can fail.

(d) Suppose that it is not so that exactly one element is $F$, that some element is $G$ and that some element is not. Then there are choices of stand-ins $e_1$ and $e_2$ such that $G(e_1(F))$ is true and $G(e_2(F))$ is false.
:::

*Proof.* If $x$ is the only element that is $F$, then $e(F) = x$, and both sentences in (a) say that $x$ is $G$. For (b), $e(F)$ is an element of $M$, and an element is $G$ or it is not.

If "the $F$ is $G$" is true, exactly one element is $F$, and (a) applies. That the converse can fail is what the tower has just shown. In numbers: no integer solves $x \cdot x = -1$. If $0$ stands in, then "the solution of $x \cdot x = -1$ is equal to $0$" has become true, and in Russell's reading it is false.

For (d) choose an element $u$ that is $G$ and an element $v$ that is not. Let $e_1$ and $e_2$ be like $e$, except that $e_1(F) = u$ and $e_2(F) = v$. This is allowed, because nothing is demanded of the value at $F$. $\blacksquare$

So (b) is the gain. There are no gaps any more, and "not" has only one meaning. One can calculate with such sentences as with all others. Part (a) says that nothing has been spoilt where the description fits. And (d) is the price. Where it does not fit, and some things are $G$ and others are not, no king decides whether the sentence is true. Our agreement does.

## Is the king of France a king?

:::write itself line
*The $F$ is $F$.* The smallest prime number is the smallest prime number. If exactly one tree in the park is older than all the others, then the oldest tree in the park is the oldest one there. Is $e(F)$ always $F$, for every choice of stand-ins?
:::

:::pause
Test it with the king who is made of iron. For which properties $F$ can you be sure that $e(F)$ is $F$, whatever has been agreed?
+++
The Eiffel Tower is not a king of France, so the claim is wrong. For a property that nothing has it is *always* wrong: whatever stands in, it does not have the property either. And $0$ is not a number $x$ with $x \cdot 0 = 1$.

One can be sure in two cases. If exactly one element is $F$, then $e(F)$ is this one. If *every* element is $F$, then $e(F)$ is $F$ as well, since it is an element. In all other cases some element is not $F$, and somebody might have agreed on that one.
:::

So **"the $F$" still sounds as if it were $F$, and it may not be.** [Gottlob Frege][^danger], who built a language for proofs long before there were computers, saw this danger in the "the" of our everyday language. Suppose, he wrote in 1893, that there were no irrational numbers, and that we still gave the name "the positive square root of 2" something to stand for:

> "then this would have no connection with the way in which the name was formed, and one could not infer that it was a positive square root of 2, and yet we would be only too inclined to infer it."

[^danger]: *Read, and translated here.* Frege, *Grundgesetze der Arithmetik*, volume 1 (1893), § 11, pages 19 and 20, [open here](https://archive.org/details/bub_gb_LZ5tAAAAMAAJ). "… so hätte diese keinen Zusammenhang mit seiner Bildung, und es dürfte nicht geschlossen werden, dass sie eine positive Quadratwurzel aus 2 wäre, und doch wären wir nur zu geneigt, das zu folgern."

In his own language, he adds, this danger is entirely avoided. There it is laid down once and for all what such a name stands for. But whoever wants to go from the name to the property has to know something more, there too, for instance that exactly one thing has it.

::drills chair

## What Frege put on the chair

Frege needed a substitute for the word "the" in his language, in which every name had to stand for something. His [agreement][^frege] distinguishes two cases, and it is not "take $0$":

- If exactly one object falls under the concept, the name stands for this object. So "the thing that gives 5 when it is increased by 3" stands for 2.
- If not, the name stands for the *extension* of the concept. This is, roughly, all things that fall under it taken together as one object.

[^frege]: *Read.* The same section, pages 18 to 20. "Hierin haben wir einen Ersatz für den bestimmten Artikel der Sprache" (in this we have a substitute for the definite article of language). Frege treats extensions as objects among the others. In a letter Bertrand Russell showed him that the system of this work runs into a contradiction: see the article ["Russell's Paradox"](https://plato.stanford.edu/entries/russell-paradox/) in the *Stanford Encyclopedia of Philosophy*, *read*. The idea of a stand-in does not need extensions. One chosen object for all cases, as with our tower, is a simpler form of the idea. The *Encyclopedia* credits it to Frege, and says that it follows a formulation by Rudolf Carnap ([section 5.1](https://plato.stanford.edu/entries/logic-free/), *read*).

:::pause
What does "the square root of 1" stand for in Frege's language? And "the king of France", at a time without a king?
+++
Both $1$ and $-1$ are square roots of $1$. So the name stands for the extension of "square root of 1", which has these two in it. This is Frege's own example.

Nobody falls under "king of France". So the name stands for the extension of this concept, which is empty.
:::

Twelve years later [Russell looked at this solution][^russell]. He tells it with the king of France, who is to be the empty class, and with a man who has a fine family of ten: "the only son of Mr. So-and-so" is to be the class of all his sons. His verdict has two halves:

> "But this procedure, though it may not lead to actual logical error, is plainly artificial, and does not give an exact analysis of the matter."

[^russell]: *Read.* Russell, "On Denoting", *Mind* 14 (1905), [open here](https://en.wikisource.org/wiki/On_Denoting).

:::pause
Is this an objection that Frege has to answer? What does each of the two want to have?
+++
Russell wants an *analysis*: what do we say when we use such a phrase? He can point out that nobody who speaks of the king of France means the empty class. So for him the agreement fails as an analysis.

In the passage above Frege offers a *substitute* for the "the" of our language, and he offers it because the original is dangerous. A substitute need not mean the same. It has to be clear, and to agree with the original where the description fits. The second is what (a) says, if one measures by Russell's reading.

That the two want different things is our way to put it. One can also hold that a substitute which takes a king for a class has gone too far.
:::

## Where the condition goes

Now to the question whether one can trust the machine. Here is an old trick. Somebody proves that $2 = 1$:

1. Let $a = b = 1$. Then $(a + b)(a - b) = b\,(a - b)$, since both sides are $0$.
2. Divide both sides by $a - b$.
3. Cancel $a - b$ on each side. So $a + b = b$, and this is $2 = 1$.

Everybody knows what is wrong: in the second line we divide by $0$, and this is forbidden. But in the machine it is *not* forbidden. Dividing by $0$ gives $0$. So does it accept the proof?

:::write where proof
Go through the three lines with the agreement $x/0 = 0$ for every $x$. Which step fails now, and why?
+++ hint
Write down what each side is after the second line, as a number.
+++
The first line is true: $0 = 0$.

The second line is fine now. If two numbers are equal, one gets equal numbers when one divides them by the same thing. Both sides are $0/0$, and this is $0$.

The third line is wrong. To cancel $a - b$ one uses that $\dfrac{x\,c}{c} = x$. With the agreement this is true for $c \ne 0$. For $c = 0$ the left side is $0$, whatever $x$ is. So the rule must be stated with the condition $c \ne 0$, and here $c = a - b = 0$.
:::

This is what happens in Lean. The rule for cancelling is a theorem there, and it has the condition $c \ne 0$. Whoever wants to use it must first prove that $c \ne 0$. [Kevin Buzzard][^buzzard], a number theorist who explained this to other mathematicians in 2020, puts it like this:

> "In other words, the problem simply shows up at a different point in the argument."

[^buzzard]: *Read.* Buzzard, "Division by zero in type theory: a FAQ", 5 July 2020, [open here](https://xenaproject.wordpress.com/2020/07/05/division-by-zero-in-type-theory-a-faq/). "It just means that Lean's / symbol doesn't mean mathematical division."

The condition has not disappeared. **It has moved from the grammar into the theorems.** In school you may not even *write* $x/0$. In Lean you may write it, but the rules that need $c \ne 0$ tell you nothing about it. With the king of France it is the same. "The $F$ is $F$" does not hold for every $F$. True is this: *if exactly one thing is $F$, then the $F$ is $F$.*

::drills condition

## Is it a good idea?

[Buzzard tells][^inconvenient] how he came to it. At first he had set up square roots "the sensible way", only for numbers that are not negative. Then every time he wrote a root, he had to add a proof that the number under it was not negative, and in the next line he had to add it again. Then he was shown the way that is usual in Lean: allow all numbers, and put the condition into the theorems. He does not claim that the agreement is closer to the truth. The two ways are "mathematically equivalent", and this one is "simply more convenient" when mathematics is written for such a program.

[^inconvenient]: *Read.* The same article. "The idiomatic way to do it is to allow garbage inputs like negative numbers into your square root function, and return garbage outputs. It is in the theorems where one puts the non-negativity hypotheses."

[Several people answered][^comments] below his article. Here are three, who do not agree with each other either.

- Martin Escardó is against it. A definition is made here for technical reasons and not for mathematical ones, and one then has to explain to students why $1/0$ makes no sense and is $0$ all the same. "The formalization of mathematics should be as close as possible to the way we think about it". If something is tedious, "*the computer* should offer better support".
- For Sebastian Reichelt $1/0 = 0$ is "actually the least harmful" case. Much worse is $0 - 1 = 0$ for the natural numbers. Read literally, as the usual subtraction, this is false, since there $0 - 1$ is $-1$. (For a subtraction that is defined to stop at $0$ it is true.) So it becomes more likely that a definition or a theorem "does not say what it is intended to say". He too disagrees with Buzzard's conclusion. In his view the program should make the usual definitions convenient.
- Neel Krishnaswami defends just this subtraction. For the natural numbers it is the "mathematically correct definition", because of [the way it fits to addition][^adjoint]. But he too warns against choices that please the machine rather than the mathematician.

[^comments]: *Read.* The comments of 5 and 6 July 2020 under the same article. Buzzard answers Escardó that one could set it up the other way, "and have 1/0 literally not make sense".

[^adjoint]: Let $a \mathbin{\dot-} b$ be $a - b$ if $a \ge b$, and $0$ otherwise. Then for all natural numbers $a$, $b$ and $c$: $a \mathbin{\dot-} b \le c$ if and only if $a \le c + b$. The word for such a fit, which he uses, is *adjoint*.

So the logicians' question has come back as a question about tools. A theorem that carries its condition, such as the one for cancelling, holds with every agreement. What these people discuss is whether to make such an agreement at all, and which one serves those who read and write proofs. If you read "$1/0$" in the usual way where something else has been agreed, you misread a true theorem.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If there is anything at all, one can choose something to stand in wherever not exactly one thing fits. Then every sentence is true or false.
- Where the description fits, nothing changes. Where it does not, the truth value depends on the agreement, unless everything or nothing has the property that is asserted.
- "The $F$ is $F$" needs a reason. It is certain if exactly one thing is $F$, or if everything is.
- The condition does not disappear. It moves into the theorems.
- When you read a result with a name in it, ask what the name stands for in the cases that nobody thinks of.
:::

## Problems

:::write laws proof | Which rules survive?
Let $a$, $b$ and $c$ be rational numbers, and let $x/0 = 0$ for every $x$. Which of these rules hold for all $a$, $b$, $c$, without any condition?

1. $\dfrac{a + b}{c} = \dfrac ac + \dfrac bc$

2. $\dfrac ab \cdot b = a$

3. $\dfrac{1}{1/a} = a$

4. $\dfrac{a\,c}{b\,c} = \dfrac ab$
+++ hint
For numbers that are not $0$ under a fraction line all four are the usual rules. So look only at the cases in which there is a $0$ below.
+++
1. This holds. For $c = 0$ both sides are $0$, since $0 + 0 = 0$.

2. This does not hold. For $b = 0$ the left side is $0$. With $a = 1$ the rule would say $0 = 1$. It is true if $b \ne 0$ or $a = 0$.

3. This holds. For $a = 0$ we have $1/a = 0$, so the left side is $1/0 = 0$, and this is $a$.

4. This does not hold. For $c = 0$ the left side is $0$, and with $a = b = 1$ the right side is $1$. If $c \ne 0$ it holds, for $b = 0$ as well.

You cannot tell from the look of a rule whether it survives. This is why it has to be proved again, with the agreement, for every rule.
:::

:::write forced proof | Not quite free
Nothing seems to force us to take $0$. Suppose that somebody agrees on other values: for every rational number $a$ they choose some rational number as the value of $a/0$. (This leaves more freedom than the stand-ins above. The properties $x \cdot 0 = 1$ and $x \cdot 0 = 2$ are the same, since no number has them. So one choice of stand-ins $e$ would give $1/0$ and $2/0$ the same value.) But they want to keep the rule for multiplying fractions without any condition:

> $\dfrac ab \cdot \dfrac cd = \dfrac{a\,c}{b\,d}$ for all rational numbers $a, b, c, d$.

1. Show that then $a/0 = 0$ for every $a$.
2. Show that with $a/0 = 0$ the rule does hold.
+++ hint
Use the rule with $b = 0$, and choose $c$ and $d$ so that $c/d$ is an ordinary fraction other than $1$ and $a\,c = a$.
+++
1. Take $b = 0$, $c = 1$ and $d = 2$. The rule says that $\dfrac a0 \cdot \dfrac12 = \dfrac{a}{0}$, since $0 \cdot 2 = 0$. A number that is equal to its half is $0$. So $a/0 = 0$.

2. If $b$ and $d$ are both not $0$, it is the usual rule. If one of them is $0$, then one factor on the left is $0$, so the left side is $0$. On the right $b\,d = 0$, so the right side is $0$ as well.

Nothing in the meaning of "the number $x$ with $x \cdot 0 = a$" settles what $a/0$ is. But whoever wants to keep a rule without conditions may have no choice left. So an agreement can be more than a whim, though it still does not tell us what $1/0$ "really" is.
:::
