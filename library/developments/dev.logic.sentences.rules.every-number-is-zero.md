---
id: dev.logic.sentences.rules.every-number-is-zero
title: What is a proof?
status: draft
commission: the reading "rules" of the inquiry "sentences" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.sentences.rules.every-number-is-zero/checks/
mathematics: dev.logic.sentences.rules.every-number-is-zero/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Every number is zero. Here is the proof.

*Assume that $x$ is zero. Then $x$ is zero. As $x$ was arbitrary, every number is zero.*

Three short sentences, and each of them sounds like a thousand sentences in good books. One assumes something. One says what follows. One notes that $x$ was arbitrary.

:::write guess line
Which word is wrong, and why?
:::

You surely feel what is wrong. But "I feel it" is not enough, if the proof has two hundred pages. Could one check a proof *without understanding it*, as one checks an addition? For this one would have to say exactly what a proof is, and which steps are allowed.

## Every line has two halves

Listen to somebody who proves something: "Assume that $\sqrt{2}$ is a fraction. … So the numerator is even. … This is a contradiction. So $\sqrt{2}$ is no fraction." The sentence "the numerator is even" in the middle is not simply claimed. It is claimed *under an assumption*. In the last sentence the assumption is gone.

So one has to keep books. Each line of a proof has two halves: on the left what is assumed at the moment, and on the right what is claimed. We write

$$\Gamma \vdash \varphi$$

for "from the assumptions $\Gamma$ one gets $\varphi$". Here $\Gamma$ is a finite set of formulas, which may be empty, and $\Gamma, \psi$ means that $\psi$ is assumed as well.

:::aloud
$\Gamma\vdash\varphi$ | gamma proves phi
:::

For each sign there are rules of two kinds. How does one *prove* a statement with this sign? And how does one *use* it, once one has it? You know all the answers, for they are what one says in a proof.

| sign | to prove it | to use it |
|:-:|---|---|
| $\varphi \land \psi$ | prove both | take one of the two |
| $\varphi \lor \psi$ | prove one of the two | distinguish two cases |
| $\varphi \to \psi$ | assume $\varphi$ and prove $\psi$ | if you have $\varphi$ too, you get $\psi$ |
| $\forall x \, \varphi$ | "let $x$ be arbitrary", and prove $\varphi$ | insert what you like for $x$ |
| $\exists x \, \varphi$ | give an example | "there is one, call it $x$" |

Then there are three more: what is assumed may be claimed; everything is equal to itself, and equals may be put in place of equals, if no letter is caught by a quantifier; and there is the proof by contradiction. Let $\bot$ stand for a statement that is always false. "Not $\varphi$" is the same as $\varphi \to \bot$. *From $\Gamma, \neg \, \varphi \vdash \bot$ follows $\Gamma \vdash \varphi$.* In the same way each entry of the table can be written with its assumptions. To prove "if", for example: from $\Gamma, \varphi \vdash \psi$ follows $\Gamma \vdash \varphi \to \psi$.

Most of these need no comment. For "every" and "some" we have to be exact.

:::atom logic.sentences.rules | The rules for "every" and "some"
*To prove "every":* from $\Gamma \vdash \varphi$ follows $\Gamma \vdash \forall x \, \varphi$, **if $x$ does not occur free in any assumption of $\Gamma$**.

*To use "every":* from $\Gamma \vdash \forall x \, \varphi$ follows $\Gamma \vdash \varphi[t / x]$, if [no letter of $t$ is caught][^caught].

*To prove "some":* from $\Gamma \vdash \varphi[t / x]$ follows $\Gamma \vdash \exists x \, \varphi$, under the same condition.

*To use "some":* from $\Gamma \vdash \exists x \, \varphi$ and $\Gamma, \varphi \vdash \chi$ follows $\Gamma \vdash \chi$, if $x$ occurs free neither in $\chi$ nor in any assumption of $\Gamma$.

If $\Gamma \vdash \varphi$ can be obtained in finitely many steps by the rules, $\varphi$ is called *derivable* from $\Gamma$.
:::

[^caught]: $\varphi[t / x]$ arises from $\varphi$ if $t$ is put in place of each free $x$. What goes wrong if [a letter of $t$ is caught](/read/dev.logic.sentences.truth.square-is-two) by a quantifier has been seen: from "for each there is something else" one would get "there is something that is not itself".

So this is a proof: *a finite list of lines, each of which comes from earlier ones by a rule.* To check it one needs no idea of what it is about.

::drills books

## A proof, checked line by line

If there is one person who is awake at every hour, then at every hour somebody is awake. Let $R(x, y)$ say that $x$ is awake in the hour $y$, and let $\Gamma$ consist of the one formula $\exists x \, \forall y \; R(x, y)$. We abbreviate $\forall y \; R(x, y)$ by $\alpha$.

| | assumed | claimed | why |
|:-:|:-:|:-:|---|
| 1 | $\Gamma, \alpha$ | $\forall y \; R(x, y)$ | it is assumed |
| 2 | $\Gamma, \alpha$ | $R(x, y)$ | use "every" |
| 3 | $\Gamma, \alpha$ | $\exists x \; R(x, y)$ | $x$ is an example |
| 4 | $\Gamma, \alpha$ | $\forall y \, \exists x \; R(x, y)$ | $y$ was arbitrary |
| 5 | $\Gamma$ | $\exists x \, \forall y \; R(x, y)$ | it is assumed |
| 6 | $\Gamma$ | $\forall y \, \exists x \; R(x, y)$ | use "some", from 5 and 4 |

In words: "There is somebody who is always awake. Call them $x$. Take any hour $y$. Then $x$ is awake in it, so somebody is. As $y$ was arbitrary, this holds at every hour."

In line 4 the condition is fulfilled. The letter $y$ is not free in $\alpha$, since there it stands under $\forall y$, and it does not occur free in $\Gamma$. In line 6 the letter $x$ is free neither in $\Gamma$ nor in what is claimed, so "some" may be used, and the assumption $\alpha$ has disappeared from the left side. It served only to give the unknown person a name.

:::pause
[The other direction is false.](/read/dev.logic.sentences.quantifiers.always-awake) Try it all the same: from $\forall y \, \exists x \; R(x, y)$ one gets $\exists x \; R(x, y)$, and calls this person $x$. So now $R(x, y)$ is assumed. Which rule refuses the step to $\forall y \; R(x, y)$?
+++
The next step would be "as $y$ was arbitrary, $\forall y \; R(x, y)$". But now $y$ is free in the assumption $R(x, y)$. It is no longer arbitrary: $x$ has been chosen for *this* $y$.
:::

## Which word is wrong?

:::atom logic.sentences.false-generalise | It stands for anything, so it holds for everything?
In a proof one may pass from $\varphi$ to $\forall x \, \varphi$ at any place, whatever has been assumed.
:::

Let us write the proof of the beginning with both halves.

| | assumed | claimed | why |
|:-:|:-:|:-:|---|
| 1 | $x = 0$ | $x = 0$ | it is assumed |
| 2 | $x = 0$ | $\forall x \; x = 0$ | "$x$ was arbitrary" |

In line 2 the letter $x$ is free on the left side. So the rule forbids this step. *The wrong word is "arbitrary".* Something had been assumed about $x$, namely that it is zero. "Arbitrary" does not mean that one says so. It means that the letter does not stand free on the left. (And at the end the assumption was forgotten altogether. It still stands there.)

What would happen without the condition? From line 2 one gets $x = 0 \to \forall x \; x = 0$, now without any assumption. Here $x$ really is arbitrary, so this holds for every $x$. Insert $0$ for the free $x$, and as $0 = 0$, every number is zero.

::drills arbitrary

::live log-sentences/bookkeeping

## What the rules respect

A list of rules is easily made. But why *these*? How do we know that nobody, with two hundred pages of allowed steps, will derive that every number is zero?

(A structure always has at least one element.)

:::atom logic.sentences.soundness | What is derivable is true
Let $\varphi$ be derivable from $\Gamma$. Then for every structure and every assignment for which all formulas of $\Gamma$ are true, $\varphi$ is true as well.

In particular a sentence that is derivable without assumptions is true in every structure.
:::

*Proof.* Call a line $\Gamma \vdash \varphi$ *correct* if it has the property that is claimed. We show: **each rule leads from correct lines to a correct line.** Then all is done, for every line of a derivation is correct if the earlier ones are, and [strong induction](/read/dev.set.numbers.least.nobody-in-the-middle) on the number of the line does the rest.

Let all formulas of $\Gamma$ be true, for a structure $M$ and an assignment.

*To prove "if".* Let $\Gamma, \varphi \vdash \psi$ be correct. If $\varphi$ is false, $\varphi \to \psi$ is true. If $\varphi$ is true, then all of $\Gamma, \varphi$ is true, so $\psi$ is, and again $\varphi \to \psi$ is true.

*By contradiction.* Let $\Gamma, \neg \, \varphi \vdash \bot$ be correct. If $\varphi$ were false, all of $\Gamma, \neg \, \varphi$ would be true, and so $\bot$. But this is never true.

*To prove "every".* Let $\Gamma \vdash \varphi$ be correct, and let $x$ not be free in $\Gamma$. Give $x$ any element $m$. The formulas of $\Gamma$ do not notice this, because [only what is free counts](/read/dev.logic.sentences.truth.square-is-two). They remain true, and so $\varphi$ is true for this $m$. This holds for every $m$, so $\forall x \, \varphi$ is true.

*To use "some".* Let $\exists x \, \varphi$ be true. Then $\varphi$ is true if $x$ is given a suitable $m$. The formulas of $\Gamma$ do not notice the change, so all of $\Gamma, \varphi$ is true now, and hence $\chi$. And $\chi$ does not notice it either if we give $x$ its old value back.

*To use "every", to prove "some", and to put equals for equals.* [To insert the name $t$ is the same as to give the thing that it names](/read/dev.logic.sentences.truth.square-is-two), if no letter is caught. The other rules are read off from the definition of truth. $\blacksquare$

:::pause
At which place would the proof break down for the rule that proves "every", if its condition were left out?
+++
At "the formulas of $\Gamma$ do not notice this". If $x = 0$ belongs to $\Gamma$, it is true while $x$ is given $0$, and it becomes false as soon as $x$ is given something else. Then nothing is known about $\varphi$ any more.
:::

So the conditions on free letters are no whim. They are just what the proof needs.

Now we can answer. "Every number is zero" is false in the integers. So nobody will ever derive it without assumptions, nor from any that are true in the integers, with two pages or with two thousand. *One world in which the assumptions are true and the sentence is false rules out all proofs of it from these assumptions at once,* also those that nobody has written yet.

::drills one-world

## What no step changes

Stand back for a moment. The same thought occurs in many places. Here are three.

| to show that … | give | to show that not, give |
|---|---|---|
| a sentence is derivable without assumptions | a derivation | a world in which it is false |
| a set [is definable](/read/dev.logic.sentences.symmetry.which-hand) | a formula | a symmetry that moves it |
| one can reach a goal | a way | a property that no step loses |

To show that something can be done, do it. To show that it cannot, one would have to look through infinitely many attempts. One way out has served each time: *find a property that is there in the beginning, that no single step loses, and that the goal does not have.* In a derivation it is that the line is correct in a chosen structure. For formulas it is that a symmetry leaves alone what they define. (But a symmetry that moves the set need not exist: there are sets that have no formula although no symmetry moves them.) Such a thing is called an *invariant*. To find it is an art, and to use it is a proof by induction with a single line.

Our theorem has a converse, and it is much deeper: *if a sentence $\varphi$ is true in every structure in which all sentences of $\Gamma$ are true, then $\varphi$ can be derived from $\Gamma$.* (For formulas with free letters one has to allow one step more, to give a bound letter a new name. From $x = x$ our rules lead to $\forall y \; y = y$, but not to $\forall x \; x = x$, because $x$ is free on the left.) The few rules that you have known for so long [are enough][^elsewhere]. Nothing that follows escapes them. Kurt Gödel [proved this in 1929](https://plato.stanford.edu/entries/goedel/) for languages whose signs can be written in a list. It holds for all languages, and we only report it here.

[^elsewhere]: If all sentences are equations, [this can be proved in a few lines](/read/dev.alg.laws.derivation.rock-scissors-paper). One builds a world from the terms themselves, and lets two terms count as the same exactly if their equation can be derived. An equation that cannot be derived is false in this world.

So what is a proof? A list that can be checked without understanding, line by line, with two halves in each line. And yet nobody finds or enjoys a proof in this way. The rules say when a proof is *right*. They do not say why it is *good*.

:::recall guess
The word is "arbitrary". The letter $x$ stands free in an assumption that is still open.
:::

:::write whole-proof proof | The rules respect the truth, with nothing in front of you
Fix a structure with at least one element. Call $\Gamma \vdash \varphi$ correct if $\varphi$ is true for every assignment for which all formulas of $\Gamma$ are true.

1. Let $\Gamma \vdash \varphi$ be correct, and let $x$ not occur free in $\Gamma$. Show that $\Gamma \vdash \forall x \, \varphi$ is correct.
2. Let $\Gamma \vdash \exists x \, \varphi$ and $\Gamma, \varphi \vdash \chi$ be correct, and let $x$ occur free neither in $\Gamma$ nor in $\chi$. Show that $\Gamma \vdash \chi$ is correct.
3. Suppose that every other rule too leads from correct lines to a correct line. Why is $\bot$ not derivable without assumptions?
+++ hint
You may use that the truth of a formula depends only on what is given to its free variables.
+++
1. Take an assignment for which all of $\Gamma$ is true, and let $m$ be any element. Change the assignment by giving $m$ to $x$. As $x$ is not free in $\Gamma$, all of $\Gamma$ is still true, and so $\varphi$ is true for the changed assignment. This holds for every $m$. So $\forall x \, \varphi$ is true for the original one.

2. Take an assignment for which all of $\Gamma$ is true. Then $\exists x \, \varphi$ is true, so there is an element $m$ such that $\varphi$ is true if $x$ is given $m$. Change the assignment in this way. All of $\Gamma$ is still true, since $x$ is not free in it, and $\varphi$ is true too. So $\chi$ is true for the changed assignment. As $x$ is not free in $\chi$, it is true for the original one as well.

3. Every line of a derivation is correct: if all earlier lines are, then so is the next one, and strong induction gives all. If $\bot$ were derivable without assumptions, it would be true for every assignment, since no formula has to be true for this. The structure has an element, so there is an assignment. But $\bot$ is always false.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Each line of a proof stands under assumptions. Know at every moment which ones are open.
- "Let $x$ be arbitrary" is a promise: no open assumption says anything about $x$.
- "There is one, call it $x$" needs a letter about which nothing has been assumed, and the conclusion must not speak of this $x$.
- To show that something cannot be derived, look for a structure in which it is false and all assumptions are true.
- To show that a goal can never be reached, look for a property that the beginning has, that no step loses, and that the goal does not have.
:::

## Problems

::problem x.logic.sentences.derivable

:::write barber proof | The barber
In a village there is said to be a barber who shaves exactly those people of the village who do not shave themselves. The barber lives in the village too.

1. Write this as a sentence, with $R(x, y)$ for "$x$ shaves $y$".
2. Prove that it is false in every structure, whatever $R$ means. Which rules do you use?
3. Let $\varphi_0, \varphi_1, \varphi_2, \dots$ be formulas about the natural numbers, each with one free variable, and let $D$ be the set of all numbers $n$ for which $\varphi_n$ is false for $n$. Show with the second part that none of these formulas defines $D$.
+++ hint
What about the barber?
+++ hint
For the third part let $R(k, n)$ say that $\varphi_k$ is true for $n$.
+++
1. $\exists x \, \forall y \; \bigl( (R(x, y) \to \neg \, R(y, y)) \land (\neg \, R(y, y) \to R(x, y)) \bigr)$.

2. Suppose that there is such an $x$, and call it $x$ (*use "some"*). What holds for every $y$ holds for $x$ too (*use "every"*, with $x$ for $y$): $R(x, x)$ implies $\neg \, R(x, x)$, and $\neg \, R(x, x)$ implies $R(x, x)$. If $R(x, x)$, then $\neg \, R(x, x)$, which is a contradiction. So $\neg \, R(x, x)$ (*to prove "if"*, since "not" is "if … then $\bot$"). But then $R(x, x)$, a contradiction again. So there is no such $x$. (On the way one has also *used "and"* and *used "if"*.) No village has such a barber.

3. If $\varphi_k$ defined $D$, then for every $n$: $\varphi_k$ is true for $n$ exactly if $\varphi_n$ is false for $n$. That is, $R(k, n)$ holds exactly if $\neg \, R(n, n)$. So $k$ would be a barber among the numbers. There is none. This is the argument that showed that [some sets have no name](/read/dev.logic.sentences.symmetry.which-hand), and it does not even need that the list contains all formulas.
:::

:::write three-letters proof | Four rules for three letters
Here are rules that have nothing to do with truth. (They come from Douglas Hofstadter's book *Gödel, Escher, Bach*.) One writes words with the letters M, I and U. In the beginning one has the word MI. One may

- add a U at the end of a word that ends in I;
- double everything that comes after the first M, for example from MIU to MIUIU;
- replace III by U, anywhere;
- strike out UU, anywhere.

1. Get MUI.
2. Can one get MU?
+++ hint
For the first part make four letters I.
+++ hint
For the second count the letters I. What do the four rules do to their number, as far as division by $3$ is concerned?
+++
1. MI, MII, MIIII, and now replace the first three: MUI.

2. No. Let $n$ be the number of the letters I. In the beginning $n = 1$. The first and the last rule do not change $n$. The second doubles it. The third makes it smaller by $3$. If $n$ is not divisible by $3$, then neither is $2n$ nor $n - 3$. So by induction in no word that one can get is the number of the I divisible by $3$. In MU it is $0$, and $0$ is divisible by $3$.

   "The number of the I is not divisible by $3$" plays here the part that "the line is correct" played for the rules of proof: it holds in the beginning, every step respects it, and it fails for what one would like to reach.
:::
