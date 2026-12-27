---
id: dev.logic.objects.evidence.name-the-numbers
title: What does a proof of "and", "or" and "if" consist of?
status: draft
commission: the reading "evidence" of the inquiry "proof-objects" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.objects.evidence.name-the-numbers/checks/
mathematics: dev.logic.objects.evidence.name-the-numbers/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Can an irrational number, raised to an irrational power, be rational? Yes. Here is the proof.

Look at the number $c = \sqrt{2}^{\sqrt{2}}$. If $c$ is rational, we are done, since $\sqrt{2}$ is irrational. If $c$ is irrational, raise it to the power $\sqrt{2}$:

$$c^{\sqrt{2}} = \sqrt{2}^{\,\sqrt{2} \cdot \sqrt{2}} = \sqrt{2}^{\,2} = 2 .$$

This is rational, and we are done as well. (The proof is usually credited to [a short note by Dov Jarden](https://oeis.org/A078333) from 1953.)

Very well. *Now name the two numbers.*

:::write guess line
Are they $\sqrt{2}$ and $\sqrt{2}$, or $c$ and $\sqrt{2}$? The proof does not say. Is something wrong with it? What do you know after it that you did not know before?
:::

Nobody doubts the proof. And yet something is missing that one had been promised. "There are two numbers", it said, and when we hold out our hand, it stays empty. To say what is missing we have to ask what one *has* when one has a proof.

## What you have in your hand

Somebody claims "$A$ and $B$". What must they give you, so that you are content? A proof of $A$ and a proof of $B$: a pair. And if they claim "$A$ or $B$"? One of the two is enough, but they must say *which* one it is.

:::pause
And what must somebody give you who claims "if $A$, then $B$"? They need not know whether $A$ is true.
+++
Something with which you can get a proof of $B$ as soon as you have a proof of $A$. That is a *function*: it takes proofs of $A$ and returns proofs of $B$.
:::

So let us take a statement as the set of its proofs, or, as one says here, as a *type*, and its proofs as the elements of this type. $a : A$ is read "$a$ is an element of $A$", or "$a$ is a proof of $A$". Pairs, elements of one of two sets with a sign saying of which, and functions [we know](/read/dev.set.maps.by-parts.known-in-pieces) from sets. For each there is a way to make it and a way to use it:

:::aloud
$a : A$ | a in A, or: a proves A
$\pi_1 p$ | pi one of p
$\lambda x.\, t$ | lambda x, t
:::

:::atom logic.typed.types | Making and using
| | made from | used by |
|---|---|---|
| $A \times B$ | $(a, b)$ | $\pi_1 p : A$, $\pi_2 p : B$ |
| $A + B$ | $\operatorname{inl} a$ or $\operatorname{inr} b$ | cases |
| $A \to B$ | $\lambda x. \, t$ | $f \, a : B$ |
| $\mathbf{0}$ | nothing | $\operatorname{abort} z$ |

Here $a : A$, $b : B$, $p : A \times B$, $f : A \to B$ and $z : \mathbf{0}$. The function that sends $x$ to $t$ is written $\lambda x. \, t$, where $t : B$ may contain the variable $x : A$. Let $c : A + B$, and let $t : C$ be made with an $x : A$, and $u : C$ with a $y : B$. Then
$$\operatorname{case}(c, \; x. \, t, \; y. \, u) : C$$
is $t$ with $a$ for $x$ if $c = \operatorname{inl} a$, and $u$ with $b$ for $y$ if $c = \operatorname{inr} b$.
:::

So $\times$, $+$ and $\to$ are "and", "or" and "if". The letters $P, Q, \dots$ stand for *basic types*, statements of which nothing is known.

The words left and right are hidden in $\operatorname{inl}$ and $\operatorname{inr}$. The empty type $\mathbf{0}$ has no way to make an element: it is the statement that is never proved, which one also writes $\bot$. Whoever has an element of it, for instance from an assumption that cannot be kept, gets [an element of every type][^abort], $\operatorname{abort} z$. And "not $A$" is $A \to \mathbf{0}$, a function that would make something impossible out of a proof of $A$.

[^abort]: From something false everything follows. One may think of it like this: from the empty set there is a function to every set, and nobody ever has to say what it does.

What has been made and is then used can be computed: $\pi_1 (a, b)$ is $a$, and $(\lambda x. \, t) \, a$ is $t$ with $a$ in the place of $x$.

Let us prove something by hand. From "$A$ and $B$" follows "$B$ and $A$". So we need a function that makes an element of $B \times A$ from an element $p$ of $A \times B$. Here it is: $\lambda p. \, (\pi_2 p, \pi_1 p)$. *The proof is a program that exchanges the members of a pair.*

:::pause
If "$A$ or $B$" is refuted, then $A$ is refuted and $B$ is refuted. Write down the proof: an element of
$$\neg (A + B) \to (\neg A \times \neg B) .$$
+++
We are given an $f : (A + B) \to \mathbf{0}$, and must return a pair of functions. The first takes an $x : A$ and has to reach $\mathbf{0}$. It can, for $\operatorname{inl} x$ is in $A + B$, and there $f$ can be applied. So
$$\lambda f. \; \bigl( \lambda x. \, f (\operatorname{inl} x), \; \lambda y. \, f(\operatorname{inr} y) \bigr) .$$
There was hardly a choice. One looks at what one has and at what is wanted, and puts them together like pieces of a puzzle.
:::

## The same rules twice

Compare this with [the rules of proof](/read/dev.logic.sentences.rules.every-number-is-zero). To prove "$A$ and $B$", prove both: this is the pair. To prove "if $A$, then $B$", assume $A$ and prove $B$: this is $\lambda x. \, t$, and the assumption is the variable $x$. From "if $A$, then $B$" and $A$ follows $B$: this is $f \, a$. A proof by cases is $\operatorname{case}$, and $\pi_1$, $\pi_2$, $\operatorname{inl}$ and $\operatorname{inr}$ belong to the simple rules for "and" and "or". The rules are not only similar. They are the same, once with proofs written out and once without, and with one exception.

:::atom logic.typed.proofs | A proof is a term
Let $A_1, \dots, A_n$ and $B$ be types that are made from basic types and $\mathbf{0}$ with $\times$, $+$ and $\to$. Read as formulas, $B$ can be deduced from $A_1, \dots, A_n$ by the *intuitionistic* rules exactly when there is a term $t : B$ that is made by the rules of the table from variables $x_1 : A_1, \dots, x_n : A_n$.

The intuitionistic rules are those for assumptions, "and", "or" and "if", and the rule that everything follows from $\bot$.
:::

*Proof.* Walk through the term from the inside to the outside, and write down for each part only its type. This is a deduction, line by line. Conversely walk through the deduction, and write in each line a term beside the formula. Each rule tells which one. $\blacksquare$

[^contradiction]: *If the assumption "not $A$" leads to a contradiction, then $A$.* With terms: from a function in $(A \to \mathbf{0}) \to \mathbf{0}$ one would have to make an element of $A$.

We have left aside "every", "some" and "equal". Of the other rules of the earlier list one is missing here, [the rule of contradiction][^contradiction]. It gives, among other things, "$A$ or not $A$" for every $A$, which is called the *law of the excluded middle*. What would a proof of this be in our new sense? For *every* statement $A$ one would have to say which of the two it is, and then prove it. Nobody can do this. For that one would have to know everything.

There it is, the empty hand of the beginning. The proof said "$c$ is rational or not", and nobody had told it which.

::drills terms

## How does one show that there is no term?

"Nobody can do this" is a feeling and no proof. Perhaps there is a clever term of the type $P + \neg P$ for a basic type $P$ after all, that nobody has found? There are infinitely many terms, and we cannot try them all. But this kind of difficulty we have met. *Find a property that no step loses, and that the end does not have.*

So far such properties came from truth: no rule leads from true to false. But "$P$ or not $P$" is always true, so this is of no use. We need *more values than two*.

:::atom logic.typed.heyting | More values than two
A *Heyting algebra* is a set $H$ of values with [an order][^order] $\le$ such that

- there are a least value $0$ and a greatest value $1$;
- any two values $a, b$ have a greatest lower bound $a \land b$ and a least upper bound $a \lor b$;
- for any two values $a, b$ there is a value $a \to b$ such that for all $c$ in $H$
  $$c \le a \to b \quad \text{exactly when} \quad c \land a \le b .$$

One writes $\neg a$ for $a \to 0$.
:::

[^order]: For all $a, b, c$: $a \le a$; if $a \le b$ and $b \le a$, then $a = b$; if $a \le b$ and $b \le c$, then $a \le c$. It is allowed that neither $a \le b$ nor $b \le a$. The greatest lower bound of $a$ and $b$ is a value below both that is above every other such value, and the least upper bound is the same the other way round.

The last condition is the rule for "if" itself: *to get from $c$ to "if $a$, then $b$", take $a$ in addition, and get to $b$.* So $a \to b$ is the largest value that together with $a$ stays below $b$.

The smallest example with more than two values has three, $0 < \frac{1}{2} < 1$. There $a \land b$ is the smaller and $a \lor b$ the larger of the two. If $a \le b$, then every $c$ satisfies $c \land a \le b$, so $a \to b$ is $1$. If $a > b$, only the $c \le b$ do, so $a \to b$ is $b$.

Give each variable of a formula a value, and calculate with $\land$, $\lor$, $\to$, and $0$ for $\bot$. Then the formula gets a value too.

:::pause
Let $p$ have the value $\frac{1}{2}$. What are the values of $\neg p$, $\neg\neg p$, $p \lor \neg p$ and $\neg\neg p \to p$?
+++
$\neg \frac{1}{2} = \bigl(\frac{1}{2} \to 0\bigr) = 0$, and $\neg 0 = 1$. So $\neg\neg p$ has the value $1$. Then $p \lor \neg p$ has the value $\frac{1}{2}$, and $1 \to \frac{1}{2}$ is $\frac{1}{2}$ as well.
:::

:::atom logic.typed.heyting-complete | What can be deduced has the value 1
1. If $B$ can be deduced from $A_1, \dots, A_n$ by the intuitionistic rules, then in every Heyting algebra, whatever values the variables have, the greatest lower bound of the values of $A_1, \dots, A_n$ is $\le$ the value of $B$. Without assumptions the value of $B$ is $1$.
2. If $B$ has the value $1$ in all Heyting algebras for all values of the variables, then $B$ can be deduced without assumptions.
3. $p \lor \neg p$, $\neg\neg p \to p$ and $\neg p \lor \neg\neg p$ cannot be deduced without assumptions.
:::

*Proof of the first part.* We check that no rule loses the property. Let $g$ be the greatest lower bound of the values of the assumptions, and $g = 1$ if there are none. An assumption has a value above $g$. For "and" it is clear. For "if" the condition for $\to$ was made: if $g \land a \le b$, then $g \le a \to b$. And if $g \le a \to b$ and $g \le a$, then $g = g \land a \le b$. Only "or" needs an idea.

:::pause
Let $g \le a \lor b$, and suppose that $g \land a \le c$ and $g \land b \le c$. Show that $g \le c$. (This is a proof by cases.)
+++
$g \land a \le c$ says $a \le g \to c$. In the same way $b \le g \to c$. So $g \to c$ is an upper bound of $a$ and $b$, and hence $a \lor b \le g \to c$. Then also $g \le g \to c$, and this says $g \land g \le c$.

The arrow has helped to move $g$ to the other side, out of the way, and later to fetch it back.
:::

And if $g \le 0$, then $g$ is below everything. $\blacksquare$

*Of the third part*, two formulas are done: with $p = \frac{1}{2}$ they have the value $\frac{1}{2}$, and not $1$. So for a basic type $P$ there is no term of the type $P + \neg P$ [without assumptions][^special], however clever. For the third formula three values are not enough, since there $\neg p$ is $0$ or $1$. But there is an example that one can see. Take as values [the open sets][^open] of the line, and as order "is contained in". Then $\land$ and $\lor$ are intersection and union, $U \to V$ is the largest open set $W$ with $W \cap U \subseteq V$ (the union of all such $W$), and $\neg U$ is the largest open set that does not meet $U$.

[^special]: For special types there may be one. For $\mathbf{0}$ in the place of $P$ take $\operatorname{inr}(\lambda x. \, x)$.

[^open]: ![open]
  A set $U$ of points of the line is *open* if with each of its points it contains all points of a small interval around it. Above: $U$, all $x > 0$. Below: $\neg U$, all $x < 0$. Both go on without end. The hollow point $0$ is in neither.

Let the value of $p$ be the set $U$ of all $x > 0$. Then $\neg p$ is the set of all $x < 0$, and $\neg\neg p$ is $U$ again. The union of the two is not the whole line. The point $0$ is missing. *At the border one cannot decide*, for in every interval around $0$, however small, there are points of both sides. (Such worlds of open sets [are found everywhere](/read/dev.top.limits.continuity.open-sets-only).)

*Of the second part* only the idea. Take the formulas themselves as values, count two of them as one if each can be deduced from the other, and let $A \le B$ mean that $B$ can be deduced from $A$. The rules of proof say precisely that this is a Heyting algebra. If each variable has itself as its value, then each formula has itself as its value. So if $B$ always has the value $1$, then in particular it has it here, and this means that it can be deduced. (The integers were made with the same trick: [take the question itself as the answer](/read/dev.set.numbers.pairs.minus-times-minus).)

The third part refutes a hope that one easily has:

:::atom logic.lambda.false-classical | Are two values enough?
"If a formula made from variables with 'and', 'or', 'if' and $\bot$ is true for all truth values of its variables, then it has an intuitionistic proof."
:::

It is false: $p \lor \neg p$ is true for both truth values, and has no intuitionistic proof.

::drills values

::live log-objects/own-open-set

## The merchant

So "$P$ or not $P$" cannot be proved here for a basic type $P$. Can it be *refuted*? Is there perhaps a statement for which neither side holds?

A merchant offers you a closed box. "In it," he says, "is either a piece of gold, or a voucher. And on the voucher it says: *whoever brings me a piece of gold gets the moon.*" You know that he cannot give anybody the moon. You also know that he has no idea whether there is any gold in this country. And still he offers you the box without hesitation. How can he be so sure of himself?

You open the box: a voucher. You travel for years, and one day you have a piece of gold. You go to the merchant and ask for the moon. He looks at the gold, takes it, and says: "I see that I have made a mistake. In the box *was* a piece of gold. Here it is." And he hands you your own gold. (Philip Wadler [tells such a story](https://homepages.inf.ed.ac.uk/wadler/papers/dual/dual.pdf) of the devil and a billion dollars, and says that Peter Selinger tells a similar one.)

Gold is $P$, and the moon is $\mathbf{0}$. The merchant's trick is a term:

$$\lambda k. \; k \bigl( \operatorname{inr} ( \lambda x. \, k ( \operatorname{inl} x ) ) \bigr) \; : \; \neg\neg (P + \neg P) .$$

:::pause
Read the term. What do you, the customer, have to do with $k$? At which place does the merchant change his mind?
+++
$k : (P + \neg P) \to \mathbf{0}$ is a customer who claims to be able to refute every box. First $k$ gets the box $\operatorname{inr}(\dots)$, with the voucher $\lambda x. \dots$ in it. If $k$ ever uses the voucher, with a piece of gold $x$, then the voucher calls $k$ *a second time*, now with the box $\operatorname{inl} x$, in which this very gold lies.

So $k$ stands in the term twice, with two different boxes, and the second is only opened if the voucher is used. Whoever claims to have a refutation has to put up with this, for a function can be applied as often as one likes.
:::

So nobody can refute "$P$ or not $P$". There is no statement for which it is false. One only cannot say, for each statement, which side it is.

Now we can say what the proof at the beginning has given us. It has *not* given two numbers. It has shown that whoever claims that there are none is wrong: if there were none, $c$ would not be rational, because of $\sqrt{2}$ and $\sqrt{2}$, and then $c$ and $\sqrt{2}$ would be two such numbers. With the usual rule of contradiction this is the same. In the new reading it is less. A proof of "there is" in the full sense would have to contain two numbers, and proofs that they do what they should. Here is one.

> $a = \sqrt{2}$ and $b = 2 \log_2 3$. Then $a^b = 2^{\log_2 3} = 3$.

And $b$ is irrational: it is positive, and if $b = \frac{m}{n}$ with natural numbers $m, n \ge 1$, then $2^m = 2^{b n} = 3^{2n}$. But $2^m$ is even and $3^{2n}$ is odd.

(In fact $\sqrt{2}^{\sqrt{2}}$ is irrational too. But this follows from a theorem of Gelfond and Schneider of 1934, which is far deeper than everything here.)

:::recall guess
Nothing is wrong with the proof. It shows that such numbers cannot fail to exist. It does not say which they are, since it uses "rational or not" without knowing the side.
:::

:::write whole-proof proof | A term, and why there is none
1. Write down a term of the type $\neg\neg(P + \neg P)$, and say in words what it does.
2. Let $H$ be a Heyting algebra. Show that the rule of proof by cases loses nothing: from $g \le a \lor b$, $g \land a \le c$ and $g \land b \le c$ follows $g \le c$.
3. Let $P$ be a basic type. Show that there is no term of the type $P + \neg P$ without assumptions.
+++ hint
In the first part you have $k : (P + \neg P) \to \mathbf{0}$ and may use it twice.
+++ hint
In the second part move $g$ to the other side of $\le$.
+++
1. $\lambda k. \, k(\operatorname{inr}(\lambda x. \, k(\operatorname{inl} x)))$. Given a refutation $k$, one first hands it "not $P$". The proof of "not $P$" takes an $x : P$ and hands $k$ the other side, $P$ with the proof $x$.

2. From $g \land a \le c$ follows $a \le g \to c$, and from $g \land b \le c$ follows $b \le g \to c$. So $g \le a \lor b \le g \to c$. This says $g \land g \le c$, that is, $g \le c$.

3. No rule loses this property: the greatest lower bound of the values of the assumptions is $\le$ the value of what is claimed. Without assumptions this bound is $1$. So every formula that has a term without assumptions has the value $1$ in every Heyting algebra. With the values $0, \frac{1}{2}, 1$ let $p$ be $\frac{1}{2}$. Then $\neg p = 0$, and $p \lor \neg p = \frac{1}{2} \ne 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A proof can be an object: for "and" a pair, for "or" a side with its proof, for "if" a function.
- The rules of proof, except the rule of contradiction, are the rules for making and using such objects.
- "$P$ or not $P$" has no proof of this kind that is the same for all $P$, but nobody can refute it either.
- To show that something has no proof of this kind, look for more values than two, such that no rule loses anything and the statement does not get the value $1$.
- Of a proof one may ask not only whether it convinces, but what one has in one's hand after it.
:::

## Problems

(Formula (e) you have already met, at the merchant's.)

::problem x.logic.typed.which

:::write twice-not proof | What does "not not" do to a set?
Let $H$ be a Heyting algebra.

1. Show that $a \le \neg\neg a$, and that $a \le b$ gives $\neg b \le \neg a$. Conclude that $\neg\neg\neg a = \neg a$.
2. Take the open sets of the line. What is $\neg\neg U$ if $U$ is the whole line without the point $0$? What if $U$ is the set of all $x$ with $0 < x < 1$ or $1 < x < 2$? Say in words what $\neg\neg$ does to an open set.
3. Show that these two are equivalent for $H$: $a \lor \neg a = 1$ for all $a$; $\neg\neg a = a$ for all $a$.
+++ hint
$c \le \neg a$ says exactly that $c \land a = 0$. This is all one needs in the first part.
+++ hint
In the third part, for the direction from the second to the first, calculate $\neg(a \lor \neg a)$.
+++
1. $c \le \neg a$ means $c \land a \le 0$. For $c = \neg a$ this gives $\neg a \land a = 0$, and this also says $a \le \neg\neg a$. If $a \le b$, then $\neg b \land a \le \neg b \land b = 0$, so $\neg b \le \neg a$. Apply this to $a \le \neg\neg a$: $\neg\neg\neg a \le \neg a$. And $\neg a \le \neg\neg(\neg a)$ is the first sentence for $\neg a$.

2. In the first case no nonempty open set misses $U$, since each contains an interval, and so points other than $0$. So $\neg U$ is empty, and $\neg\neg U$ is the whole line. In the second case $\neg U$ is the set of all $x$ with $x < 0$ or $x > 2$: the point $1$ does not belong to it, since every interval around $1$ meets $U$. So $\neg\neg U$ is the set of all $x$ with $0 < x < 2$. In words: $\neg\neg U$ consists of the points that have an interval around them in which every smaller interval meets $U$. So single missing points like these are filled in.

3. Let $a \lor \neg a = 1$ for all $a$. Put $g = \neg\neg a$. Then $g \le a \lor \neg a$, $g \land a \le a$ and $g \land \neg a = 0 \le a$. By the rule for cases $g \le a$, and $a \le g$ is the first part. Conversely, let $\neg\neg b = b$ for all $b$. For $b = a \lor \neg a$ we have $a \le b$ and $\neg a \le b$, so $\neg b \le \neg a$ and $\neg b \le \neg\neg a$. Thus $\neg b \le \neg a \land \neg\neg a = 0$, and $b = \neg\neg b = \neg 0 = 1$.
:::
