---
id: dev.set.numbers.least.nobody-in-the-middle
title: What can a proof by induction use?
status: draft
commission: the reading "least" of the inquiry "numbers" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.numbers.least.nobody-in-the-middle/checks/
mathematics: dev.set.numbers.least.nobody-in-the-middle/mathematics.yaml
assumes: []
---

All people have the same birthday. Here is the proof.

One person alone certainly has the same birthday as themselves. Now suppose that in every group of $n$ people all have the same birthday, and take a group of $n + 1$ people. Let them stand in a row. The first $n$ of them have the same birthday, and so have the last $n$. Those in the middle belong to both groups. So all $n + 1$ have the same birthday. By induction this is true for groups of every size.

:::write guess line
You were not born on the same day as everybody else. Which sentence is wrong?
:::

The proof has a first case, and it has a step from $n$ to $n + 1$. That is what one learns to do. If you have not found the mistake, you are in good company, and we shall need some pages to say it exactly.

## Everything below

Let us first look at a proof that is right. A post office sells only [stamps for $3$ and for $5$][^payable]. Which amounts can be paid exactly?

[^payable]: ![payable]
  Dark: the amounts that can be paid with stamps for $3$ and $5$. From $8$ on there is no gap in the picture.

It seems that from $8$ on everything can be paid. If we try the usual step, we are stuck: from stamps for $n$ one does not see how to get stamps for $n + 1$. But from stamps for $n - 3$ one does. One adds a stamp for $3$. So we should like to use the claim not for the number just before, but for an earlier one. May we?

:::atom set.numbers.least | Three ways to say it
1. *Strong induction.* Let $P$ be a property of natural numbers such that the following holds for every $n$: if all $m < n$ have the property $P$, then $n$ has it too. Then every natural number has the property $P$.
2. *A least element.* Every non-empty set of natural numbers has a least element.
3. *No way down for ever.* There is no endless sequence $n_0 > n_1 > n_2 > \dots$ of natural numbers.
:::

Strong induction looks as if it gave us something for nothing. In the step one may use much more than before: *everything below*. But it follows from ordinary induction, and the trick is worth remembering. Do not prove $P$ for $n$. Prove the stronger claim

$$Q(n) : \quad \text{all } m < n \text{ have the property } P .$$

$Q(0)$ is true, because there is no $m < 0$. If $Q(n)$ is true, then by the assumption $n$ has the property too. So all numbers up to $n$ have it, and [this is $Q(n + 1)$][^between]. By ordinary induction $Q(n)$ is true for every $n$, and then every number has the property $P$.

[^between]: Here one uses that $m < n + 1$ means $m \le n$: [nothing lies between $n$ and $n + 1$](/read/dev.set.numbers.laws.same-step).

:::pause
In ordinary induction there is a first case to be proved. Where has it gone in strong induction?
+++
It is hidden in the word "every". The step must be right for $n = 0$ too. There is nothing below $0$, so for $0$ one has to prove the property without any help.

Often a proof needs help that is not there for some other small numbers. These are first cases too, and one must find them oneself. Nobody asks for them.
:::

## The stamps, and the birthdays

*Claim:* every $n \ge 8$ can be paid. Here is a proof. *Let $n \ge 8$, and let all smaller numbers from $8$ on be payable. Then $n - 3$ is payable. Add a stamp for $3$. So $n$ is payable.*

:::pause
Is this proof complete? If not, which cases are missing?
+++
The number $n - 3$ is one of the "smaller numbers from $8$ on" only if $n - 3 \ge 8$, that is, if $n \ge 11$. For $n = 8, 9, 10$ the proof says nothing. We have to do these three by hand:

$$8 = 3 + 5 , \qquad 9 = 3 + 3 + 3 , \qquad 10 = 5 + 5 .$$

Now it is complete. And this was not a formality. The same words would prove that every $n \ge 7$ can be paid, and $7$ cannot.
:::

So here is the rule for all proofs of this kind. **For each number $n$ ask: is the help that I use really there?** Now ask this about the birthdays.

:::atom set.numbers.false-all-equal | All equal?
For every $n \ge 1$, any $n$ natural numbers $a_1, \dots, a_n$ are equal to each other.
:::

This is [the claim about the birthdays][^numbers-for-people], with numbers in place of people. The first case is right. And the step from $n$ to $n + 1$ is right for $n = 2$: of three people the first two agree, and the last two agree, and the one in the middle belongs to both pairs. It is right for $n = 3$, for $n = 4$ and for all others. But for $n = 1$? Two people stand in a row. The first *one* and the last *one* are the two groups, and **nobody is in the middle**.

[^numbers-for-people]: ![links]
  The dots are the sizes of the groups. An arrow means that the step is right there. A single one is missing.

One link in an endless chain is missing, and it is the first. All others hold. Indeed, *if* any two people had the same birthday, all people would. The proof proves this, and it is even interesting: to know that everybody agrees, it is enough to look at pairs.

::drills first-cases

## One theorem, three proofs

Take a claim that is needed all the time: *every natural number $n > 1$ is divisible by a prime number.* A number greater than $1$ is *prime* if it is not a product of two smaller numbers. Let us prove it with each of the three tools.

*By strong induction.* Let $n > 1$, and let the claim be true for all smaller numbers greater than $1$. If $n$ is prime, it is divisible by itself. If not, then $n = a \cdot b$ with $a, b < n$. Then $a > 1$, since otherwise $b$ would not be smaller. So $a$ is divisible by a prime number, and hence $n$ is.

*By a least element.* Look at all divisors of $n$ that are greater than $1$. There is at least one, $n$ itself. So there is a least one, $p$. If $p$ were a product of two smaller numbers $a$ and $b$, then $a > 1$ would be a divisor of $n$ too, and smaller than $p$. So $p$ is prime.

*By going down.* Begin with $n$. If it is not prime, go to a smaller divisor greater than $1$. If this is not prime, go to a smaller divisor of it, and so on. This cannot go on for ever. Where one must stop, one stands at a prime number.

::proofs three-tools

Three proofs, and in a sense it is one. The first looks up from below: everything smaller is settled. The third looks down from above: from a bad case there would be a worse one, and so on. And the second jumps at once to the place where the two meet. If a claim is false for some number, there is a *smallest* number for which it is false. For all below it is true, and from there one cannot go down any more.

:::pause
How does one get from each of the three statements to the next? Derive "a least element" from strong induction, and "no way down" from "a least element".
+++
*From strong induction to a least element.* Let $A$ be a set of natural numbers without a least element. We show that it is empty. Let $P$ be the property "is not in $A$". If all $m < n$ are not in $A$, then $n$ is not in $A$ either, for otherwise $n$ would be the least element. So by strong induction no number is in $A$.

*From a least element to no way down.* Let $n_0 > n_1 > n_2 > \dots$ be an endless sequence. The set of its members has a least element $n_k$. But $n_{k + 1}$ is smaller.
:::

The way back, from "no way down" to strong induction, is also short. Suppose that all $m < n$ having $P$ always implies that $n$ has it, and that some $n_0$ does not have it. Then some smaller $n_1$ does not have it either. So some $n_2 < n_1$ does not, and [so on for ever][^choice]. This is impossible.

[^choice]: "And so on" means a choice at each step. [Here a rule makes the choice](/read/dev.set.maps.choice.hats-in-a-line): take the smallest number without the property. Where there is no such rule, one needs a form of the axiom of choice.

What should one use? If the thing breaks into *smaller things of the same kind*, use strong induction. If one wants to *find* something, look for the least. If one wants to show that something is *impossible*, make a smaller example from every example.

::drills tools

## What does "below" mean?

A child has a bag with red and blue sweets, and plays a game with a very rich aunt. In each move the child eats one sweet.

- If it is blue, nothing else happens.
- If it is red, the aunt puts in [as many blue ones as she likes][^sweets]: ten, or a million.

The game ends when the bag is empty.

[^sweets]: ![sweets]
  Across: blue sweets. Up: red ones. A move goes one to the left, or one down and then as far to the right as the aunt likes.

:::pause yes
There are $3$ red sweets in the bag, and the aunt wants the game to go on for ever. Must it end all the same, whatever she does?
+++
She can make it last *as long as she likes*: when the first red sweet is eaten, she puts in as many blue ones as she likes. But it must end. Suppose that a game went on for ever. The number of red sweets never grows. So look at the *least* number of red sweets that occurs. From then on no red sweet is eaten any more, because this would make the number smaller. So from then on only blue ones are eaten, and nothing is added. The number of blue ones goes down for ever, and that is impossible.
:::

This is stranger than it looks. Before the game one cannot say how many moves it will have, not even roughly. *No number is large enough.* And still one can prove that it ends. An induction on the number of moves is of no use here, since there is no such number yet.

What helps is to say what "below" is to mean. For bags $(r, b)$ with $r$ red and $b$ blue sweets let us say that $(r', b')$ *lies below* $(r, b)$ if

$$r' < r , \quad \text{or} \quad r' = r \text{ and } b' < b .$$

So the red ones count first, and the blue ones only if the red ones are equal. It is how one looks up a word in a dictionary. Each move leads to a bag that lies below, whatever the aunt does. Between $(3, 0)$ and $(2, 0)$ there are infinitely many bags, $(2, 1), (2, 2), (2, 3), \dots$ And yet nobody can go down for ever.

So strong induction works for bags: *if a claim is true for a bag whenever it is true for all bags below it, then it is true for all bags.* The proof is the one that you know. If the claim were false for some bag, it would be false for one below, and so on for ever.

And now we can answer the question of the title. **A proof by induction can use everything that lies below. And "below" can mean anything, as long as nobody can go down for ever.** Numbers are only the first example. For formulas "below" are the parts of the formula, and for a tree its branches. [There are orders][^beyond] in which one can go up much further than all natural numbers, and still from each place only finitely many steps down.

[^beyond]: Sets that are ordered so that each non-empty subset has a least element are called *well-ordered*. With the axiom of choice every set can be ordered in this way, and then induction reaches every element of it.

::drills below

:::recall guess
The wrong sentence is "those in the middle belong to both groups", for $n + 1 = 2$. There is nobody in the middle. The help that the proof uses is there for all numbers but one.
:::

:::write whole-proof proof | A least element, with nothing in front of you
Use only ordinary induction, and that $m < n + 1$ means $m \le n$. Prove that every non-empty set of natural numbers has a least element.
+++ hint
Let $A$ be a set without a least element, and show that it is empty.
+++ hint
Do not prove by induction that $n$ is not in $A$. Prove that *no $m < n$* is in $A$.
+++
Let $A$ be a set of natural numbers without a least element. We show by induction on $n$ that no $m < n$ is in $A$.

For $n = 0$ there is no $m < 0$.

Let it be true for $n$. If $n$ were in $A$, it would be the least element of $A$, because all smaller numbers are not in $A$. So $n$ is not in $A$. If now $m < n + 1$, then $m < n$ or $m = n$, and in both cases $m$ is not in $A$.

So for every $n$ no $m < n$ is in $A$. Any number $m$ is smaller than $m + 1$, so it is not in $A$. So $A$ is empty.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In the step you may use the claim for everything below.
- For each number ask whether the help you use is really there. Where it is not, there is a first case to be done.
- If a claim is false somewhere, look at the smallest number for which it is false.
- If an induction does not work, try to prove more.
- To show that something ends, find something that goes down, and cannot go down for ever.
:::

## Problems

:::write chocolate proof | A bar of chocolate
A bar of chocolate consists of $n \ge 1$ squares in a rectangle. You break it along a line into two rectangles, then take one of the pieces and break it again, and so on, until only single squares are left. Never are two pieces broken at once.

1. Show that you need exactly $n - 1$ breaks, however you do it.
2. Why is ordinary induction, from $n$ to $n + 1$, awkward here?
3. Find a proof that needs no induction at all.
+++ hint
After the first break there are two bars, with $a$ and $b$ squares. What are $a + b$ and the two numbers of breaks?
+++ hint
For the third part count pieces.
+++
1. We use strong induction. For $n = 1$ no break is needed. Let $n > 1$. The first break leaves two bars with $a$ and $b$ squares, $a + b = n$ and $a, b \ge 1$, so both are smaller than $n$. By assumption they need $a - 1$ and $b - 1$ breaks, in whatever order these are mixed. Together these are $1 + (a - 1) + (b - 1) = n - 1$.

2. A bar with $n + 1$ squares need not contain a rectangle with $n$ squares, as $2 \times 3$ shows. And the first break leaves pieces of any size, not one with $n$ squares.

3. Each break makes one piece more. In the beginning there is one, and in the end there are $n$. So there were $n - 1$ breaks.
:::

:::write matches proof | Twenty-one matches
On the table lie $n$ matches. Two players take turns. Whoever has the turn takes $1$, $2$ or $3$ matches. Whoever takes the last match wins.

1. For which $n$ can the player who begins make sure to win? Find the rule from small numbers, and prove it.
2. Who wins with $21$ matches, and with which first move?
3. Now two players play with a bag of sweets, and take turns. Whoever has the turn eats one sweet. If it was red, the same player puts in as many blue ones as they like, or none. Whoever leaves the bag empty wins. Who can make sure to win with one red and $b$ blue sweets?
+++ hint
Call $n$ *bad* if the player who has the turn cannot make sure to win. Then $0$ is bad, because the last match has just been taken by the other player.
+++ hint
In the third part begin with bags without red sweets.
+++
1. The player who begins can win exactly if $n$ is not divisible by $4$. We use strong induction on $n$. For $n = 0$ the other player has just won. Let $n > 0$, and let the claim be true for all smaller numbers. If $n$ is not divisible by $4$, its remainder is $1$, $2$ or $3$. Take so many. Then a number divisible by $4$ is left, and the player whose turn it now is cannot make sure to win. In such a game this means that you can. If $n$ is divisible by $4$, then after each move a number is left that is not divisible by $4$, and the other player can win.

2. $21 = 4 \cdot 5 + 1$. So the player who begins wins, by taking one match.

3. Without red sweets each move takes one blue one, so the player who has the turn wins exactly if the number of blue ones is odd. (The empty bag is a loss for the player who has the turn, since the other one has left it.) With one red one the player who has the turn eats it, and puts in none or one blue sweet, so that the number of blue ones is even. If it is $0$, the bag is empty and they have won. If not, the other player has the turn with an even number and loses. So with one red sweet the player who begins always wins.
:::

:::write unit-fractions proof | Fractions made of ones
In old Egypt fractions were written as sums of different fractions with the numerator $1$, for example $\frac{3}{4} = \frac{1}{2} + \frac{1}{4}$. Let $p$ and $q$ be natural numbers with $0 < p < q$. Take away from $\frac{p}{q}$ the largest fraction $\frac{1}{n}$ that is not larger than it. Do the same with what is left, and so on, until nothing is left.

1. Do this with $\frac{4}{13}$.
2. Show that it always comes to an end.
3. Show that no fraction is used twice.
+++ hint
Write what is left with the denominator $n q$ and look at its numerator.
+++ hint
That $\frac{1}{n}$ is the largest means $(n - 1) \cdot p < q \le n \cdot p$.
+++
1. $\frac{1}{4} \le \frac{4}{13} < \frac{1}{3}$, and $\frac{4}{13} - \frac{1}{4} = \frac{3}{52}$. Next $\frac{1}{18} \le \frac{3}{52} < \frac{1}{17}$, and $\frac{3}{52} - \frac{1}{18} = \frac{2}{936} = \frac{1}{468}$. So $\frac{4}{13} = \frac{1}{4} + \frac{1}{18} + \frac{1}{468}$.

2. The $n$ is the least number with $n p \ge q$. So $(n - 1) p < q$, that is, $n p - q < p$. What is left is
   $$\frac{p}{q} - \frac{1}{n} = \frac{n p - q}{n q} .$$
   Its numerator $n p - q$ is a natural number smaller than $p$. If one cancels, it becomes smaller still. So the numerators go down at each step. They cannot do so for ever, so at some step the numerator is $0$. The denominators grow enormously meanwhile, and this does not matter.

3. From $(n - 1) p < q$ and $p < q$ follows $n p < 2 q$, and so $n p - q < q$. So what is left is smaller than $\frac{1}{n}$. All fractions that are taken later are at most as large as what is left, so they are smaller than $\frac{1}{n}$.
:::
