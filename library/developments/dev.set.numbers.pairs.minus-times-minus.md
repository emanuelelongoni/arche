---
id: dev.set.numbers.pairs.minus-times-minus
title: What is a negative number, and what is a fraction?
status: draft
commission: the reading "pairs-as-numbers" of the inquiry "numbers" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.numbers.pairs.minus-times-minus/checks/
mathematics: dev.set.numbers.pairs.minus-times-minus/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Why is minus times minus plus?

"Because the enemy of my enemy is my friend." This is a verse to learn by heart, and no reason. "Because it is so defined." By whom, and could they not have defined it differently? Nobody has ever seen minus two apples, let alone multiplied them by minus three.

:::write guess line
What is $-1$? Try to say it to somebody who only knows the numbers with which one counts, $0, 1, 2, 3, \dots$
:::

We shall not explain the negative numbers. We shall *make* them, out of the numbers with which one counts and nothing else. Then the question about minus times minus turns into a short calculation. And the fractions come out of the same workshop, with the same tool.

## A question without an answer

What must be added to $3$ to get $5$? The answer is $2$. What must be added to $5$ to get $3$? Among the numbers with which one counts there is no answer.

But the question is there. It consists of two numbers: the one we want to reach, $3$, and the one from which we start, $5$. Let us write it as a pair, $(3, 5)$, and think of "$3 - 5$". And although there is no answer, one can say when two questions *would have* the same answer. $(3, 5)$ and $(4, 6)$ would: both sides have grown by one. Can one say this without speaking of differences? We should like $m - n = m' - n'$. Bring what is subtracted to the other side:

$$m + n' = m' + n .$$

Now there is nothing in it but sums of numbers with which one counts. And here is the trick, which is one of the best in mathematics: *if a question has no answer, take the question itself as the answer.* But then one must count two questions as one if they would have the same answer.

:::atom set.numbers.integers | The integers
For pairs of natural numbers let $(m, n) \sim (m', n')$ mean that $m + n' = m' + n$. An *integer* is a class of this relation. The class of $(m, n)$ is written $[m, n]$.
:::

:::aloud
$(m, n) \sim (m', n')$ | the pair m, n is related to the pair m prime, n prime
$[m, n]$ | the class of the pair m, n
:::

One can see them. [Each integer is a diagonal][^diagonals] in the grid of all pairs.

[^diagonals]: ![diagonals]
  To the right $m$, upwards $n$. The large points are one integer, $-1$. The grid goes on without end, and so do the diagonals. The one through the corner is $0$.

So $-1$ is nothing mysterious. It is the class of $(0, 1)$, $(1, 2)$, $(2, 3)$ and so on: all questions of the kind "one too few".

To speak of classes we need that $\sim$ is [an equivalence relation](/read/dev.set.maps.quotient.what-a-map-forgets). That $(m, n) \sim (m, n)$ and that the two sides may be exchanged is seen at once. Only one law asks for work, and we shall look at its proof closely, because we shall need it twice.

*Proof.* Let $(m, n) \sim (m', n')$ and $(m', n') \sim (m'', n'')$, that is, $m + n' = m' + n$ and $m' + n'' = m'' + n'$. Then

$$\begin{aligned} (m + n'') + n' &= (m + n') + n'' \\ &= (m' + n) + n'' \\ &= (m' + n'') + n \\ &= (m'' + n') + n = (m'' + n) + n' . \end{aligned}$$

Now cancel $n'$. This gives $m + n'' = m'' + n$, so $(m, n) \sim (m'', n'')$. $\blacksquare$

It is the last step on which everything hangs. In sums of natural numbers [one may cancel](/read/dev.set.numbers.laws.same-step).

## Calculating with questions

How shall one add and multiply integers? Think of differences, and let the old laws tell you what they want:

$$\begin{aligned} (m - n) + (p - q) &= (m + p) - (n + q) , \\ (m - n) \cdot (p - q) &= (m p + n q) - (m q + n p) . \end{aligned}$$

On the right sides there is only one minus sign, between two numbers with which one can count. So let us *decree*:

$$\begin{aligned} [m, n] + [p, q] &= [m + p, \; n + q] , \\ [m, n] \cdot [p, q] &= [m p + n q, \; m q + n p] . \end{aligned}$$

And now we can calculate minus times minus. Write $0$ for $[0, 0]$, $1$ for $[1, 0]$ and $-1$ for $[0, 1]$. Then

$$[0, 1] \cdot [0, 1] = [0 \cdot 0 + 1 \cdot 1, \; 0 \cdot 1 + 1 \cdot 0] = [1, 0] ,$$

and this is $1$.

:::pause
Calculate $(-1) \cdot (-1)$ once more, but take $(2, 3)$ for the first factor and $(4, 5)$ for the second. Why is this more than a pastime?
+++
$[2 \cdot 4 + 3 \cdot 5, \; 2 \cdot 5 + 3 \cdot 4] = [23, 22]$, and this is $[1, 0]$, since $23 + 0 = 1 + 22$.

The rule speaks of pairs, and we want to use it for classes. So the result must not depend on which pair one takes from the class. One trial proves nothing, but one failure would have been the end of the rule.
:::

:::atom set.numbers.integers-work | The integers do what they should
1. The relation $\sim$ is an equivalence relation, and sum and product of two classes do not depend on the pairs that were chosen.
2. The integers satisfy the laws of a *commutative ring*, which are listed below. The negative of $[m, n]$ is $[n, m]$. If a product is $0$, then one of the factors is $0$.
3. The map $n \mapsto [n, 0]$ is injective and respects sums and products. Every integer is $[n, 0]$ or $[0, n]$ for a natural number $n$.
:::

*Proof that the sum does not depend on the pairs.* Let $(m, n) \sim (m', n')$, so $m + n' = m' + n$. Add $p + q$ on both sides and sort: $(m + p) + (n' + q) = (m' + p) + (n + q)$. This says $(m + p, n + q) \sim (m' + p, n' + q)$. The second pair can be exchanged in the same way.

For the product follow with a pencil. Multiply $m + n' = m' + n$ by $p$. Multiply it by $q$ too, but with the sides exchanged. Add the two equations. What you get says that $(m p + n q, \; m q + n p) \sim (m' p + n' q, \; m' q + n' p)$. And since the factors may change places, the second pair can be exchanged too. $\blacksquare$

For the third part, note that each diagonal of the grid begins at an edge: at $(n, 0)$ or at $(0, n)$. One writes $n$ for $[n, 0]$, and then $[0, n]$ is $-n$. The numbers with which one counts sit among the new ones as if they had always been there. The laws are checked by writing out both sides. And a product of two integers that are not $0$ is, up to the sign, a product of two natural numbers that are not $0$. So it is not $0$.

::drills questions

::live set-numbers/rule

## Could it have been decreed differently?

We have made a rule and found that minus times minus is plus. But the question was whether one could not have made another. For this one must say what one wants to keep.

:::atom set.numbers.rings | Rings and fields
A set with elements $0$ and $1$, with sums and products, is a *commutative ring* if for all $x, y, z$

- $(x + y) + z = x + (y + z)$, $x + y = y + x$, $x + 0 = x$, and there is a $-x$ with $x + (-x) = 0$;
- $(x y) z = x (y z)$, $x y = y x$, $x \cdot 1 = x$;
- $x (y + z) = x y + x z$.

It is a *field* if moreover $0 \ne 1$ and for every $x \ne 0$ there is an $x^{-1}$ with $x \, x^{-1} = 1$.
:::

Whatever follows from these laws alone is true in every world in which they hold. In particular this: **in every commutative ring $(-x)(-y) = x y$.**

*Proof.* First, $x \cdot 0 = 0$. For $x \cdot 0 = x (0 + 0) = x \cdot 0 + x \cdot 0$, and if one adds $-(x \cdot 0)$ on both sides, $0 = x \cdot 0$ remains.

Now look at the sum $x y + x (-y) + (-x)(-y)$ in two ways. The first two terms together are $x (y + (-y)) = x \cdot 0 = 0$, so the sum is $(-x)(-y)$. The last two together are $(x + (-x)) (-y) = 0$, so the sum is $x y$. $\blacksquare$

So nobody had a choice. *Whoever wants negative numbers and wants to go on multiplying out brackets has to take minus times minus as plus.* The rule is the price of the law $x (y + z) = x y + x z$, and it is a small price.

:::pause
Somebody decrees that $(-1) \cdot (-1) = -1$, and otherwise wants to keep all laws. Show them where this leads.
+++
$0 = (-1) \cdot 0 = (-1) \cdot (1 + (-1)) = -1 + (-1)(-1)$. With their rule this is $-1 + (-1)$. So $-2 = 0$, and then $2 = 0$. Among the integers this is false, since $2 + 0 \ne 0 + 0$. (There are worlds in which this is true: on a clock with two hours. There $-1$ and $1$ are the same, and nobody need quarrel.)
:::

## The same once more

By what must one multiply $2$ to get $6$? By $3$. By what must one multiply $6$ to get $2$? Among the integers there is no answer. You know what to do.

:::atom set.numbers.rationals | The rational numbers
For pairs of integers with $b \ne 0$ and $d \ne 0$ let $(a, b) \sim (c, d)$ mean that $a d = c b$. A *rational number* is a class of this relation. The class of $(a, b)$ is written $\frac{a}{b}$. Sum and product are given by

$$\frac{a}{b} + \frac{c}{d} = \frac{a d + c b}{b d} , \qquad \frac{a}{b} \cdot \frac{c}{d} = \frac{a c}{b d} .$$
:::

It is one idea in two materials.

| | differences | fractions |
|---|:-:|:-:|
| the question | $(m, n)$ | $(a, b)$ |
| same answer | $m + n' = m' + n$ | $a b' = a' b$ |
| a class in the grid | a diagonal | a line through the centre |
| what every element now has | $-x$ | $x^{-1}$, if $x \ne 0$ |
| what is cancelled | any $n'$ | $b' \ne 0$ |

One can see the fractions too: they are [lines through the centre][^lines], but not the upright one.

[^lines]: ![lines]
  To the right $b$, upwards $a$. All pairs on one line through the centre name one number. Some of the lines are drawn. The large points are $\frac{1}{2}$. The hollow points, with $b = 0$, do not take part, and neither does the centre.

Also the proof is the same, word by word, if one reads "times" for "plus". Let $a b' = a' b$ and $a' b'' = a'' b'$. Then

$$(a b'') \, b' = (a b') \, b'' = (a' b) \, b'' = (a' b'') \, b = (a'' b) \, b' .$$

Now cancel $b'$. Here is the one difference: *in products of integers one may cancel what is not zero, and only that.* (If $x b' = y b'$, then $(x - y) \, b' = 0$, so one of the factors is $0$.) What happens if we do not care, and admit zero below?

:::atom set.numbers.false-zero-denominator | Why not zero below?
"On the set of *all* pairs of integers, $a d = c b$ is an equivalence relation. So there is a number $\frac{0}{0}$ and a number $\frac{1}{0}$."
:::

:::pause
Which pairs are related to $(0, 0)$? What would follow for all numbers?
+++
All of them, for $0 \cdot d = c \cdot 0$ is always true. So $(1, 1) \sim (0, 0)$ and $(0, 0) \sim (2, 1)$. If $\sim$ were an equivalence relation, it would follow that $(1, 1) \sim (2, 1)$, so $1 = 2$. In the same way all numbers would be equal. But the relation is no equivalence relation: in the proof one would have to cancel the $b'$ in the middle, and it is $0$.
:::

"One must not divide by zero" is not a law that somebody passed. One may try. Whoever wants to have $(0, 0)$ among the questions finds that *all* questions would have the same answer. And whoever admits $(1, 0)$, but not $(0, 0)$? The relation [does not mind][^upright]. But one also wants to calculate, and the rule for sums gives $\frac{1}{0} + \frac{1}{0} = \frac{0}{0}$. There we are again.

[^upright]: If the pair in the middle is $(a', 0)$ with $a' \ne 0$, then both others have $0$ below too, and so they are related. The new class is the upright line. In geometry, where nobody wants to add, it is welcome: it is [a point at infinity](/read/dev.geo.infinity.height.two-rails).

For fractions, too, one has to check each rule. The sum and the product above [pass the test][^test]. "Add the numerators and add the denominators" is a tempting rule too. For denominators greater than $0$ it is a rule for pairs. It fails, as the first problem at the end shows.

[^test]: The new denominator $b d$ is not $0$, since $b$ and $d$ are not. For the product: if $a b' = a' b$, then $(a c)(b' d) = (a' c)(b d)$. For the sum: $(a d + c b) \, b' d$ and $(a' d + c b') \, b d$ are equal, since $a b' \, d d = a' b \, d d$. The second pair is exchanged in the same way.

::drills fractions

## It does not matter what they are

Is $-1$ *really* a diagonal in a grid? You will say that it is not, and that you have never thought of diagonals when you owed somebody money. You are right. Somebody else might build the integers in another way: take a second copy of $1, 2, 3, \dots$, paint it red, and give rules for calculating with colours. Which are the true integers?

[As with the natural numbers](/read/dev.set.numbers.recursion.postman), the answer is: *look at what they do.*

:::atom set.numbers.rationals-work | The smallest ordered field
The set $\mathbb{Q}$ of the rational numbers is an *ordered field*: it is a field, and [one can compare its elements][^order], with the usual laws. And if $K$ is any ordered field, there is exactly one map $j: \mathbb{Q} \to K$ with $j(1) = 1$ that respects sums and products. It is injective and respects the order.
:::

[^order]: Since $\frac{a}{b} = \frac{-a}{-b}$, every fraction can be written with a denominator greater than $0$. For $b, d > 0$ let $\frac{a}{b} \le \frac{c}{d}$ mean $a d \le c b$. In an ordered field exactly one of $x < y$, $x = y$, $y < x$ is true; $x < y$ and $y < z$ give $x < z$; and one may add the same element on both sides of $x < y$, or multiply both by the same $z > 0$.

Why is there exactly one? Write $a$ for $\frac{a}{1}$, and let us see what $j$ has to do. It sends $1$ to $1$, so it sends $2 = 1 + 1$ to $1 + 1$, and so on: *there is no choice* for the numbers with which one counts. Since $j(0) = j(0) + j(0)$, we have $j(0) = 0$, and so there is none for their negatives. If $b \ne 0$, then $j(b) \cdot j\bigl(\frac{1}{b}\bigr) = 1$, so $j(b) \ne 0$, and $j(b) \cdot j\bigl(\frac{a}{b}\bigr) = j(a)$ leaves none for the fractions. This also tells how to find the map. One has to see that it never gets stuck, and for this one needs that in an ordered field $1 + 1 + \dots + 1$ is never $0$. It is not, for $1 > 0$ there, and sums of positive elements are positive.

:::pause
Why is $1 > 0$ in every ordered field?
+++
Otherwise $1 < 0$, since $1 \ne 0$. Add $-1$ on both sides: $0 < -1$. So we may multiply $0 < -1$ by the positive element $-1$, and get $0 < (-1)(-1)$. But this is $1$. Minus times minus has decided it.
:::

So wherever one can add, subtract, multiply, divide and compare, the rational numbers are already there, in exactly one way. Suppose that two people have each built rational numbers of which this is true. Then there is exactly one map from the first to the second, and exactly one back. There and back is a map from the first to itself. There is only one of those too, and doing nothing is one. So there and back changes nothing, and the two have the same numbers under different names. *What* a fraction is, a class of pairs or a point on a line or a piece of cake, may be left to taste. The construction shows only that there is such a thing, that the wishes do not contradict each other. After that one may forget it.

And the trick with the question goes on. What number has the square $2$? That is a question without an answer too. For this one alone, [pairs would do once more][^root]. But there are very many gaps between the fractions, and to fill them all at once a pair of fractions is not enough. A whole sequence will do.

[^root]: Take pairs $(a, b)$ of fractions, think of $a + b \sqrt{2}$, and let the old laws tell you what they want: $(a, b) \cdot (c, d) = (a c + 2 b d, \; a d + b c)$. Then $(0, 1) \cdot (0, 1) = (2, 0)$.

Minus times minus is plus because $-1$ is the question "one too few", and because the brackets are to be multiplied out as before.

:::recall guess
$-1$ is what the questions $0 - 1$, $1 - 2$, $2 - 3$ and so on have in common.
:::

:::write whole-proof proof | The same proof twice, with nothing in front of you
1. For pairs of natural numbers let $(m, n) \sim (m', n')$ mean $m + n' = m' + n$. Show that from $(m, n) \sim (m', n')$ and $(m', n') \sim (m'', n'')$ follows $(m, n) \sim (m'', n'')$.
2. Do the same for pairs of integers with second number $\ne 0$ and $a b' = a' b$.
3. Show that in a commutative ring $x \cdot 0 = 0$ and $(-x)(-y) = x y$.
+++ hint
In the first part begin with $m + n''$, and add $n'$.
+++ hint
In the third part calculate $x y + x (-y) + (-x)(-y)$ in two ways.
+++
1. $(m + n'') + n' = (m + n') + n'' = (m' + n) + n'' = (m' + n'') + n = (m'' + n') + n = (m'' + n) + n'$. Cancel $n'$: $m + n'' = m'' + n$.

2. $(a b'') b' = (a b') b'' = (a' b) b'' = (a' b'') b = (a'' b') b = (a'' b) b'$. Since $b' \ne 0$, one may cancel it: $a b'' = a'' b$.

3. $x \cdot 0 = x (0 + 0) = x \cdot 0 + x \cdot 0$. Add $-(x \cdot 0)$ on both sides: $0 = x \cdot 0$. Now $x y + x (-y) + (-x)(-y)$ is $x (y + (-y)) + (-x)(-y) = 0 + (-x)(-y)$, and it is also $x y + (x + (-x))(-y) = x y + 0$. So $(-x)(-y) = x y$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a question has no answer, take the question as the answer, and say when two questions would have the same one.
- A rule for pairs is a rule for classes only if the result does not depend on the pair. Check it each time.
- The new rules are not chosen. The old laws demand them: minus times minus is plus because brackets are multiplied out.
- Zero is no denominator: with $(0, 0)$ all fractions would be equal, and with $(1, 0)$ the sums lead there.
- What numbers *are* is a matter of taste. What they do, and that there is nothing superfluous, determines them.
:::

## Problems

::problem x.set.numbers.wrong-sum

:::write no-cancelling proof | When one cannot always cancel
Take the two numbers $0$ and $1$, and let $x \vee y$ be the larger of $x$ and $y$. This operation satisfies $(x \vee y) \vee z = x \vee (y \vee z)$, $x \vee y = y \vee x$ and $x \vee 0 = x$, as addition does. We try to give it negatives.

1. For pairs let $(x, y) \sim (x', y')$ mean $x \vee y' = x' \vee y$. Show that this is not an equivalence relation.
2. So we are more generous: let $(x, y) \approx (x', y')$ mean that there is a $z$ with $x \vee y' \vee z = x' \vee y \vee z$. Show that this is an equivalence relation. How many classes are there?
3. Which pair of integers behaved like this among the fractions?
4. Suppose that a set with an operation $+$ satisfies the first group of laws of a ring, those for the sum, so that there are negatives. Let $f$ be a map from $\lbrace 0, 1 \rbrace$ to it with $f(x \vee y) = f(x) + f(y)$. Show that $f(0) = f(1) = 0$. So was it bad luck that so little was left in the second part?
+++ hint
$1 \vee y = 1$ for every $y$. So $1$ swallows everything.
+++ hint
For the last part look at $1 \vee 1$.
+++
1. $(0, 0) \sim (1, 1)$, since $0 \vee 1 = 1 \vee 0$. And $(1, 1) \sim (1, 0)$, since $1 \vee 0 = 1 \vee 1$. But $(0, 0) \sim (1, 0)$ would mean $0 \vee 0 = 1 \vee 0$, and this is false. In the proof one has to cancel, and from $x \vee 1 = y \vee 1$ nothing follows for $x$ and $y$.

2. With $z = 1$ both sides are always $1$. So any two pairs are related. This is an equivalence relation, with one single class. (The same more generous rule is used when [some elements of a ring are allowed as denominators](/read/dev.ring.points.fractions.in-a-denominator).)

3. With $\frac{0}{0}$. There $0$ swallows everything, since $0 \cdot d = 0$. If one admits this pair, and is as generous as in the second part, all fractions become equal.

4. $f(1) = f(1 \vee 1) = f(1) + f(1)$. Add the negative of $f(1)$: $0 = f(1)$. In the same way $f(0) = 0$, since $0 \vee 0 = 0$. So it was not bad luck. In every world with negatives an element with $x + x = x$ is $0$. Whoever wants to be able to undo everything must give up what cannot be undone.
:::
