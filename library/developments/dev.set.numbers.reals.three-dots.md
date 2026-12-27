---
id: dev.set.numbers.reals.three-dots
title: What is missing between the fractions, and how is it added?
status: draft
commission: the reading "filling-the-gaps" of the inquiry "numbers" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.numbers.reals.three-dots/checks/
mathematics: dev.set.numbers.reals.three-dots/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Is $0.999\dots$ equal to $1$, or a little less?

Ask this at a dinner, and nobody will get their dessert. "A little less," says one half of the table, "for however many nines you write, something is always left over." The other half has a calculation from school. Let $x = 0.999\dots$ Then $10 x = 9.999\dots = 9 + x$. So $9 x = 9$, and $x = 1$. "That is a trick," says the first half, and they do not look convinced.

:::write guess line
On which side do you sit? And what exactly is it that the three dots stand for?
:::

Notice that both sides speak of the same thing as if it were there: *the number* $0.999\dots$ But nobody has said what number that is. One can argue for a long time about the length of something that has not been introduced.

## What is written there

Without dots there is no quarrel. $0.9$ is $\frac{9}{10}$, $0.99$ is $\frac{99}{100}$, and so on. What is written there is a list of fractions,

$$0.9, \quad 0.99, \quad 0.999, \quad 0.9999, \;\dots$$

and every one of them is less than $1$. The dots want to make *one* number out of the whole list. For this list one might say: take the fraction to which it comes as close as we like. But there are lists for which this does not work:

$$1, \quad 1.4, \quad 1.41, \quad 1.414, \quad 1.4142, \;\dots$$

Here one takes each time the largest decimal number with so many places whose square is not above $2$. The squares [come as close to $2$][^near] as we like. So if there were a fraction to which the list comes as close as we like, the squares would also come close to the square of this fraction. Then this square would have to be $2$.

[^near]: If $x$ has $n$ places, then $x + \frac{1}{10^n}$ is already too large. So $2 - x^2$ is less than $\bigl(x + \frac{1}{10^n}\bigr)^2 - x^2$, and this is less than $\frac{5}{10^n}$, since $x < 2$.

:::atom nt.approx.root-two | No fraction has the square 2
There are no integers $p$ and $q \ge 1$ with $p^2 = 2 q^2$.
:::

*Proof.* Suppose there are. Divide both by $2$ as long as both are even. So we may assume that they are not both even. Now $p^2 = 2 q^2$ is even, and the square of an odd number is odd. So $p$ is even, $p = 2 r$. Then $4 r^2 = 2 q^2$, that is, $q^2 = 2 r^2$. So $q$ is even as well, and this was excluded. $\blacksquare$

([With a sheet of paper and scissors](/read/dev.ana.line.supremum.the-missing-border) one sees the same without speaking of even and odd.)

So the second list knows exactly where it wants to go, and there is nobody there. [How can one say][^zoom] that it "knows where it wants to go" without naming the place? By looking only at the members of the list: *they come close to each other.*

[^zoom]: ![zoom]
  Three strips, each ten times as fine as the one above it. The first goes from $1$ to $2$. The dark piece of a strip is the next strip. Every further decimal place says which piece.

> A sequence $x_1, x_2, x_3, \dots$ of fractions *settles* if for every fraction $\varepsilon > 0$ there is a place $N$ from which on any two members differ by less than $\varepsilon$: $\;|x_m - x_n| < \varepsilon$ for all $m, n \ge N$.

:::aloud
$\varepsilon$ | epsilon
$|x_m - x_n| < \varepsilon$ | the absolute value of x m minus x n is less than epsilon
:::

(Usually it is then called a *Cauchy sequence*.) Both lists settle. For from the $n$th decimal place on nothing changes any more in the first $n$ places. So two later members differ by less than $\frac{1}{10^n}$.

:::pause
Must a sequence settle if its steps, from each member to the next, become as small as we like? Try $1, \; 1 + \frac{1}{2}, \; 1 + \frac{1}{2} + \frac{1}{3}, \; \dots$
+++
No, this one does not. The steps are $\frac{1}{2}, \frac{1}{3}, \frac{1}{4}, \dots$ But from the $n$th member to the $2n$th there are $n$ steps, and each is at least $\frac{1}{2n}$. So these two members differ by at least $\frac{1}{2}$, however large $n$ is. *Any* two late members must be close, not only neighbours.
:::

::live set-numbers/settle

## Take the list as the number

We have been here before. $3 - 5$ was a question without an answer, and [we took the question as the answer](/read/dev.set.numbers.pairs.minus-times-minus). Only one had to say which questions count as the same. Now the question is a list that settles.

When should two lists have the same answer? The lists $1, 1.4, 1.41, \dots$ and $2, 1.5, 1.42, \dots$ approach the same empty place, one from below and one from above. We notice this without the place: *their differences go to $0$*. Let us call a sequence $d_1, d_2, d_3, \dots$ of fractions a *null sequence* if for every fraction $\varepsilon > 0$ we have $|d_n| < \varepsilon$ from some place on.

:::atom set.numbers.reals | The real numbers
Let two sequences of fractions that settle be equivalent if their differences $x_n - y_n$ form a null sequence. A *real number* is a class of this relation. The class of $x = (x_1, x_2, \dots)$ is written $[x]$. Sum and product are calculated member by member:

$$[x] + [y] = [(x_n + y_n)_n], \qquad [x] \cdot [y] = [(x_n y_n)_n] .$$

A fraction $r$ is identified with the class of $r, r, r, \dots$
:::

:::aloud
$[x]$ | the class of x
$(x_n + y_n)_n$ | the sequence of the x n plus y n
:::

This is an [equivalence relation](/read/dev.set.maps.quotient.what-a-map-forgets). Only the last law needs a word: if $|x_n - y_n|$ and $|y_n - z_n|$ are both less than $\frac{\varepsilon}{2}$ from some place on, then $|x_n - z_n|$ is less than $\varepsilon$. Two different fractions $r$ and $t$ stay different, since $r - t$ is always the same and not $0$.

And now, at last, we can say what the dots stand for. *They stand for the class of the list.* $0.999\dots$ is the class of $x_n = 1 - \frac{1}{10^n}$.

:::atom set.numbers.false-nines | The first half of the table
"Every number in the list $0.9, \; 0.99, \; 0.999, \; \dots$ is less than $1$. So the number $0.999\dots$ is less than $1$."
:::

:::pause
Every member *is* less than $1$. What is $0.999\dots$ then? Compare its list with the list of $1$.
+++
The list of $1$ is $1, 1, 1, \dots$ The differences are $\frac{1}{10}, \frac{1}{100}, \frac{1}{1000}, \dots$ This is a null sequence. So the two lists are equivalent, and $0.999\dots = 1$.

What is true for every member need not be true for the class. "Something is always left over" is right for every member of the list. But the number is none of the members.
:::

You may not be satisfied. *Because it is so defined?* [For minus times minus](/read/dev.set.numbers.pairs.minus-times-minus) this was no good reason either. Could one not have defined it so that something is left over? Keep this objection. It is a good one, and we shall come back to it when we have the means.

::drills lists

## Can one calculate with lists?

Whoever makes numbers has to show that one can calculate with them. Adding is easy: errors of less than $\frac{\varepsilon}{2}$ in both summands make less than $\varepsilon$ in the sum. Multiplying asks for a small thought. Let $x$ and $x'$ be equivalent, and let $y$ be a third list that settles. The products $x_n y_n$ and $x'_n y_n$ differ by $(x_n - x'_n) \, y_n$. The first factor becomes small. But could the second not become large at the same time?

:::pause
Why can it not?
+++
Because $y$ settles. From some place $N$ on all members lie closer than $1$ to $y_N$, and before that there are only finitely many. So there is a number $B > 0$ with $|y_n| \le B$ for all $n$. If from some place on $|x_n - x'_n| < \frac{\varepsilon}{B}$, then $|(x_n - x'_n) \, y_n| < \varepsilon$.
:::

After $x$ one exchanges $y$ in the same way. And in the same way one sees that the products settle. The laws of a commutative ring hold for each member, so they hold for the classes.

Dividing is the interesting part. What is $\frac{1}{[x]}$? One would like to take $\frac{1}{x_1}, \frac{1}{x_2}, \dots$ But there may be zeros among the members, or members closer and closer to $0$, and then the quotients run away. If $[x] = 0$, this cannot be helped. What if $[x] \ne 0$?

**A list that settles, and is no null sequence, [stays away from zero][^band].** That is: there are a fraction $\delta > 0$ and a place $N$ such that either $x_n \ge \delta$ for all $n \ge N$, or $x_n \le -\delta$ for all $n \ge N$.

[^band]: ![band]
  To the right $n$, upwards $x_n$. The large point is $x_k$. From $N$ on, all members lie in the strip around it, and the strip does not reach the line of zero.

*Proof.* Since $x$ is no null sequence, there is an $\varepsilon > 0$ such that $|x_n| \ge \varepsilon$ happens again and again, however far we go. Since $x$ settles, there is an $N$ from which on any two members differ by less than $\frac{\varepsilon}{2}$. Now take *one* $k \ge N$ with $|x_k| \ge \varepsilon$. All members from $N$ on lie closer than $\frac{\varepsilon}{2}$ to $x_k$. So they lie on the same side of $0$ as $x_k$, and farther than $\frac{\varepsilon}{2}$ from $0$. Take $\delta = \frac{\varepsilon}{2}$. $\blacksquare$

"Again and again" has become "always, from now on". This is what settling is good for. Now we may divide: put $z_n = \frac{1}{x_n}$ from $N$ on, and $z_n = 0$ before. [This list settles][^inverse], and $x_n z_n = 1$ from $N$ on. So $[x] \cdot [z] = 1$. The real numbers are a field.

[^inverse]: For $m, n \ge N$ we have $\left|\frac{1}{x_m} - \frac{1}{x_n}\right| = \frac{|x_n - x_m|}{|x_m x_n|} \le \frac{|x_n - x_m|}{\delta^2}$.

The same sentence tells us how to compare. Let $[x] < [y]$ mean that for some fraction $\delta > 0$ we have $x_n + \delta \le y_n$ from some place on. Apply the sentence to the differences $y_n - x_n$: either they are a null sequence, or they stay above some $\delta$, or below some $-\delta$. So of any two real numbers exactly one of three things is true: the first is smaller, or the second is, or they are equal. And [the usual laws hold][^laws]. For two fractions it is the old order.

[^laws]: For instance, if $x_n \ge \delta$ and $y_n \ge \delta'$ from some place on, then $x_n y_n \ge \delta \delta'$. So a product of positive numbers is positive. And if one exchanges $x$ and $y$ for equivalent lists, the differences $y_n - x_n$ change by less than $\frac{\delta}{2}$ from some place on, so the relation $<$ stays.

## Are there new gaps?

We have filled the gaps between the fractions. But now there are many new numbers, and new lists: lists of *real* numbers that settle, in the same sense as before. Do they all have a place to go? Or do we have to take lists of lists, and then lists of lists of lists?

Now that there are places to go, let us say what it means to go there. A sequence $x_1, x_2, \dots$ *converges* to $s$, and $s$ is its *limit*, if for every $\varepsilon > 0$ we have $|x_n - s| < \varepsilon$ from some place on.

First a small thing that should be so, and is: *a list converges to the number that it is.* If from the place $N$ on the members of $x$ differ by less than $\varepsilon$, then for each $k \ge N$ [the number $[x]$ lies between][^approach] $x_k - \varepsilon$ and $x_k + \varepsilon$. So $1, 1.4, 1.41, \dots$ now does have a limit, and this limit has the square $2$.

[^approach]: The ends are allowed. If $[x] > x_k + \varepsilon$, then $x_n \ge x_k + \varepsilon + \delta$ from some place on, for some $\delta > 0$. But $x_n < x_k + \varepsilon$ from $N$ on. In the same way below.

Now let $\xi_1, \xi_2, \xi_3, \dots$ be a sequence of real numbers that settles. Each $\xi_k$ is a whole list. The idea is that we do not need all of it. A single fraction near $\xi_k$ is enough, if we demand more precision each time.

:::aloud
$\xi_k$ | xi k
$\eta$ | eta
:::

:::pause
Find for each $k$ a fraction $q_k$ with $q_k \le \xi_k < q_k + \frac{1}{k}$. Then show that $q_1, q_2, q_3, \dots$ settles.
+++
Look at the multiples of $\frac{1}{k}$, and take the last one that is not above $\xi_k$. [There is a last one][^last]. The next one is above $\xi_k$.

To go from $q_k$ to $q_l$ one can go over $\xi_k$ and $\xi_l$. So
$$|q_k - q_l| \le \frac{1}{k} + |\xi_k - \xi_l| + \frac{1}{l} ,$$
and all three become small.
:::

[^last]: All members of a list that settles lie between two integers. So for every real number, also for $k \, \xi_k$, there are a smaller and a larger integer. Count upwards from the smaller one: there is [a first integer](/read/dev.set.numbers.least.nobody-in-the-middle) that is above $k \, \xi_k$.

The fractions $q_1, q_2, \dots$ settle, so they are a real number $\eta$. They converge to $\eta$, and the distance from $\xi_k$ to $q_k$ is at most $\frac{1}{k}$. So the $\xi_k$ converge to $\eta$ as well. There is a place to go. *No lists of lists: once is enough.*

One would like to say this without sequences. An *upper bound* of a set $S$ is a number $b$ with $x \le b$ for all $x$ in $S$. It is the *least upper bound* if no smaller number is an upper bound.

[^archimedean]: That is, for every element $x$ of $K$ there is a natural number $n > x$.

:::atom ana.line.equivalent-forms | Four ways to say that nothing is missing
For an ordered field $K$ the following four are equivalent.

1. Every nonempty subset with an upper bound has a least upper bound.
2. Every sequence $x_1 \le x_2 \le x_3 \le \cdots$ with an upper bound converges.
3. [No element is above all natural numbers][^archimedean], and if each of the intervals $I_1, I_2, I_3, \dots$, taken with its two ends, contains the next one, then they all have a common point.
4. No element is above all natural numbers, and every sequence that settles converges.
:::

(In 2 and 4 every $\varepsilon > 0$ in $K$ is meant.) We have shown the fourth for the real numbers. For a list that settles lies below some natural number, and so does the number that it is. The first is the most convenient. How does one get from the fourth to the first? [By asking, again and again, a question with two answers.][^halving]

[^halving]: ![halving]
  Grey: the set $S$. Each interval is half of the one above. Its left end is not an upper bound of $S$, and its right end is one.

*From 4 to 1.* Let $S$ be nonempty, let $b_0$ be an upper bound, and let $a_0$ be smaller than some element of $S$. So $a_0$ is not an upper bound. Take the middle between the two and ask: *is it an upper bound of $S$?* If yes, it becomes the new right end $b_1$. If no, it becomes the new left end $a_1$. Go on. The $n$th interval has the length $\frac{b_0 - a_0}{2^n}$, and all later ends lie in it. So the left ends settle, the right ends settle, and [both converge to the same $s$][^small]. No element of $S$ is above any $b_n$, and the $b_n$ come as close to $s$ as we like, so no element is above $s$. And if $t < s$, then some $a_n$ is above $t$. Since $a_n$ is not an upper bound, $t$ is none either. So $s$ is the least one. $\blacksquare$

[^small]: Here one needs that no element is above all natural numbers. For $2^n \ge n$, and so $\frac{b_0 - a_0}{2^n}$ becomes smaller than every $\varepsilon > 0$.

(The other ways round are the subject of [another page](/read/dev.ana.line.equivalent-forms.six-promises).)

:::atom set.numbers.reals-work | Nothing is missing any more
The real numbers are an ordered field in which every nonempty subset with an upper bound has a least upper bound. The fractions lie in it, with their sums, their products and their order.
:::

:::atom ana.line.monotone | What rises and is bounded converges
A sequence $x_1 \le x_2 \le x_3 \le \cdots$ of real numbers with an upper bound converges to its least upper bound.
:::

For let $s$ be the least upper bound and $\varepsilon > 0$. Then $s - \varepsilon$ is no upper bound, so some $x_N$ is above it, and all later members lie between $x_N$ and $s$. In particular *every infinite decimal is a number*: take any endless list of digits after $0.$ and cut it off after one place, after two, and so on. These decimals rise and are never above $1$. So they converge.

::drills gaps

## The little that is left over

Now for the objection. We *decreed* that lists whose differences go to $0$ are one number. The first half of the table feels cheated. They would like a world in which $0.999\dots$ is a little less than $1$.

Let us take them seriously. Let $K$ be any ordered field, perhaps quite different from the real numbers. There are such fields in which some positive elements are [smaller than all][^tiny] $\frac{1}{10}, \frac{1}{100}, \frac{1}{1000}, \dots$ So there is room for a remainder. In such a world, what should $0.999\dots$ be? It should be above $0.9$, above $0.99$ and so on, and it should not be larger than necessary. So it should be the least upper bound $s$ of the list, if there is one.

[^tiny]: For example the quotients of polynomials in $t$, where $f$ is called positive if $f(t) > 0$ for all large numbers $t$. There $\frac{1}{t}$ is positive and smaller than every $\frac{1}{10^n}$.

What is left over is $d = 1 - s$. It is not negative, since $1$ is an upper bound too, and $s$ is the least.

:::pause
Show that $1 - 10 d$ is also at least as large as every member of the list. What follows for $d$?
+++
The $(n+1)$st member is $1 - \frac{1}{10^{n+1}}$, and it is at most $s = 1 - d$. So $d \le \frac{1}{10^{n+1}}$ and $10 d \le \frac{1}{10^n}$. This says that the $n$th member is at most $1 - 10 d$.

So $1 - 10 d$ is an upper bound. The least one is $1 - d$. Hence $1 - d \le 1 - 10 d$, that is, $9 d \le 0$. Since $d$ is not negative, $d = 0$.
:::

So in *every* ordered field: **if the list has a least upper bound at all, then it is $1$.** Where there are remainders that are smaller than all $\frac{1}{10^n}$, the list has none. For if $d$ is such a remainder, then $1 - d$ is an upper bound below $1$, and so $1$ is not the least. And $1 - d$ is not the least either, since $1 - 10 d$ is one too. Nobody can say *which* little bit is to be left over. One can have a world with tiny remainders. But this does not make $0.999\dots$ a number a little less than $1$. Read as a least upper bound, it is $1$, or it is nothing.

::live set-numbers/leftover

Look once more at the proof. It multiplies by $10$ and compares with what it had. It is the calculation from school! That $x = 1$ follows from $10 x = 9 + x$ was no trick. It was half of a proof. What it lacked was the first line, that there *is* an $x$ with which one may calculate, place by place. And the first half of the table was right to feel that something had been passed over in silence.

How much hangs on this line, one sees if the nines go to the other side. Let $y = \dots 999$, with nines to the left without end. Then $10 y + 9 = y$, so $y = -1$. Among the real numbers this is nonsense: the numbers $9, 99, 999, \dots$ do not settle. But is there [another world](/read/dev.nt.digits.expansion.digits-to-the-left) in which they do? If there is, and if one may divide by $9$ in it, then we already know the limit.

:::recall guess
The dots stand for the whole list, and for every other list that settles at the same place. One of these is $1, 1, 1, \dots$
:::

:::write whole-proof proof | Two proofs from memory
1. Let $x_1, x_2, \dots$ be a sequence of fractions that settles and is no null sequence. Show that there are a fraction $\delta > 0$ and an $N$ with $|x_n| \ge \delta$ for all $n \ge N$.
2. Let $s$ be the least upper bound of $0.9, \; 0.99, \; 0.999, \dots$ in some ordered field. Show that $s = 1$.
+++ hint
In the first part take one late member that is far from $0$, so late that all others are near to it.
+++ hint
In the second part put $d = 1 - s$, and show that $1 - 10 d$ is an upper bound too.
+++
1. There is an $\varepsilon > 0$ such that $|x_n| \ge \varepsilon$ for arbitrarily late $n$. There is an $N$ with $|x_m - x_n| < \frac{\varepsilon}{2}$ for all $m, n \ge N$. Choose $k \ge N$ with $|x_k| \ge \varepsilon$. For $n \ge N$ we have $|x_n| \ge |x_k| - |x_k - x_n| > \varepsilon - \frac{\varepsilon}{2}$. So $\delta = \frac{\varepsilon}{2}$ will do.

2. Every member $1 - \frac{1}{10^n}$ is less than $1$. So $1$ is an upper bound, and $d = 1 - s \ge 0$. For every $n \ge 1$ we have $1 - \frac{1}{10^{n+1}} \le 1 - d$, so $10 d \le \frac{1}{10^n}$, and $1 - \frac{1}{10^n} \le 1 - 10 d$. So $1 - 10 d$ is an upper bound, and $1 - d \le 1 - 10 d$. This gives $9 d \le 0$. So $d = 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A list can know where it wants to go, although nobody is there. One sees it from the members alone: any two late ones are close to each other.
- Take the list as the number, and lists whose differences go to $0$ as the same number.
- A list that settles and is no null sequence stays away from $0$. So one can divide, and one can compare.
- Filling the gaps once is enough, since a sequence of real numbers can be followed by a sequence of fractions.
- A calculation with a number says what it is, if it is there. That it is there needs a proof of its own.
:::

## Problems

:::write one-root proof | Two lists, one number
Let $x_1, x_2, \dots$ and $y_1, y_2, \dots$ be fractions that are all at least $1$, and suppose that $x_n^2 - 2$ and $y_n^2 - 2$ are null sequences.

1. Show that $x_1, x_2, \dots$ settles.
2. Show that $[x] = [y]$ and $[x] \cdot [x] = 2$.
3. Begin with $\frac{1}{1}$, and go from $\frac{p}{q}$ always to $\frac{p + 2q}{p + q}$. Show that this list and the list $1, 1.4, 1.41, \dots$ are the same real number.
+++ hint
$x_m^2 - x_n^2 = (x_m - x_n)(x_m + x_n)$, and the second factor is at least $2$.
+++ hint
In the third part calculate $(p + 2q)^2 - 2 (p + q)^2$.
+++
1. We have $|x_m - x_n| = \frac{|x_m^2 - x_n^2|}{x_m + x_n} \le \frac{1}{2} \, |x_m^2 - x_n^2|$. From some place on $x_m^2$ and $x_n^2$ both differ from $2$ by less than $\varepsilon$, so $|x_m^2 - x_n^2| < 2 \varepsilon$ and $|x_m - x_n| < \varepsilon$.

2. In the same way $|x_n - y_n| \le \frac{1}{2} \, |x_n^2 - y_n^2|$, and this is a null sequence. The product $[x] \cdot [x]$ is the class of the $x_n^2$, and they differ from $2, 2, 2, \dots$ by a null sequence.

3. $(p + 2q)^2 - 2(p + q)^2 = -(p^2 - 2q^2)$. At the start $p^2 - 2q^2 = -1$. So it is always $1$ or $-1$, and $\left(\frac{p}{q}\right)^2 - 2 = \pm\frac{1}{q^2}$. The denominators grow, so this is a null sequence. All members are at least $1$, since $p + 2q \ge p + q$. For the decimals: if $x_n$ has $n$ places, then $x_n^2 \le 2 < \left(x_n + \frac{1}{10^n}\right)^2$, so $2 - x_n^2 < \frac{2 x_n + 1}{10^n} < \frac{5}{10^n}$. Now use the second part.
:::

:::write remainders proof | Whoever does not want to forget
Somebody wants to keep the little remainders. They take the sequences of fractions that settle, calculate member by member, and count two of them as equal only if they agree *from some place on*.

1. Show that in this world $0.9, 0.99, 0.999, \dots$ is not $1$, and that the difference $d$ satisfies $0 < d < \frac{1}{n}$ for every natural number $n \ge 1$. (Let $x < y$ mean that $x_n < y_n$ from some place on.)
2. All laws of a [commutative ring](/read/dev.set.numbers.pairs.minus-times-minus) hold. Find two elements $x \ne 0$ and $y \ne 0$ with $x y = 0$.
3. Which laws of an ordered field fail in this world?
+++ hint
For the second part let $x$ be $0$ at every second place, and $y$ at the others. Do not forget that they must settle.
+++
1. The differences are $\frac{1}{10^k}$ at the place $k$. None of them is $0$, so the two are not equal. From some place on $0 < \frac{1}{10^k} < \frac{1}{n}$.

2. Let $x = \left(1, 0, \frac{1}{3}, 0, \frac{1}{5}, \dots\right)$ and $y = \left(0, \frac{1}{2}, 0, \frac{1}{4}, 0, \dots\right)$. Both are null sequences, so they settle. Neither is $0$ from some place on. The product is $0$ at every place.

3. One cannot divide by everything that is not $0$: from $x y = 0$ and an inverse of $x$ it would follow that $y = 0$. And one cannot always compare: neither $x < y$ nor $x = y$ nor $y < x$. To count the null sequences as $0$ repairs both.

(There is another way, which keeps some of the remainders. Admit *all* sequences of fractions, also those that do not settle, and count two of them as equal if they agree at *most* places. For this somebody must have decided, once and for all, which sets of places are most: of every set and the set of the other places exactly one, never a set of finitely many places, and with any two sets also what they have in common. [Such a decision](/read/dev.top.filters.compact-tests.every-set-decided) is a strange thing. But then one can divide and compare, and there are infinitely small numbers.)
:::
