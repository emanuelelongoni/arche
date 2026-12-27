---
id: dev.ana.line.supremum.the-missing-border
title: What is missing between the fractions?
status: draft
commission: the reading "what-missing-between-fractions" of the inquiry "line-gaps" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.line.supremum.the-missing-border/checks/
mathematics: dev.ana.line.supremum.the-missing-border/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take a sheet of A4 paper and halve it across the long side. The half looks like the whole sheet, only smaller. This is the idea of the format: *halve the sheet, and it keeps its shape.*

Let us check. An A4 sheet is $297$ millimetres long and $210$ wide. So the ratio of the long side to the short side is $\frac{297}{210} = \frac{99}{70}$. The half is $210$ long and $148.5$ wide, and here the ratio is $\frac{210}{148.5} = \frac{140}{99}$.

$$\frac{99}{70} = 1.41428\dots \qquad \frac{140}{99} = 1.41414\dots$$

They are not the same. The sheet is a little too long, and its half is a little too short. Is this only bad rounding? Let us look for a better sheet. If the ratio of a sheet is $r$, then the ratio of [its half][^half] is $\frac2r$. (Here $r$ lies between $1$ and $2$, so that the half is not longer the other way.) The shape is kept only if $r = \frac2r$, that is, if $r^2 = 2$.

[^half]: ![half]
  A sheet of $3$ by $2$, and its half, drawn equally wide. The grey line marks the length that would be right. A sheet with the sides $r$ and $1$ has a half with the sides $1$ and $\tfrac r2$, and $1$ divided by $\tfrac r2$ is $\tfrac2r$.

And if $r^2$ is not $2$? If $r^2 > 2$, then $\left(\frac2r\right)^2 = \frac4{r^2} < 2$. If $r^2 < 2$, it is the other way round. So of a sheet and its half, one is too long and the other is too short. Halving throws the sheet over a border.

:::write guess line
Is there a sheet with sides in whole millimetres that stands exactly on the border, if it may be as large as you like? And what is there between the sheets that are too long and the sheets that are too short? Guess in one line.
:::

## A sheet that cannot exist

Suppose that somebody has found one: the long side is $P$ and the short side is $Q$, both in whole millimetres, and $P^2 = 2Q^2$. Then $P$ is more than $Q$ and less than $2Q$.

Cut off a square with the side $Q$. The rest has the sides $Q$ and $P - Q$. Cut off a square again, now with the side $P - Q$. [What is left][^cut] has the sides $2Q - P$ and $P - Q$. These are whole numbers again, and not $0$. What shape does the little piece have? Calculate:

$$(2Q - P)^2 - 2(P - Q)^2 = -(P^2 - 2Q^2) .$$

The right side is $0$. So the little piece also stands exactly on the border.

[^cut]: ![cut]
  Two squares are cut off. If $P^2 = 2Q^2$, then the green piece has the same shape as the whole sheet.

But then we can cut two squares from the little piece, and get a still smaller one, and so on without end. The sides are positive whole numbers, and they cannot become smaller for ever. So there is no such sheet.

:::atom nt.approx.root-two | No sheet stands on the border
There are no whole numbers $p$ and $q \ge 1$ with $p^2 = 2q^2$.
:::

Now read the same picture backwards. Begin with *any* sheet of $p$ by $q$. Put a square on its short side, and then a square on the new long side. The sheet has grown to $p + 2q$ by $p + q$. By the same calculation

$$(p + 2q)^2 - 2(p + q)^2 = -(p^2 - 2q^2) .$$

So [growing][^grow] throws a sheet over the border as well. But the number $p^2 - 2q^2$ only changes its sign, while the sheet becomes larger and larger. Divide it by $q^2$, and you see how far $\left(\frac pq\right)^2$ is from $2$. So the shape becomes better and better. Begin with a square, $1$ by $1$, and let it grow:

$$\frac11,\quad \frac32,\quad \frac75,\quad \frac{17}{12},\quad \frac{41}{29},\quad \frac{99}{70},\ \dots$$

[^grow]: ![grow]
  From $1$ by $1$ to $3$ by $2$, and to $7$ by $5$. The number $p^2 - 2q^2$ is $-1$, then $1$, then $-1$.

There is the sheet of A4 paper. One step, read in one direction, shows that nobody stands on the border. Read in the other direction, it brings us [close to it][^euclid].

[^euclid]: Whoever [cuts an A4 sheet into squares](/read/dev.nt.digits.euclid.what-euclid-writes-down) goes this way back. More about [these fractions](/read/dev.nt.approx.convergents.name-for-every-number), for other borders too.

::live ana-line/sheet

## Two crowds and nobody between them

Growing carries a sheet over the border, and halving carries it over the border. What if we first grow a sheet and then halve it? From the ratio $r$ we get

$$r' = \frac{2r + 2}{r + 2} .$$

:::pause
Check this formula. Then calculate $r' - r$ and $r'^2 - 2$. What do they say?
+++
Growing gives $\frac{p + 2q}{p + q} = \frac{r + 2}{r + 1}$, and $2$ divided by this is $r'$. Furthermore
$$r' - r = \frac{2 - r^2}{r + 2}, \qquad r'^2 - 2 = \frac{2\,(r^2 - 2)}{(r + 2)^2} .$$
If $r^2 < 2$, then $r'$ is larger than $r$, and still $r'^2 < 2$. If $r^2 > 2$, then $r'$ is smaller than $r$, and still $r'^2 > 2$. The sheet comes closer to the border and stays on its side.

Moreover $(r + 2)^2 > 4$. So the distance of the square from $2$ is less than half of what it was.
:::

:::aloud
$r'$ | r prime
:::

Put all positive fractions into two crowds. In the *lower* crowd are those whose square is less than $2$, and in the *upper* crowd are the others, whose square is greater than $2$. Every positive fraction is in one of them, and each one of the lower crowd is smaller than each one of the upper.

Who is the last of the lower crowd? Nobody, for if $r$ is in it, $r'$ is in it too and is larger. Who is the first of the upper crowd? Nobody, for the same reason. And if we go on with the step, the squares come as close to $2$ as we like, from below and from above. So the two crowds come [as close to each other as we like][^crowds].

[^crowds]: ![crowds]
  The line from $1$ to $2$, with the lower crowd dark and the upper crowd green. An arc leads from a sheet to its half. Below, the middle is enlarged. The grey line marks the border, and no fraction stands exactly on it. For $l$ below and $u$ above, $u - l = \frac{u^2 - l^2}{u + l}$.

So the gap has no width. And still something is missing: the two crowds have a border, and the border is not a fraction. How does one say this without speaking of a number that we do not have?

:::atom ana.line.supremum | Least upper bounds
Let $S$ be a set of numbers. A number $b$ is an *upper bound* of $S$ if $x \le b$ for all $x$ in $S$. It is the *least upper bound* of $S$, written $\sup S$, if it is an upper bound and no smaller number is one.

(*Number* means a number of the system in which we work: here a fraction, and later a real number.)
:::

:::aloud
$\sup S$ | the supremum of S, or: the least upper bound of S
:::

So $s = \sup S$ makes two promises. Nothing in $S$ is above $s$. And whoever goes below $s$, even a little, has something of $S$ above them. The number $s$ may belong to $S$ or not.

:::atom ana.line.false-rational-supremum | Has every bounded set of fractions a least upper bound among the fractions?
Let $S$ be a set of fractions that is not empty and has a fraction as an upper bound. Then one of the fractions is the least upper bound.
:::

This is false, and the lower crowd shows it. Which fractions are its upper bounds? A fraction of the lower crowd is none, since nobody is the last there. Neither is $0$ or a negative one. So they are exactly the fractions of the upper crowd. And this crowd has no first.

::drills border

::live ana-line/border

## One demand

The real numbers are what we get if we do not accept such gaps. They are a system of numbers in which one can calculate and compare [as usual][^field], and in which one thing more is demanded:

> Every set of numbers that is not empty and has an upper bound has a *least* upper bound.

[^field]: Such a system is called an *ordered field*. One can add, subtract, multiply, and divide by everything except $0$. Of any two different numbers one is the smaller. If $x < y$ and $y < z$, then $x < z$. And one may add the same number on both sides of $x < y$, or multiply both by the same positive number. The fractions are an ordered field too.

That there is such a system we take for granted here. Let us see what the demand can do.

First the paper. Let $S$ be the set of all real numbers $x > 0$ with $x^2 < 2$. It contains $1$. And $2$ is an upper bound, because $x > 2$ gives $x^2 > 4$. So there is $s = \sup S$, and $s \ge 1$. What is $s^2$?

The step $s' = \frac{2s + 2}{s + 2}$ works for every positive number. It does not care whether $s$ is a fraction.

- If $s^2 < 2$, then $s' > s$ and still $s'^2 < 2$. So $s'$ is in $S$ and above $s$. Then $s$ was not an upper bound.
- If $s^2 > 2$, then $s' < s$ and still $s'^2 > 2$. So everything in $S$ is below $s'$, because $x \ge s'$ gives $x^2 \ge s'^2 > 2$. Then $s$ was not the *least* upper bound.

Hence $s^2 = 2$. Is this not strange? The step that showed the hole now proves that it is filled. The step is the same. Among the fractions it said: you can always go on. Now there is a number at which going on would be a contradiction, and so this number has to be the border.

:::atom ana.line.square-root | Roots
For every real number $a \ge 0$ there is exactly one real number $s \ge 0$ with $s^2 = a$. We write $s = \sqrt a$.
:::

(For $a = 0$ and $a = 1$ take $s = a$. For $a > 1$ [another step][^other] does it, with the upper bound $a$ in the place of $2$. If $0 < a < 1$, take the root of $\frac1a$ and turn it upside down. And of two different numbers that are not negative the larger one has the larger square, so there is only one.)

[^other]: Take $s' = \dfrac{a(s + 1)}{s + a}$. Then
  $$s' - s = \frac{a - s^2}{s + a}$$
  and
  $$s'^2 - a = \frac{a(a - 1)(s^2 - a)}{(s + a)^2} .$$

*To prove something about a least upper bound, suppose that the claim is false, and move the bound.* We shall need this move again.

::drills demand

## What else follows

**Nobody is infinitely far away.** Is there a number that is larger than $1, 2, 3$ and all other natural numbers? It sounds like a foolish question. But [the usual rules][^infinite] do not exclude it. The demand does. If the natural numbers had an upper bound, they would have a least one, $s$. Then $s - 1$ is not an upper bound. So some natural number $n$ is larger than $s - 1$. But then $n + 1$ is larger than $s$, and it is a natural number too.

[^infinite]: There are ordered fields with elements that are larger than every natural number. By what we prove here, some bounded set in them has no least upper bound. The natural numbers are such a set.

:::atom ana.line.archimedean | No number is above all natural numbers
For every real number $x$ there is a natural number $n > x$. For every real number $\varepsilon > 0$ there is a natural number $n \ge 1$ with $\frac1n < \varepsilon$.
:::

(For the second sentence take $x = \frac1\varepsilon$ in the first.)

**There are fractions everywhere.** Let $x < y$. Take [a ruler][^ruler] with marks at all multiples of $\frac1n$, where $\frac1n < y - x$. We have just seen that there is such an $n$. The first mark after $x$ cannot have jumped over $y$. So there is a fraction between $x$ and $y$. Now push the ruler sideways by $\sqrt2$. No mark is a fraction now, for otherwise $\sqrt2$ would be a difference of two fractions. And again one of them lies between $x$ and $y$ too.

[^ruler]: ![ruler]
  The marks are closer to each other than $x$ and $y$. So one of them, the ring, falls between.

:::atom ana.line.dense | Between any two numbers
Let $x < y$ be real numbers. Between them there is a fraction, and there is also a number that is not a fraction.
:::

:::pause
Two real numbers have exactly the same fractions below them. Must they be equal?
+++
Yes. If $x < y$, there is a fraction $r$ with $x < r < y$. It is below $y$, and it is not below $x$.
:::

So a real number is known by the fractions below it. We began with a crowd of fractions whose border was missing. Now every real number, fraction or not, is the border of the crowd of fractions below it.

**What rises under a ceiling comes to rest.** Type $2$ into a calculator and press the root key. Then add $2$ and press the root key, again and again:

$$1.4142,\quad 1.8478,\quad 1.9616,\quad 1.9904,\ \dots$$

Where does this go? Of two neighbours $x$ and $y$ in the list, $y^2 = 2 + x$. If the numbers settle at $s$, then $s^2 = 2 + s$. This has the solutions $2$ and $-1$, so $s = 2$. This is quick, but look at another rule: begin with $1$, and always double and add $1$. If these numbers settle at $s$, then $s = 2s + 1$, so $s = -1$. But the numbers are $1, 3, 7, 15, \dots$ They settle nowhere. The equation says where the limit is *if there is one*. Somebody must first prove that there is one.

:::atom ana.line.monotone | Rising and bounded
Let $x_1 \le x_2 \le x_3 \le \cdots$ be real numbers with an upper bound. Then the sequence [converges][^limit] to its least upper bound. In the same way a falling sequence with a lower bound converges to its greatest lower bound.
:::

[^limit]: *Converges to $s$:* for each $\varepsilon > 0$ all terms from some place on have a distance less than $\varepsilon$ from $s$. More on [limits](/read/dev.ana.near.limits.distances-alone).

*Proof.* Let $s$ be the least upper bound, and $\varepsilon > 0$. Then $s - \varepsilon$ is not an upper bound. So some $x_N$ is above $s - \varepsilon$. The later terms are not smaller, and none is above $s$. So all of them lie between $s - \varepsilon$ and $s$. (For a falling sequence, put a minus sign before every number.)

:::pause
Show that the numbers of the calculator rise and stay below $2$.
+++
The first number, $\sqrt2$, lies between $0$ and $2$. If $0 \le x < 2$, then $\sqrt{2 + x} < \sqrt4 = 2$. And $\sqrt{2 + x} > x$, because $2 + x - x^2 = (2 - x)(1 + x) > 0$. So [there is a limit](/atom/ana.line.eg-nested-root), and now the equation may be used. It gives $2$ or $-1$, and $-1$ is impossible.
:::

**Intervals inside each other hold on to something.** Between a sheet and its half lies the border. Take the interval from $1$ to $2$, the interval from $\frac43$ to $\frac32$, the interval from $\frac75$ to $\frac{10}7$ and so on, [always with the next $r'$][^nest]. No fraction is in all of them, since the squares of the ends come as close to $2$ as we like, and no fraction has the square $2$. So a trap with fractions as its ends can close without catching a single fraction. Can it close without catching a real number?

[^nest]: ![nest]
  Each interval goes from a sheet $r$ of the lower crowd to its half $\tfrac2r$, and the next one lies inside. They close in on the grey line.

:::atom ana.line.nested | Nested intervals
Let $a_n \le b_n$ be real numbers, for $n = 1, 2, 3, \dots$, and let each interval $[a_n, b_n]$, with its two ends, contain the next one. Then some real number lies in all of them. If the lengths tend to $0$, there is only one.
:::

*Proof.* No left end is to the right of a right end, for of two of the intervals one lies in the other. So every $b_n$ is an upper bound of all the left ends. Let $s$ be their least upper bound. Then $a_n \le s$, because $s$ is an upper bound, and $s \le b_n$, because it is the least. If two numbers are in all the intervals, their distance is at most every length. If the lengths tend to $0$, it is $0$.

:::atom ana.line.false-nested-open | Do the ends matter?
Let $a_n < b_n$, and let each interval $(a_n, b_n)$, without its two ends, contain the next one. Then some real number lies in all of them.
:::

This is false. In all the intervals $\left(0, \frac1n\right)$ there would be a positive number that is smaller than every $\frac1n$. And we know that there is none.

::drills follows

:::recall guess
Between the two crowds there is no gap that one could measure. What is missing is the border itself.
:::

:::note
*The same proof, another number.* Do not look back. Say at each step which of the two promises of a least upper bound you use.
:::

:::write whole-proof proof | A sheet that is cut into three
Cut a sheet with the ratio $r$ across the long side into three equal parts. If $r$ lies between $1$ and $3$, a part has the ratio $\frac3r$. For the border one needs a number with the square $3$. Prove from the one demand, without the statement on roots, that there is a real number $s > 0$ with $s^2 = 3$. Use $r' = \dfrac{3r + 3}{r + 3}$.
+++ hint
Calculate $r' - r$ and $r'^2 - 3$. Write both as a multiple of $3 - r^2$ or of $r^2 - 3$.
+++
For $r > 0$ we have $r' - r = \frac{3 - r^2}{r + 3}$ and $r'^2 - 3 = \frac{9(r + 1)^2 - 3(r + 3)^2}{(r + 3)^2} = \frac{6(r^2 - 3)}{(r + 3)^2}$. So $r'$ is on the same side as $r$, and closer.

Let $S$ be the set of all real $x > 0$ with $x^2 < 3$. It contains $1$, and $2$ is an upper bound, because $x > 2$ gives $x^2 > 4$. Let $s = \sup S$. Then $s \ge 1$.

If $s^2 < 3$, then $s'$ is in $S$ and larger than $s$. This contradicts the first promise: $s$ is an upper bound. If $s^2 > 3$, then $s' < s$ and $s'^2 > 3$. Everything in $S$ is below $s'$, so $s'$ is an upper bound. This contradicts the second promise: $s$ is the least one. So $s^2 = 3$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A gap need not have a width. The fractions come as close to each other as you like, and still there can be a border without a number.
- The real numbers meet one demand more than the fractions: every set that is not empty and has an upper bound has a least one.
- To prove something about a least upper bound, suppose that the claim is false, and move the bound.
- First show that there is a limit. Then calculate it.
- One step in two directions: backwards it shows that something cannot exist, and forwards it comes as close as you like.
:::

Least upper bounds, rising sequences, nested intervals: each of them promises that some number is there. Do they all promise the same? This is the question of the next page.

## Problems

:::write order proof | Nobody overtakes
People stand on the points from $0$ to $1$, one on every point. At a signal everybody goes to some point from $0$ to $1$. The person at $x$ goes to $f(x)$. They may jump, and several may end up on the same point. But nobody overtakes: if $x \le y$, then $f(x) \le f(y)$. Show that somebody has not moved.
+++ hint
Look at the people who have *not moved to the left*, those with $x \le f(x)$. Is there one?
+++ hint
Let $s$ be the least upper bound of these points. Where does the person at $s$ go?
+++
Let $S$ be the set of all $x$ with $x \le f(x)$. The point $0$ is in it, and $1$ is an upper bound. Let $s = \sup S$.

For $x$ in $S$ we have $x \le s$, so $x \le f(x) \le f(s)$. Thus $f(s)$ is an upper bound of $S$. Since $s$ is the least one, $s \le f(s)$.

Then also $f(s) \le f(f(s))$. This says that $f(s)$ is in $S$. So $f(s) \le s$. Together $f(s) = s$.

(Compare [the chairs in the hall](/read/dev.ana.contract.converse.what-fixed-points-know). There all distances became smaller, and one looked for the person who moved least. Here only the order is kept, and the least upper bound does the work.)
:::

:::write nines proof | A gap before 1?
Some people say that $0.999\dots$ is a little less than $1$. Let $S$ be the set of the numbers $0.9,\ 0.99,\ 0.999$ and so on. Show that $\sup S = 1$. Why is no number larger than all of them and smaller than $1$?
+++ hint
How far is the $n$th number from $1$? You may use $10^n > n$.
+++
The $n$th number is $1 - \frac1{10^n}$. So $1$ is an upper bound. Let $b < 1$. There is a natural number $n \ge 1$ with $\frac1n < 1 - b$, and $\frac1{10^n} < \frac1n$. So $1 - \frac1{10^n} > b$, and $b$ is not an upper bound. Hence $1$ is the least one.

So no $b < 1$ is larger than all of them. The distance of such a $b$ from $1$ would have to be smaller than every $\frac1{10^n}$, and then $\frac1{1 - b}$ would be larger than all natural numbers. If $0.999\dots$ means the limit of the sequence, then it is $1$.
:::

:::write cuts proof | Every cut has a border
Put every real number into one of two crowds, so that neither is empty and each number of the lower crowd is smaller than each number of the upper. Show that either the lower crowd has a last number or the upper crowd has a first one, and not both. Which cases are there if one does the same with the fractions?
+++ hint
Let $s$ be the least upper bound of the lower crowd. In which crowd is $s$?
+++
Each number of the upper crowd is an upper bound of the lower one, so $s$ exists, and $s \le u$ for every $u$ of the upper crowd. If $s$ is in the lower crowd, it is its last number. If it is in the upper crowd, it is its first.

Not both: if $l$ is the last below and $u$ the first above, then $\frac{l + u}2$ lies strictly between them and is in neither crowd.

Among the fractions there are three cases: a last one below, a first one above, or neither, as with the two crowds, if $0$ and the negative fractions are put into the lower one. By the same argument there are never both. Richard Dedekind [used these cuts](https://www.gutenberg.org/ebooks/21016) in 1872 to *make* the real numbers: each cut of the third kind becomes a new number.
:::
