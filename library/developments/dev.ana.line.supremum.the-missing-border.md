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

Take a sheet of A4 paper and halve it across the long side. The half looks like the whole sheet, only smaller. This is the idea of the format: *halve the sheet, and it keeps its shape.* But the sheets that one buys are measured in whole millimetres.

Let us check. By the norm an A4 sheet is $297$ millimetres long and $210$ wide. So the ratio of the long side to the short side is $\frac{297}{210} = \frac{99}{70}$. Its exact half is $210$ long and $148.5$ wide, and here the ratio is $\frac{210}{148.5} = \frac{140}{99}$.

$$\frac{99}{70} = 1.41428\dots \qquad \frac{140}{99} = 1.41414\dots$$

They are not the same. The sheet is a little too long, and its half is a little too short. Is this only bad rounding? Let us look for a better sheet. If the ratio of a sheet is $r$, then the ratio of [its half][^half] is $\frac2r$. (Here $r$ lies between $1$ and $2$, so that the half is not longer the other way. If $r$ is more than $2$, the half has the ratio $\frac r2$, and this is not $r$. So such a sheet never keeps its shape.) The shape is kept only if $r = \frac2r$, that is, if $r^2 = 2$.

[^half]: ![half]
  A sheet of $3$ by $2$, and its half, drawn equally wide. The grey line marks the length that would be right. A sheet with the sides $r$ and $1$ has a half with the sides $1$ and $\tfrac r2$, and $1$ divided by $\tfrac r2$ is $\tfrac2r$.

And if $r^2$ is not $2$? If $r^2 > 2$, then $\left(\frac2r\right)^2 = \frac4{r^2} < 2$. If $r^2 < 2$, it is the other way round. So if a sheet is at most twice as long as wide and $r^2$ is not $2$, then of the sheet and its half one is too long and the other is too short. Halving throws the sheet over a border.

:::write guess line
Is there a sheet with sides in whole millimetres that stands exactly on the border, if it may be as large as you like? And what is there between the sheets that are too long and the sheets that are too short? Guess in one line.
:::

## A sheet that cannot exist

Suppose that somebody has found one: the long side is $P$ and the short side is $Q$, both in whole millimetres, and $P^2 = 2Q^2$. Then $P$ is more than $Q$ and less than $2Q$, because $P^2$ lies between $Q^2$ and $4Q^2$.

Cut off a square with the side $Q$. The rest has the sides $Q$ and $P - Q$. Cut off a square again, now with the side $P - Q$. [What is left][^cut] has the sides $2Q - P$ and $P - Q$. These are whole numbers again, and greater than $0$. What shape does the little piece have? Calculate:

$$(2Q - P)^2 - 2(P - Q)^2 = -(P^2 - 2Q^2) .$$

The right side is $0$. So the little piece also stands exactly on the border. Its short side is $P - Q$, and this is less than $Q$.

[^cut]: ![cut]
  Two squares are cut off. If $P^2 = 2Q^2$, then the green piece has the same shape as the whole sheet.

But then we can cut two squares from the little piece, and get a still smaller one, and so on without end. The short sides are positive whole numbers, and they cannot become smaller for ever. So there is no such sheet.

:::atom nt.approx.root-two | No sheet with whole sides stands on the border
There are no whole numbers $p$ and $q \ge 1$ with $p^2 = 2q^2$.
:::

(So no fraction has the square $2$. For $0$ this is clear, and a negative fraction has the same square as the positive one without the minus sign.)

Now read the same picture backwards. Begin with *any* sheet of $p$ by $q$, where $p$ is the long side. (If the sheet is a square, take any side as the long one.) Put a square with the side $q$ next to the short side. This gives a sheet of $p + q$ by $q$. Then put a square on its long side. The sheet has grown to $p + 2q$ by $p + q$. By the same calculation

$$(p + 2q)^2 - 2(p + q)^2 = -(p^2 - 2q^2) .$$

So [growing][^grow] throws a sheet over the border as well, if it does not stand on it. But the number $p^2 - 2q^2$ only changes its sign, while the short side becomes at least twice as long, from $q$ to $p + q$. Leave the sign away and divide by $q^2$, and you see how far $\left(\frac pq\right)^2$ is from $2$. With each step this distance falls to a quarter or less. So the shape becomes as good as we like. Begin with a square, $1$ by $1$, and let it grow:

$$\frac11,\quad \frac32,\quad \frac75,\quad \frac{17}{12},\quad \frac{41}{29},\quad \frac{99}{70},\ \dots$$

[^grow]: ![grow]
  From $1$ by $1$ to $3$ by $2$, and to $7$ by $5$. The number $p^2 - 2q^2$ is $-1$, then $1$, then $-1$.

There is the shape of the A4 sheet, for $297$ by $210$ is three times $99$ by $70$. The same step works in two directions. Backwards, again and again, it shows that no sheet with whole sides stands on the border. Forwards, it brings us [close to it][^euclid].

[^euclid]: Whoever [cuts an A4 sheet into squares](/read/dev.nt.digits.euclid.what-euclid-writes-down) and always takes the largest square that fits goes this way back, two squares at a time: $297$ by $210$, then $123$ by $87$, $51$ by $36$, $21$ by $15$, $9$ by $6$, $3$ by $3$. These are three times our sheets. More about [these fractions](/read/dev.nt.approx.convergents.name-for-every-number), for other borders too.

::live ana-line/sheet

## Two crowds and nobody between them

Growing carries a sheet over the border, if it does not stand on it. The grown sheet has a ratio between $1$ and $2$. So halving it carries it back over the border. What do we get if we first grow a sheet and then halve it? (Halving turns the ratio of the grown sheet into $2$ divided by it.) From the ratio $r$ we get

$$r' = \frac{2r + 2}{r + 2} .$$

:::pause
Check this formula. Then calculate $r' - r$ and $r'^2 - 2$. What do they say?
+++
Growing gives $\frac{p + 2q}{p + q} = \frac{r + 2}{r + 1}$, and $2$ divided by this is $r'$. Furthermore
$$r' - r = \frac{2 - r^2}{r + 2}, \qquad r'^2 - 2 = \frac{2\,(r^2 - 2)}{(r + 2)^2} .$$
If $r^2 < 2$, then $r'$ is larger than $r$, and still $r'^2 < 2$. If $r^2 > 2$, then $r'$ is smaller than $r$, and still $r'^2 > 2$. The sheet comes closer to the border and stays on its side. Only for $r^2 = 2$ nothing would change.

Moreover $(r + 2)^2 > 4$. So the distance of the square from $2$, if it is not $0$, becomes less than half of what it was.
:::

Put all positive fractions into two crowds. In the *lower* crowd are those whose square is less than $2$, and in the *upper* crowd are the others, whose square is greater than $2$. Every positive fraction is in one of them, and each one of the lower crowd is smaller than each one of the upper. (Fractions like $\frac12$ are there too, although no sheet has a long side that is half of its short side. The calculation with $r'$ is right for every positive $r$.)

Who is the last of the lower crowd? Nobody, for if $r$ is in it, $r'$ is in it too and is larger. Who is the first of the upper crowd? Nobody, for the same reason. And if we begin with $1$ and with $2$ and go on with the step, the squares come as close to $2$ as we like, from below and from above. So the two crowds come [as close to each other as we like][^crowds].

[^crowds]: ![crowds]
  The line from $1$ to $2$, with the lower crowd dark and the upper crowd green. An arc leads from a sheet to its half. Below, the middle is enlarged. The grey line marks the place where the two crowds meet, and no fraction stands there. After $n$ steps from $1$ and from $2$ we have $l \ge 1$ below and $u > 1$ above, and $l^2$ is at most $\frac1{2^n}$ away from $2$ and $u^2$ at most $\frac2{2^n}$. So $u - l = \frac{u^2 - l^2}{u + l} < \frac3{2^{n + 1}}$. Let a positive fraction $\frac ab$ be given, with positive whole numbers $a$ and $b$. The distance is less than $\frac ab$ if we take $n = 3b$, because $2^n > n$.

So the gap has no width. And still something is missing: every positive fraction is on one of the two sides, and none stands where they meet. How does one say this without speaking of a number that we do not have?

:::atom ana.line.supremum | Least upper bounds
Let $S$ be a set of numbers. A number $b$ is an *upper bound* of $S$ if $x \le b$ for all $x$ in $S$. It is the *least upper bound* of $S$, written $\sup S$, if it is an upper bound and no smaller number is one.

(*Number* means a number of the system in which we work: here a fraction, and later a real number.)
:::

So $s = \sup S$ makes two promises. Nothing in $S$ is above $s$. And whoever goes below $s$, even a little, has something of $S$ above them. The number $s$ may belong to $S$ or not.

:::atom ana.line.false-rational-supremum | If a set of fractions is not empty and has an upper bound, has it a least one?
Let $S$ be a set of fractions that is not empty and has a fraction as an upper bound. Then among all fractions that are upper bounds of $S$ there is a least one.
:::

This is false, and the lower crowd shows it. Which fractions are its upper bounds? A fraction of the lower crowd is none, since nobody is the last there. Neither is $0$ or a negative one, since $1$ is in the crowd. And everyone in the upper crowd is one. So they are exactly the fractions of the upper crowd. And this crowd has no first.

::drills border

::live ana-line/border

## One demand

The real numbers are what we get if we do not accept such gaps. They are a system of numbers in which one can calculate and compare [as usual][^field], and in which one thing more is demanded:

> Every set of numbers that is not empty and has an upper bound has a *least* upper bound.

[^field]: A system with the usual rules is called an *ordered field*, whether or not it meets the further demand. [The rules are listed here](/atom/set.numbers.rings). In it $0$ and $1$ are different. One can add, subtract, multiply, and divide by everything except $0$. Of any two different numbers one is the smaller. If $x < y$ and $y < z$, then $x < z$. And one may add the same number on both sides of $x < y$, or multiply both by the same positive number. The fractions are an ordered field too. If the further demand is met as well, one speaks of a *complete* ordered field.

[There is such a system](/atom/set.numbers.reals-work), and it can be made from the fractions. Let us see what the demand can do.

First the paper. Let $S$ be the set of all real numbers $x > 0$ with $x^2 < 2$. It contains $1$. And $2$ is an upper bound, because $x > 2$ gives $x^2 > 4$. So there is $s = \sup S$, and $s \ge 1$. What is $s^2$?

The step $s' = \frac{2s + 2}{s + 2}$ works for every positive number. It does not care whether $s$ is a fraction.

- If $s^2 < 2$, then $s' > s$ and still $s'^2 < 2$. So $s'$ is in $S$ and above $s$. Then $s$ was not an upper bound.
- If $s^2 > 2$, then $s' < s$ and still $s'^2 > 2$. So everything in $S$ is below $s'$, because $x \ge s'$ gives $x^2 \ge s'^2 > 2$. Then $s$ was not the *least* upper bound.

Hence $s^2 = 2$. Is this not strange? The step that showed the hole now proves that it is filled. The step is the same. Among the fractions it said: you can always go on. Now there is a number $s$ from which one cannot move on. A step up would lead to a member of $S$ above $s$, and a step down to a smaller upper bound. So the step has to leave $s$ where it is, and this happens only for $s^2 = 2$.

:::atom ana.line.square-root | Roots
For every real number $a \ge 0$ there is exactly one real number $s \ge 0$ with $s^2 = a$. We write $s = \sqrt a$.
:::

(For $a = 0$ and $a = 1$ take $s = a$. For $a > 1$ take the set of all $x > 0$ with $x^2 < a$. It contains $1$, and $a$ is an upper bound, because $x > a$ gives $x^2 > a^2 > a$. Then [another step][^other] does it. If $0 < a < 1$, then $\frac1a$ has a root $t > 0$, and $\left(\frac1t\right)^2 = a$. And of two different numbers that are not negative the larger one has the larger square, so there is only one.)

[^other]: Take $s' = \dfrac{a(s + 1)}{s + a}$. Then
  $$s' - s = \frac{a - s^2}{s + a}$$
  and
  $$s'^2 - a = \frac{a(a - 1)(s^2 - a)}{(s + a)^2} .$$
  Since $a > 1$ and $s \ge 1$, the numbers $s + a$ and $a(a - 1)$ are positive. So the two contradictions are the same as before.

*To prove something about a least upper bound, suppose that the claim is false. Then look for a member above it or for a smaller upper bound.* We shall need this move again.

::drills demand

## What else follows

**Nobody is infinitely far away.** Is there a number that is larger than $1, 2, 3$ and all other natural numbers? It sounds like a foolish question. But [the usual rules][^infinite] do not exclude it. Together with the demand they do. If the natural numbers had an upper bound, they would have a least one, $s$. Then $s - 1$ is not an upper bound. So some natural number $n$ is larger than $s - 1$. But then $n + 1$ is larger than $s$, and it is a natural number too.

[^infinite]: There are ordered fields with elements that are larger than every natural number. For example, take all quotients of polynomials in $t$ with fractions as coefficients (the polynomial below is not $0$, and equal quotients count as one). Call $f$ smaller than $g$ if $f(t) < g(t)$ for all large enough $t$. Can one always compare? For large $t$ the highest power in a polynomial outweighs all the lower ones together, so the polynomial has the sign of its first coefficient. If $f$ and $g$ are different, $g - f$ is a quotient of two polynomials that are not $0$. So for large $t$ its sign no longer changes. And sums and products of quotients that are positive for large $t$ are positive for large $t$. Here $t$ itself is larger than every natural number. By what we prove here, the natural numbers have an upper bound in such a field, but no least one.

:::atom ana.line.archimedean | No number is above all natural numbers
For every real number $x$ there is a natural number $n > x$. For every real number $\varepsilon > 0$ there is a natural number $n \ge 1$ with $\frac1n < \varepsilon$.
:::

(For the second sentence take $x = \frac1\varepsilon$ in the first.)

**There are fractions everywhere.** Let $x < y$. Take [a ruler][^ruler] with marks at all multiples of $\frac1n$, to the right and to the left of $0$, where $\frac1n < y - x$. We have just seen that there is such an $n$. For the same reason there are marks on both sides of $x$. Between two marks there are only finitely many others, and so there is a first mark after $x$. It is at most $\frac1n$ away from $x$, so it cannot have jumped over $y$. So there is a fraction between $x$ and $y$. Now push the ruler sideways by $\sqrt2$. No mark is a fraction now, for otherwise $\sqrt2$ would be a difference of two fractions. And again one of the marks lies between $x$ and $y$, for the old ruler has one between $x - \sqrt2$ and $y - \sqrt2$.

[^ruler]: ![ruler]
  Neighbouring marks are closer to each other than $x$ and $y$. So one of them, the ring, falls between.

:::atom ana.line.dense | Between any two different numbers
Let $x < y$ be real numbers. Between them there is a fraction, and there is also a number that is not a fraction.
:::

:::pause
Two real numbers have exactly the same fractions below them. Must they be equal?
+++
Yes. If they are different, call the smaller one $x$ and the other $y$. There is a fraction $r$ with $x < r < y$. It is below $y$, and it is not below $x$.
:::

So a real number is known by the fractions below it. We began with a crowd of fractions whose border was missing. Now every real number $x$, fraction or not, is the border of the crowd of fractions below it: their least upper bound. For no $b < x$ is an upper bound, since some fraction lies between $b$ and $x$.

**What rises under a ceiling comes to rest.** Type $2$ into a calculator and press the root key. Then add $2$ and press the root key, again and again:

$$1.4142,\quad 1.8478,\quad 1.9616,\quad 1.9904,\ \dots$$

The calculator rounds. Think of the exact numbers $\sqrt2$, $\sqrt{2 + \sqrt2}$ and so on, of which these are the first four, rounded to four places. Where do they go? If $y$ comes right after $x$, then $y^2 = 2 + x$. If the numbers settle at $s$, then $s^2 = 2 + s$. This has the solutions $2$ and $-1$, and no number of the list is negative, so $s = 2$. This is quick, but look at another rule: begin with $1$, and always double and add $1$. If these numbers settle at $s$, then $s = 2s + 1$, so $s = -1$. But the numbers are $1, 3, 7, 15, \dots$, and the $n$th is $2^n - 1$. They grow beyond every bound and settle nowhere. The equation says where the limit can be, *if there is one*. That there is one has to be proved as well.

:::atom ana.line.monotone | Rising and bounded
Let $x_1 \le x_2 \le x_3 \le \cdots$ be real numbers with an upper bound. Then the sequence [converges][^limit] to its least upper bound. In the same way a falling sequence with a lower bound converges to its greatest lower bound.
:::

[^limit]: *Converges to $s$:* for each $\varepsilon > 0$ all terms from some place on have a distance less than $\varepsilon$ from $s$. More on [limits](/read/dev.ana.near.limits.distances-alone).

*Proof.* Let $s$ be the least upper bound, and $\varepsilon > 0$. Then $s - \varepsilon$ is not an upper bound. So some $x_N$ is above $s - \varepsilon$. The later terms are not smaller, and none is above $s$. So $s - \varepsilon < x_N \le x_n \le s$ for all $n \ge N$. (For a falling sequence with a lower bound, put a minus sign before every number. Then the sequence rises and has an upper bound, and all distances stay the same.)

:::pause
Show that the exact numbers $\sqrt2$, $\sqrt{2 + \sqrt2}$ and so on rise and stay below $2$.
+++
The first number, $\sqrt2$, lies between $0$ and $2$. If $0 \le x < 2$, then $\sqrt{2 + x} < \sqrt4 = 2$. And $\sqrt{2 + x} > x$, because $2 + x - x^2 = (2 - x)(1 + x) > 0$. So [there is a limit](/atom/ana.line.eg-nested-root) $s$, with $\sqrt2 \le s \le 2$. The numbers from the second one on have the same limit. Their squares tend to $s^2$, because $y^2 - s^2 = (y - s)(y + s)$ and $0 < y + s < 4$. So the equation $s^2 = 2 + s$ holds. It gives $2$ or $-1$, and $-1$ is impossible.
:::

**Intervals inside each other hold on to something.** If $r$ is in the lower crowd and at least $1$, then $\frac2r$ is in the upper crowd, and the border lies between them. Take the interval from $1$ to $2$, the interval from $\frac43$ to $\frac32$, the interval from $\frac75$ to $\frac{10}7$ and so on, [always with the next $r'$][^nest]. The squares of the ends come as close to $2$ as we like, from both sides. So a number that is in all of them has the square $2$, and no fraction has. So a trap with fractions as its ends can close without catching a single fraction. Can it close without catching a real number?

[^nest]: ![nest]
  Each interval goes from the ratio $r$ of a sheet to the ratio $\tfrac2r$ of its half, and the next one lies inside. For if one makes our step from $\tfrac2r$, one gets $\frac2{r'}$. So the right ends make the same step as the left ends. They fall, and the left ends rise. The length is $\frac{2 - r^2}r$. It begins with $1$ and is at most $\frac1{2^n}$ after $n$ steps. The intervals close in on the grey line, the place of $\sqrt2$.

:::atom ana.line.nested | Nested intervals
Let $a_n \le b_n$ be real numbers, for $n = 1, 2, 3, \dots$, and let each interval $[a_n, b_n]$, with its two ends, contain the next one. Then some real number lies in all of them. If the lengths tend to $0$, there is only one.
:::

*Proof.* No left end is to the right of a right end, for of two of the intervals one lies in the other, and none is empty. So every $b_n$ is an upper bound of all the left ends. Let $s$ be their least upper bound. Then $a_n \le s$, because $s$ is an upper bound, and $s \le b_n$, because it is the least. If two different numbers were in all the intervals, every length would be at least their distance, and the lengths would not tend to $0$.

:::atom ana.line.false-nested-open | Do the ends matter?
Let $a_n < b_n$, and let each interval $(a_n, b_n)$, without its two ends, contain the next one. Then some real number lies in all of them.
:::

This is false. In all the intervals $\left(0, \frac1n\right)$ there would be a positive number that is smaller than every $\frac1n$. And we know that there is none.

::drills follows

:::recall guess
Between the two crowds there is no gap that one could measure, and no fraction stands between them. What is missing is the border itself, a number with the square $2$.
:::

:::note
*The same proof, another number.* Do not look back. Say at each step which of the two promises of a least upper bound you use.
:::

:::write whole-proof proof | A sheet that is cut into three
Cut a sheet with the ratio $r$ across the long side into three equal parts. If $r$ lies between $1$ and $3$, a part has the ratio $\frac3r$. For the border one needs a number with the square $3$. Prove from the one demand, without the statement on roots, that there is a real number $s > 0$ with $s^2 = 3$. Use $r' = \dfrac{3r + 3}{r + 3}$.
+++ hint
Calculate $r' - r$ and $r'^2 - 3$. Write both as a multiple of $3 - r^2$ or of $r^2 - 3$.
+++
For $r > 0$ we have $r' - r = \frac{3 - r^2}{r + 3}$ and $r'^2 - 3 = \frac{9(r + 1)^2 - 3(r + 3)^2}{(r + 3)^2} = \frac{6(r^2 - 3)}{(r + 3)^2}$. So if $r^2$ is not $3$, then $r'$ is on the same side as $r$, and closer.

Let $S$ be the set of all real $x > 0$ with $x^2 < 3$. It contains $1$, and $2$ is an upper bound, because $x > 2$ gives $x^2 > 4$. Let $s = \sup S$. Then $s \ge 1$.

If $s^2 < 3$, then $s'$ is in $S$ and larger than $s$. This contradicts the first promise: $s$ is an upper bound. If $s^2 > 3$, then $s' < s$ and $s'^2 > 3$. Everything in $S$ is below $s'$, so $s'$ is an upper bound. This contradicts the second promise: $s$ is the least one. So $s^2 = 3$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A gap need not have a width. The fractions come as close to each other as you like, and still one can cut between them at a place where no fraction stands.
- The real numbers meet one demand more than the fractions: every set that is not empty and has an upper bound has a least one.
- To prove something about a least upper bound, suppose that the claim is false, and look for a member above it or for a smaller upper bound.
- An equation for the limit says only what the limit can be. That there is one has to be proved as well.
- One step in two directions: backwards, again and again, it shows that something cannot exist, and forwards it comes as close as you like.
:::

Least upper bounds, rising sequences with an upper bound, nested intervals with their ends: each of them promises that some number is there. [Do they all promise the same?](/read/dev.ana.line.equivalent-forms.six-promises)

## Problems

:::write order proof | Nobody overtakes
People stand on the points from $0$ to $1$, one on every point. At a signal everybody goes to some point from $0$ to $1$. The person at $x$ goes to $f(x)$. They may jump, and several may end up on the same point. But nobody overtakes: if $x \le y$, then $f(x) \le f(y)$. Show that somebody has not moved.
+++ hint
Look at the people who have *not moved to the left*, those with $x \le f(x)$. Is there one?
+++ hint
Let $s$ be the least upper bound of these points. Where does the person at $s$ go?
+++
Let $S$ be the set of all $x$ from $0$ to $1$ with $x \le f(x)$. The point $0$ is in it, and $1$ is an upper bound. Let $s = \sup S$. Then $0 \le s \le 1$. So somebody stands at $s$, and also at $f(s)$.

For $x$ in $S$ we have $x \le s$, so $x \le f(x) \le f(s)$. Thus $f(s)$ is an upper bound of $S$. Since $s$ is the least one, $s \le f(s)$.

Then also $f(s) \le f(f(s))$. This says that $f(s)$ is in $S$. So $f(s) \le s$. Together $f(s) = s$.

(Compare [the chairs in the hall](/read/dev.ana.contract.converse.what-fixed-points-know). There the chairs were finitely many, any two people came closer to each other, and one looked for the person who moved least. Here there are infinitely many points. We know only that nobody overtakes, and the least upper bound does the work.)
:::

:::write nines proof | A gap before 1?
Some people say that $0.999\dots$ is a little less than $1$. Let $S$ be the set of the numbers $0.9,\ 0.99,\ 0.999$ and so on. Show that $\sup S = 1$. Why is no number larger than all of them and smaller than $1$?
+++ hint
How far is the $n$th number from $1$? You may use $10^n > n$.
+++
The $n$th number is $1 - \frac1{10^n}$. So $1$ is an upper bound. Let $b < 1$. There is a natural number $n \ge 1$ with $\frac1n < 1 - b$, and $\frac1{10^n} < \frac1n$. So $1 - \frac1{10^n} > b$, and $b$ is not an upper bound. Hence $1$ is the least one.

So no $b < 1$ is larger than all of them. The distance of such a $b$ from $1$ would have to be smaller than every $\frac1{10^n}$, and then $\frac1{1 - b}$ would be larger than all natural numbers. Let $0.999\dots$ mean the limit of the sequence. The sequence rises, so it converges to its least upper bound. So $0.999\dots = 1$.
:::

:::write cuts proof | Every cut has a border
Put every real number into one of two crowds, so that neither is empty and each number of the lower crowd is smaller than each number of the upper. Show that either the lower crowd has a last number or the upper crowd has a first one, and not both. Which cases are there if one does the same with the fractions?
+++ hint
Let $s$ be the least upper bound of the lower crowd. In which crowd is $s$?
+++
Each number of the upper crowd is an upper bound of the lower one, so $s$ exists, and $s \le u$ for every $u$ of the upper crowd. If $s$ is in the lower crowd, it is its last number. If it is in the upper crowd, it is its first.

Not both: if $l$ is the last below and $u$ the first above, then $\frac{l + u}2$ lies strictly between them and is in neither crowd.

Among the fractions there are three cases. Cut at $0$. If $0$ is put below, it is the last one there, and if it is put above, it is the first one there. And with our two crowds there is neither, if $0$ and the negative fractions are put into the lower one. They do not give it a last number, for $1$ is larger. By the same argument there are never both. Richard Dedekind [used these cuts](https://www.gutenberg.org/ebooks/21016) in 1872 to *make* the real numbers: each cut of the third kind becomes a new number.
:::
