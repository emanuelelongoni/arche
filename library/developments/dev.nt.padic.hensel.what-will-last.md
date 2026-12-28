---
id: dev.nt.padic.hensel.what-will-last
title: When does an approximate root become a root?
status: draft
commission: the reading "when-approximate-root-become-root" of the inquiry "hasse" in docs/proposals/levels, asked for in issue 1582
checks: dev.nt.padic.hensel.what-will-last/checks/
mathematics: dev.nt.padic.hensel.what-will-last/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: nt.padic.ultrametric, capability: apply}
  - {atom: nt.padic.expansion, capability: apply}
---

The number $17$ has four square roots modulo $16$. They are $1$, $7$, $9$ and $15$, for example $7^2 = 49 = 17 + 2 \cdot 16$. Modulo $32$ it has four again: $7$, $9$, $23$ and $25$.

But where are $1$ and $15$? They are gone. Even if one adds $16$ to them, one gets $17$ and $31$, and their squares leave the remainder $1$ modulo $32$, and not $17$. Modulo $64$ there are four roots, $9$, $23$, $41$ and $55$. This time $7$ and $25$ are lost, and adding $32$ does not save them.

So with each step two of the four fail, and new ones take their places. A root modulo $16$ looked perfectly right. It was the beginning of nothing.

:::write guess line
Look at the roots modulo $64$. Which of them will be lost modulo $128$? Is there anything about a root by which one could know this early?
:::

## Shoots that die

We are looking for a [$2$-adic integer](/read/dev.nt.digits.expansion.digits-to-the-left) whose square is $17$. It has infinitely many binary digits to the left, and its last $n$ digits are a root modulo $2^n$. So we have to choose one digit after the other. For the equation $x^2 = 2$ in base $7$ there was a choice only at the first step: after that, each digit was forced by those before. Here something else happens.

Let $r$ be a root modulo $2^n$, where $n \ge 3$. Then $r$ is odd. Change its newest digit, that is, [the digit that counts][^last] $2^{n-1}$:
$$(r + 2^{n-1})^2 = r^2 + 2^n r + 2^{2n-2} .$$
Modulo $2^n$ the last two terms vanish. So $r + 2^{n-1}$ is a root too. *The equation modulo $2^n$ does not see this digit.*

[^last]: The digits are found from right to left. So the newest one stands at the left end. *Last digits* are always those at the right end.

:::pause
What does the equation see modulo $2^{n+1}$? Use that $r$ is odd, and $n \ge 3$.
+++
Since $2n - 2 \ge n + 1$, the last term vanishes modulo $2^{n+1}$. The middle one does not, because $r$ is odd. So the squares of $r$ and of $r + 2^{n-1}$ differ by exactly $2^n$ modulo $2^{n+1}$. Both are $17$ or $17 + 2^n$, up to multiples of $2^{n+1}$. So *exactly one of the two* is a root modulo $2^{n+1}$, and the other one dies.
:::

So the roots come in pairs that differ only in the newest digit. One step later [one of each pair is dead][^stem], and the other one gets a new pair. The digit that is right becomes visible one step late.

[^stem]: ![stem]
  Roots of $x^2 = 17$ modulo $8$, $16$, $32$ and so on, from below. Only those are shown that begin with $1$ modulo $8$. The dots are roots that go on, and the crosses are roots that do not.

This also proves something. If one always follows the root that lives, all digits but the newest one stay as they are. So the digits settle, and in the end there is a $2$-adic number whose square is $17$. Our list of approximate roots was full of false ones, and still there is a true one behind it. And your guess? The equation modulo $64$ cannot know that $9$ and $55$ will be lost. We would like to know at least this, without following the shoots for ever: is there a true root nearby?

::live nt-digits/square-roots show=shoots

## Small is not enough

How good is an approximate root $a$ of a polynomial $f$? We measure its value $f(a)$ with [the size at $p$](/read/dev.nt.places.approximation.who-pays). If $p^n$ divides $f(a)$, then $|f(a)|_p \le p^{-n}$. One might hope that a small value is enough.

It is not. Take $x^2 = 3$ and $p = 3$. Here $0$ is a root modulo $3$. But a $3$-adic number whose square is $3$ would have a size whose square is $\frac13$, and sizes are powers of $3$ with *integers* as exponents. For $x^2 = 5$ and $p = 2$ even $1$ is a root modulo $4$. But a $2$-adic number whose square is $5$ would have the size $1$, so it would be an odd $2$-adic integer. The square of every odd $2$-adic integer leaves the remainder $1$ modulo $8$, and $5$ does not.

What is the reason in both cases? Look at the first steps of the expansion that [we know from Newton's method](/read/dev.ana.deriv.newton.what-was-dropped):
$$f(a + h) = f(a) + f'(a)\,h + c\,h^2 .$$
Here $f$ has $p$-adic integers as coefficients, $a$ and $h$ are $p$-adic integers, and so is $c$. The number $f'(a)$ is called the *slope* at $a$. In our two cases it is $0$ and $2$. Let $a$ be a root modulo $p$. We want to choose an $h$ that is divisible by $p$, so that everything vanishes. If $h$ is not $0$, then $c\,h^2$ is smaller than $h$. If the slope is a unit, a change of $h$ by one digit changes the value at the same digit. Then each digit is forced, and a root modulo $p$ with such a slope is enough. If $p$ divides the slope and the slope is not $0$, the term $f'(a)\,h$ shows a digit of $h$ only later. If the slope is $0$, this term shows nothing, and only $c\,h^2$ is left. For $x^2$ and $p = 2$ the slope is $2a$, and this is why we saw everything one step late.

So the value must be small *compared with the slope*. But how small?

## Newton does not run away

Let $f'(a) \ne 0$. Drop $c\,h^2$ and solve what remains. This gives the step
$$a' = a - \frac{f(a)}{f'(a)} .$$
For $x^2 = 17$ and $a = 1$ this is $a' = 9$, then $\frac{49}9$, then $\frac{1889}{441}$. The table shows how often $2$ divides the value and the slope.

| $a$ | $1$ | $9$ | $\frac{49}9$ | $\frac{1889}{441}$ |
|---|---|---|---|---|
| $2$ divides $a^2 - 17$ | $4$ times | $6$ | $10$ | $18$ |
| $2$ divides $2a$ | once | $1$ | $1$ | $1$ |

:::pause
Continue the row for $a^2 - 17$ by one number. Which rule do you see?
+++
The next number is $34$. If $2$ divides the value $m$ times, then it divides the step $h$ exactly $m - 1$ times. The first two terms cancel, and here $c = 1$. So the new value is $h^2$, and $2$ divides it $2m - 2$ times. This grows if $m > 2$.
:::

The rule also shows where the border is. With $m = 2$ the value does not become smaller. This happens for $x^2 = 5$. From $1$ the step leads to $3$, and $2$ divides both values, $-4$ and $4$, exactly twice. Write $\delta = |f'(a)|_p$ for the size of the slope. The step has the size $|f(a)|_p / \delta$. If $|f(a)|_p \le \delta$, the step is a $p$-adic integer, and the size of the new value is at most the square of the size of the step. If the old value is not $0$, we want the new one to be smaller. For this it is enough that
$$\frac{|f(a)|_p^2}{\delta^2} < |f(a)|_p , \quad\text{that is}\quad |f(a)|_p < \delta^2 .$$
Since $\delta \le 1$, the step is then a $p$-adic integer too.

:::atom nt.padic.hensel | The value against the square of the slope
Let $f$ be a polynomial with $p$-adic integers as coefficients, and let $a$ be a $p$-adic integer with
$$|f(a)|_p < |f'(a)|_p^2 .$$
Then there is exactly one $p$-adic integer $b$ with $f(b) = 0$ and $|b - a|_p < |f'(a)|_p$. Its distance from $a$ is $|b - a|_p = \left|\frac{f(a)}{f'(a)}\right|_p$.
:::

This is *Hensel's lemma*. We prove it. Let $\delta$ be as above and $\varepsilon = |f(a)|_p / \delta^2$. The inequality is strict, so $\delta$ is not $0$, and $\varepsilon < 1$.

:::pause
Let $h = -\frac{f(a)}{f'(a)}$ and $a' = a + h$. Why is $a'$ a $p$-adic integer, and why has the slope at $a'$ *the same size* as the slope at $a$? *Hint:* $f'(a + h)$ and $f'(a)$ differ by a multiple of $h$.
+++
We have $|h|_p = \varepsilon\delta < \delta \le 1$. So $h$ is a $p$-adic integer, and $a'$ is one too. The slopes differ by a multiple of $h$, and its size is less than $\delta$. If one adds something smaller to a number of size $\delta$, the size stays $\delta$.
:::

The first two terms of $f(a + h)$ cancel. So $|f(a')|_p \le |h|_p^2 = \varepsilon^2 \delta^2$. In the next step a number that is at most $\varepsilon^2$ takes the place of $\varepsilon$, then one that is at most $\varepsilon^4$, and so on. The steps have the sizes $\varepsilon\delta$, at most $\varepsilon^2\delta$, at most $\varepsilon^4\delta$, and they tend to $0$ very fast.

For real numbers one would now have to add up all steps. Here a sum of small things [is not larger than the largest one][^sum]. So the distance of any two later points is at most the size of the next step. The points form a Cauchy sequence. It has a limit $b$, and $b$ is a $p$-adic integer, because all points are. The number $f(b)$ differs from the value at a point by a multiple of the difference of $b$ and this point. The values tend to $0$, so $f(b) = 0$. If $f(a) \ne 0$, the first step is larger than all later ones together. So $b$ has exactly the distance $\varepsilon\delta$ from $a$, as claimed.

[^sum]: This is the reason why nothing can go wrong if the inequality holds at the start. Without it Newton's method can go to and fro for ever here too, and with the same example as for the real numbers: from $0$ to $1$ and back for $x^3 - 2x + 2$.

:::pause
Why is there no second root $b + k$ with a distance less than $\delta$ from $a$?
+++
Then $0 < |k|_p < \delta$. From $0 = f(b + k) = f'(b)\,k + c\,k^2$ we get $f'(b) = -c\,k$. The left side has the size $\delta$, since $b$ is near $a$. The right side has at most the size $|k|_p < \delta$. This is impossible.
:::

::drills starts

## What did the dead shoots know?

Try the theorem on $x^2 = 17$ and $a = 1$. The value $-16$ has the size $\frac1{16}$, and the slope $2$ has the size $\frac12$. Since $\frac1{16} < \frac14$, there *is* a root near $1$. But we saw that $1$ dies already modulo $32$!

:::pause
How do these two things fit together? How far is the root from $1$?
+++
The distance is $\left|\frac{-16}2\right|_2 = \frac18$. So the root is $1 + 8 + \cdots$, that is, $9$ modulo $16$. The approximate root $1$ was right in its last three digits, and wrong in the fourth. What died was not the root near $1$, but only the newest digit of its name.
:::

So none of the shoots was the beginning of nothing. A root modulo $2^n$ has a value of the size $2^{-n}$ at most, and the slope has the size $\frac12$. So for $n \ge 3$ there is a true root whose distance is at most $2^{-(n-1)}$, and only the digit that counts $2^{n-1}$ can be wrong. The wrong turn in our story was to take *all* digits of an approximate root seriously. The theorem says how many one may trust.

::drills trust

::live nt-digits/square-roots show=start

## Which numbers are squares?

For real numbers one knows it from the sign. For $p$-adic numbers one looks at the last digits.

:::atom nt.padic.squares | Squares among the p-adic numbers
Every $p$-adic number $x \ne 0$ is $p^n u$ with exactly one integer $n$ and exactly one unit $u$. It is a square in $\mathbb{Q}_p$ if and only if $n$ is even and $u$ is a square of a $p$-adic integer. If $p$ is odd, this holds for $u$ if and only if the last digit of $u$ is a square modulo $p$. If $p = 2$, it holds if and only if $u$ leaves the remainder $1$ modulo $8$.
:::

:::pause
Prove the two sentences on units with Hensel's lemma. Which $a$ do you take?
+++
Let $f(x) = x^2 - u$, with the slope $2a$ at $a$.

Let $p$ be odd, and let $a$ be an integer with $a^2 \equiv u$ modulo $p$. Then $p$ divides neither $a$ nor $2$. So the slope has the size $1$, and the size of the value is less than $1$. Hensel's lemma gives a root. Conversely, if $u = b^2$, take the last digits.

Let $p = 2$ and $u \equiv 1$ modulo $8$. Take $a = 1$. The value has at most the size $\frac18$, and $\frac18 < \left(\frac12\right)^2$. Conversely the square of $1 + 2y$ is $1 + 4y(y + 1)$, and $2$ divides $y(y + 1)$.
:::

The rest is quick. The square of $p^m v$ is $p^{2m} v^2$, and $v^2$ is a unit if $v$ is one. So a square has an even exponent, and its unit is a square. The converse is clear.

For an odd prime [half of the remainders][^half] other than $0$ are squares. So half of the possible last digits are allowed for a unit.

[^half]: The remainders other than $0$ [form a cyclic group](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime) for multiplication, and its order $p - 1$ is even. The squares are the even powers of a generator.

::drills squares

For example $-7$ is a square in $\mathbb{Q}_2$, because $-7 = 1 - 8$. And if $p$ is odd, $1 - p$ is a square in $\mathbb{Q}_p$, because its last digit is $1$. These are negative integers! In a field with an order squares are never negative. So [none of the fields $\mathbb{Q}_p$ can be ordered](/atom/nt.padic.no-order), and none of them is isomorphic to a subfield of the real numbers.

## Solutions other than zero

In the equation $x^2 + y^2 = 3z^2$ all terms have the same positive degree. Then one can multiply a solution by a number, and one solution is always there: all unknowns are $0$. It tells us nothing. We ask for another one.

Is there a solution in $\mathbb{Q}_p$ other than zero? We may multiply it by a power of $p$, so that all unknowns are $p$-adic integers, and *not all of them* are divisible by $p$. Take the last $n$ digits. Then we have a solution modulo $p^n$ in integers that are not all divisible by $p$. The converse is true as well, and you will prove it at the end of the page.

:::atom nt.places.primitive | From all powers to a solution
Let $f$ be a polynomial with integers as coefficients in finitely many unknowns, with all terms of the same degree. The equation $f = 0$ has a solution other than zero in $\mathbb{Q}_p$ if and only if for *every* $n \ge 1$ there is a solution modulo $p^n$ in integers that are not all divisible by $p$.
:::

:::pause
Has $x^2 + y^2 = 3z^2$ a solution other than zero in $\mathbb{Q}_3$? What does this say about fractions?
+++
Look modulo $3$. The squares are $0$ and $1$, so $x^2 + y^2$ is divisible by $3$ only if $x$ and $y$ are. Then $9$ divides $3z^2$, and so $3$ divides $z$. So modulo $9$ all three numbers of each solution are divisible by $3$. There is no solution other than zero in $\mathbb{Q}_3$, and so there is none in fractions.
:::

To show that there is no solution, one power of $p$ was enough. To show that there is one, the statement asks for all powers. But this is where Hensel's lemma helps. If one keeps all unknowns fixed but one, and the slope in this one is large enough, then a single solution modulo a small power gives a true one.

::drills forms

:::recall guess
By what can one know early whether there is a true root near an approximate one? Does this fit with your guess?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- There is a true root near an approximate one if the size of the value is less than the *square* of the size of the slope. A small value alone does not suffice.
- The theorem also says how many digits are right. One should not trust the others.
- What takes a careful estimate with real numbers can be simple with $p$-adic ones, because small errors never add up to a large one.
- Whether a unit is a square can be read from its last digit, and for $p = 2$ from its last three digits.
- For equations whose terms all have the same degree, exclude the solution zero by asking that not all unknowns are divisible by $p$.
:::

:::write whole-proof proof | From all powers to a solution
Let $p$ be a prime and $f$ a polynomial with integer coefficients in the unknowns $x_1, \dots, x_k$. For every $n \ge 1$ let there be integers $y_1, \dots, y_k$, not all divisible by $p$, such that $p^n$ divides $f(y_1, \dots, y_k)$. Show that $f = 0$ has a solution in $p$-adic integers that are not all $0$.
+++ hint
You have infinitely many lists of $k$ integers. How many possibilities are there for the last digits of a list?
+++ hint
Choose the digits one after the other, from the right, so that infinitely many of the lists still agree with your choice.
+++
For each $n$ choose such a list $Y_n$. A list has $k$ last digits, and there are only $p^k$ possibilities for them. So one possibility occurs for infinitely many $n$. Choose it, and keep only these lists. Among them one possibility for the last two digits occurs infinitely often. Choose it, and go on in this way. In each step infinitely many lists remain, and the digits that were chosen before stay as they are. This gives $k$ sequences of digits, that is, $p$-adic integers $x_1, \dots, x_k$.

The last digits of a list are never all $0$, because its numbers are not all divisible by $p$. So the numbers $x_i$ are not all divisible by $p$, and not all $0$.

Let $m \ge 1$. Infinitely many lists $Y_n$ agree with $x_1, \dots, x_k$ in the last $m$ digits. Take one of them with $n \ge m$. Then $p^m$ divides $f(Y_n)$, and $f(x_1, \dots, x_k)$ differs from it by a multiple of $p^m$. So $p^m$ divides $f(x_1, \dots, x_k)$. This holds for every $m$, and so the value is $0$.
:::

## Problems

In the next problem the *first* digit is the one at the right end, because it is found first.

::problem x.nt.padic.minus-one

:::write cubes proof | Cubes at three
Which units of the $3$-adic integers are third powers? Show that one can see it from the last two digits.
+++ hint
Compute the cubes of $1$, $2$, $4$, $5$, $7$ and $8$ modulo $9$.
+++ hint
At an integer $a$ that $3$ does not divide, the slope of $x^3 - u$ has the size $\frac13$. How small must the value be? If $a = 1$ is not good enough, try $a = 4$ and $a = 7$.
+++
A unit $u$ is a third power if and only if $u \equiv 1$ or $u \equiv -1$ modulo $9$. In base $3$ its last two digits are then $01$ or $22$.

Let $u = b^3$. Since $b$ is a unit, $b = \pm1 + 3y$ with a $3$-adic integer $y$. Then $b^3 = \pm1 + 9y \pm 27y^2 + 27y^3$, and this is $\pm1$ modulo $9$.

Conversely let $u \equiv 1$ modulo $9$. We have $1^3 = 1$, $4^3 = 64 = 10 + 2 \cdot 27$ and $7^3 = 343 = 19 + 12 \cdot 27$. Modulo $27$ the number $u$ is $1$, $10$ or $19$. So for one $a$ among $1$, $4$ and $7$ the value $a^3 - u$ is divisible by $27$. Its size is at most $\frac1{27}$. The slope $3a^2$ has the size $\frac13$, and $\frac1{27} < \frac19$. So there is a $b$ with $b^3 = u$. If $u \equiv -1$ modulo $9$, then $-u$ is a third power $b^3$, and $u = (-b)^3$.
:::
