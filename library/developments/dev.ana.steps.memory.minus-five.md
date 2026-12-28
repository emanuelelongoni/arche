---
id: dev.ana.steps.memory.minus-five
title: Why can a more exact rule give nonsense?
status: draft
commission: the reading "why-more-memory-can-hurt" of the inquiry "small-steps" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.ana.steps.memory.minus-five/checks/
mathematics: dev.ana.steps.memory.minus-five/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Money grows by the law $y' = y$ from $1$ to $e$ in a year. Two rules calculate this in $n$ steps. Each of them finds the next value from the last two.

- For the *sharp* rule the error of a single step, from exact old values, is of the size of $h^4$.
- For the *plain* rule it is of the size of $h^3$.

Both begin with the exact values at the times $0$ and $h$. Here is how far they are from $e$ after a year:

| steps | sharp | plain |
|---|---|---|
| $5$ | $0.016$ | $0.031$ |
| $10$ | $2.8$ | $0.0095$ |
| $20$ | $1\,600\,000$ | $0.0026$ |
| $40$ | $9 \cdot 10^{18}$ | $0.0007$ |

The sharp rule makes the smaller error in each step. With five steps it is ahead. Then it goes mad, and [smaller steps make it worse][^steps].

[^steps]: Nothing of this comes from rounding. With exact arithmetic the table would look the same.

:::write guess line
What could be happening? Try to imagine a reason before you see the rule.
:::

## Why anyone would remember

To go from one value to the next one has to know the law of change $f$, and to calculate $f$ may take long. A good method that forgets everything has to ask for $f$ [several times in each step][^stages]. But the last step has already asked. Why throw its answer away?

[^stages]: Suppose that each place where one asks, and also the new value, is the old value plus $h$ times a fixed combination of the answers before. Then the order is at most the number of questions, as we saw in [Do many small errors stay small?](/read/dev.ana.steps.order.two-and-a-half)

So keep the last values $z_k$ and $z_{k+1}$, and the answers $f_k = f(kh, z_k)$ and $f_{k+1} = f((k+1)h, z_{k+1})$. The law may depend on the time. A rule of this kind is

$$z_{k+2} = \alpha z_{k+1} + \beta z_k + h\,(\gamma f_{k+1} + \delta f_k)$$

with four numbers. It costs one new question in each step. Which numbers are best?

:::pause
Suppose that the rule is to be exact, from exact old values, for $y = 1$, $y = t$, $y = t^2$ and $y = t^3$. How many equations are these for the four numbers? Write down the first one.
+++
Four equations. For $y = 1$ all $f$ are $0$, so $1 = \alpha + \beta$.
:::

There is [exactly one solution][^four]:

$$z_{k+2} = -4z_{k+1} + 5z_k + h\,(4f_{k+1} + 2f_k) .$$

This is the sharp rule. It is right for every polynomial of degree at most $3$. So if the solution has four continuous derivatives, one step from exact old values goes wrong by [at most a constant times $h^4$][^taylor]. No other rule of this form can say that.

[^four]: Take the old times $0$ and $h$. Then $t$ gives $2 = \alpha + \gamma + \delta$, $t^2$ gives $4 = \alpha + 2\gamma$, and $t^3$ gives $8 = \alpha + 3\gamma$. The last two give $\gamma = 4$ and $\alpha = -4$.

[^taylor]: Take the Taylor polynomial of degree $3$ at the old time. For it the rule is exact. The values of the solution differ from those of the polynomial by the size of $h^4$. The derivatives differ by the size of $h^3$, by Taylor's formula for $y'$, and each of them is multiplied by $h$. A solution that is less smooth can do worse.

## Let nothing happen

The rule is a mixture of two things: old values, and the law. To see what the old values do by themselves, take the simplest law there is, $y' = 0$. Nothing changes, and $f$ is $0$ everywhere. What remains is

$$z_{k+2} = -4z_{k+1} + 5z_k .$$

Begin with $0$ and $0$, and all is well. Now let the second value be wrong by a tiny $d$.

:::pause
Calculate the next four values from $0$ and $d$.
+++
$-4d$, then $16d + 5d = 21d$, then $-84d - 20d = -104d$, then $416d + 105d = 521d$.
:::

[Each value is about $-5$ times the one before][^zigzag]. After $20$ steps the factor is of the order of $10^{13}$. The rule is a machine that enlarges errors, although the law does nothing at all.

[^zigzag]: ![zigzag]
  The echo of one error under the sharp rule, and under the plain one.

So this is what happened to the money. A step from exact values errs by a very small amount, of the size of $h^4$. But the number of steps is $\frac1h$. The law of the money [changes the factor $-5$ a little][^money], and still the early errors grow on the scale of $5^{1/h}$. No power of $h$ can stand up to this.

[^money]: For $y' = y$ the rule is $z_{k+2} = (4h - 4)z_{k+1} + (5 + 2h)z_k$. Its solutions are mixtures of $r^k$ and $s^k$, where $r$ is near $1$ and $s$ is about $-5 + 3h$. The start $1$, $e^h$ is exact, but $e^h$ is not $r$. It differs from $r$ by about $\frac{h^4}{36}$. So $s^k$ comes in with the factor $\frac{e^h - r}{s - r}$, about $-\frac{h^4}{216}$. With $n = \frac1h$ steps the error after a year is therefore of the size of $h^4 \cdot 5^n$, as one also sees in the table.

## The rule has a will of its own

Where does the $-5$ come from? Look for sequences $w^k$ that satisfy the rule when nothing happens. This gives $w^2 = -4w + 5$, so

$$w^2 + 4w - 5 = (w - 1)(w + 5) = 0 .$$

The zero $1$ is good. It belongs to the constant sequences, and they are the solutions of $y' = 0$. The zero $-5$ belongs to nothing in the law. It is a solution that the rule has brought along.

Every rule that takes a fixed combination of $m$ old values, and adds $h$ times a fixed combination of answers, has a polynomial of degree $m$ in this way: let $f = 0$ and put $w^k$ for $z_k$. We want no sequence to grow. So no zero may have an absolute value greater than $1$. Is that enough?

:::pause no
The rule $z_{k+2} = 2z_{k+1} - z_k$ has the polynomial $w^2 - 2w + 1 = (w - 1)^2$. Do all its sequences stay bounded?
+++
The sequence $0, 1, 2, 3, \dots$ satisfies it, since $k + 2 = 2(k + 1) - k$. A double zero at $1$ lets an error grow, though only slowly.
:::

The same happens at [each double zero on the unit circle][^double]. Inside the circle a double zero does no harm, since $kw^k$ goes to zero for $|w| < 1$.

[^double]: If $w$ is a double zero, not only $w^k$ but also $kw^k$ satisfies the rule. It is the same as with a matrix that has a double eigenvalue and [not enough eigenvectors](/read/dev.lin.invariant.diagonal.twice-is-nothing).

:::atom ana.steps.recursion-bounded | When a recursion stays quiet
All sequences with $z_{k+m} = c_{m-1}z_{k+m-1} + \cdots + c_0z_k$ are bounded if and only if the zeros of

$$w^m - c_{m-1}w^{m-1} - \cdots - c_0$$

all lie in the disc $|w| \le 1$, and those on the circle $|w| = 1$ are simple.
:::

One half we have seen. For the other half there is a fine idea. Write the whole sequence as one power series $z_0 + z_1s + z_2s^2 + \cdots$. The recursion says that this series, multiplied by the fixed polynomial $1 - c_{m-1}s - \cdots - c_0s^m$, breaks off after a few terms. So the series is a quotient of two polynomials, and [partial fractions][^fractions] show its coefficients: sums of terms such as $w^k$, and $k^iw^k$ for multiple zeros. If $0$ is a zero, a polynomial can be left over, and it touches only finitely many values at the beginning.

[^fractions]: For the sharp rule with the start $0, 1$ the series is $\frac{s}{1 + 4s - 5s^2} = \frac16\Bigl(\frac{1}{1 - s} - \frac{1}{1 + 5s}\Bigr)$. So $z_k = \frac{1 - (-5)^k}{6}$.

[The zeros of the two rules][^circle] show at a glance which one is mad.

::live ana-steps/own-rule

[^circle]: ![circle]
  The zeros of the sharp rule are $1$ and $-5$, those of the plain rule $1$ and $0$. From the old values it takes only $z_{k+1}$, and its weights for $f_{k+1}$ and $f_k$ are those that are right for all polynomials of degree at most $2$. The disc is the unit disc. Every sensible rule has the zero $1$.

::drills quiet

## Exact and quiet

So a rule with memory has to pass two tests. They have names.

- It is *consistent* if it is exact, from exact old values, for the motions $y = 1$ and $y = t$: for rest, and for uniform motion.
- It is *stable* if all its sequences stay bounded when nothing happens.

Consistency asks for much less than the sharp rule offers. The error of a step then only has to be small compared with $h$.

:::atom ana.steps.dahlquist | Consistent and stable is the same as convergent
Take a rule that calculates $z_{k+m}$ from fixed multiples of $z_k, \dots, z_{k+m-1}$ and of $hf_k, \dots, hf_{k+m-1}$. The following are equivalent.

- For every law $y' = f(t, y)$, where $f$ is continuous and satisfies $|f(t, x) - f(t, w)| \le L|x - w|$ for some $L$, and for every solution on $[0, T]$, the greatest error at the times $kh$ in $[0, T]$ tends to $0$ when $h \to 0$ and the $m$ starting values tend to the right ones.
- The rule is consistent and stable.
:::

This is the theorem of Germund Dahlquist, from 1956. That the two tests are necessary is seen from the laws in which nothing, or nearly nothing, happens: [if a rule fails at $y' = 0$ or at $y' = 1$, it fails][^needed].

[^needed]: If the rule is not exact for $y = 1$, its first step from exact values errs by a fixed amount. If it is, let it err by $ch$ in each step for $y = t$. Add up all steps. The factors of the $z$ in one step, with everything on one side, have the sum $0$, so the errors cancel except near both ends. If these tend to $0$, so does the sum of all $ch$, which is about $cT$. Hence $c = 0$.

:::pause
Let a rule have a sequence $x_k$ that is not bounded when nothing happens. How do you make starting values that tend to $0$, while the calculated values up to the time $1$ do not tend to $0$?
+++
Multiply the sequence by a small number. If $c_N$ is the largest of $|x_0|, \dots, |x_N|$, take $\frac{x_k}{\sqrt{c_N}}$ for the calculation with $N$ steps. The starting values tend to $0$, since $c_N \to \infty$. The largest calculated value is $\sqrt{c_N}$.
:::

Why are the tests sufficient? Think of an error made in one step, and follow its *echo* through all later steps. In a stable rule each echo is bounded by a fixed multiple $K$ of the error, however late it is. The same holds for the errors of the starting values, and these go to zero. There are at most $\frac Th$ steps, and in a consistent rule each of them errs by at most $h$ times something that goes to zero, the same for all steps. So all these echoes together go to zero.

There is one more thing. A wrong $z$ also gives a wrong $f$, and so each error causes new ones. But these are at most a constant times $h$ times the old ones. As in [Do many small errors stay small?](/read/dev.ana.steps.order.two-and-a-half) this costs at most a factor that does not depend on $h$.

So the idea of the proof is one sentence: *many small errors, each with a bounded echo.*

:::atom ana.steps.false-more-exact | Is a smaller error in each step enough?
If a rule with two old values errs in a single step by at most a constant times $h^4$, for each solution $y$ that is four times continuously differentiable, then it converges.
:::

The sharp rule refutes this. And as it is the only one of its form with this property, [the claim is wrong for the best rule there is][^pity].

[^pity]: There are good rules with more memory. The most exact ones among the stable rules of a given length have been found, also by Dahlquist. We do not prove this here.

::drills both-tests

## Where else this happens

Someone copies a list of numbers and at each number uses the last two copies. Someone predicts the weather for tomorrow from the forecast for today. In both cases two questions are quite different: how good is one step, and what becomes of a mistake? We often test the first one, since it needs one step only. The second one shows only after a while.

:::note
*The same theorem for grids.* If heat or waves are calculated on a grid, a similar theorem holds. Let the problem be linear and well posed: it has exactly one solution for each beginning, and the solution depends continuously on the beginning. Then a consistent linear method on grids converges if and only if it is stable. It is the theorem of Peter Lax and Robert Richtmyer.
:::

::drills echo

:::recall guess
How near were you?
:::

:::write whole-proof proof | A stable rule forgets nothing and enlarges little
Consider the rule $z_{k+2} = z_k + 2hf_{k+1}$ and the law $y' = g(t)$, so that $f_k = g(kh)$. Suppose that from exact old values it errs by at most $Ch^3$ in each step.

(a) Is it stable?

(b) Let $z_0$ and $z_1$ be exact. Prove that the error at the time $kh$ is at most $\frac{C}{2}(kh)h^2$.
+++ hint
For the error $e_k = y(kh) - z_k$ the law drops out, since $g$ does not depend on $z$.
+++ hint
$e_{k+2} = e_k + d_k$ with $|d_k| \le Ch^3$. How many of the $d_k$ come into $e_k$?
+++
(a) The polynomial is $w^2 - 1$ with the simple zeros $1$ and $-1$. So it is stable.

(b) Let $e_k = y(kh) - z_k$. The true values satisfy $y((k+2)h) = y(kh) + 2hg((k+1)h) + d_k$ with $|d_k| \le Ch^3$. Subtract the rule: $e_{k+2} = e_k + d_k$. As $e_0 = e_1 = 0$, the error $e_k$ is a sum of at most $\frac k2$ of the $d_i$. So
$$|e_k| \le \tfrac k2\,Ch^3 = \tfrac C2\,(kh)\,h^2 .$$
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To test a procedure, let it work where nothing should happen. What it produces there is its own.
- The error of one step and the fate of an error are two questions. A good answer to the first says nothing about the second.
- A recursion with constant coefficients is governed by the zeros of one polynomial. Outside the unit circle they explode, inside they die out, and on the circle everything depends on whether they are simple.
- If smaller steps make things worse, it can be an instability or the rounding. Look at the zeros, and calculate again with more digits.
:::

## Problems

::problem x.ana.steps.two-steps

:::write slow proof | A rule that is almost stable
The rule $z_{k+2} = 2z_{k+1} - z_k + h\,(f_{k+1} - f_k)$ is exact for $y = 1$ and $y = t$. For the law $y' = 0$ find starting values that tend to $0$ for $h \to 0$, for which the calculated value at the time $1$ does not tend to $0$.
+++ hint
Which sequences does the rule have when nothing happens?
+++
For $f = 0$ every sequence $z_k = ck$ satisfies the rule, since $c(k + 2) = 2c(k + 1) - ck$. Take $h = \frac1N$, $z_0 = 0$ and $z_1 = \frac{1}{N}$. These tend to $0$. But $z_N = 1$ for every $N$. With $z_1 = \frac{1}{\sqrt N}$ the value $z_N = \sqrt N$ even tends to $\infty$. So the rule does not converge. Its polynomial $(w - 1)^2$ has a double zero on the circle.
:::
