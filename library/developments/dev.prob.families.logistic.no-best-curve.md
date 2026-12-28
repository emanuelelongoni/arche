---
id: dev.prob.families.logistic.no-best-curve
title: How can a line predict a chance?
status: draft
commission: the reading "from-line-to-chance" of the inquiry "chance-as-answer" in docs/proposals/levels (issue 1645)
checks: dev.prob.families.logistic.no-best-curve/checks/
mathematics: dev.prob.families.logistic.no-best-curve/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Four pupils have learnt for $1$, $2$, $3$ and $4$ hours. The first two failed an examination, and the last two passed. (The numbers are invented.) How does the chance to pass depend on the hours?

A straight line will not do. If it is not level, it leaves the interval from $0$ to $1$, when the hours are many or few enough. So one bends it. Take a line $a + bx$, and send each number $t$ to

$$\sigma(t) = \frac{1}{1 + e^{-t}} .$$

This lies strictly between $0$ and $1$, and it grows with $t$. The model says that a pupil with $x$ hours passes with [the chance $\sigma(a + bx)$][^odds], and that the four results are independent.

[^odds]: One can also say it like this: the odds of passing are $e^{a+bx}$. Each further hour multiplies them by $e^b$.

A program is asked for the best $a$ and $b$. It runs for a long time and reports the slope $b = 47$. Another program reports $b = 212$.

:::write guess line | Which program is right?
How would you find out? What does a large $b$ mean for the curve?
:::

## Both are wrong

"Best" means that the observed results get the greatest chance. The chance of all four results is the product

$$\begin{aligned}
&\left(1 - \sigma(a+b)\right)\left(1 - \sigma(a+2b)\right) \\
&\quad\cdot \sigma(a+3b)\,\sigma(a+4b) .
\end{aligned}$$

:::pause
Put $a = -2.5\,b$, so that the curve has the height $\frac12$ in the middle between $2$ and $3$. What happens to the product if $b$ grows?
+++
As $1 - \sigma(t) = \sigma(-t)$, the four factors are $\sigma(1.5b)$, $\sigma(0.5b)$, $\sigma(0.5b)$ and $\sigma(1.5b)$. All of them grow with $b$ and tend to $1$. For $b = 5$ the product is about $0.85$, and for $b = 10$ about $0.99$.
:::

So with the middle at $2.5$ hours a steeper curve is always better, and [no curve is the best][^steep]: the product comes as near to $1$ as one likes, but it is less than $1$ for every curve. The slopes $47$ and $212$ tell us when the programs lost patience. They tell us nothing about the pupils.

[^steep]: ![steep]
  The curves for $b = 1$, $3$ and $12$. All have the height $\frac12$ at $2.5$ hours. The steeper such a curve is, the better it explains the four results. In the limit it is a step.

This is strange. These data look clearer than any others: whoever learnt for more than two and a half hours passed. And just here the method has no answer.

:::pause yes
Exchange the results of the second and the third pupil: hours $1, 2, 3, 4$ with the results failed, passed, failed, passed. Do you expect a best curve now?
+++
Yes. If $b$ is very large, then the curve is nearly a step, and wherever the step stands, some result gets a chance near $0$. So a very steep curve is bad now. The best slope turns out to be about $0.91$, and the chances to pass are then $0.20$, $0.39$, $0.61$ and $0.80$.
:::

*Mistakes make the answer possible.* Our question is now: for which data exactly is there a best curve?

::live prob-families/own-results

## The hill and its equation

Let us allow several numbers for each pupil: hours of learning, hours of sleep, and so on. Write them into a vector $x_i$. Let its first entry be always $1$, so that $a$ needs no special treatment. The answers are $y_i = 1$ or $y_i = 0$, and the model says that $y_i = 1$ has the chance $\sigma(x_i \cdot \beta)$ for an unknown vector $\beta$.

To treat both answers alike, turn round the vectors of the answers $0$: let $z_i = x_i$ if $y_i = 1$, and $z_i = -x_i$ if $y_i = 0$. Then each observed answer has the chance $\sigma(z_i \cdot \beta)$. The logarithm of the product is

$$L(\beta) = -\sum_i \ln\left(1 + e^{-z_i \cdot \beta}\right) .$$

:::pause
Go through the space along a line, $\beta + th$ with a real number $t$. The function $\ln(1 + e^{-s})$ has the second derivative $\sigma(s)\left(1 - \sigma(s)\right)$. What do you conclude for $L$?
+++
The second derivative of $L$ along the line is $-\sum_i \sigma(s_i)(1 - \sigma(s_i))(z_i \cdot h)^2$ with $s_i = z_i \cdot (\beta + th)$. This is never positive. So $L$ is concave along each line: there is one hill at most. And the second derivative is $0$ only if $h$ is perpendicular to all $z_i$.
:::

So $\beta$ is a maximum exactly if all first derivatives are $0$. This gives [the equation][^sums]

$$\sum_i y_i\,x_i = \sum_i \sigma(x_i \cdot \beta)\,x_i .$$

[^sums]: The first entry says: the number of those who passed is the sum of the predicted chances. The second one says the same for the hours: the hours of those who passed are what the model expects.

On the left stands what was observed, and on the right what the model expects. One hill, one equation. But does the hill have a top?

## Look along every direction

Start at $0$ and go out in the direction of a vector $\beta$. Look at the terms $-\ln(1 + e^{-t\,z_i \cdot \beta})$ for growing $t$.

If $z_i \cdot \beta < 0$ for some $i$, then this term falls without end, since $\ln(1 + e^{tc}) \ge tc$. The other terms are never positive, so $L(t\beta)$ tends to $-\infty$. This is what we want, even if the hill may rise a little at first.

If all $z_i \cdot \beta \ge 0$, then no term falls. If one of them is positive, then there is no top: from *any* point $\gamma$ one can go to $\gamma + t\beta$. There no term falls, and at least one rises.

What does this second case, with at least one positive product, mean for the data? All answers $1$ have $x_i \cdot \beta \ge 0$ and all answers $0$ have $x_i \cdot \beta \le 0$, and not all are $0$. So the plane $x \cdot \beta = 0$ has [all the ones on one side and all the zeros on the other][^plane]. Points on the plane itself are allowed, but not all of them may lie there. We say that $\beta$ *separates* the data.

[^plane]: ![plane]
  Two numbers for each person. On the left a line separates the answers, with one point of each kind on it. On the right no line does.

:::atom prob.families.logistic | When logistic regression has an answer
Let $x_1, \dots, x_n \in \mathbb{R}^p$ and $y_1, \dots, y_n \in \{0, 1\}$ with $n \ge 1$, and let $L$ be as above.

(a) $L$ is concave, and $\beta$ is a maximum exactly if it solves the equation above.

(b) $L$ has a maximum if and only if no $\beta$ separates the data.

(c) If $L$ has a maximum, it is the only one if and only if $x_1, \dots, x_n$ span $\mathbb{R}^p$.
:::

One step is still missing. If no direction separates the data, then $L(t\beta)$ tends to $-\infty$ for *every* $\beta$ for which at least one of the products $x_i \cdot \beta$ is not $0$. (For the other $\beta$ it is constant.) But there are infinitely many directions. Could $L$ fall so late in some of them that far away there are always points higher than at $0$?

:::pause
Suppose that the $x_i$ span $\mathbb{R}^p$ and that nothing separates the data. For a vector $\beta$ of length $1$ let $m(\beta)$ be the largest of the numbers $-z_i \cdot \beta$. What do you know about $m$ on the sphere of all these $\beta$?
+++
It is positive everywhere. Otherwise all $z_i \cdot \beta \ge 0$. As $\beta$ does not separate, all would be $0$, but the $x_i$ span the space and $\beta \ne 0$. It is also continuous, and the sphere is closed and bounded. So $m$ has a least value $c > 0$ there. This gives a bound that is the same for all directions: $L(t\beta) \le -tc$ for all $t \ge 0$. So outside a large ball $L$ is lower than at $0$, and within the ball it has a greatest value.
:::

If the $x_i$ do not span the space, do the same within their span. A part of $\beta$ that is perpendicular to all $x_i$ changes none of the products.

::drills separated

## Two groups

The simplest case can be solved by hand. There are two groups, $x = 0$ and $x = 1$, and neither is empty. In the first group $k_0$ of $n_0$ persons answer yes, in the second $k_1$ of $n_1$. The equation says that in each group the predicted number is the observed one. So $\sigma(a) = \frac{k_0}{n_0}$ and $\sigma(a + b) = \frac{k_1}{n_1}$, and

$$b = \ln\left(\frac{k_1}{n_1 - k_1} : \frac{k_0}{n_0 - k_0}\right) ,$$

[the logarithm of a quotient of odds][^ratio]. If one of the four numbers $k_0$, $n_0 - k_0$, $k_1$, $n_1 - k_1$ is $0$, there is no solution. This is not rare: a medicine helped all twelve patients who got it, and half of the others. Then no finite $b$ is the best.

[^ratio]: See [Can one learn a chance from a sample with the wrong proportions?](/read/dev.prob.families.two-classes.half-are-ill) for what remains if the persons are chosen by their answer alone, with positive chances. The logarithm of the quotient of the odds in the whole population is then the same for the chosen persons. The number that one calculates from the counts only estimates it, and can differ.

What does one do in a case like that of the medicine? One can say honestly that the data give no upper bound for $b$. An interval that is open to one side is a good answer. Or one can bring in something else that one knows. If a slope of $47$ is absurd from the start, one can give large vectors a low weight beforehand, and maximise

$$L(\beta) - \kappa\,\|\beta\|^2$$

with a number $\kappa > 0$. As $L \le 0$, this is at most $-\kappa\|\beta\|^2$. So it is lower outside a large ball than at $0$, and it has a maximum. There is only one, since $L$ is concave and $-\kappa\|\beta\|^2$ is strictly concave: in the middle between two maxima the value would be higher. But then the answer depends on $\kappa$, and for separated data very much so. *The method answers now, but a part of the answer has been put in by hand.*

::drills solve

:::write whole-proof proof | A theorem on inequalities
Let $z_1, \dots, z_n \in \mathbb{R}^p$. You may use that $\ln(1 + e^{-s})$ is convex, and the theorem on when $L(\beta) = -\sum\ln(1 + e^{-z_i \cdot \beta})$ has a maximum. Prove that exactly one of these two statements holds:

(1) There is $\beta$ with $z_i \cdot \beta \ge 0$ for all $i$ and $z_i \cdot \beta > 0$ for at least one $i$.

(2) There are numbers $c_1, \dots, c_n > 0$ with $c_1z_1 + \dots + c_nz_n = 0$.
+++ hint
If (1) is false, $L$ has a maximum. What is the gradient there?
+++
*Not both.* Let $\beta$ be as in (1) and $c_i$ as in (2). Then $0 = \left(\sum c_iz_i\right) \cdot \beta = \sum c_i(z_i \cdot \beta)$. All terms are at least $0$ and one is positive. This is impossible.

*At least one.* Let (1) be false. Then nothing separates the data, so $L$ has a maximum at some $\beta$. There the gradient is $0$. The derivative of $-\ln(1 + e^{-s})$ is $\frac{1}{1 + e^s}$. So the gradient is $\sum c_iz_i$ with $c_i = \frac{1}{1 + e^{z_i \cdot \beta}}$, and these numbers are positive. This is (2).

*So a question about pupils and examinations has proved a theorem on linear inequalities.* It is called the lemma of Stiemke.
:::

:::recall guess
This was your answer about the two programs:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A line can predict a chance if one bends it: $\sigma(a + bx)$. Then the odds are $e^{a+bx}$.
- The logarithm of the likelihood is concave, so there is one hill at most.
- The hill has a top exactly if no plane separates the answers. Too clear data have no best curve.
- To pass from "in each direction" to "outside a ball" one needs one positive number that serves all directions. A continuous positive function on the sphere has a least value, since the sphere is closed and bounded.
:::

## Problems

:::write one-more-pupil proof | One more pupil
The four pupils of the opening have learnt $1, 2, 3, 4$ hours, with the results failed, failed, passed, passed. A fifth pupil comes, with $x$ hours.

(a) For which $x$ and which result is there a best curve $\sigma(a + bx)$ for all five?

(b) What if the fifth pupil has learnt exactly $3$ hours and failed?

(c) Suppose that in truth the chance to pass is $\sigma(a_0 + b_0x)$ with some finite $a_0, b_0$. More and more pupils are examined, independently, and without end at each of the times $1$, $2$, $3$ and $4$ hours. Will there be a best curve in the end?
+++ hint
(b) May a point lie on the border?
+++
(a) The data are separated if there is a number $m$ such that all with fewer hours failed and all with more hours passed, and those with exactly $m$ hours may have any result, as long as not all pupils have $m$ hours. The other direction, with less learning for passing, is excluded by the first four. If the fifth passed, there is such an $m$ exactly if $x \ge 2$: for $x \ge 3$ any $m$ between $2$ and $3$, for $2 \le x < 3$ take $m = x$. If the fifth failed, there is one exactly if $x \le 3$. So there is a best curve exactly if the fifth passed with less than $2$ hours or failed with more than $3$ hours.

(b) Then $m = 3$ separates: those with fewer hours failed, the one with more hours passed, and the two with $3$ hours lie on the border. So there is no best curve. The best chance for those with $3$ hours would be $\frac12$, and the curve would like to be a step there.

(c) Yes, with the chance $1$. All chances lie strictly between $0$ and $1$. So sooner or later, among the pupils with $1$ hour and also among those with $4$ hours, both results occur. Then nothing separates: with both results at $1$ and at $4$ both places would have to lie on the border, and a line $a + bx$ that is $0$ at two places is $0$ everywhere.
:::

:::write prices-of-bets proof | No free lunch
On a market there are $p$ bets. Tomorrow one of $n$ states will occur, and in the state $i$ one unit of the bet $j$ brings the gain $z_{ij}$, which may be negative. All bets cost nothing today. A portfolio is a vector $\beta \in \mathbb{R}^p$, with negative entries allowed, and in the state $i$ it brings $z_i \cdot \beta$.

(a) A *free lunch* is a portfolio that never loses and wins in at least one state. Which of the two statements of the theorem on inequalities is this?

(b) Conclude: there is no free lunch exactly if one can give positive chances $q_1, \dots, q_n$ with the sum $1$ to the states such that every bet has the mean gain $0$.

(c) There are two states and one bet, which brings $2$ in the first state and $-1$ in the second. Find the chances. Are they the true chances of the states?

(d) What corresponds to the pupils of the opening?
+++ hint
Divide the numbers $c_i$ by their sum.
+++
(a) It is the first statement, with $z_i$ as the vector of the gains in the state $i$.

(b) By the theorem there is no free lunch exactly if there are $c_i > 0$ with $\sum c_iz_i = 0$. Put $q_i = \frac{c_i}{c_1 + \dots + c_n}$. Then $\sum_i q_iz_{ij} = 0$ for each $j$, and this is the mean gain of the bet $j$. Conversely such $q_i$ are themselves numbers $c_i$.

(c) $2q_1 - q_2 = 0$ and $q_1 + q_2 = 1$ give $q_1 = \frac13$ and $q_2 = \frac23$. They need not be the true chances. They are the chances that fit the prices. Nothing was said about how likely the states are.

(d) The separated data are a free lunch: a direction in which one never loses and sometimes wins. Whoever finds it, buys more and more of it. So the program with $b = 47$ and the program with $b = 212$ behave like greedy traders. *Where there is a free lunch, every portfolio can be improved: add the free lunch to it. No state becomes worse, and at least one becomes better.*
:::
