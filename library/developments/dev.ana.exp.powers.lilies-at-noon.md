---
id: dev.ana.exp.powers.lilies-at-noon
title: Which functions turn sums into products?
status: draft
commission: the reading "which-functions-sums-products" of the inquiry "growing" in docs/proposals/levels
mathematics: dev.ana.exp.powers.lilies-at-noon/mathematics.yaml
assumes: []
raised: 2027-01-01
mathematics-changed: yes
---

Lilies grow on a pond. At midnight they cover one square metre. The area doubles from each midnight to the next: two square metres after one day, four after two days, eight after three.

:::write guess line
How much do they cover at noon of the first day? And what could be meant by the area after $\sqrt2$ days? Guess the first answer before you read on.
:::

One and a half square metres, somebody says, because noon is the middle between $1$ and $2$. The measurements at midnight alone cannot refute this. But lilies do not know what time it is. So let us suppose that *equal spans of time bring equal factors*, at every hour and not only from midnight to midnight.

Now test the guess. From midnight to noon the lilies would have grown by the factor $1.5$. The second half of the day is as long as the first one, so they would grow by the factor $1.5$ again. That makes $2.25$, and not $2$.

If the factor for half a day is $h$, then $h\cdot h=2$. So at noon they cover $\sqrt2=1.41\ldots$ square metres.

## One rule

Let $f(x)$ be the area after $x$ days, with $f(0)=1$. In the time $y$ it grows by the same factor, whenever this time begins. This factor is $f(y)$, because it is so if one begins at $0$. So
$$f(x+y)=f(x)\cdot f(y)$$
for all times $x$ and $y$. One adds times and multiplies areas.

How many functions obey this rule? The pond gives one more fact, $f(1)=2$. Is that enough?

:::write fractions proof | All fractions
Let $f$ obey the rule for all real numbers, and let $f(1)=2$. Find $f(3)$, $f(-1)$, $f\!\left(\frac13\right)$ and $f\!\left(\frac53\right)$. Why can no value be negative?
+++ hint
$\frac13+\frac13+\frac13=1$. And $x=\frac x2+\frac x2$.
+++
$f(3)=f(1)f(1)f(1)=8$. From $f(1)=f(1+0)=f(1)f(0)$ we get $f(0)=1$, and so $f(-1)f(1)=f(0)=1$ and $f(-1)=\frac12$.

Every value is a square, $f(x)=f\!\left(\frac x2\right)^2$, so none is negative. None is $0$ either, because $f(x)f(1-x)=2$.

Three thirds make a day: $f\!\left(\frac13\right)^3=2$. So $f\!\left(\frac13\right)=\sqrt[3]2$, because there is only one real number with the cube $2$. (For $\frac12$ one has to use that the value is positive: $-\sqrt2$ has the square $2$, too.) Then $f\!\left(\frac53\right)=\left(\sqrt[3]2\right)^5$.
:::

In the same way *every* fraction $\frac pq$ has exactly one possible value, $\left(\sqrt[q]2\right)^p$. This is why one writes $2^{p/q}$ for this number. It is not an agreement that one has to learn. The rule forces it.

::live ana-exp/pond

::drills rule

## Between the fractions

Now for the area after $\sqrt2$ days. [The number $\sqrt2$ is no fraction][^gap], so no number of equal parts of it makes a whole number of days. Somebody claims boldly: *three square metres*. Can we refute this?

[^gap]: [What is missing between the fractions?](/read/dev.ana.line.supremum.the-missing-border)

:::pause
Suppose $f(1)=2$ and $f(\sqrt2)=3$. What does the rule say about $f(2\sqrt2)$, about $f(\sqrt2-1)$, and about $f(m+n\sqrt2)$ with whole numbers $m$ and $n$? Does it contradict itself?
+++
The values are $9$, $\frac32$ and $2^m3^n$. There is no contradiction. A time can be written as $m+n\sqrt2$ in one way only, since $\sqrt2$ is no fraction. And if two such times are added, the exponents are added too, just as the rule demands.
:::

So the rule has no objection to $3$, and none to any other positive number. But look at the lilies. After $\sqrt2-1=0.414\ldots$ days they would cover $1.5$ square metres, and at noon, which is later, only $1.41\ldots$ They would have gone back. *Lilies never retreat.* This is what we have to use.

::live ana-exp/cloud

Every wrong claim is caught, [sooner or later][^caught]. For $1.41$ days are less than $\sqrt2$ days, and $1.42$ days are more. So
$$2^{1.41}\le f(\sqrt2)\le2^{1.42} ,$$
that is, the area lies between $2.657$ and $2.676$. With more digits one gets closer bounds. Do they close in on one number?

[^caught]: Even by the dots alone. Let the claim be $2^d$ with $d\ne\sqrt2$, and take a fraction $\frac pq$ between $d$ and $\sqrt2$. Look at the time $t=q\sqrt2-p$. The rule gives it the area $2^{qd-p}$, and $t$ and $qd-p$ have different signs. Now take away the whole days of $t$, so that a time between $0$ and $1$ is left. If $t>0$, the area there is less than $1$, the area at the beginning. If $t<0$, it is more than $2$, the area after one day.

:::pause
The bounds belong to times that differ by $\frac1n$ of a day. By which factor do the areas differ? Show that this factor tends to $1$ for $n\to\infty$. *(Bernoulli's inequality says $(1+u)^n\ge1+nu$ for $u\ge0$.)*
+++
The factor is $\sqrt[n]2=1+u$ with $u>0$. From $2=(1+u)^n\ge1+nu$ we get $u\le\frac1n$. So the factor lies between $1$ and $1+\frac1n$.
:::

So the bounds leave room for *one* number and no more. This number is called $2^{\sqrt2}$. It is $2.6651\ldots$

In this way every time $x$ gets one value, $a^x$. Do these values obey the rule again? They do, because $a^xa^y$ and $a^{x+y}$ lie between the same bounds, and these differ by a factor as close to $1$ as one likes.

:::atom ana.exp.powers | One function for each value at 1
Let $a>0$. There is exactly one function $f$ on the real line that never falls or never rises, with $f(1)=a$ and
$$f(x+y)=f(x)f(y)\quad\text{for all }x,y .$$
Its values are written $a^x$. They are positive, and $a^{p/q}=\left(\sqrt[q]a\right)^p$. The function is continuous, and if $a\ne1$, every positive number is a value. One may also demand "continuous" instead of "never falls or never rises".

Further $(ab)^x=a^xb^x$ and $(a^x)^y=a^{xy}$ for every $b>0$ and all real $x$ and $y$.
:::

The two last laws need no new work. As a function of $x$, the product $a^xb^x$ is continuous, obeys the rule, and is $ab$ at $x=1$. There is only one such function, and it is called $(ab)^x$. *It is a convenient way to prove an equation: show that both sides do the same job, if only one thing can do it.*

:::recall guess
At noon there are $\sqrt2$ square metres. After $\sqrt2$ days there are as many as lie above $2^r$ for all fractions $r<\sqrt2$ and below $2^s$ for all fractions $s>\sqrt2$. There is exactly one such number.
:::

## Without the demand

The false claims about $\sqrt2$ days were refuted by the lilies, and not by the rule. But so far they speak only of the times $m+n\sqrt2$. Perhaps the rule refutes them at some other time, if one only thinks hard.

It does not.

:::atom ana.exp.false-only-powers | Not true
From $f(x+y)=f(x)f(y)$ for all real $x,y$ and $f(1)=2$ it does not follow that $f(x)=2^x$ for all $x$.
:::

To see this, put a function $g$ with $g(x+y)=g(x)+g(y)$ into the exponent, $f(x)=2^{g(x)}$. If $g$ respects sums, $f$ turns sums into products. Now $g(x)=x$ is not the only choice. [There is such a $g$](/read/dev.lin.bases.maps.any-values) with $g(1)=1$ and any value at $\sqrt2$ that one likes. Take for it the number $c$ with $2^c=3$. Then $f$ agrees with $2^x$ at all fractions, and $f(\sqrt2)=3$.

:::figure wild
The claim "three square metres after √2 days", drawn for many of the times *m* + *n*√2. The line is $2^x$. The cloud obeys the rule as faithfully as the line does.
:::

Nobody can draw the whole of such a function. [Near every point it comes as close as one likes to every positive height.][^dense] To get it, the construction linked above uses the axiom of choice. This is what the harmless words "never retreats" have done: *they excluded monsters.*

[^dense]: Let $f(c)=2^d$ with $d\ne c$. For fractions $r$ and $s$ the value at $r+sc$ is $2^{r+sd}$. The map that takes $(r,s)$ to $(r+sc,\,r+sd)$ has the determinant $d-c\ne0$. So it takes the plane onto the plane, and the pairs of fractions to points that come close to every point.

:::write wild proof | How wild it must be
Let $f$ obey the rule with $f(1)=2$, and suppose that $f(c)\ne2^c$ for some $c$. Show that in every interval of positive length, however short, $f$ takes values larger than one million.
+++ hint
The quotient $q(x)=\frac{f(x)}{2^x}$ obeys the rule, too, and is $1$ at every fraction $r$. So $q(x+r)=q(x)$. Suppose $q(c)=1.1$. What are $q(2c)$ and $q(100c)$? Then move $100c$ by a fraction into the interval.
+++
The quotient $q$ obeys the rule, and $q(r)=1$ for all fractions $r$. But $q(c)\ne1$. If $q(c)<1$, take $-c$ in place of $c$. So we may suppose $q(c)>1$. Then $q(nc)=q(c)^n$ becomes as large as one likes.

Now let an interval of positive length be given. Take two numbers $u<v$ in it, and put $m=2^u$. Then $2^x\ge m>0$ for $u\le x\le v$. Choose $n$ with $q(nc)\cdot m>10^6$. There is a fraction $r$ such that $nc+r$ lies between $u$ and $v$. There $q(nc+r)=q(nc)q(r)=q(nc)$, and $f(nc+r)=q(nc)\,2^{nc+r}>10^6$.

Nothing depends on the value $2$ at $1$. If $f(1)=a>0$ and $f(c)\ne a^c$ for some $c$, take $q(x)=\frac{f(x)}{a^x}$. It is again $1$ at every fraction, and between $u$ and $v$ we have $a^x\ge m$ with the smaller one of $a^u$ and $a^v$ as $m>0$.
:::

::drills monsters

## A sum that does the same

There is quite another way to get a function that turns sums into products. In the bank that pays interest at every moment [the coin grows in heaps](/read/dev.ana.series.e.the-generous-bank): the coin itself, its interest, the interest on the interest, and so on. After a time $x$ all heaps together are
$$E(x)=1+x+\frac{x^2}{2!}+\frac{x^3}{3!}+\cdots$$
Here $2!=1\cdot2$, $3!=1\cdot2\cdot3$ and so on.

On that page it was taken for granted that this is a power of the number $e$. Now we can prove it. We have to show that $E$ obeys the rule and that it never falls. (The rule alone is not enough, as the monsters have shown.)

Multiply $E(x)$ by $E(y)$. Every term of the first sum meets every term of the second one:

| | $1$ | $y$ | $\frac{y^2}2$ | $\frac{y^3}6$ |
|---|---|---|---|---|
| $1$ | $1$ | $y$ | $\frac{y^2}2$ | $\frac{y^3}6$ |
| $x$ | $x$ | $xy$ | $\frac{xy^2}2$ | $\cdots$ |
| $\frac{x^2}2$ | $\frac{x^2}2$ | $\frac{x^2y}2$ | $\cdots$ | |
| $\frac{x^3}6$ | $\frac{x^3}6$ | $\cdots$ | | |

:::pause
Add the table along the slanting lines, from the lower left to the upper right. The first line is $1$ and the second is $x+y$. What is the third, and what is the fourth?
+++
The third is $\frac{x^2}2+xy+\frac{y^2}2=\frac{(x+y)^2}2$. The fourth is
$$\frac{x^3}6+\frac{x^2y}2+\frac{xy^2}2+\frac{y^3}6=\frac{(x+y)^3}6 .$$
In general the terms $\frac{x^j}{j!}\frac{y^k}{k!}$ with $j+k=n$ have the sum $\frac{(x+y)^n}{n!}$, by the binomial theorem.
:::

So the slanting lines are the terms of $E(x+y)$. *And so $E(x)E(y)=E(x+y)$.* One may add the table in another order than it was written, because the sums converge even if one makes all terms positive. [With other sums this can go wrong](/read/dev.ana.series.rearrangement.the-head-start).

For $x\ge0$ the function $E$ never falls, since no term falls. For negative numbers use $E(-x)=\frac1{E(x)}$. So $E$ is the *one* function that belongs to its value at $1$, and this value is $e$.

One may also put in [a complex number](/read/dev.set.complex.field.two-quarter-turns) $z=a+ib$ with $i^2=-1$. The series *converges* means: with more and more terms the results close in on one number.

:::atom ana.exp.series | The exponential series
For every complex number $z$ the series $E(z)=1+z+\frac{z^2}{2!}+\frac{z^3}{3!}+\cdots$ converges, and

(a) $E(z+w)=E(z)E(w)$ for all $z$ and $w$. So $E(z)$ is never $0$.

(b) For real $x$ it is the power $e^x$ of the number $e=E(1)$.

(c) $E$ is its own slope: $\frac{E(z+h)-E(z)}h\to E(z)$ for $h\to0$.

One writes $e^z$ for $E(z)$, also for complex $z$.
:::

Part (c) follows from the rule as well. We have $\frac{E(z+h)-E(z)}h=E(z)\cdot\frac{E(h)-1}h$, so one only has to know the slope at $0$. And there $\frac{E(h)-1}h=1+\frac h2+\frac{h^2}6+\cdots$ tends to $1$. *Every power $a^x$ changes at each moment in [proportion to what is there][^everybase].*

[^everybase]: Let $a>0$. On the real line $E$ is strictly increasing and takes every positive value, so there is exactly one *real* number $c$ with $E(c)=a$. It is called $\log a$. By the rules for real powers $a^x=E(cx)$. For $c\ne0$ we have $\frac{E(c(x+h))-E(cx)}h=c\,E(cx)\cdot\frac{E(ch)-1}{ch}$, and this tends to $c\,E(cx)=c\,a^x$. For $c=0$ the function is constant and its slope is $0$.

::drills series

Two things are left open here. The rule may be read backwards: [what turns products into sums?](/read/dev.ana.exp.logarithm.two-strips) And the series does not ask if $z$ is real. [What does it do in the plane?](/read/dev.ana.exp.euler.imaginary-interest)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Equal spans bring equal factors: $f(x+y)=f(x)f(y)$. The value at $1$ then decides the values at all fractions.
- At $\sqrt2$ the rule alone allows every positive value. Only one of them fits if $f$ never falls or never rises, or if it is continuous. This is what $a^x$ means for a real number $x$.
- All other solutions with a positive value at $1$ are unbounded in every interval of positive length.
- The series $1+z+\frac{z^2}{2!}+\cdots$ obeys the rule, because the binomial theorem adds up the table of products along its slanting lines. On the real line it is $e^x$.
- To show that two expressions are equal, show that both do what only one thing can do.
:::

## Problems

:::write half proof | Two measurements
1. At noon a colony of bacteria covers $3$ square centimetres and at $5$ p.m. it covers $24$. It grows by equal factors in equal times. After what time has it doubled? How much did it cover at $11$ a.m.?
2. A substance decays by equal factors in equal times. After $30$ years half of it is left. After what time is a tenth left? Give two whole numbers of years between which the answer lies, without a calculator.
3. Two colonies grow by equal factors in equal times, each with its own factor, and the slower one begins with a million times as much. Does the faster one always overtake it?
+++ hint
In the second part use $2^{10}=1024$ and $2^3=8$.
+++
1. In five hours it grows by the factor $8=2^3$. So it doubles in $\frac53$ hours, that is in $100$ minutes. In one hour it grows by $8^{1/5}=2^{3/5}$. So at $11$ a.m. it covered $3\cdot2^{-3/5}$, which is about $1.98$ square centimetres.

2. After $x$ years $2^{-x/30}$ is left. We look for $2^{x/30}=10$. From $2^{10}>10^3$ we get $2^{10/3}>10$, so $x<100$. From $2^3<10$ we get $x>90$. A closer bound is found by trying: $2^{33}=8\,589\,934\,592<10^{10}$, so $2^{3.3}<10$ and $x>99$. The answer lies between $99$ and $100$ years.

3. Yes. The areas are $10^6a^x$ and $b^x$ with $a<b$. Their quotient is $10^{-6}\left(\frac ba\right)^x$, and $\frac ba>1$. A power with a base larger than $1$ becomes as large as one likes.
:::

:::write bank proof | Which laws fit a savings book?
A function $f$ is continuous on the real line and never $0$, and for all $x$ and $y$
$$f\!\left(\frac{x+y}2\right)^2=f(x)\,f(y) .$$
In words: at half-time the size $|f|$ is the geometric mean of the two sizes. Which functions are these?
+++ hint
Divide by $f(0)$ and put $y=0$.
+++
A continuous function that is never $0$ has the same sign everywhere. Let first $f>0$, and put $g=\frac f{f(0)}$. Then $g(0)=1$ and $g$ has the same property. With $y=0$ we get $g\!\left(\frac x2\right)^2=g(x)$ for all $x$. Put $x+y$ for $x$: $g(x+y)=g\!\left(\frac{x+y}2\right)^2=g(x)g(y)$. So $g$ obeys the rule and is continuous, and $g(x)=a^x$ with $a=g(1)>0$. Hence $f(x)=c\,a^x$ with $c=f(0)>0$. If $f<0$, then $-f$ has the property as well. So the functions are exactly the $c\,a^x$ with $a>0$ and $c\ne0$, and all of these do have the property.
:::
