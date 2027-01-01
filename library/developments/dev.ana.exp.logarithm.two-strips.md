---
id: dev.ana.exp.logarithm.two-strips
title: What turns products into sums?
status: draft
commission: the reading "what-undoes-them" of the inquiry "growing" in docs/proposals/levels
mathematics: dev.ana.exp.logarithm.two-strips/mathematics.yaml
assumes: [dev.ana.exp.powers.lilies-at-noon]
raised: 2027-01-01
mathematics-changed: yes
---

Two strips of paper lie beside each other, with the same marks on both. Push the upper one until its $1$ stands above the $2$ of the lower one. Now look along the strips. Below the $3$ of the upper strip stands a $6$. Below the $4$ stands an $8$, below the $5$ a $10$. *The strips multiply by two.*

Push the $1$ to the $3$, and they multiply by three. For more than three hundred years engineers calculated in this way, with wood instead of paper.

:::write guess line
Where must the marks stand so that this works? Say the $1$ is at the left end and the $10$ at the right end. Which number stands in the middle? Guess before you look at the strips.
:::

::live ana-exp/strips

## Where the marks stand

The paper shows only the marks from $1$ to $10$. Think of both strips as continued without end, with a mark for every positive number and the larger numbers always farther to the right. Let $L(x)$ say how far to the right of the $1$ the mark $x$ stands. For a mark to the left of the $1$ it is negative. If the upper $1$ stands above the lower $x$, then the upper $y$ stands $L(x)+L(y)$ to the right of the lower $1$. There we want to read $xy$. So the strips work exactly if
$$L(xy)=L(x)+L(y)$$
for all positive $x$ and $y$. To push is to add. So we need a function that turns products into sums.

:::pause
What are $L(1)$, $L(100)$ and $L\!\left(\frac1{10}\right)$, if $L(10)$ is the length of the paper strip? Which number stands in the middle?
+++
$L(1)=L(1\cdot1)=2L(1)$, so $L(1)=0$. Then $L(100)=2L(10)$ and $L\!\left(\frac1{10}\right)=-L(10)$. In the middle stands the number $m$ with $2L(m)=L(10)$. So $m^2$ and $10$ stand at the same place, and $m=\sqrt{10}=3.16\ldots$
:::

:::recall guess
In the middle stands $\sqrt{10}$, a little to the right of the $3$. The small numbers have much room, and the large ones stand close together: from $1$ to $2$ it is as far as from $5$ to $10$.
:::

Where is the $2$? From $2^{10}=1024$ we see it without any instrument. Ten times the distance of the $2$ is a little more than three times the length of the strip, because $1024$ is a little more than $1000$. So the $2$ stands a little to the right of three tenths. [More exactly, $L(2)=0.301029\ldots L(10)$.][^million]

[^million]: A computer finds that $2^{1\,000\,000}$ lies between $10^{301\,029}$ and $10^{301\,030}$. So a million times $L(2)$ lies between $301\,029$ and $301\,030$ times $L(10)$.

## The way back

[We know which functions turn sums into products](/read/dev.ana.exp.powers.lilies-at-noon): if they never fall or never rise and are not $0$ everywhere, they are the powers $a^x$. For $a\ne1$ such a function takes every positive value exactly once. So it can be read backwards.

:::atom ana.exp.logarithm | The logarithm
Let $a>0$, $a\ne1$ and $x>0$. The *logarithm* $\log_ax$ is the exponent $y$ with $a^y=x$. For $a=e=2.718\ldots$ one writes $\log x$ and speaks of the *natural* logarithm.

(a) For $x,y>0$ and every real number $c$ we have $\log_a(xy)=\log_ax+\log_ay$ and $\log_a(x^c)=c\log_ax$. Further $\log_ax=\frac{\log x}{\log a}$.

(b) $1-\frac1x\le\log x\le x-1$, with equality only for $x=1$.

(c) The slope of $\log x$ is $\frac1x$, and so $\log x=\int_1^x\frac{dt}t$.

(d) The functions $L$ on the positive numbers that never fall or never rise and turn products into sums are exactly the functions $c\log x$ with a real number $c$.
:::

The sign $\int_1^x\frac{dt}t$ stands for the area under the curve $\frac1t$ from $1$ to $x$. For $x<1$ one goes to the left, and the area counts as negative. Below we look at it closely.

[So there are many logarithms][^ln] and yet only one: $\log_ax$ and $\log x$ differ only by the fixed factor $\frac1{\log a}$. Going from the natural logarithm to the base $a$ multiplies all lengths on the strips by $\frac1{|\log a|}$, and the marks keep their proportions. For $a<1$ the strips also change their direction, and the larger numbers stand to the left. (For $a=\frac1e$ this is all that changes.)

[^ln]: On this page $\log$ is the natural logarithm. Many books and most calculators write $\ln$ for it, and $\log$ for $\log_{10}$. John Napier published the first table of logarithms in 1614. They were not yet the natural ones: his logarithms fell when the numbers grew.

The law (a) is the rule of the powers, read backwards. If $x=a^u$ and $y=a^v$, then $xy=a^{u+v}$. So the exponent of $xy$ is $u+v$.

The logarithm shows itself where nobody has asked for it. Write down the powers of two, $2,4,8,16,32,64,128,256,512,1024$ and so on, and look only at the first digit. Among the first hundred powers $30$ begin with a $1$ and only five with a $9$.

:::pause
The number $2^{100}$ has $31$ digits. How many of the numbers $2^1,2^2,\ldots,2^{100}$ begin with a $1$? Look at the first one of each new length.
+++
Each time the powers reach a new length, the first one begins with a $1$, because its half is still shorter. The next one is its double and begins with $2$ or $3$, and the later ones of this length are larger still. So each of the lengths from $2$ to $31$ has exactly one power that begins with $1$. That makes $30$ of a hundred.
:::

And $\log_{10}2=0.301029\ldots$ This is no accident. The number $2^n$ has one digit more than the whole part of $\log_{10}2^n=n\log_{10}2$ says. So among the first million powers of two $301\,029$ begin with a $1$. *Who only counts the ones measures the logarithm of two.* On the strip the powers of two walk to the right in equal steps, and the way from $1$ to $2$ takes up a little more than three tenths of it.

::drills laws

## One slope for all

How closely do the marks stand at the place $x$? This is the question about the slope of $L$. The rule answers it nearly alone.

:::pause
Let $L$ turn products into sums. Write $L(x+h)-L(x)$ as one value of $L$. What does this say about the slope at $x$ in comparison with the slope at $1$?
+++
$L(x+h)-L(x)=L\!\left(\frac{x+h}x\right)=L\!\left(1+\frac hx\right)$. So a step $h$ at $x$ makes the same difference as a step $\frac hx$ at $1$. If $L$ has the slope $c$ at $1$, then its slope at $x$ is $\frac cx$.
:::

So if such a function has a slope at $1$, all its slopes are of the form $\frac cx$, and only the factor $c$ is left open. (If the function never falls or never rises, it is $c\log x$ by (d), and the next problem finds its slope at $1$.) *The natural logarithm is the one with $c=1$.* This is what is natural about it.

:::write squeeze proof | The slope at one
[For every $t$ we have $1+t\le e^t$.](/atom/ana.ineq.exponential-tangent) Use this to show $1-\frac1x\le\log x\le x-1$ for $x>0$. Then find the slope of $\log$ at $1$.
+++ hint
Put $t=\log x$. For the other side put $\frac1x$ in the place of $x$.
+++
With $t=\log x$ we get $1+\log x\le x$. This holds for every positive number, so for $\frac1x$ as well: $1-\log x\le\frac1x$. These are the two bounds.

Put $x=1+h$. Then $\frac h{1+h}\le\log(1+h)\le h$. Divide by $h$. For $h>0$ the quotient $\frac{\log(1+h)}h$ lies between $\frac1{1+h}$ and $1$, and for $-1<h<0$ it lies between the same two numbers in the other order. Both tend to $1$ for $h\to0$.
:::

## An area

A function with the slope $\frac1x$ and the value $0$ at $1$ [measures the area](/read/dev.ana.integral.fundamental-one.broken-milometer) under the curve $\frac1x$, from $1$ to $x$, with a minus sign for $x<1$. So the logarithm can be seen. And one also sees why it turns products into sums.

:::figure stretch
The area under $\frac1x$ from $1$ to $2$, and the area from $3$ to $6$. The second piece is three times as wide and a third as high at the corresponding place.
:::

:::pause
Why are the two areas equal? What does this say about the area from $1$ to $6$?
+++
Stretch the first piece three times to the side. The point $x$ goes to $3x$. Then press it down to a third of its height, so $\frac1x$ becomes $\frac1{3x}$. This is exactly the height of the curve at $3x$. So the first piece has become the second one. The stretching multiplied the area by $3$, and the pressing by $\frac13$. Nothing has changed.

The area from $1$ to $6$ consists of the area from $1$ to $3$ and the area from $3$ to $6$. So it is $\log3+\log2$.
:::

So whoever knows only the curve $\frac1x$ and its areas can find the law $\log(xy)=\log x+\log y$ without ever having heard of powers. This is how it was first noticed for areas, [around the middle of the 17th century][^sarasa].

And where must the right end stand so that the area is exactly $1$?

::live ana-exp/ends

If the piece begins at $1$, its right end must be the number with the logarithm $1$. This is $e=2.718\ldots$ If it begins at $2$, the end is $2e$, for it is only the first piece, stretched and pressed. *The number of the bank that pays interest at every moment stands on this curve*, and nobody has spoken of money.

[^sarasa]: Grégoire de Saint-Vincent described the equal areas in 1647, and Alphonse Antonio de Sarasa saw soon after that they behave like logarithms.

::drills area

## Slowly, but without end

The logarithm has no ceiling, for $\log2^n=n\log2$ becomes as large as one likes. But it takes its time. On our strip ten centimetres lead from $1$ to $10$. How long would it have to be for the number of all atoms of the earth, which is roughly $10^{50}$? Five metres.

*It goes to infinity, and it is in no hurry.* Every power of $x$ with a positive exponent, be it the hundredth root, wins against the logarithm in the end.

:::write slow proof | Even the hundredth root is faster
Show that $\frac{\log x}{x^c}\to0$ for $x\to\infty$, for every $c>0$. You have only $\log y<y$ for all $y>0$.
+++ hint
The bound is crude. Use it for a small power of $x$ instead of $x$ itself.
+++
Take $y=x^{c/2}$. Then $\frac c2\log x=\log y<x^{c/2}$. So for $x>1$
$$0<\frac{\log x}{x^c}<\frac2c\cdot\frac{x^{c/2}}{x^c}=\frac2c\,x^{-c/2}\to0 .$$
A crude bound for a small power gives a good bound for $x$.
:::

:::atom ana.exp.slow | Logarithms, powers, exponentials
Let $c>0$ and $a>1$. Then $\frac{\log x}{x^c}\to0$ and $\frac{x^c}{a^x}\to0$ for $x\to\infty$, and $x^c\log x\to0$ for $x\to0$, $x>0$.
:::

The second statement is the first one in other clothes. The logarithm of $\frac{x^c}{a^x}$ is $c\log x-x\log a$. As $\log x$ is small in comparison with $x$, this goes to $-\infty$.

:::pause
Which is larger for large $x$, $\sqrt[100]x$ or $\log x$? And for $x=10^{100}$?
+++
For large $x$ the root. But at $x=10^{100}$ it is $10$, and the logarithm is $100\log10=230.2\ldots$ (This is so because $e^{2.302}<10<e^{2.303}$.) The root wins only much later: "in the end" says nothing about when.
:::

::drills growth

Wherever one multiplies and would like to add, there is a logarithm. [It shows that multiplying positive numbers and adding real numbers are one and the same group](/read/dev.grp.homs.isomorphism.what-is-kept). The sum $1+\frac12+\frac13+\dots+\frac1n$ [follows it at a bounded distance](/read/dev.ana.series.stirling.pack-of-cards). And in the plane? There, too, one may ask for a number $z$ with $e^z=w$. For $w\ne0$ [there are too many answers.](/read/dev.ana.exp.euler.imaginary-interest)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The logarithm of $x$ is an exponent. So products become sums, and powers become multiples.
- All logarithms are multiples of one. With the slope $\frac1x$ it is the natural one.
- $\log x$ is the area under $\frac1x$ from $1$ to $x$, and for $x<1$ it is minus the area. A piece may be stretched $b$ times and pressed to a $b$-th of its height, and this carries the area from $1$ to $a$ to the area from $b$ to $ab$.
- $1-\frac1x\le\log x\le x-1$.
- The logarithm has no ceiling, and yet it is slower than every power $x^c$ with $c>0$.
:::

## Problems

::problem x.ana.exp.digits

::problem x.ana.exp.exchange
