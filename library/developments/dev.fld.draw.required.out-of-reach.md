---
id: dev.fld.draw.required.out-of-reach
title: Which lengths are out of reach?
status: draft
commission: the reading "which-lengths-out-reach" of the inquiry "constructible" in docs/proposals/levels
mathematics: dev.fld.draw.required.out-of-reach/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.draw.criterion, capability: apply}
  - {atom: fld.extensions.product-basis, capability: apply}
  - {atom: fld.extensions.one-element, capability: apply}
---

Type $1$ into a calculator. Then repeat the same three keys: times $2$, square root, square root. After five rounds it shows $1.25963\ldots$, and

$$\sqrt[3]2=1.25992\ldots$$

Go on, and the two numbers can soon no longer be told apart. If the calculator made no rounding errors, the difference after twenty rounds would be less than [a millionth of a millionth][^twenty].

[^twenty]: Each round turns $2^e$ into $2^{(1+e)/4}$. So the distance of the exponent from $\frac13$ becomes four times smaller, and after twenty rounds it is $\frac1q$ with $q=3\cdot4^{20}$. The calculator would show $\sqrt[3]2/t$ with $t=2^{1/q}$. As $2=t^q\ge1+q(t-1)$, we have $t-1\le\frac1q$. So the difference is $\sqrt[3]2\cdot\frac{t-1}t<\frac2q<10^{-12}$.

Doubling and taking square roots can be done with ruler and compass. A cube with the edge $\sqrt[3]2$ has twice the volume of a cube with the edge $1$. So one can double the cube as exactly as one likes, more exactly than any pencil can draw.

And yet it is said that the doubling of the cube is *impossible*, and that this has been proved.

:::write guess line
What can that mean? Someone draws a segment and claims that it has exactly the length $\sqrt[3]2$. How could one refute them, without looking at the drawing? Guess.
:::

## The wrong reason

One may say: the procedure of the calculator never ends. The numbers come closer and closer and never arrive. So $\sqrt[3]2$ is out of reach.

Look at the procedure more closely. After $n$ rounds the calculator shows $2^{e_n}$, where $e_0=0$ and $e_{n+1}=\frac{1+e_n}4$. The exponents are

$$0,\quad\tfrac14,\quad\tfrac5{16},\quad\tfrac{21}{64},\quad\dots$$

[They come closer and closer to $\frac13$][^third] and never arrive.

[^third]: If $e_n=\frac13-\varepsilon$, then $e_{n+1}=\frac14\left(\frac43-\varepsilon\right)=\frac13-\frac\varepsilon4$. The error becomes four times smaller in each round. [When does repeating a step lead to a solution?](/read/dev.ana.contract.banach.repeating-a-step)

:::pause no
"So $\frac13$ cannot be drawn either." Is this right?
+++
Of course not. One can divide a segment into three equal parts with ruler and compass, exactly and in a few strokes. Only *this procedure* does not arrive at $\frac13$. That one way fails says nothing about the others.
:::

A drawing may have any finite number of strokes. So there are infinitely many drawings, and we cannot try them all. We need something that *all* finite drawings have in common, and that $\sqrt[3]2$ does not have.

::live fld-draw/near

The tool gives [the degree][^shown] of each number that is reached.

[^shown]: After $n$ rounds the first number is $2^{a/4^n}$ with $a=\frac{4^n-1}3$. For $n=0$ it is $1$, of degree $1$. For $n\ge1$ the number $a=1+4+\dots+4^{n-1}$ is odd, so there are integers $x,y$ with $ax+4^ny=1$. So this number and $2^{1/4^n}$ generate the same field, and its degree is $4^n$, since $X^{4^n}-2$ is irreducible by Eisenstein. The second number is the cosine of the part $\frac{4^n-1}{18\cdot4^n}$ of a full turn. Let $\frac km$ be this fraction in lowest terms. For $m\le2$ the degree is $1$. For $m>2$ let $c=\cos\left(\frac km360°\right)$ and $\zeta=c+i\sin\left(\frac km360°\right)$. This $\zeta$ has order $m$, so it [has the degree $\varphi(m)$](/atom/fld.galois.cyclotomic). As $2c=\zeta+\zeta^{-1}$, the real field $\mathbb{Q}(c)$ lies in $\mathbb{Q}(\zeta)$. And $\zeta$ is not real and is a root of $X^2-2cX+1$, so it has degree $2$ over $\mathbb{Q}(c)$. So $c$ has the degree $\frac{\varphi(m)}2$.

## Every number that can be drawn has a degree

We know what stands behind each drawing: [a tower of real fields][^tower]

$$\mathbb{Q}=F_0\subset F_1\subset\dots\subset F_r$$

in which each field has the degree $2$ over the one below. If a number $z$ can be drawn, it lies in $F_r$ for such a tower.

[^tower]: Each new mark costs at most one square root. [What does each stroke of the pencil solve?](/read/dev.fld.draw.criterion.what-a-stroke-solves)

What can one say about $F_r$, if nothing is known about the drawing, not even the number of strokes?

:::pause
Find the degree of $F_r$ over $\mathbb{Q}$. Then compare it with the degree of the field $\mathbb{Q}(z)$.
+++
Degrees multiply in a tower, so $[F_r:\mathbb{Q}]=2^r$. The field $\mathbb{Q}(z)$ lies between $\mathbb{Q}$ and $F_r$. So $2^r=[F_r:\mathbb{Q}(z)]\cdot[\mathbb{Q}(z):\mathbb{Q}]$, and the degree of $z$ [divides $2^r$][^divides]. So it is a power of $2$ itself.
:::

[^divides]: [What does a small field see in a larger one?](/read/dev.fld.extensions.finite-domain.room-to-divide)

:::atom fld.draw.required | What all drawings have in common
If a real number $z$ can be drawn with ruler and compass, then it satisfies a rational equation other than $0=0$, and its degree $[\mathbb{Q}(z):\mathbb{Q}]$ is a power of $2$.
:::

The argument has a beautiful laziness. We did not follow the number $z$ from stroke to stroke. We climbed with the whole drawing [to the top][^stairs], and only there did we look at $z$ *once*.

[^stairs]: ![stairs]
  Each floor has twice the number of the one below. A step by the factor $3$ leads from no floor to another.

## Two old problems

*Doubling the cube.* The number $\sqrt[3]2$ is a root of $X^3-2$. This polynomial has no rational root. So it is irreducible, since a factorisation of a polynomial of degree $3$ has a factor of degree $1$. So $\sqrt[3]2$ has degree $3$. And $3$ is not a power of $2$.

:::atom fld.draw.order | The cube cannot be doubled
The length $\sqrt[3]2$ cannot be drawn with ruler and compass from a segment of the length $1$.
:::

The proof takes three lines. The problem had been open for more than two thousand years.

*Three equal parts of an angle.* Some angles can be divided into three equal parts, for example $90°$, since $30°$ can be drawn. But is there a construction that works for every angle? Then it would work for $60°$, which can be drawn too, and give the angle of $20°$.

Let us say that an angle can be drawn if its cosine can be drawn. We need an equation for $\cos20°$. There is a formula that connects an angle with three times this angle: $\cos3\alpha=4\cos^3\alpha-3\cos\alpha$. With $\alpha=20°$ and $u=2\cos20°$ it becomes

$$u^3-3u-1=0 .$$

:::pause
Finish the proof.
+++
A rational root of $X^3-3X-1$ would be [an integer that divides $1$][^rational], so $1$ or $-1$. The values there are $-3$ and $1$. So there is no rational root, and the polynomial of degree $3$ is irreducible. So $u$ has degree $3$, and $u$ cannot be drawn. If $\cos20°$ could be drawn, then $u=2\cos20°$ could be drawn too.
:::

[^rational]: Let $\frac ab$ be a root in lowest terms of a polynomial of degree $3$ with integer coefficients and the leading coefficient $1$, and let $b>0$. Multiply the equation by $b^3$. Then $a^3$ is a multiple of $b$, so $b=1$, and the integer $a$ divides the constant coefficient.

:::atom geo.constructions.false-trisect | Three equal parts of every angle
"With ruler and compass one can divide an angle of $60°$ into three equal parts." This is false, since $\cos20°$ has degree $3$ over the rational numbers.
:::

*Squaring the circle.* To draw a square with the area of the unit circle one needs the side $\sqrt\pi$, and with it one could draw $\pi$. But $\pi$ is not a root of any polynomial with rational coefficients other than $0$. One says that $\pi$ is *transcendental*. That it is so is a theorem of Lindemann, and it is [much deeper][^lindemann] than anything on this page. If one believes it, nothing remains to be done.

[^lindemann]: [The numbers $e$ and $\pi$](/atom/nt.transc.values)

::drills degree

## What an impossibility says

People still send in constructions that divide an angle into three equal parts. Many of them are quite good. How should one read them?

A drawing can prove that something is *possible*, if one checks each step. But if one attempt to draw $20°$ fails, this does not exclude all other attempts. And a measurement always leaves room for a small error, so it cannot prove that an angle is exactly $20°$. If somebody shows you a drawing for $20°$, look for one of these:

- It only comes close. For example, one can add $60°$ to the angle that one has and halve twice, again and again. This gives $15°$, $18.75°$, $19.6875°$, and so on, and it approaches $20°$.
- It uses a tool that is not allowed, for instance a ruler with two marks.
- It begins with more than the segment of length $1$. If an angle of $40°$ is already on the paper, one can halve it.
- It contains a mistake.

At least one of these is the case. For a drawing that begins with the segment of length $1$, uses only the allowed steps and contains no mistake can only come close to $20°$. One knows this without looking at the drawing, and this is the answer to the question at the beginning: one refutes the claim with the *degree* of the number.

:::pause yes
Someone says: "I can draw an angle whose cosine agrees with $\cos20°$ in the first hundred digits." Can this be true?
+++
Yes. For every number and every number of digits there is even a rational number that agrees with it so far. The theorem speaks only about the exact number.
:::

## Which whole numbers of degrees?

The angles that can be drawn can be added, subtracted and halved. The regular pentagon can be drawn, so $72°$ can be drawn, because $2\cos72°=\frac{\sqrt5-1}2$. Together with $60°$ this gives $12°$, then $6°$ and $3°$.

:::pause
Which whole numbers of degrees can be drawn, then? Use that $20°$ cannot be drawn.
+++
All multiples of $3°$ can be drawn. Suppose that $n°$ can be drawn, where $3$ does not divide $n$. Then $n°$ and a multiple of $3°$ have the difference $1°$ or $2°$, so $1°$ or $2°$ can be drawn, and in any case $2°$. Then $20°$ could be drawn, as ten times $2°$. This is false. So the angles are exactly the multiples of $3°$.
:::

So nobody can draw an exact protractor with a mark for every single degree with ruler and compass. The first mark that is missing is the one for $1°$. A protractor with a mark for every third degree is possible.

::drills angles

:::recall guess
This was your guess about a refutation without looking. What would you ask such a person now?
:::

:::write whole-proof proof | A length out of reach, with nothing in front of you
Prove that a cube cannot be doubled with ruler and compass. You may use: if a number $z$ can be drawn, it lies in a field $F_r$ with $\mathbb{Q}=F_0\subset F_1\subset\dots\subset F_r$, where each $F_{i+1}$ has degree $2$ over $F_i$.
+++ hint
What is the degree of $F_r$ over $\mathbb{Q}$, and what does it say about the degree of $z$?
+++
A cube with twice the volume of the unit cube has the edge $z=\sqrt[3]2$. Suppose that $z$ can be drawn. Then $z\in F_r$ for a tower as described. Degrees multiply, so $[F_r:\mathbb{Q}]=2^r$. As $\mathbb{Q}\subseteq\mathbb{Q}(z)\subseteq F_r$, the degree $[\mathbb{Q}(z):\mathbb{Q}]$ divides $2^r$.

On the other hand $z$ is a root of $X^3-2$. If $\frac ab$ in lowest terms were a rational root, then $a^3=2b^3$. So $a$ would be even, $a=2a'$, and $4a'^3=b^3$, so $b$ would be even too, a contradiction. A polynomial of degree $3$ over $\mathbb{Q}$ without a rational root is irreducible, because in a factorisation one factor would have degree $1$. So $[\mathbb{Q}(z):\mathbb{Q}]=3$. But $3$ does not divide $2^r$. So $z$ cannot be drawn.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The degree of a number that can be drawn is a power of $2$. So $\sqrt[3]2$ and $\cos20°$ are out of reach.
- To show that something is impossible, find a property that no allowed move can destroy. Here it is this: the degree of the field of all coordinates is a power of $2$. Each new mark leaves the degree as it is or doubles it.
- That one procedure never ends proves nothing. $\frac13$ is the limit of a procedure, too.
- "Impossible" is about the exact number. As near as one likes is always possible.
- We have found a condition that is *necessary*. It is not enough: there are numbers of degree $4$ that cannot be drawn. One is the root of $X^4-2X-2$ between $1$ and $2$. This polynomial is irreducible by Eisenstein with the prime $2$, but the root [lies in no tower of our kind](/atom/fld.draw.block).
:::

## Problems

::problem x.fld.reach.small-angles

:::write other-roots proof | Other solids, other roots
(a) For which whole numbers $n\ge1$ can the edge of a cube with the volume $n$ be drawn?

(b) Let $p$ be a prime and $m\ge1$. When can $\sqrt[m]p$ be drawn? You may use that $X^m-p$ is irreducible over $\mathbb{Q}$, by Eisenstein.

(c) A ball of radius $1$ is given. Can one draw the radius of a ball with twice the volume? Can one draw the edge of a cube with the volume of the ball?
+++ hint
In (a), when does $X^3-n$ have a rational root?
+++
(a) Exactly if $n$ is a cube. If $n=k^3$, the edge is $k$. If $n$ is not the cube of a whole number, $X^3-n$ has no rational root, since such a root would be a whole number. So it is irreducible, and $\sqrt[3]n$ has degree $3$.

(b) Exactly if $m$ is a power of $2$. The degree of $\sqrt[m]p$ is $m$. If it can be drawn, $m$ is a power of $2$. Conversely, for $m=2^k$ one takes $k$ square roots.

(c) The radius would be $\sqrt[3]2$, so it cannot be drawn. The cube would have the edge $z=\sqrt[3]{\frac{4\pi}3}$. If $z$ could be drawn, $z$ would satisfy a rational equation, and so would $\pi=\frac34z^3$. By Lindemann's theorem this is not so.
:::

:::write sevenths proof | An angle that can be divided, though it cannot be drawn
Let $\alpha=\frac{360°}7$.

(a) Show that $u=2\cos\alpha$ satisfies $u^3+u^2-2u-1=0$, and conclude that $\alpha$ cannot be drawn. You may use that $1+\zeta+\dots+\zeta^6=0$ for $\zeta=\cos\alpha+i\sin\alpha$.

(b) Suppose that somebody has given you the angle $\alpha$ on paper. Show that you can then divide it into three equal parts with ruler and compass.

(c) Is there an angle that can be drawn and cannot be divided into three equal parts, and one that cannot be drawn and cannot be divided either?
+++ hint
For (b), look for integers $x,y$, which may be negative, such that $\frac\alpha3=x\cdot120°+y\alpha$, that is, $1=7x+3y$.
+++
(a) Let $u=\zeta+\zeta^{-1}$. Then $u^2=\zeta^2+2+\zeta^{-2}$ and $u^3=\zeta^3+3\zeta+3\zeta^{-1}+\zeta^{-3}$. So $u^3+u^2-2u-1=\zeta^3+\zeta^{-3}+\zeta^2+\zeta^{-2}+\zeta+\zeta^{-1}+1$. As $\zeta^{-k}=\zeta^{7-k}$, this is the sum of all seven powers, so $0$. A rational root would be $1$ or $-1$, and the values there are $-1$ and $1$. So $u$ has degree $3$ and cannot be drawn.

(b) We have $\frac\alpha3=\frac{120°}7$. Try $\frac{120°}7=x\cdot120°+y\cdot\frac{360°}7$. Divided by $\frac{120°}7$ this says $1=7x+3y$, for example $x=1$ and $y=-2$. So $\frac\alpha3=120°-2\alpha$. The angle of $120°$ can be drawn, and $2\alpha$ can be taken away from it.

(c) $60°$ is an example of the first kind. For the second kind take an angle $\beta$ between $0°$ and $180°$ for which $u=2\cos\beta$ satisfies no rational equation other than $0=0$. One such angle has $\cos\beta=\frac1{2\pi}$, so $u=\frac1\pi$. For if $\frac1\pi$ satisfied a rational equation, so would $\pi$, and by Lindemann's theorem it does not. So $\beta$ cannot be drawn. The third part has $v=2\cos\frac\beta3$ with $v^3-3v=u$. Suppose that $\beta$ is given on paper, that is, besides $(0,0)$ and $(1,0)$ the point $\left(\frac u2,\sqrt{1-\frac{u^2}4}\right)$ is marked. These coordinates lie in a real field of degree $1$ or $2$ over $\mathbb{Q}(u)$, and each new mark costs at most one more square root. So if $\frac\beta3$ could be drawn from it, $v$ would have a power of $2$ as its degree over $\mathbb{Q}(u)$, by the same proof as in the text. But $X^3-3X-u$ is irreducible over $\mathbb{Q}(u)$. For the calculations with $u$ are the same as with a letter, since $u$ satisfies no equation. A root would be a fraction $\frac{P(u)}{Q(u)}$ in lowest terms. From $P^3-3PQ^2=uQ^3$ one sees that $Q$ divides $P^3$, so $Q$ is constant, and we may take $Q=1$. So a polynomial $P$ would satisfy $P^3-3P=u$. But the left side is constant or has a degree that is a multiple of $3$, and the right side has degree $1$. So $\beta$ can neither be drawn nor divided.
:::
