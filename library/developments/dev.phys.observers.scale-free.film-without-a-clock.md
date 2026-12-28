---
id: dev.phys.observers.scale-free.film-without-a-clock
title: What does a film without a clock know about a fall?
status: draft
commission: the reading "film" of the inquiry "before-forces" in docs/proposals/levels, written on issue 1636
checks: dev.phys.observers.scale-free.film-without-a-clock/checks/
mathematics: dev.phys.observers.scale-free.film-without-a-clock/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody has filmed a stone that is let go beside a measuring rod. You have the pictures, taken at an even pace, but nobody has written down how many the camera took in a second. Give the number $0$ to the picture in which the stone is let go. From there to picture $10$ it falls one foot. How far does it fall from picture $10$ to picture $20$?

It gets faster, so it will be more than one foot. Here are two answers that sound reasonable. Call ten steps from picture to picture a round. The first answer says: in each round one foot more than in the round before, so $1, 2, 3, 4$ feet. The second says: in each round twice as much, so $1, 2, 4, 8$ feet.

Both can be refuted [without letting go of a single stone][^candidates], if one is ready to assume one thing about nature.

[^candidates]: ![candidates]
  The two answers. The marks on the rod show where the stone is after each round.

:::write guess line
What could be wrong with $1, 2, 3, 4$? Nobody has measured anything. Think of what you do not know about the camera.
:::

## Throw away every second picture

Take the film with the first answer, and throw away every second picture, so that the pictures $0, 2, 4, \dots$ are left. This is a film too. It looks as if it had been taken by a slower camera. Ten steps from picture to picture now last as long as twenty did before. So in the first round the stone now falls $1 + 2 = 3$ feet, and in the second $3 + 4 = 7$.

With one camera the second round is twice the first. With the other camera it is not twice $3$. But the stone does not know which camera we use. If "in each round one foot more" is the law of the fall, for *which* camera does it hold?

:::pause
Do the same with the second answer, $1, 2, 4, 8$.
+++
Joined in pairs this is $1 + 2 = 3$ and $4 + 8 = 12$. The second round is four times the first, and with the old camera it was twice the first. So this answer fails as well.
:::

The first to argue in this way, as far as we know, was seventeen years old. In October 1646 Christiaan Huygens wrote [a letter to Marin Mersenne][^letter]. He says which principle his reasoning rests on. Take two stretches of time, the first from the moment of letting go, the second right after it. If in another trial the two stretches are longer or shorter, but in the same ratio to each other, then the distances covered in them are in the same ratio as before. If a stone falls one foot in the first minute and five in the second, he says, then in the first two minutes it has fallen six, and in the next two it must fall thirty, because $1$ is to $5$ as $6$ is to $30$. The opinion that the distances are $1, 2, 4, 8$ he calls "fort ridicule".

[^letter]: *Read in the original.* [Letter 14 in the first volume](https://dbnl.org/tekst/huyg003oeuv01_01/huyg003oeuv01_01_0016.php) of his collected works, pages 24 to 28, in French. The editors give the date as 28 October 1646. Huygens was born in April 1629.

His principle is an assumption about nature, and a bold one. It says that *the fall contains no time of its own*: nothing in it marks one length of time as special. We shall see where that is false.

## Which progressions pass the test?

Let $d_1, d_2, d_3, \dots$ be the distances in the successive rounds, and $S(n) = d_1 + \cdots + d_n$ the whole way after $n$ rounds. If we join $k$ rounds to one, the first new round is $S(k)$ long, and the first $n$ new rounds together $S(nk)$. Compare the first round with the $n - 1$ rounds after it, once for the old rounds and once for the new ones. The two stretches of time are both times as $1$ to $n - 1$. So by the principle $S(nk) - S(k)$ is to $S(k)$ as $S(n) - S(1)$ is to $S(1)$. Add $1$ to both quotients:

$$\frac{S(nk)}{S(k)} = \frac{S(n)}{S(1)} \qquad\text{for all positive whole numbers } n \text{ and } k.$$

Now let us do what Huygens did. Let the distances grow by the same amount $x$ in each round, so that they are $a, a + x, a + 2x, a + 3x$. Joined in pairs they give $2a + x$ and $2a + 5x$. The principle asks that

$$\frac{2a + 5x}{2a + x} = \frac{a + x}a .$$

:::pause
Which $x$ are possible?
+++
Multiply out: $2a^2 + 5ax = 2a^2 + 3ax + x^2$, so $2ax = x^2$. Either $x = 0$, and then the stone does not get faster, or $x = 2a$. With $a = 1$ the distances are $1, 3, 5, 7, \dots$
:::

There is one single way to grow by the same positive amount each time, and it is the [odd numbers][^gnomons]. Let us test them. Joined in pairs they are $1 + 3 = 4$ and $5 + 7 = 12$, and $4$ is to $12$ as $1$ is to $3$. Joined in threes they are $9$ and $27$. The whole way after $n$ rounds is $1 + 3 + \cdots + (2n - 1) = n^2$.

[^gnomons]: ![gnomons]
  Each odd number bends round the square before it and makes the next square.

:::atom phys.observers.odd-numbers | Which progressions survive a change of the unit of time?
Let positive distances $d_1, d_2, \dots$ satisfy the principle. If each is the one before plus the same amount, which may be $0$, they are to each other as $1, 1, 1, \dots$ or as $1, 3, 5, 7, \dots$ If each is the same multiple of the one before, they are all equal. The odd numbers do satisfy the principle.
:::

Eight years before that letter Galileo had published the odd numbers as [the law of falling bodies][^groove]. He had measured. The boy in Holland writes that if there is an order in the fall at all, he believes it is this one.

[^groove]: *Reported.* In the [*Two New Sciences*](https://archive.org/details/dialoguesconcern00galiuoft) of 1638, pages 178 and 179 of the English edition of 1914, a bronze ball rolls down a smooth groove, and the time is weighed as water that has run out of a vessel. The distances were "as the squares of the times", in trials "repeated a full hundred times". This was rolling, not falling. Rolling is slow enough to be timed.

::drills join

## Is that really all?

Huygens writes that he finds no other progression with any regularity that has the property, and that he believes there is no order at all in the fall, or it is that of the odd numbers. Is he right?

:::atom phys.observers.false-only-odd | Are the odd numbers the only growing progression?
Let growing positive distances $d_1 < d_2 < d_3 < \cdots$ with $d_1 = 1$ satisfy the principle. Then they are the odd numbers.
:::

:::pause no
Try the distances for which the whole way after $n$ rounds is $n^3$. Do they fail?
+++
They pass. The whole ways are $1, 8, 27, 64$, so the distances are $1, 7, 19, 37$. Joined in pairs they are $8$ and $56$, and $1$ is to $7$ as $8$ is to $56$. In general $\frac{(nk)^3}{k^3} = n^3$. So the cubes have the property as well, and the claim in the box is false.
:::

::live phys-observers/own-film

The same calculation works for $S(n) = n^p$ with any number $p > 0$. What he believed went further than what he had shown: the odd numbers are the only answer *among those that grow by the same positive amount each time*. But now a new question can be asked. Are these all?

Write $f(n) = \frac{S(n)}{S(1)}$. The principle becomes very short:

$$f(nk) = f(n)\,f(k) .$$

The function $f$ turns [products into products][^hom]. And it never falls, because the stone does not climb back. These two facts together are enough.

[^hom]: Such a function is a *homomorphism*: it does not matter whether one multiplies first and then applies $f$, or the other way round. The logarithm turns products into sums, and $f$ turns them into products again. Without the condition that $f$ never falls there are many more of them, as the last problem shows.

Let $p$ be the number with $f(2) = 2^p$. What can $f(3)$ be? It lies between $f(2)$ and $f(4)$, so between $2^p$ and $4^p$. That is not much. But look at $3^{12} = 531441$, which lies between $2^{19}$ and $2^{20}$. So $f(3)^{12}$ lies between $2^{19p}$ and $2^{20p}$, and $3^{12p}$ lies there too. The quotient of $f(3)$ and $3^p$ has a twelfth power between $2^{-p}$ and $2^p$. With higher and higher powers of $3$ the bounds stay the same: every power of this quotient lies between $2^{-p}$ and $2^p$. A number other than $1$ [cannot do that][^powers]. So $f(3) = 3^p$, and in the same way $f(n) = n^p$ for every $n$.

[^powers]: The powers of a number greater than $1$ grow beyond every bound, and those of a positive number less than $1$ come as near to $0$ as you like.

And if we look at the film between the rounds? Fractions of a round are no trouble, since a round can be divided into $k$ equal parts, which are rounds for a faster camera. And [between any two real numbers there is a fraction][^gaps]. As the stone never climbs, the fractions leave no room for anything else.

[^gaps]: The time $t$ need not be a fraction. But the way $s(t)$ lies between the ways at the fractions below $t$ and those above, and [these close in on one number](/read/dev.ana.line.supremum.the-missing-border), because $t^p$ is continuous.

:::atom phys.observers.scale-free | A law without a unit of time is a power
Let the way $s(t) > 0$ be defined for all $t > 0$ and never fall when $t$ grows. If for each positive whole number $n$ the ratio of $s(nt)$ to $s(t)$ is the same for all $t$, then there is exactly one number $p$ with $s(t) = s(1)\,t^p$ for all $t > 0$, and $p \ge 0$.
:::

So the film without a clock knows a great deal. Apart from the length of the first round a single number is left open, the exponent $p$. To find it, one look at the film is enough: how many times as long as the first round is the way of two rounds? That is $2^p$.

:::recall guess
This was your guess about what is wrong with $1, 2, 3, 4$.
:::

::drills powers

## Listen to the exponent

You can find $p$ without a film, without a clock, and almost without looking.

*What you need.* A thread about $170$ centimetres long, five metal nuts, and a metal tray or a hard floor. Tie one nut to the lower end, and the others at the heights $10$, $40$, $90$ and $160$ centimetres above it. These are $1$, $4$, $9$ and $16$ times ten centimetres. Hold the thread at the top, stretched, so that the lowest nut just touches the tray. Let go, and listen.

The nut at the height $h$ arrives when a free fall has covered the way $h$. If the way is $s(1)\,t^p$ with $p > 0$, then it arrives at a time proportional to $h^{1/p}$. The heights are proportional to $1^2, 2^2, 3^2, 4^2$.

:::pause
What will you hear if $p = 2$? What if $p$ were smaller than $2$, or larger?
+++
The time of the $k$-th click is proportional to $(k^2)^{1/p} = k^{2/p}$. For $p = 2$ this is $k$, and the clicks come at equal distances. If $p$ were smaller than $2$, the pauses would get longer and longer, and if it were larger, shorter and shorter.
:::

Try the thread on this bench first. Then tie a second one with the nuts at equal distances, and compare. Your ear is a good judge of whether four clicks are even.

::live clicks

:::note
*How good is the ear?* On the Earth the clicks at the four heights are $0.14$ seconds apart. A nut that is tied half a centimetre too high comes less than four thousandths of a second late. The slowness of your hand does not matter: all the nuts start together.
:::

Whether the clicks are even does not depend on $g$. On the Moon the nuts would arrive more slowly and just as evenly, though without air you would not hear them. So the evenness of the clicks tests nothing but the exponent.

::drills thread

## Where a fall has a time of its own

Now take a paper case for a small cake, or a coffee filter, and let it fall. It is fast almost at once, and soon one no longer sees it get faster. It comes nearer and nearer to a final speed. If you film this with two cameras that take many pictures, a stranger can tell from the pictures alone about how many times faster one camera was than the other. For there is a mark in the film, for example the moment at which the paper has nine tenths of its final speed, and one can count the pictures up to it in both films. The principle is false here. The paper feels the air, and with the air something has come in that has a time of its own: the [final speed divided by $g$][^filter]. For the paper it is about a tenth of a second. The change from a fall that is nearly free to one that is nearly steady takes a few times as long. For small nuts the final speed divided by $g$ is two seconds or more, and so within half a second one hardly notices the air.

[^filter]: *Estimated.* A filter of one gram, fifteen centimetres wide, falls in the end with about one metre per second, and $1/9.8$ is about $0.1$ seconds. This time is made of $g$ and a speed, as [units allow](/read/dev.phys.observers.one-constant.keys-on-a-string).

A law without a preferred time is a power. Read backwards, the same sentence helps just as much: *if a motion does not follow a power, look for the time that hides in it.*

::drills hidden

::live phys-observers/two-cameras

:::write whole-proof proof | The odd numbers, with nothing in front of you
A body passes the distances $a, a + x, a + 2x, a + 3x$ in four successive equal intervals of time, with $a > 0$ and $x > 0$. Suppose that the distances for intervals of twice the length are to each other as those for the simple intervals. Prove that the four distances are to each other as $1, 3, 5, 7$. Where did you use that $x$ is not $0$?
+++ hint
Join the first two and the last two.
+++
The first two intervals together give $2a + x$, and the last two $2a + 5x$. By assumption $(2a + 5x)\,a = (2a + x)(a + x)$. Multiplying out gives $2a^2 + 5ax = 2a^2 + 3ax + x^2$, so $2ax = x^2$. As $x \ne 0$, we may divide by it, and $x = 2a$. The distances are $a, 3a, 5a, 7a$.

For $x = 0$ the equation holds as well. A body that moves with a constant speed has no preferred time either.
:::

## What this rests on

| | |
|---|---|
| **Assumed** | The film begins when the body is let go. The body never climbs back. Nothing in the motion marks a special length of time. |
| **Follows** | The way is a constant times a power $t^p$. If the ways in successive rounds grow by the same positive amount each time, then $p = 2$. |
| **Measured** | $p = 2$ for a ball that rolls in a groove, by Galileo. For falling nuts, what your own ear has told you. |
| **Ends where** | something brings a time with it. The air does, and so does a push at the beginning if the body also falls. |

Why $2$, and not $3$? The unit of time has told us all it can. The number $2$ comes from somewhere else, and for this one has to [go below the deck of a ship](/read/dev.phys.observers.free-fall.below-decks).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Before you believe a law, change the interval at which you look, and see whether the law survives.
- If only ratios matter, expect a power. If it is not a power, look for the hidden scale.
- A test that excludes many answers has not yet shown that only one is left.
- A condition for products together with "it never falls" is very strong. Compare with the powers of $2$.
- To find an exponent, no unit is needed.
:::

## Problems

:::write moons short | Four moons and one exponent
Io, Europa, Ganymede and Callisto run round Jupiter, nearly in circles. Take them for circles of radius $r$ about the centre of Jupiter, and suppose that the period is a constant times a power of $r$. Find the exponent from two of the moons, and then test it with the other two.

| Moon | $r$ in thousand kilometres | period in days |
|---|---|---|
| Io | $422$ | $1.769$ |
| Europa | $671$ | $3.551$ |
| Ganymede | $1070$ | $7.155$ |
| Callisto | $1883$ | $16.69$ |

Now do not suppose a power. Suppose only that there is a period $T(r) > 0$ for every radius $r > 0$, that it never falls when $r$ grows, and that the ratio of two periods depends only on the ratio of the two radii. Why must $T$ be a constant times a power?
+++ hint
If $T = c\,r^q$, then $\frac{T'}T = \left(\frac{r'}r\right)^q$. Take logarithms.
+++
From Io and Europa $q = \frac{\log(3.551/1.769)}{\log(671/422)}$, which is about $1.50$. With $q = \tfrac32$ the period of Ganymede should be $1.769 \cdot (1070/422)^{3/2}$, about $7.14$ days, and that of Callisto $1.769 \cdot (1883/422)^{3/2}$, about $16.67$ days. Both fit to better than one part in a hundred.

If the ratio of two periods depends only on the ratio of the two radii, then $T$ obeys the same law as the way of the stone, with $r$ in the place of the time. As it never falls either, it is a constant times a power. Kepler had found the exponent $\tfrac32$ [for the planets](/atom/ana.ode.kepler). They run on ellipses, and there half the long axis takes the place of $r$.
:::

:::write half-speed proof | A film that is lawful at half speed
Let $\varepsilon = \tfrac15$ and
$$s(t) = t^2\bigl(1 + \varepsilon\sin(2\pi\log_2t)\bigr) \qquad (t > 0).$$
Show that $s(2t) = 4\,s(t)$ for all $t$. So the film looks lawful at half speed, at a quarter and at an eighth of the speed. Show that $s$ grows, and that $s$ is not a power. Why does this not contradict the theorem?
+++ hint
$\log_2(2t) = \log_2t + 1$.
+++ hint
The derivative is $t$ times $2 + \varepsilon\bigl(2\sin\theta + \tfrac{2\pi}{\log 2}\cos\theta\bigr)$, where $\theta = 2\pi\log_2t$ and $\log 2$ is the natural logarithm, about $0.693$.
+++
$\sin(2\pi\log_2(2t)) = \sin(2\pi\log_2t + 2\pi) = \sin(2\pi\log_2t)$, so $s(2t) = 4t^2(\dots) = 4s(t)$.

In the derivative the bracket is at least $-\sqrt{4 + (2\pi/\log2)^2}$, which is greater than $-9.3$. So the derivative is at least $t\,(2 - 1.86) > 0$, and $s$ grows. If $s$ were a constant times a power, then $s(2t) = 4s(t)$ would make it $s(1)\,t^2 = t^2$. But at $t = 2^{1/4}$ the sine is $1$, and $s(t) = \tfrac65t^2$.

The theorem asks for the condition with *every* $n$, and here it fails for $n = 3$. If the condition holds for $n = 2$ and for $n = 3$, and $s$ never falls, it is a constant times a power. Here is why. With $s(2t) = 2^ps(t)$ for all $t$ the proof for $f(3)$ goes through, so $s(3t) = 3^ps(t)$, and $s(r) = s(1)\,r^p$ for all products $r$ of powers of $2$ and $3$, also with negative exponents.

These products come as near to every positive number as you like. The number $\beta = \log_23$ is not a fraction, since $3^b = 2^a$ with whole numbers $a, b > 0$ would make an odd number even. Divide the interval from $0$ to $1$ into $N$ equal parts. Among the $N + 1$ numbers $0, \beta, 2\beta, \dots, N\beta$, each without its whole part, two lie in the same part. So their difference $\delta$ has the form $a + b\beta$ with whole numbers $a$ and $b$, where $b \ne 0$. It is not $0$, and we may choose the sign so that $0 < \delta < \frac1N$. The multiples of $\delta$ leave no gap longer than $\frac1N$ on the line, and $2^{m\delta}$ is a product of powers of $2$ and $3$ for each whole number $m$.

So each $t > 0$ lies between two such products that are as near to it as you like. As $s$ never falls, $s(t)$ lies between their values, and $r^p$ is continuous. This leaves only $s(t) = s(1)\,t^p$.
:::

:::write primes proof | If the stone may climb back
Leave out the condition that the way never falls. Find a list $S(1), S(2), S(3), \dots$ of positive numbers with $S(1) = 1$ and $S(nk) = S(n)S(k)$ for all $n$ and $k$ that is not a list of powers $n^p$. How much freedom is there?
+++ hint
Every whole number greater than $1$ is a product of primes, in one way up to the order.
+++
The values at the primes can be chosen at will. Choose a positive number $S(q)$ for each prime $q$, and for $n = q_1^{a_1}\cdots q_r^{a_r}$ put $S(n) = S(q_1)^{a_1}\cdots S(q_r)^{a_r}$. As the factorisation is unique, this is well defined, and in a product the exponents are added, so $S(nk) = S(n)S(k)$. With $S(2) = 4$ and $S(q) = 1$ for all other primes, for example, the list is $1, 4, 1, 16, 1, 4, 1, 64, \dots$ It is no list of powers, since $S(2) = 2^p$ asks for $p = 2$ and $S(3) = 3^p$ for $p = 0$.

So without an order the primes know nothing of each other. The condition that the list never falls ties them together so firmly that one value, $S(2)$ for example, decides all the others.
:::
