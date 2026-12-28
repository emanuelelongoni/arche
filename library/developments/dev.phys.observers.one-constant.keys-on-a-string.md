---
id: dev.phys.observers.one-constant.keys-on-a-string
title: What can be known of a swing without calculating it?
status: draft
commission: the reading "units" of the inquiry "before-forces" in docs/proposals/levels, written on issue 1636
checks: dev.phys.observers.one-constant.keys-on-a-string/checks/
mathematics: dev.phys.observers.one-constant.keys-on-a-string/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Tie your keys to a thread and let them swing, not too far to either side. Count the time of one full swing, there and back. Now tie a second bunch of keys to the same thread, so that it carries twice the weight. Is the swing faster, slower, or the same? And what if the thread is [four times as long][^keys]?

[^keys]: ![keys]
  Two threads, one four times as long as the other, pulled aside by the same angle.

:::write guess line
What does twice the weight do to the time of a swing? What does four times the length do? Guess before you try it, and say what makes you think so.
:::

The keys will tell you, and later on this page we shall ask them. But one can know both answers before. No law of motion is needed for it, and no calculation with forces. It is enough to know what the time can depend on, and that nature has never heard of the metre.

## A formula that only Ann can use

Ann measures threads in metres and times in seconds. After some trials she notes that a full swing on a thread of length $l$ takes about

$$T = 2\sqrt l .$$

Her friend Ben measures in feet. For the same thread his number $l$ is about $3.28$ times as large as hers. He puts it into Ann's formula and gets a time that is wrong. For his numbers $T = 1.1\sqrt l$ is about right.

So Ann's formula is good enough for her numbers, near the ground, but it is not only about threads. It is also about the metre, which hides in the number $2$. If a formula is to be about threads alone, it must not hide anything. Everything that decides the time must stand in it by name. And then it must be right for everybody, whatever units they use.

What could decide the time? The length $l$ of the thread. Perhaps the mass $m$ of the keys. And certainly the Earth, since without a pull downwards nothing would swing. Its pull shows itself in one number, [the rate $g$ at which a falling thing gets faster][^g].

[^g]: *Measured.* Near the ground, and if the air does not matter, each second of falling adds a speed of about $9.8$ metres per second. It is the same for a stone and a bunch of keys. So $g$ is about $9.8$ metres per second, per second.

Each of these is a number *together with a unit*. Take a metre that is $\lambda$ times smaller, and all lengths get $\lambda$ times larger numbers. Take a second that is $\mu$ times smaller, and the numbers of all times are multiplied by $\mu$. A speed is a length for each time, so its number is multiplied by $\lambda\mu^{-1}$, and $g$, a speed for each time, by $\lambda\mu^{-2}$.

:::atom phys.observers.units | What a quantity does when the units change
A positive quantity has the *dimension* $(a, b, c)$ if its number is multiplied by $\lambda^a\mu^b\nu^c$ when the metre, the second and the kilogram are replaced by units that are $\lambda$, $\mu$ and $\nu$ times smaller. If $a = b = c = 0$, it is a *pure number*. A relation between quantities is *independent of units* if, whenever it holds for their numbers in one system of units, it holds for their numbers in every other.
:::

| Quantity | Dimension |
|---|---|
| length $l$ | $(1, 0, 0)$ |
| time $T$ | $(0, 1, 0)$ |
| mass $m$ | $(0, 0, 1)$ |
| speed | $(1, -1, 0)$ |
| $g$ | $(1, -2, 0)$ |

Two people who use different units describe the same thread. [What is about the thread is what they agree on][^torsor].

[^torsor]: This is the old game with [Celsius and Fahrenheit](/read/dev.grp.actions.torsor.points-without-origin). There two people had different zeros. Here they have the same zero, for no thread is no thread in every unit, but different ones.

## Making everything equal to one

We look for a law $T = f(l, m, g)$ that is independent of units. One can play with powers until the units fit. The quantity $\sqrt{l/g}$ is multiplied by $\sqrt{\lambda / (\lambda\mu^{-2})} = \mu$ when the units change, just like a time. So $T = \sqrt{l/g}$ would be possible, and also $T = 7\sqrt{l/g}$.

But who says that $f$ is made of powers at all? It might be a sum, or a sine, or a table that nobody can write down. Playing finds *one* law. We want to know *all* of them.

So let us stop playing with the formula, and play with the units. Nobody forces us to use the metre. Take *the thread itself* as the unit of length. Then $l = 1$. Take the bunch of keys as the unit of mass. Then $m = 1$. And what is left is the unit of time.

:::pause
Can the unit of time be chosen so that $g = 1$ too? What is it, for a thread of one metre?
+++
Yes. When the second is replaced by a unit that is $\mu$ times smaller, $g$ is multiplied by $\mu^{-2}$. With $l$ as the unit of length its number was $\frac gl$ before, so take $\mu = \sqrt{g/l}$. The new unit of time is $\frac1\mu = \sqrt{l/g}$ seconds. For one metre this is $\sqrt{1/9.8}$, about $0.32$ seconds.
:::

In these units the law says $T = f(1, 1, 1)$. This is some number, call it $C$. Now comes the point. Another person, with another thread and other keys, on the Moon if you like, does the same with *their* thread and keys. They too get $T = f(1, 1, 1) = C$. It is the same $f$, so it is the same $C$. In its own units every swing takes the same time.

It remains to go back to seconds. The unit of time was $\sqrt{l/g}$ seconds, so in seconds

$$T = C\sqrt{\frac lg} .$$

There is no other law. The mass has dropped out, because no other quantity here knows of the kilogram: one can change the unit of mass, then $m$ changes and nothing else does, so the time cannot listen to $m$. And a thread four times as long has twice the time.

:::atom phys.observers.one-constant | A law without a choice
Let $p_1, \dots, p_m$ be positive quantities whose dimensions are linearly independent, and let them determine another positive quantity $q$ by a law independent of units. Then the dimension of $q$ is a combination of theirs, with coefficients $c_1, \dots, c_m$, and there is one constant $C > 0$ with $q = C\,p_1^{c_1}\cdots p_m^{c_m}$ for all values of $p_1, \dots, p_m$.
:::

Why is the dimension of $q$ a combination of theirs? A change of units that leaves the numbers of all $p_i$ as they are must leave the number of $q$ as it is, since they determine it. So every triple $(\log\lambda, \log\mu, \log\nu)$ that is perpendicular to the dimensions of all $p_i$ is perpendicular to the dimension of $q$ too, and then this lies in their span. Divide $q$ by the product of powers with these coefficients. The quotient does not change with the units, so one can calculate it where all $p_i$ are $1$, and there it is always the same number $C$.

That the dimensions are *independent* is just what we needed to make all the given quantities equal to $1$: it says that a system of linear equations for the logarithms of $\lambda$, $\mu$ and $\nu$ has [a solution for every right side][^rank].

[^rank]: For $p_i$ with the dimension $(a_i, b_i, e_i)$ we want $\lambda^{a_i}\mu^{b_i}\nu^{e_i}p_i = 1$. With $x = \log\lambda$, $y = \log\mu$ and $z = \log\nu$ this is $a_ix + b_iy + e_iz = -\log p_i$. If the rows of such a system are independent, then [so are enough of its columns](/read/dev.lin.rank.rows.thousand-rows), and every right side can be reached.

:::recall guess
This was your guess about the weight and the length.
:::

::drills swings

::live phys-observers/own-units

## The same formula for something else

Let the keys fall instead of swing, from rest at the height $h$. How long do they need until they reach the ground? If the air does not matter and $g$ is the same all the way down, the time can only depend on $h$, on $m$ and on $g$. These have the same dimensions as before, and so

$$t = C'\sqrt{\frac hg} .$$

It is the same formula, though falling and swinging are not the same. Only [the constants differ][^constants]. The argument did not look at the motion at all. It looked at the names of the quantities, and so it cannot tell a swing from a fall.

[^constants]: After the time $t$ the falling keys have the speed $gt$ and the way $\frac12gt^2$ behind them. So $h = \frac12gt^2$, and $C' = \sqrt2$, about $1.41$. For the swing $C$ depends on the width, and it tends to $2\pi$, about $6.28$, as the swings get narrower. That too follows from a law of motion. No change of units can find these numbers.

That is the strength of the method, and its weakness: it is only as good as the list of names.

## What did we forget?

We did not say how far to the side the keys were pulled. Let $\alpha$ be the largest angle between the thread and the vertical. An angle is the quotient of two lengths, the arc and the radius, and so it is a pure number. No change of units can alter it. For each angle the argument gives a constant, but it may be another one for another angle:

$$T = C(\alpha)\sqrt{\frac lg} .$$

Does the angle matter? Units do not know. We shall have to look.

And there is more that we did not mention: the thickness $d$ of the bunch of keys, the density $\varrho$ of the air. If $d$ belongs on the list, then $\frac dl$ is a second pure number, and $C$ may depend on it too. With the density of the air a second quantity knows of the kilogram, and even the mass may matter again. So the following is a trap.

:::atom phys.observers.false-any-formula | Does one fitting formula settle the law?
If some product of powers of the given quantities has the dimension of $q$, then every law independent of units makes $q$ a constant times this product.
:::

:::pause no
Let a law give a length $q$ from two lengths $l$ and $d$. The dimension of $l$ is the right one. Must $q$ be a constant times $l$?
+++
No. For example $q = l + d$ is a law independent of units. Both lengths have the same dimension, so when one of them is made equal to $1$, no freedom is left for the other. The pure number $\frac dl$ remains, and $q = l\,(1 + \frac dl)$.
:::

How many independent pure numbers can one make from a given list? Take logarithms. A list of $n$ quantities becomes a point of $\mathbb R^n$. Changing the units shifts this point, and all the shifts together form [a subspace $W$][^lines]. Its dimension $r$ is the number of independent rows in the table of dimensions. A pure number of the form $x_1^{c_1}\cdots x_n^{c_n}$ has the logarithm $c_1\log x_1 + \cdots + c_n\log x_n$, which does not notice the shifts exactly if $c$ is perpendicular to $W$. So the lists $c$ are [the equations of $W$][^equations]. Choose $n - r$ independent ones. They give $n - r$ pure numbers, and every other pure number, such as $1 + \frac dl$, is a function of these.

[^lines]: ![lines]
  Two lengths $l$ and $d$, drawn by their logarithms. A change of units moves every point along the slanted lines. On each line $\frac dl$ is constant.

[^equations]: A subspace of dimension $r$ in $\mathbb R^n$ is described by [$n - r$ independent equations](/read/dev.lin.dual.annihilator.equations-of-a-subspace), and if two points have the same values in all of them, their difference lies in the subspace. So two lists with the same $n - r$ pure numbers differ only by a change of units. As the equations are independent, their values can be prescribed in any way.

:::atom phys.observers.pi | How many pure numbers a relation is about
Let the dimensions of $n$ quantities span a space of dimension $r$. Then there are $n - r$ pure numbers, products of powers of the quantities, such that every relation independent of units is a relation between these pure numbers, and between nothing else. They can take any positive values, independently of each other.
:::

This is usually called [Buckingham's theorem][^buckingham]. For the swing with $T$, $l$, $g$, $m$ and $d$ there are $5 - 3 = 2$ of them, for instance $T\sqrt{g/l}$ and $\frac dl$. If the angle is always the same, an experiment has to find out only one function of one number, $\frac dl$. Without the theorem it would have to vary four quantities.

[^buckingham]: *Reported.* Edgar Buckingham gave it this form in 1914, in the paper [*On physically similar systems*](https://doi.org/10.1103/PhysRev.4.345). The way of thinking is older.

::drills names

## Ask the thread

Now we need the thread. You can find out four things with it: whether the mass really does not matter, whether four times the length takes twice the time, what $C$ is for a small angle, and whether the angle matters.

*What you need.* A thin thread of more than a metre, something small and heavy, a hook or a door frame, a tape measure and the stopwatch of a phone. Measure $l$ from the hook to the middle of the weight. Use the same small angle each time: pull the weight aside by the same part of the length, and by less than a hand's breadth for each half metre of thread.

*What to do.* Let it swing a few times. Start the clock at the lowest point, count *ten* full swings, and stop. Do this for at least three lengths, the longest about four times the shortest.

:::pause
Why ten swings and not one? Starting and stopping together are wrong by perhaps two tenths of a second.
+++
The error is the same whether you wait for one swing or for ten. After ten swings it is spread over ten. So the time of one swing is wrong by about $0.02$ seconds instead of $0.2$. For a swing of two seconds this is one part in a hundred instead of one in ten. For a short thread, with a swing of one second, it is two in a hundred.
:::

Enter what you have found. The picture shows the logarithms of the lengths and times. If $T$ is a constant times a power of $l$, your points lie on a line, and the power is its slope. If the angle and $g$ are the same each time and nothing else matters, units promise the slope $\frac12$.

::live swings

:::note
*What the slope can tell.* A slope near $\frac12$ does not prove the law. But compare only the shortest and the longest thread, at the same place. Let the longest be exactly four times as long, and the two times be wrong by at most one part in a hundred. Then a slope of $0.6$ between these two points would show that something was forgotten, that the angle was not the same, or that the lengths were measured to the wrong point.
:::

:::note
*Where $2\pi$ comes from.* Units cannot tell. One needs a law of motion, and that is an assumption about the world: the weight is a point that is let go at rest and keeps its distance $l$ from the hook, nothing brakes it, and only the part $g\sin\theta$ of the pull acts along the arc, where $\theta$ is the angle to the vertical. So $l\,\theta'' = -g\sin\theta$. For small angles $\sin\theta$ is nearly $\theta$, and $l\,\theta'' = -g\,\theta$ has the solution $\theta = \alpha\cos\bigl(\sqrt{g/l}\;t\bigr)$, which repeats after the time $2\pi\sqrt{l/g}$. The small difference between $\sin\theta$ and $\theta$ [does not spoil this](/atom/ana.rates.small-swings): $C(\alpha)$ tends to $2\pi$ as $\alpha$ tends to $0$. And for each width below $180$ degrees this law gives [an exact formula](/atom/x.ana.elliptic.pendulum). A light thread keeps the distance for widths up to $90$ degrees. For wider swings it would go slack, and one has to think of a light rod.
:::

For small swings $C$ is nearly $2\pi$. So each measurement gives an estimate: $g$ is about $4\pi^2\frac l{T^2}$. You have weighed the pull of the Earth with a bunch of keys. An error of one part in a hundred in $T$ makes about two parts in a hundred in $g$, because $T$ is squared.

Then take twice the weight, with the same length and the same angle. And at last pull the thread aside until it is nearly level, and count again. This time you should find [a difference][^wide]. (Tie the keys firmly for this, let them swing through the door and not towards its posts, and keep faces and glass out of the way.)

[^wide]: ![wide]
  *Calculated from the law of motion with [the exact formula](/atom/x.ana.elliptic.pendulum), not measured.* The time of a wide swing, divided by that of a very narrow one. At $30$ degrees the swing takes less than two parts in a hundred longer, at $90$ degrees about $18$. In air a wide swing soon gets narrower, and this makes the difference over ten swings smaller.

## Look at the extremes

A formula like this can be tested in the head. Let $g$ become smaller and smaller, as it would far from the Earth. Then $\sqrt{l/g}$ grows beyond all bounds: without a pull the keys never come back. Let the thread become very short, and the swings become very fast. Both are as they should be. If someone had offered $T = C\sqrt{g/l}$, this would have been enough to refuse it.

::drills lists

::live phys-observers/own-product

:::write whole-proof proof | Two quantities, with nothing in front of you
Let a positive quantity $q$ be determined by a length $l > 0$ and a time $t > 0$ through a law $q = f(l, t)$ that is independent of units, and let $q$ have the dimension of a speed. Prove that $q = C\,\frac lt$ with one constant $C$ for all $l$ and $t$. Where does the proof fail if $q$ is determined by *two* lengths and a time?
+++ hint
What does independence of units say, written with $\lambda$ and $\mu$?
+++ hint
Choose $\lambda$ and $\mu$ so that the right side has nothing left to depend on.
+++
Independence says $f(\lambda l, \mu t) = \lambda\mu^{-1}f(l, t)$ for all positive $\lambda$ and $\mu$. Take $\lambda = \frac1l$ and $\mu = \frac1t$. Then $f(1, 1) = \frac tl\,f(l, t)$, so $f(l, t) = C\,\frac lt$ with $C = f(1, 1)$.

With two lengths $l$ and $d$ there is only one unit of length. If it makes $l$ equal to $1$, the other length has the number $\frac dl$, and nothing is left to choose. We get $f(l, d, t) = \frac lt\,f(1, \frac dl, 1)$. The last factor may be any function of the pure number $\frac dl$.
:::

## What this rests on

A theorem rests on its hypotheses. A statement about keys rests on more, and it is honest to keep the accounts.

| | |
|---|---|
| **Assumed** | The time is determined by $l$, $m$, $g$ and the angle, and by nothing else that matters. The law holds in all units. |
| **Follows** | $T = C(\alpha)\sqrt{l/g}$. The mass has no influence. |
| **Measured** | That $g$ is the same for all falling things, about $9.8$ metres per second, per second. What your own keys did. |
| **Follows from a law of motion** | $C(\alpha)$ tends to $2\pi$ for narrow swings, and it is about $18$ parts in a hundred larger at $90$ degrees. |
| **Ends where** | something else matters: a thick bunch of keys on a short thread, a feather in air, a heavy rope instead of a thread. |

Suppose the keys had disobeyed: with the same angle and the same $g$ the time does not grow like $\sqrt l$, or it changes with the mass. The theorem would not have been wrong. Either the measurement was, or something assumed was, most likely the list, and this too is worth knowing. A constant other than $2\pi$ would be another matter, for units promise no constant.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a formula holds only in one system of units, something hides in its numbers.
- Before you calculate, ask what the answer can depend on, and count the units.
- Use the freedom you have to make things equal to $1$. What no change of units can alter is what the question is about.
- If one of the given quantities is the only one that knows of a unit, and what you ask for does not know of it either, it has no influence.
- Units find a law up to a constant, or up to a function of the pure numbers. They never find this constant or this function.
- Test a formula at the extremes, where you know the answer.
:::

## Problems

:::write waves short | Waves at sea
Far out at sea the speed $v$ of the crest of a wave is determined by its wavelength $L$, by $g$ and perhaps by the density $\varrho$ of the water, a mass for each volume. What can you say about $v$? Which waves reach the coast first after a distant storm, the long or the short ones? Near the coast the depth $h$ of the water matters too. What can you say now?
+++ hint
Which of the quantities know of the kilogram?
+++
The dimensions of $L$, $g$ and $\varrho$ are $(1,0,0)$, $(1,-2,0)$ and $(-3,0,1)$, and they are independent. A speed is $(1,-1,0) = \tfrac12(1,0,0) + \tfrac12(1,-2,0)$. So $v = C\sqrt{gL}$, and the density has no influence. The crests of waves four times as long are twice as fast. A whole group of waves does not travel as fast as its crests. But if its speed too is determined by $L$, $g$ and $\varrho$, then it is $C'\sqrt{gL}$ with another constant, and so the long swell arrives first.

With the depth there is the pure number $\frac hL$, and $v = C\bigl(\tfrac hL\bigr)\sqrt{gL}$ with some function $C$. Units cannot tell which function. (If the water is so shallow that the wavelength no longer matters, then only $g$ and $h$ are left, and $v = C\sqrt{gh}$.)
:::

:::write pythagoras proof | A famous theorem from units
The area $F$ of a right-angled triangle is determined by its hypotenuse $c$ and one of its acute angles $\alpha$. What form must the law have? Now draw the height onto the hypotenuse. It cuts the triangle into two smaller ones. Use your law for all three.
+++ hint
$F = c^2\,A(\alpha)$ for some function $A$. Which angles do the two small triangles have, and which hypotenuses?
+++
Lengths are the only quantities with a unit here, an area has the dimension $(2,0,0)$, and the angle is a pure number. So for each angle $F = A(\alpha)\,c^2$ with a positive number $A(\alpha)$.

Let $a$ and $b$ be the other two sides. The height cuts the triangle into [two right-angled triangles][^cut] with the hypotenuses $a$ and $b$. Each of them shares an acute angle with the large triangle, and the two acute angles of a right-angled triangle add up to a right angle. So both have the acute angle $\alpha$ too. Their areas add up to the area of the large one:
$$A(\alpha)\,a^2 + A(\alpha)\,b^2 = A(\alpha)\,c^2 .$$
Since $A(\alpha) > 0$, we get $a^2 + b^2 = c^2$.

What was used? That lengths have no natural unit: a triangle can be enlarged without changing its angles. On a sphere this is false, and there the theorem is false too.
:::

[^cut]: ![cut]
  All three triangles have the angle $\alpha$, and the areas of the two small ones add up to that of the large one.

::problem x.phys.observers.planets
