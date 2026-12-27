---
id: dev.set.numbers.laws.same-step
title: Why is m + n = n + m?
status: draft
commission: the reading "arithmetic" of the inquiry "numbers" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.numbers.laws.same-step/checks/
mathematics: dev.set.numbers.laws.same-step/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Three bags with five apples each, or five bags with three apples each: it is the same number of apples. Everybody knows it, and hardly anybody finds it strange. Three steps and then five steps lead as far as five steps and then three.

But $2^5 = 32$ and $5^2 = 25$.

A sum is a repeated step, a product is a repeated sum, and a power is a repeated product. Twice one may exchange the two numbers, and the third time one may not.

:::write guess line
Why does the rule stop? Guess in one line what sums and products have, and powers have not.
:::

To find out, we must look at something that one has known since childhood as if one saw it for the first time. We shall know only what comes next.

## Standing and walking

The natural numbers are [a first number $0$ and a next number $s(n)$][^numbers] for each $n$, and nothing else is given. How does one add?

[^numbers]: No number has $0$ as its next one, different numbers have different next ones, and a set that contains $0$, and with each number the next one, contains all. It follows that [one may define maps by "and so on"](/read/dev.set.numbers.recursion.postman).

:::atom set.numbers.arithmetic | Sum, product and order
Let $m$ be a natural number. The maps $n \mapsto m + n$ and $n \mapsto m \cdot n$ are defined by a first value and a rule for the next one:

$$\begin{aligned} m + 0 &= m , & \quad m + s(n) &= s(m + n) , \\ m \cdot 0 &= 0 , & m \cdot s(n) &= m \cdot n + m . \end{aligned}$$

One writes $1$ for $s(0)$. Then $m + 1 = s(m)$.

One writes $m \le n$ if there is a natural number $k$ with $m + k = n$, and $m < n$ if besides $m \ne n$.
:::

So $m + n$ means: *[stand at $m$ and walk $n$ steps][^walk].* The two numbers have different parts to play. One is a place and the other is a journey. And $m \cdot n$ means: begin with nothing, and put down a bag with $m$ apples, $n$ times.

[^walk]: ![walk]
  Above: stand at $3$ and walk $5$ steps. Below: stand at $5$ and walk $3$ steps.

:::pause
Let $2 = s(1)$, $3 = s(2)$ and $4 = s(3)$. Prove that $2 + 2 = 4$, and write down for each equality why it holds.
+++
$$\begin{aligned} 2 + 2 &= 2 + s(1) = s(2 + 1) \\ &= s(2 + s(0)) = s(s(2 + 0)) \\ &= s(s(2)) = s(3) = 4 . \end{aligned}$$

Each step is one of the names, or one of the two lines about sums. This is not meant to make us more certain that two and two are four. It shows that nothing else is needed.
:::

Now $m + n = n + m$ is no longer a matter of course. It says that somebody who starts at $3$ and walks $5$ steps meets somebody who starts at $5$ and walks $3$. Why should they?

## The same beginning, the same step

We have one tool, and it is a sharp one. An instruction such as "begin with $c$, and then always do $g$" is carried out by [exactly one map][^one]. So whenever two maps carry out the same instruction, they are the same map.

[^one]: This is the half of the recursion theorem that is easily overlooked. *There is* a map with the first value $c$ and the rule $g$. And there is *only one*.

> **Same beginning, same step: same map.** To show that $f(n) = h(n)$ for all $n$, show that $f(0) = h(0)$, and that $f$ and $h$ get from each value to the next by the same rule.

This is induction, put into a handy form. Let us try it on brackets: $(k + m) + n = k + (m + n)$. Fix $k$ and $m$, and let $n$ run. On the left we begin with $(k + m) + 0 = k + m$, and each further $n$ is one step on. On the right we begin with $k + (m + 0) = k + m$. And as $n$ goes on, $m + n$ goes one step on, and so does $k + (m + n)$. Same beginning, same step.

Now to the two walkers. Fix $m$ and let $n$ run. The left side $m + n$ begins with $m$ and goes one step on each time, by definition. What does the right side do?

$$n + m : \qquad 0 + m , \quad 1 + m , \quad 2 + m , \quad \dots$$

We should like it to begin with $m$ and to go one step on each time. These are two small claims, and neither is in the definition, for here the number that *stands* is changed, and not the one that walks.

:::pause
Show that $0 + n = n$ for all $n$.
+++
Let $n$ run. The left side begins with $0 + 0 = 0$ and goes one step on each time. The right side begins with $0$ and goes one step on each time. Same beginning, same step.

This looks like a joke, but it is not the definition: $n + 0 = n$ was given, and $0 + n = n$ was not.
:::

The second claim is $s(n) + m = s(n + m)$: *whoever stands one step further on arrives one step further on*. Fix $n$ and let $m$ run. Both sides begin with $s(n)$. Each time $m$ goes on, the left side goes one step on. On the right $n + m$ goes one step on, and so does the number after it. Same beginning, same step.

So the right side $n + m$ begins with $m$, and goes one step on whenever $n$ does. The left side $m + n$ does the same. $\blacksquare$

There is quite another way to see it. Put [$m$ dark and $n$ light points in a row][^row], and walk round to the other side of the table.

[^row]: ![row]
  Above: counted from the left. Below: counted from the right. From this side one sees $3$ dark points and then $5$ light ones. Whoever sits opposite sees $5$ light ones first.

::proofs steps-matching

The second way is quicker, and it says what one *sees*. But it uses that a row has the same number of points from whichever end one counts, and [this must be proved too][^count]. The first proof can be seen in the row as well. The claim $s(n) + m = s(n + m)$ says that the last of the first $s(n)$ points may be put behind the $m$ others. If one does this with one point after another, the two groups have changed places.

[^count]: That a finite collection has only one number, however one counts it, is the beginning of [counting by matching](/read/dev.comb.tally.rules.same-number).

::drills sums

## Bags of apples

The same tool gives the laws for products. In a picture [$m \cdot n$ is a rectangle][^rect]: $n$ columns with $m$ points each.

[^rect]: ![rect]
  $3 \cdot 5$: five columns with three points each. One may also see three rows with five. On the right the columns are divided into $2$ and $3$.

The law about brackets and sums is $k \cdot (m + n) = k \cdot m + k \cdot n$. Fix $k$ and $m$ and let $n$ run. Both sides begin with $k \cdot m$. If $n$ goes on, the left side gets one more bag, $+ k$. So does the right side, if one moves a bracket in the sum. Same beginning, same step.

:::pause
For $m \cdot n = n \cdot m$ one needs again to know how the right side behaves if $n$ runs. Which two small claims are these? Guess them from the sums.
+++
$0 \cdot m = 0$ and $s(n) \cdot m = n \cdot m + m$. In the first, one puts down empty bags: it begins with $0$, and each step adds $0$. The second says: if there is one more apple in each of $m$ bags, there are $m$ more apples.

The second is proved with $m$ running. Both sides begin with $0$. On the left each step adds $s(n)$. On the right it adds $n$ in the first part and $1$ in the second, together $n + 1$. Here one uses that in sums the order and the brackets do not matter.

Now $m \cdot n$ and $n \cdot m$ both begin with $0$, and both get $m$ more whenever $n$ goes on.
:::

The laws of school arithmetic for sums and products come out in this manner. Nothing is used but the two lines for the sum, the two lines for the product, and the postulates. We have shown some of them, and the others are of the same kind.

:::atom set.numbers.laws | The laws of arithmetic
For all natural numbers $k, m, n$ the following hold.

- $(k + m) + n = k + (m + n)$, and $m + n = n + m$. If $m + k = n + k$, then $m = n$. If $m + n = 0$, then $m = n = 0$.
- $(k \cdot m) \cdot n = k \cdot (m \cdot n)$, and $m \cdot n = n \cdot m$, and $m \cdot 1 = m$, and $k \cdot (m + n) = k \cdot m + k \cdot n$. If $m \cdot n = 0$, then $m = 0$ or $n = 0$.
- $m \le n$ or $n \le m$. If both hold, then $m = n$. If $k \le m$ and $m \le n$, then $k \le n$.
- If $m < n$, then $m + k < n + k$, and if besides $k \ne 0$, then $m \cdot k < n \cdot k$. And $m < n$ holds exactly if $m + 1 \le n$.
:::

The laws that are equalities follow from our principle. For some of the others one also needs that different numbers have different next ones, or that $0$ is no next number. If $m + s(k) = n + s(k)$, then the numbers $m + k$ and $n + k$ have the same next number, so they are equal, and one can go down with $k$ until $m = n$ is left. The last line says that *nothing lies between a number and the next*. For fractions this is false.

:::pause
Let $m$ and $n$ be natural numbers. Why is $m \le n$ or $n \le m$? Let $m$ stand still, and let $n$ walk on from $0$. What can change at a step?
+++
Fix $m$ and let $n$ run. For $n = 0$ we have $0 \le m$, because $0 + m = m$.

Suppose that it is true for $n$. If $m \le n$, then $m \le s(n)$ as well, for $m + k = n$ gives $m + s(k) = s(n)$. If $n \le m$, then $n + k = m$ for some $k$. For $k = 0$ we have $m = n$, and so $m \le s(n)$. If $k$ is not $0$, it is a next number, $k = s(j)$. Then $s(n) + j = n + s(j) = m$, so $s(n) \le m$.
:::

::drills products

## Where it stops

Powers are made in the same way: $m^0 = 1$ and $m^{s(n)} = m^n \cdot m$. Wherever a product has $+$, there is now a $\cdot$, and instead of $0$ one begins with $1$. It is tempting to think that the proofs go over too.

:::atom set.numbers.false-powers | The same again?
For all natural numbers $k, m, n$ one has $m^n = n^m$ and $(k^m)^n = k^{(m^n)}$.
:::

Both are false: $2^5 \ne 5^2$, and $(2^1)^2 = 4$, but $2^{(1^2)} = 2$. But *where* does the proof of the first break? Fix $m$, let $n$ run, and look at the two sides.

- $m^n$ begins with $1$, and each step multiplies by $m$.
- $n^m$ begins with $0^m$. This is $0$, unless $m = 0$. So for $m \ne 0$ even the beginning is not the same. And from $n^m$ to $(n + 1)^m$ there is no rule as simple as "multiply by $m$".

For products the second list was saved by a small miracle: *if there is one more apple in each of $m$ bags, there are $m$ more apples.* For powers it does not happen.

:::pause
Which laws *do* go over? Look at $k^{m + n}$ and let $n$ run. With what does it begin, and what is its step?
+++
It begins with $k^m$, and each step multiplies by $k$. The map $n \mapsto k^m \cdot k^n$ also begins with $k^m$ and also multiplies by $k$ at each step. So

$$k^{m + n} = k^m \cdot k^n .$$

In the same way $k^{m \cdot n}$ begins with $1$, and each step multiplies it by $k^m$. So does $(k^m)^n$. So $(k^m)^n = k^{m \cdot n}$. This is the true law in place of the second false one.
:::

A sum in the exponent becomes a product, and a product becomes a power. There is a picture for powers too, though it is no rectangle. If $M$ has $m$ elements and $K$ has $k$, then $k^m$ is [the number of maps from $M$ to $K$](/read/dev.set.maps.by-parts.known-in-pieces). In $M \to K$ the two sets have quite different parts to play, and nobody expects that they can be exchanged. It is the sum and the product that are special.

::drills powers

## Why, then?

We have a proof that $m + n = n + m$. Has it told us *why*? Let us leave the numbers for a moment and look at things that can be done again and again: a turn of a cube, a shuffle of cards, any map $g$ from a set to itself. Let $g^n$ mean "do $g$, $n$ times one after the other". So $g^0$ changes nothing, and $g^{n + 1} = g^n \circ g$.

The proof of $k^{m + n} = k^m \cdot k^n$ used of the product only that brackets may be moved, and that $1$ changes nothing. So it holds here too, with the same words:

$$g^{m + n} = g^m \circ g^n .$$

:::aloud
$g^n$ | g to the n
$g^m \circ g^n$ | g to the m, after g to the n
:::

And here is something even simpler. *One $g$ can pass any number of others*: $g \circ g^n = g^n \circ g$. For both sides begin with $g$, and each step adds one more $g$ at the end. So several can pass too, one at a time:

$$g^m \circ g^n = g^n \circ g^m .$$

*Repetitions of the same thing never get into each other's way.* Nothing about sums was needed for this.

:::pause
Two different things may well get into each other's way. Let $a$ mean "put on your socks" and $b$ "put on your shoes". Is $a \circ b = b \circ a$? And why does the argument above say nothing about it?
+++
They are not equal. In one order the socks end up over the shoes. The argument is about $g^m$ and $g^n$, repetitions of *one* thing. Neither of $a$ and $b$ is a repetition of the other, nor are they both repetitions of a third.
:::

::live set-numbers/shuffles

Now go back to the numbers. All we know is what comes next, so take for $g$ the one step $s$. To get to $m + n$, go $m$ steps from $0$ and then $n$ steps more. To get to $n + m$, go $n$ steps first. So $m + n = n + m$ says that $m$ steps and $n$ steps can be exchanged, and they can, because **all steps are the same step**. The small claim $s(n) + m = s(n + m)$ was just this: one step can pass $m$ others. It is no law about apples. It is what is left when one thing is repeated and nothing else is done.

In the product $m \cdot n$ both numbers still count repetitions of this step. "One more apple" is done $m$ times, and all this is done $n$ times. In a power only the exponent counts. The step is "multiply by $m$", and this is not some fixed step done $m$ times. For "multiply by $1$" would be that fixed step done once. But it changes nothing, and nothing, done twice, is not "multiply by $2$". So the two numbers have different parts to play, in the power itself and not only in its definition.

:::recall guess
In sums and products both numbers count repetitions of one and the same step. In a power only the exponent counts.
:::

:::write whole-proof proof | Two walkers, with nothing in front of you
Let sums be defined by $m + 0 = m$ and $m + s(n) = s(m + n)$. Prove that $m + n = n + m$ for all natural numbers $m$ and $n$.
+++ hint
Fix $m$ and let $n$ run. What do you have to know about $0 + m$, and about $s(n) + m$?
+++
*First,* $0 + n = n$ for all $n$. For $n = 0$ this is the definition. If $0 + n = n$, then $0 + s(n) = s(0 + n) = s(n)$.

*Second,* $s(n) + m = s(n + m)$ for all $n$ and $m$. We use induction on $m$. For $m = 0$ both sides are $s(n)$. If it holds for $m$, then $s(n) + s(m) = s(s(n) + m) = s(s(n + m)) = s(n + s(m))$.

*Now the law.* We use induction on $n$. For $n = 0$ it says $m = 0 + m$, and this is the first claim. If $m + n = n + m$, then $m + s(n) = s(m + n) = s(n + m) = s(n) + m$ by the second claim.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that two maps on the natural numbers are equal, compare the beginning and the step.
- Let the second number run, since the definition is about it. If on one side the first number runs, one needs a small claim about it.
- If a pattern seems to go on, test the beginning first.
- $k^{m + n} = k^m \cdot k^n$ needs only that brackets may be moved, and that $1$ changes nothing. So it holds for everything that can be repeated.
- Repetitions of one thing can be exchanged. Two different things cannot always be.
:::

## Problems

:::write two-things proof | Two shuffles
Let $a$ and $b$ be maps from a set $X$ to itself.

1. Suppose that $a \circ b = b \circ a$. Show that $(a \circ b)^n = a^n \circ b^n$ for all $n$.
2. Let $X = \lbrace 1, 2, 3 \rbrace$, let $a$ exchange $1$ and $2$, and let $b$ exchange $2$ and $3$. Show that $(a \circ b)^2 \ne a^2 \circ b^2$.
3. Which law of powers of natural numbers have you proved in the first part? Which property of the numbers does it use that $k^{m + n} = k^m \cdot k^n$ does not use?
+++ hint
For the first part you need first that $b^n \circ a = a \circ b^n$.
+++
1. First, $b^n \circ a = a \circ b^n$ for all $n$. For $n = 0$ both sides are $a$. If it holds for $n$, then $b^{n + 1} \circ a = b^n \circ b \circ a = b^n \circ a \circ b = a \circ b^n \circ b = a \circ b^{n + 1}$.

   Now the claim. For $n = 0$ both sides change nothing. If it holds for $n$, then
   $$\begin{aligned} (a \circ b)^{n + 1} &= a^n \circ b^n \circ a \circ b \\ &= a^n \circ a \circ b^n \circ b = a^{n + 1} \circ b^{n + 1} . \end{aligned}$$

2. Here $a^2$ and $b^2$ change nothing, so $a^2 \circ b^2$ changes nothing. But $a \circ b$ sends $1$ to $2$, since $b$ leaves $1$ where it is. And it sends $2$ to $3$. So $(a \circ b)^2$ sends $1$ to $3$.

3. It is $(k \cdot l)^n = k^n \cdot l^n$. Let $a$ and $b$ be "multiply by $k$" and "multiply by $l$". Then $a^n$ is "multiply by $k^n$", and so on. Apply both sides to $1$. The law uses that $k \cdot l = l \cdot k$, while the other one uses only that brackets may be moved and that $1$ changes nothing.
:::

:::write once-only proof | The only exception
We have $2^4 = 4^2$. Show that there are no other natural numbers $m < n$ with $m^n = n^m$. You may use the laws of powers, and that $a < b$ implies $a^k < b^k$ for $k \ge 1$.

1. Show by induction that $n^{n + 1} > (n + 1)^n$ for $n \ge 3$.
2. Conclude that $m^n > n^m$ for $3 \le m < n$.
3. Deal with $m = 0$, $m = 1$ and $m = 2$.
+++ hint
For the step in the first part compare $(n + 1)^2$ with $n \cdot (n + 2)$, and take both to the power $n + 1$.
+++ hint
In the second part let $n$ run. To compare $m^{n + 1}$ with $(n + 1)^m$, compare their $n$-th powers.
+++
1. For $n = 3$ it says $81 > 64$. Let it hold for $n$. We have $(n + 1)^2 = n (n + 2) + 1 > n (n + 2)$, and so
   $$\begin{aligned} (n + 1)^{n + 2} \cdot (n + 1)^n &= \bigl( (n + 1)^2 \bigr)^{n + 1} \\ &> n^{n + 1} \cdot (n + 2)^{n + 1} \\ &> (n + 1)^n \cdot (n + 2)^{n + 1} . \end{aligned}$$

   So $(n + 1)^{n + 2} > (n + 2)^{n + 1}$, since otherwise the product with $(n + 1)^n$ would not be larger.

2. For $n = m + 1$ this is the first part. Let $m^n > n^m$. Then
   $$\begin{aligned} (m^{n + 1})^n &= (m^n)^{n + 1} > (n^m)^{n + 1} \\ &= (n^{n + 1})^m > \bigl( (n + 1)^n \bigr)^m \\ &= \bigl( (n + 1)^m \bigr)^n . \end{aligned}$$

   So $m^{n + 1} > (n + 1)^m$, since otherwise the $n$-th power would not be larger.

3. For $m = 0 < n$ we have $0^n = 0$ and $n^0 = 1$. For $m = 1 < n$ we have $1^n = 1$ and $n^1 = n$. For $m = 2$ and $n = 3$ we have $8 \ne 9$, and for $n = 4$ we have equality. For $n \ge 5$ we have $2^n > n^2$: this is $32 > 25$ for $n = 5$, and the step from $n$ to $n + 1$ is the one of the second part, with $m = 2$.
:::
