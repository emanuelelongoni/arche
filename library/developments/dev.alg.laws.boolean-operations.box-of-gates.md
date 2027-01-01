---
id: dev.alg.laws.boolean-operations.box-of-gates
title: Which operations can be composed from given ones?
status: draft
commission: the reading "compose-from-few" of the inquiry "laws" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.laws.boolean-operations.box-of-gates/checks/
mathematics: dev.alg.laws.boolean-operations.box-of-gates/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A box is full of small parts. Each part has two wires that lead in and one that leads out, and on a wire there is either current or none. Half of the parts are "and" gates: there is current at the end if there is current on both wires. The others are "or" gates: there is current at the end if there is current on at least one.

You may take as many as you like, and connect the end of one with the beginnings of others. But no wire may lead back in a circle, and every wire that leads into a gate or to the lamp must come from a switch or from a gate. Build a machine with one switch that lights a lamp when the switch is *off*.

You can try for years.

:::write guess line
Do you see why it is impossible? Look for something that every machine built from "and" and "or" has, and that this one has not. One line.
:::

## What all machines have in common

Write $1$ for current and $0$ for none. Then "and" is the smaller of two numbers, $x \wedge y$, and "or" is the larger, $x \vee y$.

Imagine any machine from this box, however large. Now turn on one more switch. At the first gates nothing can go out by this: the smaller of two numbers does not fall if one of them rises, and neither does the larger. So nothing goes out at the next gates, and so on to the lamp. *Whoever turns on a switch never turns off the lamp.*

But the machine that we want has to do just this. So nobody can build it.

:::pause
Is this all? Find a second thing that all these machines have in common.
+++
If all switches are off, the lamp is off. If all switches are on, the lamp is on. So one cannot build a lamp that always burns, and none that never does.
:::

Notice how the proof works. We did not go through all the machines. We found a property that the parts have and that is not lost when parts are connected.

## Composing

What is a machine? It is a [term][^terms]. The switches are the variables, the gates are the *keys*, that is, the operations, and the lamp shows the value.

[^terms]: A *term* is a written expression in variables and keys. It gets a value as soon as the variables have values. [More about terms](/read/dev.alg.laws.unique-reading.open-places). In a machine the end of one gate may lead to several others. In the term this part is then written several times.

:::atom alg.laws.clone | Term operations
Let $A$ be an algebra and $n \ge 1$. A term $t$ in the variables $x_1, \dots, x_n$ gives an operation on $A$ with $n$ places: put in $n$ elements, and take the value. Such operations are called *term operations* of $A$.

They contain the *projections* $(x_1, \dots, x_n) \mapsto x_i$, and if one puts term operations into a term operation, the result is again one.
:::

A set of operations on one set that contains all projections and all that can be composed from its members is called a *clone*. So the term operations of an algebra form a clone. Which operations belong to it is a question that one can ask for any keys on any set.

::drills respect

::live alg-laws/own-wish

## One gate is enough

Let us add a third kind of gate, "not", which turns $x$ into $1 - x$. And let there be at least one switch. What can we build now? *Everything.*

Take any wish. It says for each position of the $n$ switches whether the lamp shall burn. Take one position at which it shall burn, say on, off, on. The machine

$$x_1 \wedge (\text{not } x_2) \wedge x_3$$

burns [at this position and at no other][^one]. Build such a machine for each position at which the lamp shall burn, and connect them all with "or".

[^one]: ![one]
  Three switches have eight positions. Here $101$ means on, off, on. A line joins two positions that differ in one switch. The machine burns only at the dark corner. A wish is a set of corners.

:::pause
One case is missing. Which, and what do you do?
+++
If the lamp shall never burn, there is no such position, and nothing to connect. Then $x_1 \wedge (\text{not } x_1)$ will do.
:::

::live alg-laws/own-wish show=all

And now throw all these gates away and take only one new kind, "not both", $x \mid y = 1 - xy$. It gives

:::aloud
$x\mid y$ | x stroke y
:::

$$\begin{aligned} x \mid x &= \text{not } x , \\ \text{not } (x \mid y) &= x \wedge y , \\ (\text{not } x) \mid (\text{not } y) &= x \vee y . \end{aligned}$$

:::atom alg.laws.boolean-operations | What can be computed with zero and one
Let $n \ge 1$. Every map from $\{0, 1\}^n$ to $\{0, 1\}$ is a term operation for the one key $x \mid y = 1 - xy$.

The term operations for $\wedge$ and $\vee$ are exactly the maps that are not constant and respect the order: if no switch is turned off, the lamp does not go out.
:::

So whatever can be calculated from a fixed number of switches can be calculated with a single kind of gate.

The second half says more than we have shown. We know that machines from "and" and "or" never turn off the lamp when a switch is turned on, and that they are not constant. It says that *nothing else* stands in the way.

:::pause
Prove it. Let $f$ respect the order, and let it not be constant. For a position $u$ at which the lamp shall burn, take the "and" of all switches that are on in $u$, and leave out the others.
+++
Since $f$ respects the order and is not constant, it is $0$ if all switches are off. So in each $u$ with $f(u) = 1$ at least one switch is on, and the machine for $u$ makes sense. It burns at all positions in which the switches of $u$ are on, and perhaps others. There $f$ is $1$ as well, because $f$ respects the order. Connect the machines for all such $u$ with "or". There is at least one, since $f$ is not constant. The result burns whenever $f$ is $1$, and never when $f$ is $0$.
:::

[For example][^cube] let there be three switches, and let the lamp burn exactly if at least two are on. At four positions it burns. The machine for "all three" is not needed, since the others burn there already. What remains is $(x \wedge y) \vee (y \wedge z) \vee (z \wedge x)$, [the majority](/read/dev.alg.structures.distributive.eight-cases).

[^cube]: ![cube]
  The eight positions of three switches, each one above those with fewer switches on. Dark: the majority is on. From a dark point every way up stays dark.

::drills gates

## The machines form an algebra

How many different machines with two switches can one build from "and" and "or"? Two terms may look different and do the same, as $x$ and $x \vee (x \wedge y)$. Up to this there are four: $x$, $y$, $x \wedge y$ and $x \vee y$. Whatever two of these you connect, the result is one of the four.

Where have we seen this before? They form a [free algebra](/read/dev.alg.laws.free-unique.nothing-equal-without-reason) on two generators, for all the laws that hold in $\{0, 1\}$ with $\wedge$ and $\vee$. These are the laws of distributive lattices. And this is no accident.

Let $A$ be any algebra. All maps from $A^n$ to $A$ form an algebra: one calculates with their values. It is a product of copies of $A$, one for each element of $A^n$. Begin with the $n$ projections and press the keys. What one reaches are the term operations.

:::atom alg.laws.term-operations | Term operations form a free algebra
The term operations of $A$ with $n$ places are the subalgebra of all maps $A^n \to A$ that is generated by the $n$ projections. It is free on $n$ generators, with the projections in the place of $x_1, \dots, x_n$, in the class of all algebras that satisfy every law of $A$.

If $A$ is finite with $c$ elements, this free algebra has at most $c^{(c^n)}$ elements. So every algebra that satisfies all laws of $A$ and is generated by $n$ elements is finite too, with at most so many elements.
:::

:::pause
Why can the projections be sent anywhere? Let $B$ satisfy all laws of $A$, and let $b_1, \dots, b_n$ be elements of $B$. Where must the operation of a term $t$ go, and what has to be checked?
+++
It must go to $t(b_1, \dots, b_n)$. But the same operation may come from two different terms $t$ and $t'$. That they give the same operation on $A$ says that $t \approx t'$ is a law of $A$. Then it is a law of $B$ too, and $t(b_1, \dots, b_n) = t'(b_1, \dots, b_n)$. So it makes sense. And it respects the keys, since a key applied to terms gives a term, whose value is the key applied to the values.
:::

The last statement is worth a moment. Somebody has an algebra that you have never seen. You learn only that it satisfies every law of a finite algebra $A$ and that five elements generate it. Then you know that it is finite, and how large it can be at most.

::drills count

## Two sides

:::recall guess
Compare your guess with what we have used: the order, and the two constant positions.
:::

We have seen two ways to describe the same operations. One lists the parts from which they are built. The other names what they respect: the order, or some other relation between elements. To show that something *can* be built, build it. To show that it *cannot*, name something that all machines respect and that this one does not. For "and" and "or" the two descriptions meet: what respects the order, and all-off and all-on, can be built. That on a finite set the two sides always meet, if one looks at everything that is respected, is [a theorem of its own](/atom/alg.closure.pol-inv).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The operations that can be composed from given ones are the term operations.
- To show that something cannot be composed, find a property that the given operations and the projections have, that composing does not destroy, and that this one does not have.
- Every map from $\{0, 1\}^n$ to $\{0, 1\}$ with $n \ge 1$ can be composed from "not both". Take one machine for each position at which the lamp shall burn, and connect them with "or". If it shall never burn, take $x_1 \wedge (\text{not } x_1)$.
- "And" and "or" give exactly the maps that respect the order and are not constant.
- The term operations with $n$ places are the free algebra on $n$ generators for the laws of $A$. For a finite $A$ it is finite.
:::

## Problems

:::write two-nots proof | Three "nots" from two
You have as many "and" and "or" gates as you like, but only *two* "not" gates. There are three switches $x$, $y$, $z$. Build a machine with three lamps, of which the first burns exactly when $x$ is off, the second exactly when $y$ is off, and the third exactly when $z$ is off.
+++ hint
Use the first "not" for the question whether at most one switch is on.
+++ hint
With the first "not" and more gates, build a wire that has current if exactly one or exactly three switches are on. Apply the second "not" to it.
+++
Let $r = \text{not } \big((x \wedge y) \vee (y \wedge z) \vee (z \wedge x)\big)$. This is $1$ exactly if at most one switch is on.

The term $\big(r \wedge (x \vee y \vee z)\big) \vee (x \wedge y \wedge z)$ is $1$ exactly if one or all three are on. Let $s$ be its "not". So $s$ is $1$ exactly if none or two are on.

Now $x$ is off in exactly these cases: none is on; one is on, and it is $y$ or $z$; two are on, and they are $y$ and $z$. So the first lamp gets

$$(r \wedge s) \;\vee\; \big(r \wedge (y \vee z)\big) \;\vee\; (s \wedge y \wedge z) .$$

If $x$ is on, all three brackets are $0$. The first is $1$ only if no switch is on. The second would need at most one switch on, and one of $y$, $z$. The third would need $y$ and $z$ on with exactly two switches on. The other two lamps are built in the same way, with the letters exchanged. The wires $r$ and $s$ are used for all three.
:::

:::write affine proof | A gate from geometry
Let there be only one kind of gate, with three wires leading in: $g(x, y, z) = x + y + z$ modulo $2$.

1. Which maps $\{0, 1\}^n \to \{0, 1\}$ can be composed from it?
2. Can one build "and"? Can one build "not"?
3. A subset $U$ of $\{0, 1\}^n$ is closed if with any three points it contains $g$ of them, taken entry by entry. Describe the closed sets with four elements.
+++ hint
What happens to the number of variables in a sum if you put sums with an odd number of variables into $g$?
+++
1. Exactly the sums of an odd number of different variables. A single variable is such a sum. If three sums with an odd number of variables are added, the number of all summands is odd, and if two equal ones are left out, it stays odd. Conversely $x_1 + x_2 + x_3 + x_4 + x_5 = g(g(x_1, x_2, x_3), x_4, x_5)$, and so on.
2. No. $x \wedge y$ is none of the maps $x$ and $y$, and with two variables there are no others. And "not $x$" is $1$ at $0$, while each of these sums is $0$ if all variables are $0$.
3. Let $a, b, c$ be three different points of $U$. Then $a + b + c$ belongs to $U$, and it is different from all three, for $a + b + c = a$ would give $b = c$. So a closed set with four elements is $\{a, b, c, a + b + c\}$, and each such set is closed: the sum of any three of these points is the fourth, and $g(a, a, b) = b$. These are the *planes* over the field with two elements: $a + b + c = a + (b - a) + (c - a)$, since $3a = a$ and $-1 = 1$. A closed set that is not empty contains all [affine combinations](/atom/geo.affine.average) of its points, that is, all sums $\lambda_1 P_1 + \dots + \lambda_k P_k$ with $\lambda_1 + \dots + \lambda_k = 1$. Over this field each $\lambda_i$ is $0$ or $1$, so they are the sums of an odd number of points, and these the gate can build.
:::
