---
id: dev.set.numbers.recursion.postman
title: What are the natural numbers, if all we know is what comes next?
status: draft
commission: the reading "counting-on" of the inquiry "numbers" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.numbers.recursion.postman/checks/
mathematics: dev.set.numbers.recursion.postman/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

In a strange town every house has a sign that points to one house, [the *next* one][^street]. One house is the post office. A postman starts there with a piece of chalk and always follows the signs. The order for the day is short:

> *Write $1$ on the door of the post office. On the door of each next house write twice the number that you have just written.*

[^street]: ![street]
  The first houses of a town in which the order can be carried out. The arrows are the signs.

In some towns this ends in a quarrel at a door that already bears another number. In others there are doors on which nothing is ever written.

:::write guess line
What must a town be like, so that every order of this kind can be carried out and no door stays empty? Before you answer, draw a town in which something goes wrong.
:::

It is a children's game, but there is a serious question in it. What does $1 \cdot 2 \cdot 3 \cdots n$ mean? The three dots say: and so on. Try to say it without them. You will say "begin with $1$, and at each next number multiply by it". This is an order for the postman. Whether it makes sense depends on the town, and the town is called the natural numbers.

## Three towns with a fault

Let us draw what may go wrong. Two of [these towns][^faults] lead to a quarrel, and the third has empty doors.

[^faults]: ![faults]
  The dark house is the post office. Above: the signs lead back to it. In the middle: they lead back to a later house. Below: one house is never reached, and its sign points to itself.

- In the first town the postman comes back to the post office. The number there is $1$, and now it should be $8$.
- In the second the way runs into a circle. One house is the next one of two different houses.
- In the third there is a house to which the postman never comes.

Now forbid exactly this. Let $N$ be the set of the houses, $0$ the post office, and $s(n)$ the next house after $n$. So $s$ is a map from $N$ to $N$.

:::atom cat.numbers.postulates | The postulates
Let $N$ be a set with an element $0$ and a map $s : N \to N$. The *Dedekind–Peano postulates* are:

- **No way back.** $0$ is not a value of $s$.
- **No meeting.** $s$ is injective: if $s(m) = s(n)$, then $m = n$.
- **Nothing left over (induction).** Let $A$ be a subset of $N$ that contains $0$, and that contains with each $n$ also $s(n)$. Then $A = N$.

If they hold, the elements of $N$ are called *numbers*, and $s(n)$ is the *successor* of $n$.
:::

:::aloud
$s(n)$ | s of n
$s(m) = s(n)$ | s of m equals s of n
:::

The first two are plain. The map $s$ is [injective, and it misses an element][^injective]. The third needs a moment. We should like to say "every house is reached after some number of steps". But we have no numbers yet! They are what we want to describe. So we speak of sets of houses instead. A set that contains the post office, and with each house the next one, contains every house to which the postman comes. If the town had houses that are never reached, one could leave them all out, and the rest would still be such a set.

[^injective]: *Injective*: no value is taken twice. [A map of a finite set to itself that is injective misses nothing](/read/dev.set.maps.composite.the-way-back). So the first two postulates already make the town infinite.

:::pause
Which postulate fails in each of the three towns, and why do the other two hold there?
+++
In the first only "no way back" fails: no two signs point to the same house, and everything is reached. In the second only "no meeting" fails: no sign points to the post office, and everything is reached. In the third only "nothing left over" fails: the set of the houses that are reached contains the post office, and with each house the next one, and it is not everything.

So none of the three can be left out. Each forbids something that the others allow.
:::

::drills towns

::live set-numbers/town

The third postulate is what makes proofs possible. To show something for every number, let $A$ be the set of the numbers for which it is true. Show that $0$ is in $A$, and that with $n$ also $s(n)$ is in $A$. This is a [*proof by induction*][^induction].

[^induction]: The postulate speaks of subsets $A$ that contain $0$, and for which the values of $s$ on $A$ lie in $A$, in signs $s(A) \subseteq A$. This says the same as $A \subseteq s^{-1}(A)$, because [image and preimage answer each other](/read/dev.set.maps.there-and-back.questions-at-a-distance).

:::pause
No house is its own next house. Prove it by induction: $s(n) \ne n$ for every number $n$. Where do you use the other two postulates?
+++
Let $A$ be the set of all $n$ with $s(n) \ne n$.

$0$ is in $A$, because $0$ is not a value of $s$ at all, and so $s(0) \ne 0$. Here we used "no way back".

Let $n$ be in $A$. If $s(s(n)) = s(n)$, then $s(n) = n$ by "no meeting", and this is false. So $s(n)$ is in $A$. By induction $A = N$.
:::

## Why does the order succeed?

Let us make the orders a little more general, so that $1 \cdot 2 \cdots n$ is one of them. The postman carries a value $y$ from some set $Y$. At the post office it is $c$. On the way from the house $n$ to the next one it is changed by a rule, and the rule may look at the house too: from $y$ it makes $g(n, y)$.

:::atom set.numbers.recursion | Orders can be carried out
Let $N$ with $0$ and $s$ satisfy the postulates. Let $Y$ be a set, $c \in Y$, and let $g : N \times Y \to Y$ be a map. Then there is exactly one map $r : N \to Y$ with

$$r(0) = c \qquad \text{and} \qquad r(s(n)) = g(n, r(n)) \quad \text{for all } n .$$
:::

One says that $r$ is defined by *recursion*. Write $n + 1$ for $s(n)$. For $c = 1$ and $g(n, y) = (n + 1) \cdot y$ [this is][^dots] $1 \cdot 2 \cdots n$, with the value $1$ for $n = 0$. The dots mean this theorem.

[^dots]: Here sums and products are the usual ones. They too are made by orders for the postman: to add $n$ is to go $n$ steps, and to multiply $m$ by $n$ is to begin with $0$ and add $m$, $n$ times.

It looks as if there were nothing to prove. The door of $0$ gets a value, and if the door of $n$ has one, so has the next. By induction every door gets a value, and we are done. Are we?

:::atom set.numbers.false-induction-suffices | Is induction enough?
Let $N$ with $0$ and $s$ satisfy the third postulate, "nothing left over", and perhaps not the others. Then for every set $Y$, every $c \in Y$ and every map $g : Y \to Y$ there is a map $r : N \to Y$ with $r(0) = c$ and $r(s(n)) = g(r(n))$ for all $n$.
:::

The argument uses the third postulate only. So it should work in our first town too, for nothing is left over there. But in the first town the postman ends in a quarrel.

:::pause
What has the argument not shown?
+++
It has shown that every door gets *a* value. This is true. But a map gives each element *exactly one* value. The induction shows that there is at least one, and it is silent about whether there are two.

For the second half one needs the other two postulates. A door can get a second value only if one arrives there a second time.
:::

So the proof has two halves, and each is an induction. But first one must say what it means that a value "is written" on a door, without speaking of a journey. We do what we have done with the postulate. Look at [pairs][^pairs] $(n, y)$, "on the door of $n$ stands $y$".

[^pairs]: ![pairs]
  The order of the opening. Across: the houses. Up: the values. An arrow leads from a pair to the one that it requires. Dark: the pairs that are forced. The set of all pairs is closed too, but it says too much.

*Proof.* Call a set of pairs *closed* if it contains $(0, c)$, and with each pair $(n, y)$ also $(s(n), g(n, y))$. We say that $(n, y)$ *requires* this second pair. The set of all pairs is closed. Let $R$ be the set of those pairs that lie in *every* closed set. Then $R$ is closed as well: $(0, c)$ lies in every closed set, and if $(n, y)$ does, so does the pair that it requires. So $R$ is the smallest closed set. If $(n, y)$ is in $R$, we call $y$ a value of $n$.

*At least one value.* The pair $(0, c)$ is in $R$. If some $(n, y)$ is in $R$, then so is $(s(n), g(n, y))$. By induction every $n$ has at least one value.

*At most one value.* For $0$: suppose that $R$ contains $(0, y)$ with $y \ne c$. Strike this pair out. What is left still contains $(0, c)$. And it is still closed, because no pair *requires* $(0, y)$: this would need a house whose next one is $0$. So there is a closed set smaller than $R$, and this is impossible.

Now let $n$ have only one value $y$, and suppose that $s(n)$ has a value $z$ other than $g(n, y)$. Strike out $(s(n), z)$. It is not the pair $(0, c)$, because $s(n) \ne 0$. Which pair of $R$ could require it? Only a pair $(m, x)$ with $s(m) = s(n)$ and $g(m, x) = z$. By "no meeting" $m = n$, so $x = y$, and then $z = g(n, y)$, which was excluded. So again a smaller set is closed, and this is impossible.

By induction every $n$ has exactly one value $r(n)$, and this is the map. The two equations say that $R$ is closed. A second map $r'$ with the same equations agrees with $r$ at $0$, and if it agrees at $n$, it agrees at $s(n)$. So by induction it is the same. $\blacksquare$

The idea of the second half is worth keeping: *whatever is not the beginning, and is not required by anything else, can be struck out*, and in the smallest set nothing can be struck out.

There is a second proof, and it is closer to the postman. Do not take all pairs and throw away what is too much. Begin with a short list, for the first few doors, and make it longer. For each $n$ there is a correct list that reaches as far as $n$: one makes it longer by one door at a time, and by the first two postulates the new door has not been asked for anything yet. [Two correct lists agree wherever both say something.][^lists] So they can be glued together to one endless list.

[^lists]: A *list* here is a map from some set $D$ of numbers to $Y$. The set $D$ contains $0$, and if $s(n)$ is in $D$, so is $n$. The list is correct if the two equations hold as far as it goes. Maps that agree where they overlap [can be glued](/read/dev.set.maps.by-parts.known-in-pieces).

::proofs above-below

You have seen this before. The smallest equivalence relation that contains given pairs [was found from above and from below](/read/dev.set.maps.quotient.what-a-map-forgets) too. From above it is there at once, and one does not see what it looks like. From below one sees each step, and must show that the steps fit together.

::drills orders

## There is only one such town

You count $0, 1, 2, \dots$ Somebody else counts $\mathrm{I}, \mathrm{II}, \mathrm{III}, \dots$, and a third person folds a sheet of paper and counts its layers, $1, 2, 4, 8, \dots$ In each case there is a first one, a next one for each, no way back, no meeting, and nothing left over. Are these three different kinds of natural numbers?

:::atom set.numbers.unique | Only the names differ
Let $N$ with $0$ and $s$ satisfy the postulates, and let $M$ with $e$ and $t$ satisfy them too. Then there is exactly one map $\varphi : N \to M$ with

$$\varphi(0) = e \qquad \text{and} \qquad \varphi(s(n)) = t(\varphi(n)) \quad \text{for all } n ,$$

and it is bijective.
:::

The equations are an order for the postman: *walk in the town $N$, and write on each door the name of the house in $M$ where you would be after as many steps there*. So there is exactly one such map. In the same way there is exactly one map $\psi : M \to N$ back. Go there and back: $\psi \circ \varphi$ sends $0$ to $0$, and the next house to the next. But the map that leaves every house where it is does this too, and *there is only one*. So $\psi \circ \varphi$ is this map. For $\varphi \circ \psi$ it is the same, and so $\varphi$ [can be undone][^undone].

[^undone]: Nobody had to look at a single element. That something which is described by its maps is unique up to names is an idea [that works for much more than numbers](/read/dev.cat.products.comparison.known-by-arrows).

:::aloud
$\varphi(n)$ | phi of n
$\psi \circ \varphi$ | psi after phi
:::

That is all one can ask for. We did not say *what* the numbers are. We said what one may do with them, and showed that this leaves only the names open. Whatever can be said with the first house and the next one is true in all such towns or in none. So we write $\mathbb{N}$ for any of them, and $n + 1$ for $s(n)$.

But is there such a town at all?

:::atom set.numbers.exists | Where to find one
Let $X$ be a set, $t : X \to X$ an injective map, and $e$ an element of $X$ that is not a value of $t$. Let $N$ consist of the elements that lie in *every* subset of $X$ which contains $e$ and with each $x$ also $t(x)$. Then $N$, with $e$ as first element and $t$ as successor, satisfies the postulates.
:::

"No way back" and "no meeting" were assumed, and "nothing left over" holds because $N$ is the smallest set of its kind. Any subset of $N$ that contains $e$ and with each $x$ also $t(x)$ is one of the subsets of which $N$ is the common part. So $N$ lies in it. (And $t$ sends $N$ to $N$: if $x$ lies in all these subsets, so does $t(x)$.)

The hypotheses matter. On the circle $0 \to 1 \to 2 \to 0$ with $e = 0$ the set $N$ is the whole circle, and there is a way back. But they ask for more than is needed. Take the positive real numbers, let $t$ double them, and let $e = 1$. This does not fit, because $1$ is a value of $t$, taken at $\frac{1}{2}$.

:::pause
Repair the example. Find a set of real numbers that contains $1$ and with each number its double, and in which $1$ is not the double of anything. What is $N$ then?
+++
For example, take all real numbers that are at least $1$. Their doubles are at least $2$, so $1$ is not one of them. The smallest subset that contains $1$, and with each $x$ also $2x$, consists of $1, 2, 4, 8, \dots$ Every other set that you may have found gives the same $N$. So do all positive real numbers, although they do not fit: $\frac{1}{2}$ is not in $N$, and so within $N$ nothing has $1$ as its double.
:::

So numbers can be found in every set that is mapped injectively to a proper part of itself. That there is such a set at all cannot be proved from finite sets. It is an axiom, the *axiom of infinity*.

::drills one-town

## What all journeys have in common

Now look back at the faulty towns. There an order could end in a quarrel, or leave a door empty. But we can turn things round. Let any town be given, faulty or not: a set $Y$, a first house $c$, and a sign at each house, that is, a map $g : Y \to Y$. Send somebody for a walk in it, and let the postman in $\mathbb{N}$ write down where the walker is after $0, 1, 2, \dots$ steps. This is an order, $r(0) = c$ and $r(n + 1) = g(r(n))$. So there is exactly one such map $r : \mathbb{N} \to Y$.

[Every walk in every town][^follow] is a picture of the one town $\mathbb{N}$, drawn by the map $r$. A walk in a circle is a picture in which $\mathbb{N}$ is wound up. A walk in the second faulty town is wound up from some place on. Each faulty town in which nothing is left over is $\mathbb{N}$ [with some houses declared to be the same](/read/dev.set.maps.quotient.what-a-map-forgets).

[^follow]: ![follow]
  Above: the beginning of $\mathbb{N}$. Below: a town whose signs run into a circle. The lines show where the walker is after $n$ steps.

:::pause yes
A walker in some town comes to a house where they have been before. Must the walk now repeat itself for ever?
+++
Yes. The next house depends only on the house where one is. If $r(m) = r(n)$, then $r(m + 1) = g(r(m)) = g(r(n)) = r(n + 1)$, and so on by induction. From here on the walk repeats what it has done between the two visits.
:::

::live set-numbers/town show=walk

So a walk either never comes to the same house twice, or it runs into a circle and stays there. If the town has only finitely many houses, it must be the second. This small remark is met everywhere. It is the first half of the reason why [the powers of an element of a finite group come back](/read/dev.grp.foundations.order-of-power.come-back). (The other half is that there two houses never have the same next one, so that the circle contains the beginning.) And it will tell us in the last problem why the decimals of a fraction repeat.

What are the natural numbers, then? They are what is left of a walk if one forgets the town.

:::recall guess
The towns in which every order can be carried out, and in which no door stays empty, are exactly those that satisfy the three postulates. We have shown that the postulates are enough. That they are also necessary, you can find in the first problem.
:::

:::write whole-proof proof | Recursion, with nothing in front of you
Let $N$ with $0$ and $s$ satisfy the postulates, let $Y$ be a set, $c \in Y$, and $g : Y \to Y$ a map. Prove that there is exactly one map $r : N \to Y$ with $r(0) = c$ and $r(s(n)) = g(r(n))$ for all $n$. Say at each place which postulate you use.
+++ hint
Look at sets of pairs $(n, y)$ that contain $(0, c)$, and with $(n, y)$ also $(s(n), g(y))$. Take the smallest.
+++ hint
If a pair is in the smallest set, one cannot strike it out. So some other pair requires it, or it is $(0, c)$.
+++
Call a set of pairs closed if it contains $(0, c)$ and with $(n, y)$ also $(s(n), g(y))$. Let $R$ be the set of the pairs that lie in all closed sets. It is closed, and no smaller set is.

Every $n$ has at least one $y$ with $(n, y) \in R$: this is true for $0$ and passes from $n$ to $s(n)$. (Nothing left over.)

Every $n$ has at most one. If $(0, y) \in R$ with $y \ne c$, then $R$ without this pair is still closed, because $0$ is not a value of $s$. (No way back.) This is impossible. Let $y$ be the only value at $n$, and let $(s(n), z) \in R$ with $z \ne g(y)$. The pair $(s(n), z)$ is not $(0, c)$, because $s(n) \ne 0$. (No way back.) So if $R$ without it were not closed, there would be a pair $(m, x) \in R$ with $s(m) = s(n)$ and $g(x) = z$. Then $m = n$ (no meeting), so $x = y$ and $z = g(y)$, a contradiction. So $R$ without this pair is closed, and this is impossible too. By induction the claim holds for all $n$. (Nothing left over.)

Let $r(n)$ be the only $y$ with $(n, y) \in R$. The equations hold because $R$ is closed. If $r'$ satisfies them too, then $r'(0) = r(0)$, and $r'(n) = r(n)$ implies $r'(s(n)) = g(r'(n)) = g(r(n)) = r(s(n))$. So $r' = r$ by induction. (Nothing left over.)
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "And so on" is a definition by recursion: a first value, and a rule for the next one.
- To define a map, show that there is a value, and that there is only one. These are two proofs.
- If you have no numbers to count steps with, take the smallest set that contains the beginning and with each thing the next.
- In a smallest set nothing can be struck out. This is how one proves that something is *not* in it.
- It does not matter what the numbers are made of. What matters is what comes next.
- A walk that comes back to an old place repeats itself for ever.
:::

## Problems

:::write necessary proof | Every order, and no empty door
Let $N$ be a set with an element $0$ and a map $s : N \to N$. Suppose that for every set $Y$, every $c \in Y$ and every map $g : Y \to Y$ there is exactly one map $r : N \to Y$ with $r(0) = c$ and $r(s(n)) = g(r(n))$ for all $n$. Show that $N$ satisfies the three postulates.
+++ hint
You may choose $Y$, $c$ and $g$. For "no way back" two elements are enough: write $0$ on the first door and $1$ on all others.
+++ hint
For "no meeting" let the postman remember the last house as well: take pairs for $Y$. For "nothing left over" let the subset $A$ itself be $Y$.
+++
*No way back.* Let $Y = \lbrace 0, 1 \rbrace$, $c = 0$ and $g(y) = 1$ for both $y$. Then $r(0) = 0$ and $r(s(n)) = 1$ for all $n$. So $s(n) \ne 0$ for all $n$.

*No meeting.* Let $Y = N \times N$, $c = (0, 0)$ and $g(a, b) = (s(a), a)$. The map $r$ gives each $n$ a pair $(a(n), b(n))$ with $a(0) = 0$ and $a(s(n)) = s(a(n))$. The map that sends each $n$ to itself also has these two properties, so $a(n) = n$, because there is only one. Then $b(s(n)) = a(n) = n$. So $n$ can be read off from $s(n)$, and $s(m) = s(n)$ implies $m = n$.

*Nothing left over.* Let $A$ contain $0$ and with each $n$ also $s(n)$. Let $Y = A$, $c = 0$, and let $g$ be the map $s$ on $A$. There is a map $r : N \to A$ with $r(0) = 0$ and $r(s(n)) = s(r(n))$. Read it as a map to $N$. The map that sends each $n$ to itself has the same properties, so $r(n) = n$. But $r(n)$ is in $A$. So $A = N$.
:::

:::write shapes proof | The towns with nothing left over
Let a town with the first house $0$ satisfy the third postulate, and perhaps not the others. Let $r(n)$ be the house where the postman is after $n$ steps. Here you may use the natural numbers as you know them.

1. Show that every house is some $r(n)$.
2. Suppose that some house is visited twice. Let $n$ be the smallest number for which $r(n)$ has been visited before, and let $r(n) = r(m)$ with $m < n$. Show that the town has exactly $n$ houses, and describe the signs.
3. Show that at least one of the first two postulates holds. When do both hold?
+++ hint
For the first part look at the set of all $r(n)$.
+++ hint
For the third part look at the two houses from which one comes to $r(m)$, for $m \ge 1$.
+++
1. The set of all $r(n)$ contains $0 = r(0)$, and with $r(n)$ also the next house $r(n + 1)$. So it is the whole town.

2. The houses $r(0), \dots, r(n - 1)$ are different, because $n$ was the first number at which a house came again. The set of these houses contains $0$. It contains with each house the next one: after $r(i)$ comes $r(i + 1)$ for $i < n - 1$, and after $r(n - 1)$ comes $r(n) = r(m)$. So it is the whole town. The signs lead from $r(0)$ on to $r(n - 1)$, and from there back to $r(m)$.

3. If no house is visited twice, $r$ is bijective by the first part, and it carries the signs of $\mathbb{N}$ to the signs of the town. So both hold. Otherwise take $n$ and $m$ as in the second part. If $m = 0$, the town is a circle. Then $0$ is a next house, but no house is the next one of two. If $m \ge 1$, the houses $r(m - 1)$ and $r(n - 1)$ are different, and both lead to $r(m)$. So there is a meeting. But $0$ is not a next house, because the next houses are $r(1), \dots, r(n - 1)$.

   So both hold exactly if no house is visited twice, and otherwise exactly one of them fails.
:::

:::write decimals proof | Why the decimals of a fraction repeat
Divide $1$ by $7$ by hand. At each step there is a remainder. One writes a zero behind it and divides again by $7$. The remainders are $1, 3, 2, 6, 4, 5, 1, \dots$, and $\frac{1}{7} = 0.142857\,142857 \dots$

Now let $q \ge 2$ be a whole number and $p$ one of the numbers $0, \dots, q - 1$.

1. Describe the division of $p$ by $q$ as a walk in a town. How many houses has it, and what is the sign at the house $x$?
2. Show that from some place on the decimals of $\frac{p}{q}$ repeat. (Here $0.25000\dots$ repeats too, with the digit $0$.)
3. For $\frac{1}{7}$ they repeat from the beginning, and for $\frac{1}{12} = 0.08333\dots$ they do not. Show: if $q$ has no common divisor with $10$ except $1$, the decimals repeat from the beginning.
+++ hint
The houses are the possible remainders. The next digit depends only on the remainder.
+++ hint
For the third part: when is it possible that two houses have the same next house?
+++
1. The houses are the $q$ numbers $0, \dots, q - 1$. The walk begins at $p$. The sign at $x$ points to the remainder of $10x$ on division by $q$. The digit that is written on this step is the whole part of $\frac{10x}{q}$.

2. There are only $q$ houses, so among the first $q + 1$ stations some house comes twice. From then on the walk repeats, and since each digit depends only on the house, the digits repeat too.

3. Let $x$ and $y$ have the same next house. Then $q$ divides $10x - 10y = 10(x - y)$. Since $q$ has no common divisor with $10$ except $1$, it divides $x - y$. This number lies between $-q$ and $q$, so it is $0$, and $x = y$. So no two houses have the same next house. If the walk came first to a house that had been visited before, and this house were not the first one, it would be the next house of two different houses, as in the problem before. So the first house that is visited again is the first of all, and everything repeats from the beginning.
:::
