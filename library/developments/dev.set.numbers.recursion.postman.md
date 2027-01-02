---
id: dev.set.numbers.recursion.postman
title: What are the natural numbers, if all we know is what comes next?
status: draft
commission: the reading "counting-on" of the inquiry "numbers" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.numbers.recursion.postman/checks/
mathematics: dev.set.numbers.recursion.postman/mathematics.yaml
raised: 2027-01-02
mathematics-changed: yes
assumes: []
---

Somebody thinks of one of the numbers $0, 1, 2, 3, \dots$ and tells you only its last digit.

:::pause
Call the number $n$. Can you name the last digit of $7n$? Of $n^2$? Of $2^n$?
+++
Of $7n$ and of $n^2$, yes. If $n$ grows by $10$, then $7n$ grows by $70$ and $n^2$ by $20n + 100$, and the last digit stays.

Of $2^n$, no. Try $n = 2$ and $n = 12$: $2^2 = 4$, and $2^{12} = 4096$.
:::

The last digit of $n$ settles that of $7n$ and that of $n^2$, but not that of $2^n$. Now look at how these numbers are made. For $7n$ begin with $0$, add $7$, and so on. For $2^n$ begin with $1$, double, and so on. Let us keep only the last digits and write them beside the digits of $n$:

| $n$ ends in | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| add $7$ | 0 | 7 | 4 | 1 | 8 | 5 | 2 | 9 | 6 | 3 |
| double | 1 | 2 | 4 | 8 | 6 | 2 | 4 | 8 | 6 | 2 |

After $9$ comes $0$ again. In the first row $3 + 7 = 10$, and a $0$ stands there already. In the second row the double of $2$ is $4$. But [a $1$ stands there][^digits].

[^digits]: ![digits]
  Inside: the ten digits, each with its next one. Outside: what doubling writes beside them. Two values are due at $0$.

Among the numbers $0, 1, 2, \dots$ themselves nobody is afraid of such a clash. One says "and so on" and means a definite thing. But the ten digits have a first one too, and each of them has a next one. *What do the numbers have that the digits have not?*

:::write guess line
What must a place be like, so that every instruction of this kind, "begin with this, and then always do that", can be carried out in it, and in exactly one way? Guess in one line.
:::

## Where did you come from?

Such a place is a set $N$ with a first element $0$ and a map $s : N \to N$ that says what comes next. We shall call it a *town*. Its elements are the houses, and at each house $n$ a sign points to the next house $s(n)$. In the town of the ten digits the signs run in a circle.

An *instruction* for the town consists of a set $Y$ of values, a first value $c$ in $Y$, and a rule $g : N \times Y \to Y$. It says: write $c$ at $0$, and if $y$ stands at $n$, write $g(n, y)$ at $s(n)$. The rule may look at the house. So $1 \cdot 2 \cdot 3 \cdots n$ comes from an instruction too: begin with $1$, and on the way from $n$ to the next number multiply by this next number.

The instruction *can be carried out* if there is a map $r : N \to Y$ with

$$\begin{aligned} r(0) &= c , \\ r(s(n)) &= g(n, r(n)) \quad \text{for all } n . \end{aligned}$$

::live set-numbers/arrivals

One town bears this instruction and not that one. There are endlessly many instructions, and nobody can try them all. So let us look at a clash, and look at it *backwards*.

:::pause
On the way through a town two different values are due at the same house, for the first time. Where did each of them come from? Can both have come from the same house?
+++
Each is the first value, or it was sent on from a house whose sign points here. They cannot both come from the same house, for at that house only one value stood, and the rule makes only one value of it.

So they came from two different houses, or one of them is the first value and the other was sent back to the beginning.
:::

A clash needs a house at which one can arrive in two ways. Either the signs of two houses point to it, or it is the first house and a sign points to it all the same. This is a fault of the town, and some instructions get past it by luck, like adding $7$.

:::pause
Find an instruction that has no luck: it fails in *every* town in which one can arrive somewhere in two ways.
+++
At each next house write the house from which you come, and at $0$ write something that is no house, such as "nobody". Two houses whose signs meet then send two different values, and "nobody" differs from every house.

In the town of the digits "nobody" stands at $0$, and then $9$ is due there.
:::

*Write down where you come from*: "nobody" at $0$, and at each next house the house before it. Let us call this instruction *where from*. Its values are the houses and one word more, "nobody", and its rule is $g(n, y) = n$. So it can be carried out if there is a map $r$ with

$$\begin{aligned} r(0) &= \text{nobody} , \\ r(s(n)) &= n \quad \text{for all } n . \end{aligned}$$

If there is such a map, no $s(n)$ is $0$, because a house stands at the one and "nobody" at the other. And if $s(m) = s(n)$, then $m = r(s(m)) = r(s(n)) = n$. [One can read off from a next house whose next it is.][^back] Conversely, if $0$ is no next house and no house is the next one of two, then every next house has one origin, and one can write it there. (At a house that is neither first nor next, write what you like.)

[^back]: So *where from* [undoes the step afterwards](/read/dev.set.maps.composite.the-way-back). That is possible only if the step is *injective*, which means that it takes no value twice.

So this single instruction finds both faults. If it can be carried out, can all the others be carried out too?

::drills from

## Nothing left over

Take the town $0 \to 1 \to 2 \to \cdots$ and build one more house, $\infty$, whose sign points to itself. Here *where from* can be carried out: at $\infty$ write $\infty$. Now let the values be the positive whole numbers, begin with $1$ and always double.

:::pause
What must stand at $\infty$?
+++
A positive whole number that is its own double. There is none. (If $0$ were allowed as a value, it would do.)
:::

Nothing clashes at $\infty$, and still nothing can stand there. The walk from $0$ never comes to this house, so what stands at $0$ does not settle what stands at $\infty$.

Another time one has too much choice. Beside the road $0 \to 1 \to 2 \to \cdots$ build a second one, $0' \to 1' \to 2' \to \cdots$. The walk never comes to the second road, and one may begin at $0'$ with any value one likes. But an instruction should say exactly what stands at each house. So we forbid houses that are left over.

:::pause
We should like to demand: "every house is reached from $0$ after some number of steps". Why may we not say this here? And how can one say it otherwise?
+++
We have no numbers yet. They are what we want to describe.

But if some houses are never reached, one can leave them all out. What remains still contains $0$, and with each house the next one. So demand that nothing can be left out in this way.
:::

Instead of counting steps, one speaks of sets of houses. If a set contains $0$, and with each house the next one, then a walk from $0$ never leaves it. So we demand that the only such set is the whole town. This completes the list. (In examples we go on using the numbers that everybody knows, but not in the proofs.)

:::atom cat.numbers.postulates | The postulates
Let $N$ be a set with an element $0$ and a map $s : N \to N$. The *Dedekind–Peano postulates* are:

- **No way back.** $0$ is not a value of $s$.
- **No meeting.** $s$ is injective: if $s(m) = s(n)$, then $m = n$.
- **Nothing left over (induction).** Let $A$ be a subset of $N$ that contains $0$, and that contains with each $n$ also $s(n)$. Then $A = N$.

If they hold, the elements of $N$ are called *numbers*, and $s(n)$ is the *successor* of $n$.
:::

The first two together say that *where from* can be carried out. None of the three follows from the others, as [three towns][^misfits] show.

[^misfits]: ![misfits]
  In each row one postulate fails and the other two hold. Below each house: where one comes from. Above, a sign leads back to the first house. In the middle, two signs lead to one house. Below, one house is left over.

The third postulate makes proofs possible. To show something for every number, let $A$ be the set of the numbers for which it is true. Show that $0$ is in $A$, and that with $n$ also $s(n)$ is in $A$. Then $A = N$. This is a *proof by induction*.

For example, *no number is its own next one*. Let $A$ be the set of all $n$ with $s(n) \ne n$. It contains $0$, because $0$ is not a next house at all. Now let $n$ be in $A$. Then $n$ and $s(n)$ are two different houses, so by "no meeting" their next houses are different too: $s(n) \ne s(s(n))$. So $s(n)$ is in $A$. Hence $A = N$.

:::pause
Show by induction: in a town with nothing left over, every house is the first one or a next one.
+++
Let $A$ consist of $0$ and of all next houses. It contains $0$. And it contains with each $n$ also $s(n)$, because $s(n)$ is a next house. So $A = N$.
:::

So in a town with nothing left over every house answers the question "where did you come from?": *from nobody, for I am the first*, or *from this house*. The first two postulates say that no house has two answers.

::drills towns

## One instruction stands for all

Let the three postulates hold. Why should every instruction go through, and not only *where from*? It looks as if there were nothing to prove, and as if the third postulate were enough.

:::atom set.numbers.false-induction-suffices | Is induction enough?
Let $N$ with $0$ and $s$ satisfy the third postulate, "nothing left over", and perhaps not the others. Then for every set $Y$, every $c \in Y$ and every map $g : Y \to Y$ there is a map $r : N \to Y$ with $r(0) = c$ and $r(s(n)) = g(r(n))$ for all $n$.
:::

The argument: the house $0$ gets a value, and if $n$ has one, so has $s(n)$. So by induction every house has a value.

::drills fault

This claim is **false**. In the town of the ten digits nothing is left over, and still doubling fails there. What the argument shows is true: every house gets *at least* one value. But a map gives each element *exactly* one, and the argument has never asked about a second. This is easily overlooked. [Edmund Landau had overlooked it in his lectures on the foundations of analysis][^landau], where he defined the sum, until his assistant Grandjot lectured from his notes.

[^landau]: Landau tells it himself in the [preface of his *Foundations of Analysis*](https://mathshistory.st-andrews.ac.uk/Extras/Landau_Foundations/) (1930). Grandjot thought that Peano's postulates needed additions. They do not: Dedekind had already given the proof in 1888, in *Was sind und was sollen die Zahlen?*

So we have to show that a second value never comes. Where would it come from? To ask this, we need the values themselves to have origins. So we make a town of them.

Its houses are the pairs $(n, y)$, to be read as "at $n$ stands $y$". The first house is $(0, c)$. The sign at $(n, y)$ leads to $(s(n), g(n, y))$. In this town nearly everything may be left over. Leave out what can be left out: let $R$ be the set of the pairs that lie in *every* set which contains the first pair, and with each pair the next one.

:::figure columns
Doubling, in two towns. Across: the houses. Up: some of the values. The dark points are the pairs in $R$, with their signs. On the left the town is the circle $0 \to 1 \to 2 \to 0$, and each house gets one value after the other. On the right the town is $0 \to 1 \to 2 \to \cdots$, and each house has one value.
:::

$R$ contains the first pair, and with each pair the next one, because all those sets do. And in $R$ nothing is left over any more: a part of $R$ that contains the first pair, and with each pair the next, is itself one of those sets, and so it contains $R$. Therefore in $R$, too, *every pair is the first one, or the next one of a pair in $R$*.

:::atom set.numbers.recursion | Instructions can be carried out
Let $N$ with $0$ and $s$ satisfy the postulates. Let $Y$ be a set, $c \in Y$, and let $g : N \times Y \to Y$ be a map. Then there is exactly one map $r : N \to Y$ with

$$\begin{aligned} r(0) &= c , \\ r(s(n)) &= g(n, r(n)) \quad \text{for all } n . \end{aligned}$$
:::

*Proof.* We show by induction that each house $n$ has exactly one value, that is, exactly one $y$ with $(n, y)$ in $R$.

*The house $0$.* It has the value $c$. Let $(0, y)$ be in $R$. Where does this pair come from? Not from another pair, for then $0$ would be a next house. So it is the first pair, and $y = c$.

*From $n$ to $s(n)$.* Let $x$ be the only value of $n$. Then $s(n)$ has the value $g(n, x)$. Let $(s(n), y)$ be in $R$. Where does this pair come from? It is not the first pair, because $s(n) \ne 0$. So it is the next one of a pair $(m, z)$ in $R$, with $s(m) = s(n)$ and $y = g(m, z)$. By "no meeting" $m = n$. So $z = x$, and $y = g(n, x)$.

Let $r(n)$ be the only value of $n$. The two equations hold, because $R$ contains the first pair and with each pair the next. If a map $r'$ satisfies them too, it agrees with $r$ at $0$, and if it agrees at $n$, it agrees at $s(n)$. So by induction $r' = r$. $\blacksquare$

*A second value would need a second origin, and there is none.* This is why one question about origins answers for all instructions:

> **One instruction stands for all.** Let nothing be left over in a town. Then the following three say the same. *Where from* can be carried out. There is no way back and no meeting. Every instruction can be carried out.

One says that $r$ is defined by *recursion*, and the theorem is the *recursion theorem*. Write $n + 1$ for $s(n)$. For $c = 1$ and $g(n, y) = (n + 1) \cdot y$ the value $r(n)$ is [the factorial $n!$][^dots], the product $1 \cdot 2 \cdots n$, with $0! = 1$. The three dots mean this theorem.

[^dots]: Here the product is the usual one. Sum and product are themselves defined by such instructions, and [that is where $m + n = n + m$ comes from](/read/dev.set.numbers.laws.same-step).

What about houses that are left over? They too betray themselves, by a second solution. Let $A$ be a subset that contains $0$, and with each house the next one. Write "yes" at $0$. At a next house write "yes" if it lies in $A$, and otherwise copy what stood at the house before. Here "yes" everywhere is a solution. But "yes" in $A$ and "no" outside is a solution as well, for a house whose next one lies outside $A$ lies outside $A$ itself. If there is only one solution, then $A = N$.

*So the towns in which every instruction can be carried out, and in exactly one way, are those that satisfy the three postulates, and no others.*

:::recall guess
Compare your guess with the three postulates. The ten digits violate only one of them: $0$ comes after $9$. You wrote:
:::

::drills orders

## There is only one such town

You count $0, 1, 2, \dots$ Somebody else counts $\mathrm{I}, \mathrm{II}, \mathrm{III}, \dots$, and a third person folds a sheet of paper and counts its layers, $1, 2, 4, 8, \dots$ In each case there is a first one, a next one for each, no way back, no meeting, and nothing left over. Are these three different kinds of natural numbers?

:::atom set.numbers.unique | Only the names differ
Let $N$ with $0$ and $s$ satisfy the postulates, and let $M$ with $e$ and $t$ satisfy them too. Then there is exactly one map $\varphi : N \to M$ with

$$\begin{aligned} \varphi(0) &= e , \\ \varphi(s(n)) &= t(\varphi(n)) \quad \text{for all } n , \end{aligned}$$

and it is bijective.
:::

Go through both towns at once. In $N$ this is an instruction: begin with $e$, and always take the next house of $M$. So there is exactly one such map $\varphi$. Its pairs form the set $R$ that belongs to the first pair $(0, e)$ and the signs $(n, m) \to (s(n), t(m))$, and over each $n$ there lies [exactly one $m$][^both].

[^both]: ![both]
  Across: $0, 1, 2, 3$. Up: $1, 2, 4, 8$. Each column has one dark point, and so has each row.

:::pause
Why is $\varphi$ bijective? No new calculation is needed.
+++
Nothing in the description of $R$ tells the two towns apart. Read it from the side of $M$, which satisfies the postulates too. Then the theorem says that beside each $m$ there lies exactly one $n$. So each $m$ is the value of exactly one $n$.
:::

The set $R$ treats both towns alike. So it gives each house of $N$ one partner in $M$, and each house of $M$ one partner in $N$. We have not said *what* the numbers are. We have said what one can do with them, and this leaves only the names open. So we write $\mathbb{N}$ for any of these towns, and $n + 1$ for $s(n)$.

But is there such a town at all?

:::atom set.numbers.exists | Where to find one
Let $X$ be a set, $t : X \to X$ an injective map, and $e$ an element of $X$ that is not a value of $t$. Let $N$ consist of the elements that lie in *every* subset of $X$ which contains $e$ and with each $x$ also $t(x)$. Then $N$, with $e$ as first element and $t$ as successor, satisfies the postulates.
:::

We have met this $N$ already. It is made from $X$ as $R$ was made from the pairs, so it contains $e$ and with each $x$ also $t(x)$, and nothing in it is left over. There is no way back and no meeting in $X$, and so there is none in the part $N$.

:::pause
The positive real numbers, with $1$ as first element and doubling as the step, do not fit: $1$ is the double of $\frac12$. Does one find the numbers there all the same?
+++
Yes. Leave out what can be left out, and $1, 2, 4, 8, \dots$ remains. The number $\frac12$ has gone, and within this set $1$ is not the double of anything. That $e$ is no value of $t$ is needed only within $N$.

On the circle $0 \to 1 \to 2 \to 0$ this does not help. There nothing can be left out.
:::

So there are natural numbers as soon as there is a set that can be mapped injectively to a proper part of itself. That there is such a set does not follow from the other axioms of set theory. [It is an axiom of its own][^infinity], the *axiom of infinity*.

[^infinity]: Dedekind thought in 1888 that he could prove it. For $X$ he took all things that can be objects of his thought, and for $t(x)$ the thought that $x$ can be such an object. Today one does not accept "all things" as a set.

::drills one-town

## One, two, many

Back to a town with a fault. One of its houses can be reached in two ways. Could the town be repaired, if each house kept in mind where one came from? Then "house $x$, reached from $y$" and "house $x$, reached from $z$" would be two different houses.

So let a town be given in which nothing is left over, with the first house $c$ and the next house $g(y)$ after $y$. In the new town one begins at $(c, \text{nobody})$. From any house whose first entry is $y$, one goes on to $(g(y), y)$. Again keep only what cannot be left out.

:::pause
Begin with the smallest town of all: a single house, whose sign points to itself. What does it become? And what does this become, if one does it again?
+++
The house $c$ becomes two: $(c, \text{nobody})$, and after it $(c, c)$, whose sign points to itself. The first is never seen again.

Now the second of them can be reached from the first, and from itself. So it becomes two houses. There are three, and the sign of the last one points to itself.
:::

[First, and all the rest. Then first, second, and all the rest.][^many] One, two, many: the last house stands for everything that comes later, and each time one more is singled out.

[^many]: ![many]
  One house, after remembering no time, once, twice and three times.

::live set-numbers/arrivals show=remember

*Remembering adds exactly one house.* For each old house $y$ there is one new house $(g(y), y)$, all these are different because of their second entries, and $(c, \text{nobody})$ comes on top. None of them can be left out. So a town with $k$ houses becomes one with $k + 1$, and in a finite town there is always something left to remember.

One can also see *where* the house is added. By the recursion theorem there is exactly one walk through the old town, a map $r : \mathbb{N} \to Y$ with $r(0) = c$ and $r(n + 1) = g(r(n))$, where $Y$ is the set of its houses. In the new town one stands after $n + 1$ steps at $(r(n + 1), r(n))$. When has one been there before? Exactly when one had been at $r(n)$ in the old town before step $n$, for $r(n)$ decides $r(n + 1)$. So everything happens [as before, one step later][^lasso]: one more house stands before the circle, and the circle is as long as it was.

[^lasso]: If a walk comes to a house where it has been before, it repeats from there on for ever, since each house decides the next. So a town with nothing left over is $\mathbb{N}$ with other names, or it is finite: a circle, perhaps with a road that leads to it. A circle without a road violates only "no way back". A circle with a road violates only "no meeting".

Is there a town to which remembering gives nothing new? Forgetting leads back, from $(x, y)$ to $x$. Every house is found in this way, and it is found only once exactly if it has a single origin: it is the first house and no next one, or it is not the first and is the next one of exactly one house. These are the towns that satisfy the postulates. In $\mathbb{N}$ the new house $(n + 1, n)$ says nothing that $n + 1$ did not say already.

*Among the towns in which nothing is left over, the natural numbers are the one that has nothing to remember: the first number is no next one, and every other number is the next one of exactly one.* [They too get one house more][^lambek], and they do not notice it: $n \mapsto n + 1$ matches all numbers with the numbers without $0$.

[^lambek]: In the language of categories: $\mathbb{N}$ matches $1 + \mathbb{N}$, "one thing more than $\mathbb{N}$", and it has exactly one walk into every town. With this last property as definition it is called a *natural numbers object*. That each element is made in one of two ways, as $0$ or as a next one, [is also how one introduces it as a type](/read/dev.logic.objects.constructors.a-world-of-points).

The old question is useful in finite towns too. Let somebody walk in a town with finitely many houses, where no two signs point to the same house. At some time they come to a house in which they have been before.

:::pause
Take the first time that this happens. Which house is it?
+++
Ask where they came from. It is the house where the walk began. Any other house was entered before, from some house, and now it is entered again. No two signs point to it, so both times one came from the same house. But then that house was seen twice, and earlier.
:::

Without meetings a walk in a finite town comes back to its beginning before it sees any other house again, because any other house would need a second origin. For the same reason [the powers of an element of a finite group come back to $1$](/read/dev.grp.foundations.order-of-power.come-back).

## Two who remember nothing

You walk in an unknown town and can remember none of its houses. Will you ever notice that the way has come back to where it was? Not if you are alone. You may go round a circle for ever, and every house looks new. But [two together][^two] can find out.

[^two]: Computer programs find out in this way whether a calculation has begun to repeat itself, without storing what they have seen. Donald Knuth ascribes the idea to Robert Floyd (*The Art of Computer Programming*, volume 2).

They know the way back to the first house, they see whether they stand together, and they know whether they have met already. They need nothing else. They begin together at the first house. At each move the slow one takes one step and the quick one takes two, and after each move they look whether they stand at the same house. As soon as they do, the slow one goes back to the beginning. From now on both take one step at each move, until they stand together again. (If they have met at the first house, this is so at once.)

::live set-numbers/arrivals show=two

:::pause
What is special about the house at which they stand together the second time? Ask where they came from.
+++
One can reach it in two ways. If a move was needed after the slow one went back, they stood at two different houses one move earlier, for otherwise they would have been together before.

If no move was needed, they had met at the first house itself. Then a sign leads back to it.
:::

*The second meeting is at the fault itself.* If they had to move again after the slow one went back, they stood at two different houses one move before, and the signs of both lead to the place where they meet. If not, they had met at the first house, and a sign leads back to it.

Do they come together at all? In a finite town each of them gets into the circle at some time. Once both are in it, the quick one is some number of houses behind the slow one, and with each move one house less. So they meet, say after $n$ moves. The slow one has made $n$ steps and the quick one $2n$, so $n$ more steps have led from the meeting place back to it. Now the slow one begins again. After $n$ moves it is at the meeting place once more, and so is the other. They meet again then, if they have not met before.

And in $\mathbb{N}$? After $n$ moves the quick one is $n$ houses ahead, and they never meet. *But they never find this out.* After a thousand moves they have noticed nothing that they would not have noticed on a circle of five thousand houses. If there is a fault on their way, it shows itself when they go on long enough. That there is none shows itself at no time.

*So nobody can learn by counting that counting never comes back to where it was. One has to demand it, and this is what the first two postulates do.*

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "And so on" is a definition by recursion: a first value, and a rule for the next one. It is safe where nothing is left over and no place can be reached in two ways.
- To define a map, show that there is a value, and that there is only one. Induction alone gives only the first half. The second is sure for every instruction only if no house has two origins.
- If a second value troubles you, ask where it came from.
- If you have no numbers to count steps with, take what lies in every set that contains the beginning and with each thing the next. In it each thing is the beginning, or comes from another one in it.
- If the way comes back to where it was, this shows itself when one goes on long enough. That it never comes back shows itself at no time, and so one has to demand it.
- It does not matter what the numbers are made of. The first is no next one, every other is the next one of exactly one, and nothing is left over.
:::

## Problems

:::write two-digits short | Two digits instead of one
Now you are told the last *two* digits of $n$. For which of them can you name the last digit of $2^n$? And what is the smallest number of houses in a town with nothing left over in which "begin with $1$, always double, and keep the last digit" can be carried out?
+++
For all except $00$. The last digits of $2^0, 2^1, 2^2, \dots$ are $1, 2, 4, 8, 6, 2, 4, 8, 6, \dots$ From $2$ on they repeat after $4$ steps, and so also after $100$. So two numbers $n \ge 1$ with the same last two digits give the same last digit. Only $n = 0$ is an exception: $2^0 = 1$, while $2^{100}$ ends in $6$. If $n$ ends in $00$, one does not know which it is.

Five houses. At least five are needed, since the values $1, 2, 4, 8, 6$ all occur and each needs a house. Five suffice: one house before a circle of four.
:::

:::write three-definitions short | Three definitions
Somebody defines three maps from $\mathbb{N}$ to $\mathbb{N}$.

- $f(0) = 0$, $f(1) = 1$, and $f(n + 2) = f(n + 1) + f(n)$ for all $n$.
- $h(0) = 5$, and $h(n) = h(n + 1) + 1$ for all $n$.
- $k(0) = k(1) = 0$, and for all $n \ge 1$ both $k(2n) = k(n) + 1$ and $k(2n + 1) = k(6n + 4) + 1$.

One of them exists, and there is only one such map. One does not exist. About the third nobody knows. Which is which, and why?
+++
*$f$ exists.* The rule needs the last two values, so carry both along. The instruction "begin with $(0, 1)$, and make $(b, a + b)$ of $(a, b)$" can be carried out in exactly one way, and $f(n)$ is the first entry of the pair at $n$. Any map $f$ as described gives a solution $n \mapsto (f(n), f(n + 1))$, so there is only one. These are the Fibonacci numbers.

*$h$ does not exist.* It would have to begin $5, 4, 3, 2, 1, 0$, and then $h(6) + 1 = 0$. The line looks like a rule, but what comes after $0$ is no value in $\mathbb{N}$. With values in the integers there is exactly one such map, $h(n) = 5 - n$.

*About $k$ nobody knows.* The value at $2n + 1$ is explained by the value at the larger number $6n + 4$, and not by an earlier one. So the theorem says nothing. Follow the explanations: an even number $m$ leads to $\frac m2$, and an odd one from $3$ on to $3m + 1$. At each step $k$ would fall by $1$, and this can happen only finitely often. So if $k$ exists, one reaches $1$ from every $m \ge 1$. Conversely, if one always reaches $1$, then $k(m)$ must be the number of steps, and this is the only solution. Whether one always reaches $1$ is the Collatz problem, and it is open.
:::

:::write undo-step proof | Undoing a step
Let nothing be left over in a town $N$ with the first house $0$ and the signs $s$. Look for maps $p : N \to N$ with $p(s(n)) = n$ for all $n$. Show that there are at least two such maps exactly if the town satisfies all three postulates.
+++
Let $p$ be such a map. If $s(m) = s(n)$, then $m = p(s(m)) = p(s(n)) = n$. So there is no meeting. Conversely, if there is no meeting, $p$ is settled at every next house, and elsewhere it is free. Since nothing is left over, every house except perhaps $0$ is a next house. So the value of $p$ at $0$ is the only thing that can be free.

Let there be two different maps $p$. Then there is no meeting, and the two differ at a house that is no next house. This is $0$, so there is no way back either, and all three postulates hold.

Now let the postulates hold. Then $p$ must undo $s$ at the next houses, which is possible because $s$ is injective, and $p(0)$ may be any house. There are at least two houses, since $s(0) \ne 0$. So there are at least two maps $p$.
:::

:::write sums proof | Adding never fails
In the town of the ten digits doubling fails. But let any town $N$ be given in which nothing is left over, and perhaps there is a way back or a meeting. Show that for every house $a$ the instruction "begin with $a$, and always take the next house" can be carried out in it. In other words, there is a map $f : N \to N$ with $f(0) = a$ and $f(s(n)) = s(f(n))$ for all $n$.
+++
The first thought is induction on $n$. This gives each house at least one value, and a second one cannot be excluded in this way, since the town may have a fault. But there is another house in the question over which one can do induction: $a$.

Let $A$ be the set of all houses $a$ for which there is such a map. It contains $0$: take the map that leaves every house where it is. Let $a$ be in $A$, with the map $f$. Put $f'(n) = s(f(n))$. Then $f'(0) = s(a)$, and $f'(s(n)) = s(f(s(n))) = s(s(f(n))) = s(f'(n))$. So $s(a)$ is in $A$. Since nothing is left over, $A = N$.

So $a + n$ makes sense in every such town, as it does on a clock. This is why the gap in Landau's lectures could be closed for sums by such a short argument. Landau owed it to László Kalmár. For powers it cannot be done, as the digits show.
:::

:::write necessary proof | If the rule sees only the value
Let $N$ be a set with an element $0$ and a map $s : N \to N$. Suppose that for every set $Y$, every $c \in Y$ and every map $g : Y \to Y$ there is exactly one map $r : N \to Y$ with $r(0) = c$ and $r(s(n)) = g(r(n))$ for all $n$. Here the rule sees only the value, and never the house. Show that $N$ satisfies the three postulates all the same.
+++
*Where from* cannot be used as it stands, because its rule looks at the house. So the values must carry the house along with them.

*No way back.* Let $Y = \lbrace 0, 1 \rbrace$, $c = 0$ and $g(y) = 1$ for both $y$. Then $r(0) = 0$ and $r(s(n)) = 1$ for all $n$. So $s(n) \ne 0$ for all $n$.

*No meeting.* Let $Y = N \times N$, $c = (0, 0)$ and $g(a, b) = (s(a), a)$: the present house, and the one before. The map $r$ gives each $n$ a pair $(a(n), b(n))$ with $a(0) = 0$ and $a(s(n)) = s(a(n))$. The map that sends each $n$ to itself also has these two properties, so $a(n) = n$, because there is only one. Then $b(s(n)) = a(n) = n$. So $n$ can be read off from $s(n)$, and $s(m) = s(n)$ implies $m = n$.

*Nothing left over.* Let $A$ contain $0$ and with each $n$ also $s(n)$. Let $Y = A$, $c = 0$, and let $g$ be the map $s$ on $A$. There is a map $r : N \to A$ with $r(0) = 0$ and $r(s(n)) = s(r(n))$. Read it as a map to $N$. The map that sends each $n$ to itself has the same properties, so $r(n) = n$. But $r(n)$ is in $A$. So $A = N$.
:::

:::write decimals proof | Why the decimals of a fraction repeat
Let $\frac pq$ be a fraction in lowest terms between $0$ and $1$. Divide $p$ by $q$ by hand, without ever stopping. For $\frac17$ one gets $0.142857\,142857\dots$, and for $\frac1{12}$ one gets $0.08333\dots$ Why do the decimals always repeat in the end, and for which fractions do they repeat from the first place after the point?
+++
One may first look for a pattern in the decimals, and find none. The digits do not decide one another: in $\frac1{17} = 0.05882352\dots$ the first $5$ is followed by an $8$, and the second by a $2$. What decides everything that follows is the *remainder*. At each step one writes a zero behind it and divides again by $q$.

So the division is a walk. The houses are the remainders $0, 1, \dots, q - 1$, the walk begins at $p$, and after $x$ comes the remainder of $10x$ on division by $q$. The digit written on this step is the whole part of $\frac{10x}q$, so it depends only on the house. There are finitely many houses, so some house comes twice, and from there on everything repeats.

When does the walk come back to its beginning? Suppose first that $q$ has no common divisor with $10$ except $1$. If $x$ and $y$ have the same next house, then $q$ divides $10(x - y)$, and so it divides $x - y$. This number lies between $-q$ and $q$, so $x = y$. There is no meeting, and the first house that comes twice is the beginning. The decimals repeat from the first place.

Conversely, let them repeat from the first place, always after $k$ digits, and let $a$ be the whole number that the first $k$ digits form. Multiplying by $10^k$ moves the point by $k$ places. So $10^k \cdot \frac pq = a + \frac pq$, and $(10^k - 1)\,p = a q$. Since $p$ and $q$ have no common divisor except $1$, $q$ divides $10^k - 1$. This number is divisible neither by $2$ nor by $5$, and so $q$ is not either.

So the decimals of a fraction in lowest terms repeat from the first place exactly if $q$ is divisible neither by $2$ nor by $5$.
:::
