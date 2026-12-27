---
id: dev.set.maps.quotient.what-a-map-forgets
title: What does a map forget?
status: draft
commission: the reading "forget" of the inquiry "maps" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.maps.quotient.what-a-map-forgets/checks/
mathematics: dev.set.maps.quotient.what-a-map-forgets/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take a fraction and add its numerator to its denominator. From $\frac12$ you get $3$. From $\frac24$ you get $6$. But $\frac12$ and $\frac24$ are the same number. So what is the sum of numerator and denominator of *the number one half*?

There is no such thing. We asked about the way of writing, and a number does not know how it was written.

Now change the rule a little, and divide the sum by the denominator. From $\frac12$ you get $\frac32$, and from $\frac24$ you get $\frac64$. This time it is the same number. Also $\frac36$ gives $\frac96$, and $\frac{-5}{-10}$ gives $\frac{-15}{-10}$. The rule seems to be safe. But every number can be written in infinitely many ways, and nobody can try them all.

:::write guess line
How can one tell whether a rule for fractions is a rule for numbers? Guess in one line.
:::

## What a map cannot tell apart

Send every integer to its remainder on division by $3$. The remainder is $0$, $1$ or $2$, also for negative numbers: $-2 = 3 \cdot (-1) + 1$. This map [sorts the integers][^sorted]. The numbers $-2$, $1$, $4$ and $7$ all become $1$, and whoever is told only the remainder cannot tell them apart.

[^sorted]: ![sorted]
  The integers from $-3$ to $8$, sorted by their remainder on division by $3$.

Every map sorts in this way. For any map $f : X \to Y$ write $x \sim y$ if $f(x) = f(y)$. What can we say about this [relation][^relation], if we know nothing about $f$? Three things at least, and we know them because they are true of *equality*:

[^relation]: A *relation* on $X$ settles for any two elements $x$ and $y$, in this order, whether $x$ is related to $y$. One may think of it as the set of all pairs $(x, y)$ for which the answer is yes. The relation $\le$ on the integers is an example.

:::atom grp.order.equivalence-relation | Equivalence relations
A relation $\sim$ on a set $X$ is an *equivalence relation* if for all $x, y, z \in X$

- $x \sim x$ (it is *reflexive*);
- if $x \sim y$, then $y \sim x$ (it is *symmetric*);
- if $x \sim y$ and $y \sim z$, then $x \sim z$ (it is *transitive*).

The *class* of $x$ is the set $[x]$ of all $y \in X$ with $x \sim y$.
:::

:::aloud
$x \sim y$ | x is related to y
$[x]$ | the class of x
:::

If the relation comes from a map $f$, the class of $x$ consists of all elements that have the same value as $x$. It is the [fibre][^fibre] of $f$ over $f(x)$. For the remainders, $[1] = \lbrace \dots, -2, 1, 4, 7, \dots \rbrace$, and $[4]$ is the same set. One can also describe the relation without speaking of remainders: $x \sim y$ exactly if [$x - y$ is a multiple of $3$][^difference].

[^fibre]: The fibre of $f : X \to Y$ over $y \in Y$ is the set of all solutions $x$ of $f(x) = y$. See [When can a map be undone?](/read/dev.set.maps.composite.the-way-back) In other words, it is [the preimage](/read/dev.set.maps.there-and-back.questions-at-a-distance) of the set $\lbrace y \rbrace$.

[^difference]: Let $x = 3k + r$ and $y = 3l + s$, with remainders $r$ and $s$ from $0$ to $2$. Then $x - y = 3(k - l) + (r - s)$. This is a multiple of $3$ exactly if $r - s$ is. But $r - s$ lies between $-2$ and $2$, so then $r = s$. [More about these classes](/atom/set.maps.eg-remainders).

::drills laws

:::pause
Is the first law superfluous? *From $x \sim y$ follows $y \sim x$, and from both together $x \sim x$.* Test this on the integers, with $x \sim y$ if $xy$ is odd.
+++
The relation is symmetric and transitive, because it says that both numbers are odd. But $2 \sim 2$ is false. The argument begins with "from $x \sim y$", and $2$ is related to nothing. It proves $x \sim x$ only for those $x$ that are related to something.
:::

## Relations, pieces, maps

Every map gives an equivalence relation. Does every equivalence relation come from a map? We would have to give each $x$ a value, and the same value to $x$ and $y$ exactly if $x \sim y$. Only the relation is given. What could the value be?

The class. Send $x$ to $[x]$. For this to work, two things must be true.

*If $x \sim y$, then $[x] = [y]$.* Let $z$ be in $[y]$, that is, $y \sim z$. Then $x \sim z$, and $z$ is in $[x]$. Since also $y \sim x$, the same argument shows that every element of $[x]$ is in $[y]$.

*If $[x] = [y]$, then $x \sim y$.* For $y$ lies in $[y]$, so it lies in $[x]$.

Even less is enough for the second conclusion. If the classes have even one element $z$ in common, then $x \sim z$ and $z \sim y$, so $x \sim y$, and the classes are equal. So classes never overlap partly. And every $x$ lies in a class, namely in its own. The classes cut $X$ into pieces.

:::atom grp.order.equivalence-and-partition | Relations and pieces
A *partition* of a set $X$ is a set of non-empty subsets of $X$, called *blocks*, such that every element of $X$ lies in exactly one block.

- The classes of an equivalence relation on $X$ form a partition of $X$.
- For every partition of $X$, "$x$ and $y$ lie in the same block" is an equivalence relation, and its classes are the blocks.
:::

So we have [three descriptions of one thing][^five]: a relation that obeys three laws, a cutting into pieces, and a map, as far as only its fibres matter. With the relation one checks. With the pieces one sees. With the map one calculates.

[^five]: ![five]
  Each row is one of the five ways to sort three elements. Left: points that are joined lie in one piece. Middle: a table of all pairs, dark if they are related. Right: a map with these fibres.

::drills ways

## One element out of many

Now comes a step that is easy to say and that is taken everywhere in mathematics. *Declare related elements to be the same, and go on as if they were.*

:::atom grp.order.quotient-set | The set of classes
Let $\sim$ be an equivalence relation on $X$. The *quotient* of $X$ by $\sim$ is the set of classes,

$$X/{\sim} = \lbrace [x] : x \in X \rbrace .$$

The *projection* $\pi : X \to X/{\sim}$ sends $x$ to $[x]$. It is surjective, and $\pi(x) = \pi(y)$ exactly if $x \sim y$. An element of a class is called a *representative* of it.
:::

:::aloud
$X/{\sim}$ | X modulo the relation
$\pi(x)$ | pi of x
:::

For the remainders on division by $3$ the quotient has three elements. The rational numbers can be made in this way too. One begins with the pairs $(a, b)$ of integers with $b \ne 0$, and relates $(a, b)$ and $(c, d)$ if $ad = bc$. [This is an equivalence relation][^cancel]. The class of $(a, b)$ is the number $\frac ab$. So $(1, 2)$ and $(2, 4)$ are two representatives of one class, and this class is the number $\frac12 = \frac24$.

[^cancel]: Only the third law needs a calculation. Let $ad = bc$ and $cf = de$. Then $adf = bcf = bde$, and since $d \ne 0$, we have $af = be$.

And now we can say what went wrong at the beginning. To define a map on $X/{\sim}$, one would like to say: *take a representative $x$ of the class, and do $f$ with it*. But somebody else takes another representative. The result has to be the same.

:::atom grp.order.well-defined-map | Rules with representatives
Let $\sim$ be an equivalence relation on $X$, and let $f : X \to Y$ be a map. There is [a map $\bar f : X/{\sim} \to Y$ with $\bar f([x]) = f(x)$][^triangle] for all $x \in X$ exactly if

$$x \sim y \quad\text{implies}\quad f(x) = f(y) .$$

There is only one such $\bar f$. It is injective exactly if $f(x) = f(y)$ also implies $x \sim y$.
:::

[^triangle]: ![triangle]
  First the projection, then $\bar f$: together this is $f$. If there is such an $\bar f$, one says that the rule $[x] \mapsto f(x)$ is *well defined*.

:::aloud
$\bar f$ | f bar
:::

If there is $\bar f$, then from $[x] = [y]$ follows $f(x) = \bar f([x]) = \bar f([y]) = f(y)$. Conversely, let $f$ give the same value to related elements. Then on each class it has exactly one value, because a class is not empty. Let $\bar f$ send the class to this value. There was no choice, so $\bar f$ is the only one. And $\bar f([x]) = \bar f([y])$ says $f(x) = f(y)$. So $\bar f$ is injective exactly if $f(x) = f(y)$ is possible only for $[x] = [y]$, that is, for $x \sim y$.

So nobody needs to try all the ways of writing a fraction. It is enough to compare two at a time, if one allows any two. Let $\frac ab = \frac cd$, that is, $ad = bc$. For the rule $\frac ab \mapsto \frac{a+b}{b}$ we have to compare $(a + b)d$ with $b(c + d)$. The first is $ad + bd$, the second $bc + bd$, and they are equal. The rule is safe.

:::pause
There is an even shorter reason. What does the rule do to the *number* $\frac ab$?
+++
It adds $1$, because $\frac{a+b}{b} = \frac ab + 1$. If a rule can be said without mentioning a representative, there is nothing to check.
:::

:::pause no
Take a whole number $x \ge 0$, and tell somebody only its remainder on division by $3$. Can they find the remainder of $2^x$ on division by $3$?
+++
No. The numbers $1$ and $4$ have the same remainder. But $2^1 = 2$ has the remainder $2$, and $2^4 = 16$ has the remainder $1$.

What should they be told instead? Whether $x$ is even or odd. Since $2^2 = 3 + 1$, multiplying by $2^2$ does not change the remainder. The powers $1, 2, 4, 8, 16, \dots$ have the remainders $1, 2, 1, 2, 1, \dots$. The rule was not bad. It was given on the wrong classes.
:::

::drills rules

::live set-maps/told

## What every map is made of

Let us use this on the relation that a map $f$ brings along itself: $x \sim y$ if $f(x) = f(y)$. Then the condition holds in both directions, and $\bar f$ is injective. A map can fail to be a bijection for two reasons, because it takes values twice, and because it misses elements of the target. The first fault has been repaired in the source. The second is easy to repair in the target: keep only the values.

:::atom grp.order.canonical-factorisation | Sort, match, include
Let $f : X \to Y$ be a map, and let $x \sim y$ mean $f(x) = f(y)$. Then $f$ is [composed of three maps][^stages]

$$X \to X/{\sim} \;\to\; f(X) \to Y .$$

The first is the projection $x \mapsto [x]$, which is surjective. The second is $[x] \mapsto f(x)$, a bijection. The third is the inclusion $y \mapsto y$, which is injective.
:::

[^stages]: ![stages]
  A digit is sent to the last digit of its square. From above: ten digits, six classes, six values, and the values among all ten digits. The hollow ones are not values.

So all that a map forgets, it forgets in the first step. In the second nothing happens but a change of names, and in the third the values are only seen as elements of $Y$. The sentence returns wherever sets carry calculations, for example [when a subspace is made zero](/read/dev.lin.spaces.quotient.make-it-zero). If $f$ respects the calculations, then one can calculate with classes by means of representatives, because the class of the result depends only on the classes. Then all three maps respect the calculations.

::live set-maps/stages

::drills factor

## Does it matter what a class is?

An element of $X/{\sim}$ is a set of elements of $X$. For the remainders on division by $3$ it is an infinite set of integers. But one rarely thinks of these sets. One says $0$, $1$, $2$, or thinks of a clock with three hours. Is this cheating?

Let us see what we *need* of the classes. We spoke of the values of $f$ on a class. We could as well have said: the values of $f$ at those elements that $\pi$ sends to one point. Then all that is needed is that $\pi$ is surjective, and that $\pi(x) = \pi(y)$ holds exactly if $x \sim y$. What the elements of $X/{\sim}$ *are* plays no part. So let us admit everything that does the same work.

:::atom cat.forks.scheme | Whatever does the work
Let $\sim$ be an equivalence relation on $X$. A set $Q$ with a map $q : X \to Q$ *does the work of a quotient* of $X$ by $\sim$ if $q$ is surjective and

$$q(x) = q(y) \quad\text{exactly if}\quad x \sim y .$$
:::

The set $\lbrace 0, 1, 2 \rbrace$ with the remainder does the work for our example. Now let $Q$ with $q$ and $Q'$ with $q'$ both do the work for the same relation. Then $q(x) \mapsto q'(x)$ is a rule with representatives. It gives every element of $Q$ a value, since $q$ is surjective, and it is well defined: from $q(x) = q(y)$ follows $x \sim y$, and then $q'(x) = q'(y)$. In the same way $q'(x) \mapsto q(x)$ is a map back, and the two undo each other.

:::atom cat.forks.scheme-comparison | Only the names differ
Let $Q$ with $q$ and $Q'$ with $q'$ both do the work of a quotient of $X$ by $\sim$. There is exactly one map $g : Q \to Q'$ with $g \circ q = q'$, and it is a bijection.
:::

For example, let $x \sim y$ mean that the integers $x$ and $y$ are both even or both odd. The remainder on division by $2$ does the work, with the values $0$ and $1$. So does $x \mapsto (-1)^x$, with the values $1$ and $-1$. The bijection translates $0$ into $1$ and $1$ into $-1$.

So it does not matter what the elements of a quotient are. What does? *The maps that leave it.* To give a map from $Q$ to any set $Y$ is the same as to give a map from $X$ to $Y$ that has equal values on related elements. For $X/{\sim}$ we have proved this, and the bijection carries it to every $Q$ that does the work. It is called the *universal property* of the quotient, and in most cases it is all that one needs to know. [The set of all pairs is known by the maps that arrive][^product], and a quotient by those that leave.

[^product]: To give a map to the pairs $(x, y)$ is to give two maps, one for each entry. See [What does a product know of its factors?](/read/dev.cat.products.comparison.known-by-arrows) There, too, exactly one matching of two candidates respects their maps.

## If only a few pairs are given

A lamp shines each day in one colour. It has done so for ever, and always will. Its colours repeat after $4$ days: any two days that lie $4$ days apart have the same colour. They also repeat after $6$ days.

:::pause
How many different colours can the lamp have at most?
+++
Two. Go [six days forwards and four days back][^lamp]. The colour is the same after each step, so any two days that lie $2$ days apart have the same colour. All even days have one colour, and all odd days have one. These may be different, because $4$ and $6$ are even.
:::

[^lamp]: ![lamp]
  Above, a step of six days. Below, a step of four days back. Together they lead two days on.

::live set-maps/lamp

Here a relation was given that is far from being an equivalence relation: day $n$ with day $n + 4$, and day $n$ with day $n + 6$. More pairs followed from it. In the same way one [glues the ends of a thread](/read/dev.top.built.quotient-map.the-superfluous-point) and gets a circle, by naming one single pair of points. What follows from a few given pairs?

There are two ways to answer. *From above:* look at all equivalence relations that hold for the given pairs, and relate $x$ and $y$ if every one of them does. There is at least one, the relation that holds always. What all of them say together holds for the given pairs and obeys the three laws, because each of them does. *From below:* begin at $x$ and walk along the given pairs, forwards or backwards, in finitely many steps. Whatever is reached has to be related to $x$. And "reached by such a walk" is an equivalence relation: one may stand still, go back, and walk on after arriving. It holds for the given pairs, for each of them is a walk of one step.

:::atom grp.order.generated-equivalence | What follows from given pairs
Let $R$ be a relation on a set $X$. Among the equivalence relations that hold for all pairs of $R$ there is a smallest one. It relates $x$ and $y$ exactly if there are $n \ge 0$ and elements

$$x = x_0, \; x_1, \; \dots, \; x_n = y$$

such that for each $i$ from $1$ to $n$ the pair $(x_{i-1}, x_i)$ or the pair $(x_i, x_{i-1})$ belongs to $R$.
:::

*Smallest* means that it relates two elements only if every other one does. It is called the equivalence relation *generated* by $R$. The first way shows that it exists, and says nothing about how to find it. The second finds it.

::proofs above-below

::drills generated

What does one have to know in order to define a map on the quotient? One expects: first find the generated relation, then test the map on all related pairs. But let $f : X \to Y$ have the same value on each *given* pair. The relation $f(x) = f(y)$ is an equivalence relation, as we saw at the beginning, and it holds for the given pairs. So it holds for everything that follows from them.

> A map that respects the given pairs respects all that follows from them.

So one need not know what follows. The lamp has told us this already. Its colours are a map that respects the steps of $4$ and of $6$ days, and it had to respect the steps of $2$, whether anybody had noticed them or not.

:::recall guess
This is what you guessed. A rule for fractions is a rule for numbers exactly if any two ways of writing the same number lead to the same result.
:::

:::write whole-proof proof | A map on the classes, with nothing in front of you
Let $\sim$ be an equivalence relation on a set $X$, let $\pi : X \to X/{\sim}$ be the projection, and let $f : X \to Y$ be a map. Prove that there is a map $\bar f : X/{\sim} \to Y$ with $\bar f \circ \pi = f$ if and only if $x \sim y$ implies $f(x) = f(y)$, and that there is never more than one.
+++ hint
For one direction, what does $\pi$ do to related elements?
+++ hint
For the other, let $C$ be a class. How many values does $f$ take on $C$? You have to exclude two things.
+++
Let $\bar f \circ \pi = f$, and let $x \sim y$. Then $\pi(x) = \pi(y)$, so $f(x) = \bar f(\pi(x)) = \bar f(\pi(y)) = f(y)$.

Conversely, let $x \sim y$ imply $f(x) = f(y)$. Let $C$ be a class. It is not empty, so $f$ takes at least one value on $C$. Any two elements of $C$ are related, so $f$ takes at most one value on $C$. Let $\bar f(C)$ be this value. For $x \in X$ the element $x$ lies in the class $\pi(x)$, so $\bar f(\pi(x)) = f(x)$.

Let $g$ be another map with $g \circ \pi = f$. Every class is $\pi(x)$ for some $x$, and $g(\pi(x)) = f(x) = \bar f(\pi(x))$. So $g = \bar f$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a rule begins with "take a representative", take any two of the same class and compare the results.
- Better still, say the rule without a representative. Then there is nothing to compare.
- To see that something is an equivalence relation, find a map and say "the same value".
- Do not ask what the elements of a quotient are. Ask which maps leave it.
- If a few pairs generate the relation, test a map on these pairs only. The rest follows.
:::

## Problems

The last part of the first problem uses a fact about integers: if $m$ and $n$ have no common divisor greater than $1$, then there are integers $u$ and $v$ with $um + vn = 1$. This is known as the theorem of Bézout. [Why it is true](/read/dev.nt.division.linear-equation.reached-from-two) is a question of its own. The symbol $X/{\sim} \times X/{\approx}$ stands for the set of all pairs of a class of $\sim$ and a class of $\approx$. *Congruence modulo $m$* relates $x$ and $y$ if $x - y$ is a multiple of $m$.

::problem x.set.maps.two-quotients

:::write wrong-sum proof | How not to add fractions
A team has won $1$ of $2$ games, and then $1$ of $3$. Altogether it has won $2$ of $5$. So let us "add" fractions with positive denominators like this: from $\frac ab$ and $\frac cd$ make $\frac{a+c}{b+d}$.

1. Show that this is not a rule for numbers.
2. Let $p < q$ be two rational numbers. Show that the result lies strictly between $p$ and $q$, however one writes $p = \frac ab$ and $q = \frac cd$ with positive denominators.
3. Show that *every* rational number strictly between $p$ and $q$ is the result for some way of writing $p$ and $q$.
+++ hint
Replace $a$ by $bp$ and $c$ by $dq$.
+++ hint
The result is $\lambda p + \mu q$ with $\lambda + \mu = 1$. What are $\lambda$ and $\mu$? For the last part, first write a number between $p$ and $q$ in this form.
+++
1. From $\frac12$ and $\frac13$ one gets $\frac25$, and from $\frac24$ and $\frac13$ one gets $\frac37$. These are different numbers.

2. Since $a = bp$ and $c = dq$, the result is $\frac{bp + dq}{b + d}$. Subtract $p$: the difference is $\frac{d(q - p)}{b + d} > 0$. Subtract the result from $q$: the difference is $\frac{b(q - p)}{b + d} > 0$.

3. Let $s$ be rational with $p < s < q$, and let $\mu = \frac{s - p}{q - p}$. Then $0 < \mu < 1$ and $s = (1 - \mu)p + \mu q$. Write $\mu = \frac mn$ with whole numbers $0 < m < n$. Let $k > 0$ be a common multiple of a denominator of $p$ and a denominator of $q$. Then $p$ can be written with the denominator $b = (n - m)k$ and $q$ with the denominator $d = mk$. Now $b + d = nk$, and the result is $\frac{(n - m)p + mq}{n} = s$.

So the result is [an average](/read/dev.grp.actions.torsor.points-without-origin) of $p$ and $q$ with the weights $\frac{b}{b+d}$ and $\frac{d}{b+d}$: the larger denominator pulls harder. The team did nothing wrong. "$1$ of $2$" and "$2$ of $4$" are the same share, but not the same games, and here the number of games counts.
:::
