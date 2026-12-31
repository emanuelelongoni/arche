---
id: dev.ana.measure.generator.four-boxes
title: How few sets decide a measure?
status: draft
commission: the reading "how-few-sets-decide-a-measure" of the inquiry "measure" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.measure.generator.four-boxes/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Four boxes stand in a row. Together they hold one kilogram of sand. You may put [the first two boxes][^boxes] on the scales together, and then the second and the third together. Each time the scales show half a kilogram.

[^boxes]: ![boxes]
  Two weighings, each of half a kilogram. The third one, of all four boxes, gives one kilogram.

How much sand is in the second box?

:::pause
Find two answers that are far apart.
+++
Each box may hold a quarter of a kilogram. Or the second and the fourth box hold half a kilogram each, and the other two are empty. Both agree with everything the scales have shown. In the first case the second box holds $\frac14$, and in the second case $\frac12$.
:::

You have weighed two sets of boxes, and you do not know what is in the box that they have in common.

Now put the line in the place of the boxes. The [Borel sets][^borel] of the line are all sets that one gets from intervals by complements and unions of sequences, in as many rounds as one likes. Nobody can list them, and most of them nobody will ever see. Suppose that two measures give each bounded interval the same finite value. *Do they agree on all Borel sets?* If the answer were no, we could never know a measure, for all we ever calculate are the values of simple sets.

[^borel]: A *measure* gives each set of a system a value from $0$ to $\infty$. The empty set gets $0$, and values add up along sequences of sets no two of which have a common point. The length is one: [What is length for a complicated set?](/read/dev.ana.length.dust.half-a-stick)

:::write guess line
What do you believe? Can two different measures agree on all intervals? What did the scales lack that intervals have?
:::

## What goes through by itself

Borel sets are made step by step. So let us follow the steps. Let $\mu$ and $\nu$ be two measures on the same sets, and let both give the whole space $X$ the same finite value. Put all sets on which they agree into a collection $\mathcal D$. We hope that nothing leads out of $\mathcal D$. Then everything that is made from simple sets in $\mathcal D$ is in $\mathcal D$ too.

:::pause
Try each step. If $A$ and $B$ are in $\mathcal D$, is the complement of $A$? Is $B \setminus A$, if $A$ lies in $B$? Is the union of a growing sequence of sets in $\mathcal D$? Is $A \cap B$, what the two have in common?
+++
- *Complement and difference:* yes. $\mu(B \setminus A) = \mu(B) - \mu(A)$, and the same for $\nu$. One may subtract, because all values are finite.
- *Growing union:* yes. The value of the union [is the limit][^limit] of the values, for both measures.
- *What two sets have in common:* no. The boxes show it.
:::

[^limit]: The value of the union of a growing sequence is the limit of the values. [Limits of sets](/atom/ana.measure.continuity)

So the plan breaks at one place only. It is a different story [from groups][^groups]. If two homomorphisms agree on some elements, the elements on which they agree form a subgroup, and so they agree on everything that can be made from the first ones. The sets on which two measures agree need not be closed under all steps.

[^groups]: [What does a set of elements generate?](/read/dev.grp.foundations.generated-subgroup.what-you-can-reach) The smallest system of sets that contains some given ones and is closed under some steps is found as there: it is what all such systems have in common.

::drills boxes

::live ana-measure/weigh

## Ask it only of the simple sets

The boxes fail because nobody weighed what the two sets have in common. For intervals this cannot happen. What two intervals have in common is an interval again, or empty. So let us ask for it, but only from the simple sets. Is this enough? The trouble may come back one step later, when the sets are no longer simple.

Call a collection *good* if it contains all simple sets and is closed under two steps: differences $B \setminus A$ with $A$ in $B$, and unions of growing sequences. What all good collections have in common is good. It is the smallest good collection. Call it $\mathcal D_0$. It holds only sets that are there for a reason.

:::atom ana.measure.generator | Two measures that agree on simple sets
Let $\mathcal E$ be a collection of subsets of $X$ that contains $X$ and with any two sets also what they have in common.

- Every collection that contains $\mathcal E$ and is closed under differences $B \setminus A$ with $A \subseteq B$ and under unions of growing sequences contains all sets that arise from $\mathcal E$ by complements and unions of sequences.
- Two finite measures on these sets that agree on $\mathcal E$ are equal.
:::

*Proof.* The heart is this claim: with two sets, $\mathcal D_0$ contains what they have in common. We know it [for two simple sets][^square], and we want it for any two. The trick is to fix one set and to let the other one move.

[^square]: ![square]
  Each point of the square is a pair of sets. At first we know the claim for two simple sets, then for one simple set and any other, then for all pairs.

*Fix a simple set $E$.* Look at all sets $A$ in $\mathcal D_0$ for which $A \cap E$ is in $\mathcal D_0$. All simple sets are among them. And these sets are closed under the two steps, for

$$\begin{aligned}(B \setminus A) \cap E &= (B \cap E) \setminus (A \cap E), \\ (A_1 \cup A_2 \cup \cdots) \cap E &= (A_1 \cap E) \cup (A_2 \cap E) \cup \cdots .\end{aligned}$$

So they form a good collection. It lies in $\mathcal D_0$, and $\mathcal D_0$ is the smallest one. So it is all of $\mathcal D_0$.

*Now fix any set $E$ of $\mathcal D_0$.* Look again at all sets $A$ in $\mathcal D_0$ for which $A \cap E$ is in $\mathcal D_0$. This time the simple sets are among them because of what we have just shown. The two steps are the same as before. So again it is all of $\mathcal D_0$. This proves the claim.

*The rest is easy.* Complements are differences, for $X$ is in $\mathcal E$. With complements and common parts we have unions of two sets, and so of finitely many. The union of any sequence is the union of the growing sequence $A_1$, $A_1 \cup A_2$, $A_1 \cup A_2 \cup A_3$, and so on. So $\mathcal D_0$ contains everything that arises from $\mathcal E$, and so does each good collection.

The sets on which two finite measures agree form a good collection, if $\mathcal E$ is among them. So they are all sets. $\blacksquare$

:::pause
The second round uses the same two formulas as the first one. Why could one not begin with it?
+++
For an arbitrary set $E$ of $\mathcal D_0$ one does not know at the beginning that $A \cap E$ is in $\mathcal D_0$ for the simple sets $A$. This is the place where the collection could fail to be good. The first round delivers just that, with the roles exchanged: there $E$ was simple and $A$ arbitrary.
:::

*Fix one, move the other, twice.* This trick is worth a name, since it returns whenever a claim about two things is known only for simple ones.

:::recall guess
On an interval of finite length nobody can find two different measures that agree on all intervals in it, if the values are finite. Two intervals never hide what they have in common.
:::

::drills proof

## When the whole is infinite

The length of the line is infinite, and then one cannot subtract. Is it only the proof that fails?

Count fractions. For a set $B$ of numbers let $\mu(B)$ be the number of fractions in $B$, and let $\nu(B) = 2\mu(B)$. Both are measures. An interval that is longer than a point contains infinitely many fractions, so both give it the value $\infty$. They agree on all intervals $[a, b)$ with $a < b$, and on the whole line. But a single fraction has the value $1$ for one and $2$ for the other. So the claim is false without a condition.

[The remedy][^windows] is to look through windows.

[^windows]: ![windows]
  Larger and larger windows. In each one the values are finite, and there the theorem holds.

:::pause
As before, $X$ is simple, and with two sets what they have in common. Suppose that there is a growing sequence of simple sets $X_1, X_2, \dots$ whose union is $X$, and that $\mu$ and $\nu$ are finite on each $X_n$. They agree on all simple sets. Show that they are equal.
+++
Look at $\mu(B \cap X_n)$ as a function of $B$, with $n$ fixed. It is a finite measure, and so is $\nu(B \cap X_n)$. If $B$ is simple, so is $B \cap X_n$, and the two agree. By the theorem they agree for all $B$. Now let $n$ grow. The sets $B \cap X_n$ grow to $B$, and the limits are $\mu(B)$ and $\nu(B)$.
:::

For the line take as simple sets the intervals $[a, b)$, the empty set and the whole line, and as windows $[-n, n)$. So two measures on the Borel sets of the line that agree on all intervals $[a, b)$, with *finite* values, are equal. Our first question has the answer yes.

## The only volume

What do we expect of a volume in space? That a cube has a finite volume, and that nothing changes when a set is moved to another place. This seems to be very little. How many measures behave like this?

Let $\mu$ be a measure on the Borel sets of the plane that does not change when a set is translated. The unit square, with its left and lower edge but without the other two, has the finite value $c$.

:::pause
Cut the unit square into [four equal squares][^cube]. What is the value of each? And of a square of side $\frac18$?
+++
The four squares are translates of each other, so they have the same value, and together they have $c$. Each has $\frac c4$. In the same way a square of side $\frac18$ has the value $\frac c{64}$. This is $c$ times its area.
:::

[^cube]: ![cube]
  Halve the sides again and again. Two squares of this kind have no common point, or one contains the other.

So $\mu$ and $c$ times the area agree on all squares that arise in this way. Two of them have nothing in common, or one lies in the other. So these squares, together with the empty set, are simple sets as in the theorem. Every open set [is a union of a sequence][^open] of such squares, and so all Borel sets in the unit square arise from them. By the theorem $\mu$ and $c$ times the area agree there. By translations and unions of sequences they agree everywhere.

[^open]: Around each point of an open set there is such a square inside the set, if the side is short enough. And there are only countably many such squares.

:::atom ana.lebesgue.unique | There is only one volume
Let $\mu$ be a measure on the Borel sets of $\mathbb R^n$ that does not change under translations, and let the cube $[0, 1)^n$ have the finite value $c$. Then $\mu$ is $c$ times the volume.
:::

Everything else about volume comes for free. Has a square of side $\frac13$ the ninth part? It must. Has a line in the plane [the area $0$][^line]? It must. Nobody asked for it.

[^line]: Take a piece of the line of length $1$. Move it by $\frac1n$ across its direction, for $n = 1, 2, 3, \dots$ These copies have no common point and lie in one square of side $3$. All have the same area, so it is $0$.

One can turn this around. If you want to show that some measure is the volume, you need not calculate it for strange sets. Show that translations do not change it, and look at one cube. This is how one finds [what a linear map does to every volume][^det].

[^det]: Another way with the same idea: among all functions of $n$ vectors that behave like a signed volume there is only one, up to a factor. [Why are all volumes multiples of one?](/read/dev.lin.det.unique.twenty-seven-terms)

::drills volume

## Does every price list come from a measure?

We know now that there is at most one measure with given values on simple sets, if there are windows with finite values. Is there one at all? For the length this was real work, one page long. Must we do it again each time?

Let the simple sets form an *algebra*: $X$ is simple, complements of simple sets are simple, and unions of two simple sets are simple. Each simple set $A$ has a price $\mu_0(A)$ from $0$ to $\infty$, and the empty set costs $0$.

:::write rebuild short | Build it again
Remember how the length of a complicated set was built from the lengths of intervals. Say in three sentences how one builds a measure from the prices of simple sets. Where will there be something to prove?
+++ hint
First a price for every set. Then the sets that cut well.
+++
The outer price $\mu^*(T)$ of any set $T$ is the greatest lower bound of the total prices of all sequences of simple sets that cover $T$. A set $A$ cuts well if $\mu^*(T) = \mu^*(T \cap A) + \mu^*(T \setminus A)$ for every $T$. The sets that cut well are closed under complements and unions of sequences, and on them $\mu^*$ is a measure. To prove are two things: that the simple sets cut well, and that a simple set has as outer price its old price, so that no clever cover makes it cheaper.
:::

*Simple sets cut well.* If the sets $A_1, A_2, \dots$ cover $T$, then the sets $A_k \cap A$ cover the part of $T$ in $A$, and the sets $A_k \setminus A$ cover the rest. All these are simple, and the prices of the two parts of $A_k$ add up to its price. So a cut costs nothing.

*No simple set gets cheaper.* Let the simple sets $A_1, A_2, \dots$ cover a simple set $A$. Take from each $A_k$ only what lies in $A$ and was not covered before. These are simple sets without common points, and their union is exactly $A$. Each costs at most as much as $A_k$. We would be finished if we knew that *their prices add up to the price of $A$*.

This is the only thing one has to know, and it speaks of simple sets alone.

:::atom ana.length.extension | A measure from an algebra of simple sets
Let $\mathcal A_0$ be an algebra of subsets of $X$, and let $\mu_0$ give each set of $\mathcal A_0$ a value from $0$ to $\infty$, with $\mu_0(\varnothing) = 0$. Suppose that

$$\mu_0(A_1 \cup A_2 \cup \cdots) = \mu_0(A_1) + \mu_0(A_2) + \cdots$$

for all sequences of sets in $\mathcal A_0$, no two with a common point, whose union is in $\mathcal A_0$.

Then there is a measure with these values, on all sets that arise from $\mathcal A_0$ by complements and unions of sequences. If $X$ is the union of a sequence of sets in $\mathcal A_0$ with finite values, there is only one.
:::

Is the condition not clear, if the prices add up for finitely many sets? Try to measure the fractions. The simple sets are now the finite unions of sets of fractions $x$ with $a \le x < b$. The price of such a piece is $b - a$, and pieces from $-\infty$ or to $\infty$ cost $\infty$. For finitely many sets the prices add up.

:::pause
Is there a measure on sets of fractions with these values?
+++
No. A single fraction $q$ lies in all the pieces $q \le x < q + \frac1n$, so it could have at most the value $\frac1n$, for every $n$, and so it has the value $0$. All fractions form a sequence, so everything would have the value $0$. But the piece $0 \le x < 1$ has the price $1$.
:::

The price list is the same as for the line. What is missing are the points between the fractions. The condition on sequences is the place where [the line without gaps][^gaps] enters, and in every other use of the theorem there is a place like this.

[^gaps]: On the line one shows that an interval is never cheaper than its length by going from a sequence of open intervals to finitely many. [In how many ways can one say that the line has no gaps?](/read/dev.ana.line.equivalent-forms.six-promises)

::drills prices

## The same method for other properties

The theorem gave us equality of two measures. But the method is older than its use: *to show that all Borel sets have some property, show that the simple sets have it and that no step leads out of the sets that have it.*

Here is a property that one would like every Borel set to have. Say that a set $A$ *lies tightly* if for every $\varepsilon > 0$ there are a closed set $F$ in $A$ and an open set $U$ around $A$ [with $\mu(U \setminus F) < \varepsilon$][^tight].

[^tight]: ![tight]
  The set $A$ between a closed set $F$ and an open set $U$. What lies between $F$ and $U$ can be made as small as one likes.

Let $\mu$ be a finite measure on the Borel sets of the line, or of any metric space.

- *A closed set $A$ lies tightly.* Take $F = A$. If $A$ is not empty, take for $U$ all points that are closer to $A$ than $\frac1n$. For growing $n$ these open sets shrink, and what they have in common is $A$. As $\mu$ is finite, $\mu(U \setminus A)$ goes to $0$.
- *With $A$ its complement lies tightly.* Take the complements of $U$ and $F$ and exchange their roles.

:::pause
Let $A_1, A_2, \dots$ lie tightly, between $F_n$ and $U_n$, with $\mu(U_n \setminus F_n) < \frac{\varepsilon}{2^{n+1}}$. The union $U$ of all $U_n$ is open. But the union of all $F_n$ need not be closed. What can one do?
+++
Let $V$ be the union of all $F_n$. Then $\mu(U \setminus V)$ is less than $\frac\varepsilon4 + \frac\varepsilon8 + \cdots = \frac\varepsilon2$. The finite unions $F_1 \cup \cdots \cup F_m$ are closed, and they grow to $V$. As $\mu$ is finite, the value of $U \setminus (F_1 \cup \cdots \cup F_m)$ goes to $\mu(U \setminus V)$. So for some large $m$ it is less than $\varepsilon$.
:::

:::atom ana.measure.regular | Closed inside, open outside
Let $\mu$ be a finite measure on the Borel sets of a metric space, $A$ a Borel set and $\varepsilon > 0$. Then there are a closed set $F$ and an open set $U$ with $F \subseteq A \subseteq U$ and $\mu(U \setminus F) < \varepsilon$. The same holds for the length on the line.
:::

This time no step made trouble, and no trick was needed. No set was written down, and still we know something about every Borel set.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To prove something about all Borel sets, do not look at Borel sets. Collect all sets that have the property, and show that no step leads out.
- Two finite measures that agree on the whole and on simple sets are equal, if two simple sets always have a simple set in common. Equal means here: on everything that is made from the simple sets by complements and unions of sequences. If the whole is infinite, look through growing windows with finite values.
- Fix one thing, move the other, and then exchange the roles.
- A measure in space that no translation changes and that is finite on a cube is the volume, up to a factor. So uniqueness is a way to calculate.
- To build a measure from an algebra of simple sets, there is one thing to check: the prices add up when a sequence of simple sets without common points has a simple set as its union.
:::

:::write proof proof | From memory
Let two finite measures agree on $X$ and on a collection $\mathcal E$ that contains with two sets what they have in common. You know that the smallest collection $\mathcal D_0$ that contains $X$ and $\mathcal E$ and is closed under differences and growing unions contains with two sets what they have in common. Show that the measures agree on all sets that arise from $\mathcal E$ by complements and unions of sequences.
+++ hint
First show that $\mathcal D_0$ is closed under complements and unions of sequences. Then ask where the two measures agree.
+++
As $X$ is in $\mathcal D_0$, complements are differences. So $A \cup B$, the complement of what the two complements have in common, is in $\mathcal D_0$ with $A$ and $B$. The union of a sequence $A_1, A_2, \dots$ is the union of the growing sets $A_1 \cup \cdots \cup A_n$. So $\mathcal D_0$ contains all sets that arise from $\mathcal E$. The sets among them on which the measures agree contain $X$ and $\mathcal E$. They are closed under differences, because the values are finite, and under growing unions, because values of growing sets tend to the value of the union. So they contain $\mathcal D_0$, which is everything.
:::

## Problems

:::write independent proof | Independence from simple events
Let $P$ be a measure with $P(X) = 1$. Let $\mathcal E$ and $\mathcal F$ be two collections of measurable sets. Each contains $X$ and with two sets what they have in common. Suppose that $P(E \cap F) = P(E)P(F)$ for all $E$ in $\mathcal E$ and $F$ in $\mathcal F$. Show that the same holds for every set $E$ that arises from $\mathcal E$ by complements and unions of sequences, and every $F$ that arises from $\mathcal F$ in this way.
+++ hint
Fix one, move the other, twice. For fixed $F$ both sides are measures in $E$.
+++
Fix $F$ in $\mathcal F$. Then $P(E \cap F)$ and $P(E)P(F)$ are two finite measures in $E$, and they agree on $\mathcal E$. So they agree on all $E$ that arise from $\mathcal E$. Now fix such an $E$. Then $P(E \cap F)$ and $P(E)P(F)$ are two finite measures in $F$. By the first round they agree on $\mathcal F$, so they agree on all $F$ that arise from it. So to see that two experiments do not influence each other one tests simple events only. ([The problem on its own](/atom/x.ana.length.independent-systems).)
:::

:::write coins proof | Tossing a coin for ever
A coin is tossed again and again, without end. Call a set of endless results *simple* if some number $k$ of first tosses decides whether a result belongs to it. If exactly $j$ of the $2^k$ possible beginnings of length $k$ belong to it, give it the price $\frac j{2^k}$. Show that these prices come from a measure.
+++ hint
The sets form an algebra, and prices add up for finitely many sets. Show that there is nothing to check for sequences: if a simple set is the union of a sequence of simple sets, no two with a common point, then only finitely many of these are not empty.
+++
The price does not depend on $k$, for each beginning of length $k$ has two continuations of length $k + 1$. So the prices add up for finitely many simple sets without common points: take one $k$ that is large enough for all of them.

Now let the simple set $S$ be the union of simple sets $S_1, S_2, \dots$, no two with a common point. Let $R_n$ be what is left of $S$ without $S_1, \dots, S_n$. It is simple. Suppose that no $R_n$ is empty. These sets shrink. One of the two first results, heads or tails, occurs in $R_n$ for infinitely many $n$, and so for all $n$. Fix it. Among the elements of $R_n$ that begin like this one of the two second results occurs for all $n$. Fix it, and go on. This gives an endless result $x$. Each $R_n$ is decided by its first $k$ tosses, and it contains an element with the same first $k$ tosses as $x$. So $x$ is in every $R_n$. Then $x$ is in $S$ and in none of the $S_n$, a contradiction. So some $R_n$ is empty, and then all further $S_m$ are empty. The sum over the sequence is a finite sum, and the theorem gives the measure. The thought is the one that finds finitely many intervals in a cover of $[0, 1]$: halve, and keep the half that makes trouble.
:::
