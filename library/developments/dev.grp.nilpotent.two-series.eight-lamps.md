---
id: dev.grp.nilpotent.two-series.eight-lamps
title: How many commutators can one nest before nothing is left?
status: draft
commission: the reading "what-two-central-series-count" of the inquiry "nilpotent" in docs/proposals/levels/designs/nilpotent.yaml
mathematics: dev.grp.nilpotent.two-series.eight-lamps/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Eight lamps stand in a circle, and one of them is on. A clock ticks. At each tick every lamp compares itself with its right neighbour, and after the tick it is on exactly if the two were different. What happens in the end? Now do the same with six lamps, and then with seven.

::live grp-nilpotent/lamps

:::write guess line
For which numbers of lamps does everything go dark in the end, whatever pattern one begins with? Try some, and write down your guess.
:::

## Twice as far

Look at two ticks at once. After the first tick lamp $i$ shows whether lamps $i$ and $i+1$ were different. After the second it shows whether two of these answers are different. Lamp $i+1$ comes in twice, and it drops out. So *after two ticks each lamp has been compared with the lamp two places further*.

:::pause
With which lamp has each one been compared after four ticks? After eight? What does this say about eight lamps, and about one lit lamp among six?
+++
Two ticks make a comparison over two places. Do this twice: the lamp in the middle drops out again, and four places are left. In the same way eight ticks compare over eight places, and $2^k$ ticks over $2^k$ places.

With eight lamps the lamp eight places further is the lamp itself. It is never different from itself. So after eight ticks all is dark, whatever one began with.

With six lamps $2^k$ places never lead back to the start, since $6$ does not divide $2^k$. So after $2^k$ ticks a single lit lamp has become [two lit lamps][^two]. This happens again and again, for $2, 4, 8, 16, \dots$ ticks. If all lamps had once been dark, they would have stayed dark.
:::

[^two]: ![rows]
  One lamp among eight, and the eight ticks after it. In the rows $1$, $2$ and $4$ exactly two lamps are on.

In the same way $2^k$ ticks compare lamps that are $2^k$ places apart. Among eight lamps the lamp eight places further is the lamp itself, so after eight ticks everything is dark. With six lamps $2^k$ places never lead back to the start. So after $2^k$ ticks a single lit lamp has become two lit lamps, however large $k$ is, and it never dies out. This used nothing about the number six, except that it does not divide any power of $2$. So everything goes dark, from every pattern, exactly if the number of lamps is a [power of $2$][^one].

[^one]: One lamp alone counts too, since $1 = 2^0$. Its right neighbour is the lamp itself, so it goes out at the first tick.

:::recall guess
This was your guess:
:::

If you tried only eight lamps, you may have thought that each tick loses something. With six lamps something is lost only at the first two ticks. For example, after the first one the number of lit lamps is even. From the second tick on the patterns go round in a circle. For some patterns this circle is only the dark one, but not for a single lit lamp.

:::pause
Eight ticks are enough for eight lamps. Are fewer enough for every pattern?
+++
No. Each pattern has [at most two forerunners][^fore]: if one knows the pattern after the tick and the state of one lamp before it, then one knows all lamps before it. So at most $2$ patterns are dark after one tick, at most $4$ after two, and at most $2^m$ after $m$ ticks. But there are $2^8$ patterns. So some pattern needs eight ticks.

One lit lamp is such a pattern. If it were dark after $m < 8$ ticks, so would be every other single lamp, by turning the circle. And [patterns can be laid over each other][^lay], so all of them would be dark after $m$ ticks.
:::

[^fore]: Go round the circle: lamp $i$ and the answer "different" or "the same" give lamp $i+1$.

[^lay]: Let the sum of two patterns have those lamps on that are on in exactly one of them. The tick of a sum is the sum of the ticks. In linear algebra one says that the tick is a linear map over the field with two elements, and [a power of it is zero](/read/dev.lin.annihilate.nilpotent.hundredth-power).

## The tick is a commutator

Why does this stand in a text on groups? Let $t$ be the turn of the circle by one place, and let a pattern $f$ be the action "switch the lamps of $f$". Patterns and turns together form [a group][^wreath]. In it $tft^{-1}$ is the pattern $f$, turned by one place. A pattern is its own inverse. The *commutator* of two elements $a$ and $b$ is $[a, b] = aba^{-1}b^{-1}$. It is $e$ exactly if $ab = ba$. So here

$$[f, t] = f\,t\,f^{-1}t^{-1} = f \cdot tft^{-1} ,$$

and this is the pattern of the lamps at which $f$ and the turned $f$ differ. *This is the tick.* (If $t$ turns the other way, each lamp is compared with its left neighbour.) The clock forms $[f, t]$, then $[[f, t], t]$, then $[[[f, t], t], t]$, and so on.

[^wreath]: It is [a semidirect product](/read/dev.grp.products.semidirect.conjugation-twist) of the group of patterns with the group of turns. With $n$ lamps it has $2^n \cdot n$ elements.

So we can ask the question of the lamps in every group. Take an element $g$ and form the commutator with some $x_1$. Take the result and form the commutator with some $x_2$, then with some $x_3$, and so on. In each round you may choose the new element as you like. *Is there a number of rounds after which one always has $e$?*

This is a different game from the one in which [commutators are paired with commutators](/read/dev.grp.solvable.rounds.four-books). There both entries sink. Here the second entry is fresh in each round, and this makes it harder to reach $e$.

:::pause
Play it in the group of the six symmetries of a triangle. Can you go on for ever? You may use $srs^{-1} = r^{-1}$ for a turn $r$ and a reflection $s$.
+++
Yes. For a turn $r^k$ one has $[r^k, s] = r^k\,s r^{-k} s^{-1} = r^{2k}$. With three corners $r \to r^2 \to r^4 = r \to \cdots$, always with the same $s$. Here $[[r,s],s] = r$.
:::

## Counting from above

For subgroups $A$ and $B$ let $[A, B]$ be the subgroup generated by all $[a, b]$ with $a \in A$ and $b \in B$. Put

$$\gamma_1 = G, \qquad \gamma_2 = [\gamma_1, G], \qquad \gamma_3 = [\gamma_2, G], \qquad \dots$$

This is the *lower central series*. Read $\gamma_i$ as what may still be there [after $i - 1$ rounds][^off]. All these subgroups are normal, and each lies in the one before.

[^off]: The numbering is unlucky at first sight, but everybody uses it. It pays as soon as one takes commutators of commutators: [there the numbers add](/read/dev.grp.nilpotent.depths.first-diagonal).

:::pause
Find the lower central series for the symmetries of a square and of a regular polygon with $8$ corners. For which polygons does it reach $\{e\}$?
+++
Let the polygon have $n$ corners, and let $r$ be the smallest turn. The commutators of two symmetries are turns, and $[r, s] = r^2$. [So $\gamma_2$ consists of the powers of $r^2$][^whyr]. From $[r^k, s] = r^{2k}$ it follows that $\gamma_3$ consists of the powers of $r^4$, $\gamma_4$ of those of $r^8$, and so on. For the square the numbers of elements are $8, 2, 1$. For eight corners they are $16, 4, 2, 1$.

The series reaches $\{e\}$ exactly if $r^{2^k} = e$ for some $k$, so exactly if $n$ is a power of $2$. For three corners it is $6, 3, 3, 3, \dots$, and for six corners $12, 3, 3, \dots$
:::

[^whyr]: Modulo the powers of $r^2$ all symmetries commute, since $r$ and $r^{-1}$ become the same there. So no commutator lies outside.

:::atom grp.nilpotent.nilpotent-group | Nilpotent
A group $G$ is *nilpotent* if $\gamma_{c+1} = \{e\}$ for some $c$. The smallest such $c \ge 0$ is called the *class* of $G$.
:::

So the class is the number of rounds. Class $1$ means that the group is commutative and has more than one element. The square has class $2$, and the polygon with $8$ corners has class $3$. The group of the eight lamps has class $8$: [eight rounds are always enough][^any], and with the clock fewer are not.

[^any]: A comparison over $j$ places is one tick of some pattern: add the patterns that are turned by $0, 1, \dots, j-1$ places, and let the clock tick once. The commutator of two elements of the group is a sum of two comparisons, and that of a pattern with any element is one comparison. So after $m$ rounds one has a pattern that comes out of $m$ ticks. After eight ticks all is dark.

:::note
*The wrong turn.* "In a finite group each round loses something, so it has to end." A round may lose nothing. If $\gamma_{k+1} = \gamma_k$ once, then it stays so for ever, and if this is not $\{e\}$, no number of rounds is enough for all choices.
:::

::drills above

## Counting from below

Now ask each element for itself: how long can it survive?

Let $Z_i$ be the set of those $g$ for which $i$ rounds always lead to $e$, whatever $x_1, \dots, x_i$ are. Then $Z_0 = \{e\}$. And $Z_1$ consists of all $g$ with $[g, x] = e$ for all $x$. This is [the centre](/read/dev.grp.actions.class-equation.conjugating-itself). An element lies in $Z_{i+1}$ exactly if $[g, x]$ lies in $Z_i$ for every $x$.

:::pause
Suppose that $Z_i$ is a normal subgroup. Show that $Z_{i+1}$ is one too, by looking at the group $G/Z_i$.
+++
That $[g, x]$ lies in $Z_i$ means that the cosets of $g$ and $x$ commute in $G/Z_i$. So $g$ is in $Z_{i+1}$ exactly if its coset lies in the centre of $G/Z_i$. The centre is a normal subgroup, and so is the set of all elements of $G$ that lie in its cosets.
:::

So $Z_{i+1}/Z_i$ is the centre of $G/Z_i$. *One divides by the centre, and then again by the centre, and so on.* The chain

$$\{e\} = Z_0 \subseteq Z_1 \subseteq Z_2 \subseteq \cdots$$

is the *upper central series*. It climbs, while the $\gamma_i$ descend. Do they meet?

:::atom grp.nilpotent.central-series | The two ways have the same length
For every group $G$ and every $c \ge 0$: $Z_c = G$ exactly if $\gamma_{c+1} = \{e\}$. In this case $\gamma_{c+1-i} \subseteq Z_i$ for $0 \le i \le c$.
:::

*If the lower series arrives.* If $\gamma_{c+1} = \{e\}$, then all commutators with $c$ rounds are $e$. So every element is in $Z_c$.

*If the upper series arrives.* Here one has to be careful. $\gamma_3$ contains commutators $[a, x]$ in which $a$ is a *product* of commutators, and not one commutator. But this is no obstacle, because the $Z_i$ are subgroups.

:::pause
Let $Z_c = G$. Show $\gamma_2 \subseteq Z_{c-1}$, then $\gamma_3 \subseteq Z_{c-2}$, and go on.
+++
Each commutator $[g, x]$ lies in $Z_{c-1}$, because $g$ lies in $Z_c$. As $Z_{c-1}$ is a subgroup, it contains everything that these commutators generate. So $\gamma_2 \subseteq Z_{c-1}$. If $\gamma_{i} \subseteq Z_{c+1-i}$, then all $[a, x]$ with $a \in \gamma_i$ lie in $Z_{c-i}$, and so does all of $\gamma_{i+1}$. At the end $\gamma_{c+1} \subseteq Z_0 = \{e\}$. On the way we have found $\gamma_{c+1-i} \subseteq Z_i$.
:::

The same argument shows more. [Every chain][^squeeze] from $\{e\}$ to $G$ in which commutators with $G$ lead down one step has its terms between those of the two series. *The upper series climbs as fast as possible, and the lower one falls as fast as possible.* So no such chain can be shorter than the class.

[^squeeze]: ![squeeze]
  Such a chain is called a *central series*. Here $G$ is the product of a group with two elements and the group of the square. The lower series is on the left, the upper one on the right.

:::atom grp.nilpotent.false-upper-equals-lower | Are the two series the same?
If $G$ has class $c$, then $\gamma_{c+1-i} = Z_i$ for all $i$.
:::

This is false, although it holds for the square and for the eight corners. Let $G$ be the product of $C_2$ and the group of the square. Its class is $2$. A commutator in it has the first entry $e$, so $\gamma_2$ has two elements. But the centre has four, since the first entry may be anything.

::drills below

## Which groups are nilpotent?

:::pause
Let $G$ have $p^n$ elements, where $p$ is a prime. Show that $G$ is nilpotent, and that its class is at most $n$.
+++
[A group with $p^k > 1$ elements has a centre with more than one element](/read/dev.grp.actions.class-equation.conjugating-itself). As long as $Z_i \ne G$, the group $G/Z_i$ is of this kind. So $Z_{i+1}$ is larger than $Z_i$, by a factor of at least $p$. After at most $n$ steps one is at $G$.
:::

:::atom grp.nilpotent.p-groups-nilpotent | Powers of a prime
Every group with $p^n$ elements, where $p$ is a prime and $n \ge 0$, is nilpotent of class at most $n$.
:::

This explains the lamps once more. The group of $n$ lamps has $2^n \cdot n$ elements. If $n$ is a power of $2$, so is this number, and the game has to end.

:::atom grp.nilpotent.closure-properties | Parts of nilpotent groups
Let $G$ be nilpotent of class $c$. Then every subgroup and every quotient of $G$ is nilpotent of class at most $c$. A product of finitely many nilpotent groups is nilpotent, and its class is the largest of theirs.
:::

For who plays in a subgroup plays in $G$. A game in a quotient is [the picture of a game in $G$][^pic]. And in a product one plays in all places at the same time.

[^pic]: Choose for each coset one of its elements. If the game in $G$ ends in $e$, so does its picture.

For solvable groups there is one more rule: if $N$ and $G/N$ are solvable, so is $G$. *It is wrong for nilpotent groups.*

:::atom grp.nilpotent.false-extension-closed | Putting together
If $N$ is a normal subgroup of $G$ and $N$ and $G/N$ are nilpotent, then $G$ is nilpotent.
:::

This is false. The symmetries of the triangle have the normal subgroup of the three turns. It is commutative, and so is the quotient with two elements. After one round one is in the subgroup. But then the game is not over, for the next partner may come from outside and move the turns for ever. So one has to know how $G$ acts on $N$. If it does not act at all, everything is fine:

:::atom grp.nilpotent.central-quotient-criterion | Dividing by the centre
Let $N$ be a subgroup of the centre of $G$. If $G/N$ is nilpotent of class $c$, then $G$ is nilpotent of class at most $c + 1$. If $G$ is nilpotent of class $c \ge 1$ and $N$ is the whole centre, then $G/N$ has class exactly $c - 1$.
:::

After $c$ rounds the coset is trivial, so one is in $N$, and one more round gives $e$. This is how one finds the class of a small group by hand: divide by the centre, look at the smaller group, and count.

::drills which

:::write whole-proof proof | Put together, with nothing in front of you
Let $Z_0 = \{e\}$, and let $Z_{i+1}$ consist of all $g$ with $[g, x] \in Z_i$ for every $x \in G$. You may use that all $Z_i$ are normal subgroups. Prove for $c \ge 0$: $Z_c = G$ exactly if $\gamma_{c+1} = \{e\}$.
+++ hint
In one direction show $\gamma_{i} \subseteq Z_{c+1-i}$ by induction on $i$. In the other show $\gamma_{c+1-i} \subseteq Z_i$ by induction on $i$.
+++
Let $Z_c = G$. We show $\gamma_i \subseteq Z_{c+1-i}$ for $1 \le i \le c+1$. For $i = 1$ this is $G \subseteq Z_c$. If it holds for some $i \le c$, then $[a, x] \in Z_{c-i}$ for all $a \in \gamma_i$ and $x \in G$. These commutators generate $\gamma_{i+1}$, and $Z_{c-i}$ is a subgroup. So $\gamma_{i+1} \subseteq Z_{c-i}$. For $i = c + 1$ we get $\gamma_{c+1} \subseteq Z_0 = \{e\}$.

Let $\gamma_{c+1} = \{e\}$. We show $\gamma_{c+1-i} \subseteq Z_i$ for $0 \le i \le c$. For $i = 0$ this is the assumption. Let it hold for some $i < c$, and let $g \in \gamma_{c-i}$. For every $x$ we have $[g, x] \in \gamma_{c+1-i} \subseteq Z_i$. So $g \in Z_{i+1}$. For $i = c$ we get $G = \gamma_1 \subseteq Z_c$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a nilpotent group nested commutators $[[[g, x_1], x_2], \dots]$ end in $e$ after a fixed number of rounds, whatever one chooses. The smallest such number is the class.
- One can count from above with $\gamma_{i+1} = [\gamma_i, G]$, or from below by dividing by the centre again and again. The terms may differ, the number of steps does not.
- If $\gamma_{k+1} = \gamma_k \ne \{e\}$ for some $k$, the group is not nilpotent.
- Groups with $p^n$ elements are nilpotent. The symmetries of a polygon with $n \ge 3$ corners are nilpotent exactly if $n$ is a power of $2$.
- Two nilpotent parts do not make a nilpotent group. A central part and a nilpotent quotient do.
:::

*What comes next?* In a group with $p^n$ elements the rounds always end. [Which other finite groups have this property](/read/dev.grp.nilpotent.finite.orders-that-multiply)? And if both entries of a commutator have already sunk, [how deep does it lie](/read/dev.grp.nilpotent.depths.first-diagonal)?

## Problems

::problem x.grp.nilpotent.central-series.12

:::write infinite-circle proof | Lamps without end
Lamps stand on a line, one at each whole number, and only finitely many are on. The rule is the same: after a tick lamp $i$ is on exactly if lamps $i$ and $i + 1$ were different. Show that a single lit lamp never goes dark. Is the group of these patterns and all shifts nilpotent? What is its centre?
+++ hint
Which is the leftmost lit lamp after a tick?
+++
Let $m$ be the leftmost lamp that is on. Then lamp $m - 1$ is off and differs from lamp $m$, so after the tick lamp $m - 1$ is on. So after each tick the leftmost lit lamp is one place further to the left, and there is always one. A tick is a commutator with a shift, as before. So the game has no end, and the group is not nilpotent.

The centre is $\{e\}$. Let $z = f t^k$ commute with everything, where $f$ is a pattern and $t$ the shift by one place. If $k \ne 0$, take a single lit lamp $\delta$. Then $z \delta z^{-1}$ is this lamp shifted by $k$ places, and this is not $\delta$. So $k = 0$. And $f = tft^{-1}$ means that $f$ does not change when it is shifted. As only finitely many lamps are on, $f$ is dark. So here $Z_1 = \{e\}$, and the upper series does not even begin to climb.
:::
