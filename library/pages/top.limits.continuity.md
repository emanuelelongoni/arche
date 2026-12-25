---
id: top.limits.continuity
status: draft
reading:
  - id: dev.top.limits.continuity.open-sets-only
    says: How one finds the definition, beginning with several distances that agree about every arrival.
  - id: dev.top.nearness.axioms.all-around
    says: The same notion found from the other side, by asking which sets lie all around a point.
  - id: dev.top.nearness.homeomorphism-tests.the-same-space
    says: When two spaces count as the same, and how one shows that they do not.
  - id: dev.top.sierpinski.restore.two-point-maps
    says: Why an open set is itself a continuous map, to a space with two points.
says: |-
  A *topology* on a set $X$ says which subsets of $X$ are called **open**. The empty set and $X$ are open, every union of open
  sets is open, and so is the intersection of finitely many. A set with a topology is a *space*.

  A map $f : X \to Y$ between spaces is **continuous** if for every open set $V$ of $Y$ the set $f^{-1}(V)$, which consists of
  all $x$ with $f(x) \in V$, is open in $X$.
needs: 'Sets, their unions and intersections, and maps between them. The examples use the real numbers. No knowledge of $\varepsilon$ and $\delta$ is needed.'
techniques:
  - name: Pull the set back
    says: 'To show that a set is open, write it as $f^{-1}(V)$ with $f$ continuous and $V$ open. To show that it is closed, take $V$ closed. No point has to
      be looked at.'
  - atom: top.nearness.generated
    name: Test only a few open sets
    says: 'If every open set of $Y$ can be made from certain ones by finite intersections and arbitrary unions, it is enough to pull these back. For maps
      to $\mathbb R$ the half-lines will do.'
  - atom: top.built.patching
    name: Cut the space into pieces
    says: 'When a map is given by different rules in different places. It is enough to check each piece, if the pieces are all open, or
      if they are closed and there are finitely many.'
neighbours:
  same:
    items:
      - name: Closed sets pull back to closed sets
        says: 'A set is *closed* if its complement is open. The points that $f$ sends outside $V$ are exactly those outside $f^{-1}(V)$. So
          the two conditions say the same.'
      - atom: top.nearness.at-a-point
        name: Continuous at every point
        says: 'If $f(x)$ lies in an open set $V$, some open set around $x$ is sent into $V$. When this holds for every $x$ and $V$, each
          $f^{-1}(V)$ is a union of such open sets.'
      - atom: top.nearness.continuous-closure
        name: What touches keeps touching
        says: 'A point *touches* a set $A$ if every open set around the point meets $A$. The map is continuous exactly when, for every $A$, it sends the points
          that touch $A$ to points that touch $f(A)$.'
      - atom: top.filters.nets-suffice
        name: Nets that converge are sent to nets that converge
        says: 'And to the image of each limit. A net is a sequence whose stages need not be the numbers $1, 2, 3, \dots$ With sequences alone this is false in some spaces.'
  weaker:
    items:
      - atom: ana.cont.continuous
        name: Continuity with $\varepsilon$ and $\delta$
        says: 'The case of the real numbers, or of any two sets with a distance. The number $\varepsilon$ describes one open set around $f(x)$, and $\delta$
          one around $x$ that is sent into it.'
      - atom: ana.cont.uniform
        name: Uniform continuity
        says: 'One $\delta$ for all points at once. This is a sentence about distances. The open sets alone do not know what “the same room everywhere” means.'
      - atom: top.nearness.homeomorphism-tests
        name: A homeomorphism
        says: A continuous map that has a continuous inverse. It matches the points and it matches the open sets.
  elsewhere:
    items:
      - atom: top.nearness.preorders
        name: A map that respects an order
        how: a case of this
        says: 'Call a set open if with each element it contains all larger ones. Between two such spaces the continuous maps are those with $f(x) \le f(y)$ whenever $x \le y$.'
      - atom: ana.measure.space
        name: A measurable function
        how: only alike
        says: 'Here too the inverse image of a good set must be good. But the good sets obey other rules: complements are allowed, and
          only countable unions.'
  confused:
    items:
      - name: An open map
        says: 'It sends open sets *forwards* to open sets. The map $x \mapsto x^2$ of $\mathbb R$ is continuous, and it sends the numbers between $-1$ and $1$ to those
          with $0 \le y < 1$. These do not form an open set.'
      - atom: top.nearness.false-bijection
        name: A continuous map that is one to one and onto
        says: 'Its inverse need not be continuous. Take the real numbers twice, once with every subset open and once with the usual open sets. Doing nothing
          is continuous in one direction only.'
      - atom: top.filters.false-sequences-suffice
        name: A map that respects limits of sequences
        says: 'Among sets with a distance this is the same. In general it says less.'
      - atom: top.built.false-separately
        name: A map of two variables that is continuous in each
        says: 'Move $x$ alone, or $y$ alone, and all is well. Move both along the diagonal, and there may be a jump.'
  next:
    items:
      - atom: top.compact.sequential
        name: Compact spaces
        says: 'Those in which, whenever some open sets together cover the whole, finitely many of them already do.'
      - atom: top.built.initial
        name: Topologies made to order
        says: 'Products, and parts of a space, get the fewest open sets for which certain maps are continuous.'
      - atom: top.nearness.metric-topology
        name: The open sets of a distance
        says: Different distances can have the same open sets, and then the same continuous maps.
---

## How much room is there?

:::note
![taps]
*Two taps.* Across: the position. Up: the temperature. The pale band is the water you accept, and the thick line shows the positions that give it. On the right the left end of this line belongs to it.
:::

How exactly must one set the tap of a shower? Nobody can say, before you have said how exact the water has to be. Let it be warmer than $37$ degrees and colder than $40$. A good tap then gives you some room: around each position that is right, the positions a little to the left and to the right are right too. How much room there is depends on the tap, and on the position. But there is some.

In an old hotel it can be different. Up to a certain position the water is cold, and there it jumps to $38$ degrees. This position is right. But there is no room to the left of it, however little one asks for.

“A small turn makes a small change”, one would like to say of the good tap. But how small is small? No number is right for all taps, and none for all wishes. The way out is not to name any number. Call a set *open* if it leaves some room around each of its points. The temperatures between $37$ and $40$, without the ends, form an open set. The single temperature $38$ does not. And now one can say what is good about the good tap:

> For each open set of temperatures, the positions that give them form an open set.

This is what it means to be continuous. A very small example shows how the definition is read. An alarm has two states, $0$ for quiet and $1$ for ringing. Declare open the sets $\varnothing$, $\lbrace 1 \rbrace$ and $\lbrace 0, 1 \rbrace$, but not $\lbrace 0 \rbrace$. Let the alarm depend on the temperature $x$.

- *It rings for $x > 80$.* The temperatures that go to $1$ are those above $80$, an open set. Those that go to $\varnothing$ are none, and all go to $\lbrace 0, 1 \rbrace$. So this alarm is continuous.
- *It rings for $x \ge 80$.* The temperatures that go to $1$ have the smallest element $80$, which has no room below it. This alarm is not continuous.

With other open sets the answer would be another. If $\lbrace 0 \rbrace$ were open too, neither alarm would be continuous. Of “room” one needs only that it obeys three rules, those in the definition above. So one can speak of continuity wherever somebody has said what the open sets are.

| The points | A set is open if … | A map is continuous if … |
| --- | --- | --- |
| the real numbers | with each $x$ it contains all numbers near $x$ | (to the real numbers) $f(y)$ comes as near to $f(x)$ as one likes, for all $y$ near enough to $x$ |
| the endless strings of $0$ and $1$ | for each string in it, some finite beginning already guarantees that one is in it | (to the whole numbers, with all sets open) each answer is settled by a finite beginning of the string |
| things with an order $\le$ | with each $x$ it contains all that are larger | (to another such set) it respects the order |
| any set | always: all sets are open | always: every map from here is continuous |
| $0$ and $1$ | it is not $\lbrace 0 \rbrace$ | (from a space $X$ to here) the points of $X$ that go to $1$ form an open set |

The last line says something strange and useful. An open subset of $X$ *is* a continuous map from $X$, namely to this small space.

::drills room

## The move it allows

:::note
*No point is touched.* The proofs here contain no $\varepsilon$, no $x$ that is close to another, and no estimate. All of this was done once, when one showed that adding and multiplying are continuous.
:::

A definition is good if it makes a proof short. This one allows a move: **pull the open set back**. Here it is at work.

*One after the other.* Let $f : X \to Y$ and $g : Y \to Z$ be continuous, and $W$ open in $Z$. A point goes into $W$ under $g \circ f$ exactly when $f$ sends it into $g^{-1}(W)$. So

$$(g \circ f)^{-1}(W) = f^{-1}(g^{-1}(W)) .$$

This is open, by using the definition twice. Hence $g \circ f$ is continuous.

*Sets given by a condition.* In the plane, and among matrices, a set is open if with each point it contains all points whose coordinates are near enough. We take from analysis that sums and products of coordinates are continuous.

:::note
![above-one]
*Pulled back.* On the right the numbers greater than $1$. On the left the points whose product is such a number. The curves $xy = 1$ do not belong to the set.
:::

Now look at the points $(x, y)$ of the plane with $xy > 1$. They form an open set. For $(x, y) \mapsto xy$ is continuous, and the numbers greater than $1$ form an open set. In the same way the square matrices of real numbers with $\det A \ne 0$ form an open set. So if a matrix is invertible, all matrices with nearly the same entries are invertible too.

And the solutions of $f(x) = 0$, for a continuous $f : X \to \mathbb R$, always form a *closed* set, one whose complement is open. For the other points are those that go to a number different from $0$, and these numbers form an open set. The space $X$ may be any space.

:::pause
Why is the map backwards, and not forwards? What goes wrong if one asks that $f$ sends open sets to open sets?
+++
Then a map from $\mathbb R$ to $\mathbb R$ with one value only would not be continuous, although nothing changes there at all. The question about the tap runs backwards too: from the water that you want, to the positions that give it.

There is also a reason in the sets themselves. Inverse images respect everything: $f^{-1}(V \cap W) = f^{-1}(V) \cap f^{-1}(W)$, and likewise for unions and complements. Images do not. Two sets without a common point can have the same image.
:::

::drills back

## Why this is the right definition

:::write three-rules line
Suppose that you may decide yourself what “room” means. Which rules would you still have to obey? Guess in one line.
:::

The three rules look like a choice. Why not two, or five? Let us start from less. Somebody hands us a set $X$ and some subsets of it, *any* subsets, which we call *tolerances*: “between $37$ and $40$ degrees”, “not too loud”. We say that a set $U$ *leaves room around* $x$ if finitely many of the tolerances that $x$ meets (perhaps none) together guarantee that one is in $U$.

:::note
![tolerances]
*Two tolerances.* The point lies in both. What they have in common lies in $U$, though neither of them does.
:::

:::claim tolerances | Room obeys three rules, and no others
Let $\mathcal T$ be any family of subsets of $X$. The sets $U$ that leave room around each of their points form a topology on $X$. And every topology on $X$ is obtained in this way from some family.
+++
Every $x$ in $X$ meets the condition for $U = X$ without any tolerance, so $X$ is open. The empty set has no point that could complain. Let $U$ be a union of open sets and $x \in U$. Then $x$ lies in one of them, and the tolerances that guarantee this one guarantee $U$. Now let $U$ and $V$ be open and $x$ in both. Take the finitely many tolerances for $U$ and the finitely many for $V$. Together they are finitely many, and they guarantee $U \cap V$.

For the last sentence let a topology be given, and take all its open sets as tolerances. An open set $U$ leaves room around each of its points, since $U$ itself is a tolerance. Conversely let $U$ leave room around each of its points. For $x \in U$ let $W_x$ be what the finitely many tolerances for $x$ have in common. It is open, contains $x$ and lies in $U$. So $U$ is the union of all $W_x$, and it is open.
:::

So the three rules are exactly what is true of room, no matter what the tolerances are. A fourth rule, unless it followed from these, would forbid some family of tolerances. And a collection of sets that breaks one of the three comes from no tolerances at all.

:::recall three-rules
This was your guess.
:::

Now change the words of the definition one at a time.

| What if one had said … | What one gets |
| --- | --- |
| “every intersection of open sets is open” | On $\mathbb R$ the intervals from $-\tfrac1n$ to $\tfrac1n$ would leave the single point $0$, and it would be open. So would every point and every set, and every map from $\mathbb R$ would be continuous. |
| “every union of *finitely many* open sets” | A set may have room around each of its points and still not count as open. |
| $f(U)$ is open, in place of $f^{-1}(V)$ | another notion. For it a constant map from $\mathbb R$ to $\mathbb R$ is bad. And a map with a jump is good, if its values are only $0$ and $1$ and all sets of values count as open. |
| “if $x_n$ converges to $x$, then $f(x_n)$ converges to $f(x)$” | the same, for sets with a distance. In general too little: there are spaces in which only the sequences that stand still at last converge, and still not every set is open. |
| “for every $\varepsilon$ a $\delta$” | the same, where there is a distance, and nothing where there is none |

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write no-switch proof | No tap can switch
A device shows a light that is either on or off. What it shows depends on a real number $x$. Let every subset of $\lbrace \text{on}, \text{off} \rbrace$ be open. Show: if the device depends continuously on $x$, then it always shows the same.
+++ hint
Suppose it is off at $a$ and on at $b$, with $a < b$. Look for the last moment at which it is off.
+++ hint
Let $s$ be the least upper bound of all $x$ between $a$ and $b$ where the light is off. What does it show at $s$? There is room around $s$.
+++
Suppose the light is off at $a$ and on at $b$. We may let $a < b$, for otherwise we exchange the words. Let $S$ be the set of all $x$ with $a \le x \le b$ where it is off, and $s$ its least upper bound. The positions with “on” form an open set, and so do those with “off”.

*If it is on at $s$*, it is on at all $x$ near $s$, say for $s - r < x \le s$. No element of $S$ is larger than $s$, so none is larger than $s - r$. Then $s - r$ is a smaller upper bound, which cannot be.

*If it is off at $s$*, then $s < b$. It is off at all $x$ near $s$, so also at some $x$ with $s < x < b$. This $x$ is in $S$ and larger than $s$, which cannot be.

So a device that sorts all real numbers into two kinds has a jump somewhere, unless it puts all of them into one kind.
:::

:::write above proof | Where one graph lies above another
Let $f$ and $g$ be continuous maps from a space $X$ to $\mathbb R$. Show that the points $x$ with $f(x) < g(x)$ form an open set. You may use that $\mathbb R$ has a number between any two, but not that $g - f$ is continuous.
+++ hint
If $f(x) < g(x)$, there is a number $c$ with $f(x) < c < g(x)$.
+++ hint
For a fixed $c$, which points have $f(x) < c < g(x)$?
+++
For a real number $c$ let $U_c$ be the set of all $x$ with $f(x) < c$ and $c < g(x)$. It is the intersection of $f^{-1}(\lbrace y : y < c \rbrace)$ and $g^{-1}(\lbrace y : y > c \rbrace)$, so it is open. Every point of $U_c$ has $f(x) < g(x)$. Conversely, if $f(x) < g(x)$, then $x$ lies in $U_c$ for each $c$ between the two values. So the set in question is the union of all $U_c$, and it is open.
:::

:::write strings short | What a finite look can settle
You see the signs of an endless string of $0$ and $1$ one after another. Which of these statements describe an open set of strings, and which a closed one: “some sign is $1$”, “all signs are $0$”, “there are infinitely many $1$”?
+++ hint
Open: whenever the statement is true, you will know it after finitely many signs.
+++ hint
Closed: whenever it is false, you will know it after finitely many signs.
+++
“Some sign is $1$” is open: when it is true, you see the $1$ after finitely many signs. It is not closed. For the string of zeros it is false, and you never know. “All signs are $0$” is the opposite statement, so it is closed and not open. “Infinitely many $1$” is neither. Whatever beginning you have seen, the rest may be all $0$ or all $1$. So nothing is ever settled, neither when it is true nor when it is false.
:::
