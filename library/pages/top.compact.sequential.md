---
id: top.compact.sequential
status: draft
reading:
  - id: dev.top.separation.compact.enough-opens
    says: How one meets the condition while trying to separate a point from a set, and what it is good for there.
  - id: dev.top.filters.compact-tests.every-set-decided
    says: Compactness as a promise of limits, once one allows more than sequences.
  - id: dev.top.finite.induction.one-margin-for-all
    says: How one margin for each point becomes one margin for all of them.
  - id: dev.top.compact.three-forms.one-more-axis
    says: What the definition means in spaces with a distance, and why closed and bounded is not enough there.
  - id: dev.top.finite.plane-colouring.seven-points
    says: Infinitely many wishes that can be granted together, because any finitely many can.
says: |-
  A space $X$ is **compact** if the following holds for *every* family of open sets of $X$: if together they cover $X$, then
  finitely many of them already cover $X$.

  A subset $K$ of a space is compact if it is so as a space of its own. This means: whenever open sets of the large space together
  contain $K$, finitely many of them together contain $K$.
needs: 'What the *open* sets of [a space](/atom/top.limits.continuity) are, that a set is *closed* if its complement is open, and what a *continuous* map is. On the real line a set is open if with each number it contains all numbers near it.'
techniques:
  - name: Choose at every point, keep finitely many
    says: 'Something can be done near each point, each time with another number or another set. The places where it is done are open and cover the space. Keep
      finitely many, and then take the largest or the smallest number, or the intersection.'
  - name: Turn “there is none” into a covering
    says: 'Suppose that no point does what you want. Then each point fails for a reason. If each reason holds on an open set, these sets cover the space. Finitely many reasons remain, and
      these often contradict each other.'
  - atom: ana.line.heine-borel.proof-by-bisection
    name: Follow the bad part
    says: 'To prove that a space *is* compact. If finitely many sets do not suffice for the whole, they do not suffice for one of two halves, and so on. The bad parts shrink towards a
      point, and the set around this point contains one of them entirely. So this part was not bad after all.'
neighbours:
  same:
    items:
      - name: Closed sets that meet, however few one takes
        says: 'Take the complements of the open sets. Then the definition reads: if any finitely many sets of a family of closed sets have a common point, all of them have one.'
      - atom: top.filters.compact-tests
        name: Every net has a subnet that converges
        says: 'In place of coverings one speaks of limits. A net is a sequence whose stages need not be the numbers $1, 2, 3, \dots$'
      - atom: top.compact.closed-projection
        name: Projections along $X$ keep closed sets closed
        says: 'For every space $Y$, a closed set of pairs in $X \times Y$ has a closed shadow in $Y$. So one can recognise a compact space from outside.'
      - atom: top.compact.subbase
        name: Only simple coverings
        says: 'If all open sets are made from certain ones by finite intersections and unions, it is enough that coverings by *these* have a finite part that covers.'
  stronger:
    items:
      - atom: top.family.compact
        name: A locally compact space
        says: 'Each point has some compact set around it, one that contains an open set around the point. The real line is an example. What is lost is the passage to the whole: on the line a continuous function can grow without bound.'
  weaker:
    items:
      - name: A finite space
        says: One open set for each point is enough. Whatever topology it has, it is compact.
      - atom: top.compact.three-forms
        name: Compact spaces with a distance
        says: 'Here three conditions are the same: compact; every sequence has a subsequence that converges; complete, and for each $r > 0$ covered by finitely many balls of radius $r$.'
      - atom: ana.line.heine-borel
        name: Closed intervals
        says: 'All $x$ with $a \le x \le b$. From this, and since a product of finitely many compact spaces is compact, it follows that in $\mathbb R^n$ the compact sets are those that are closed and bounded.'
  elsewhere:
    items:
      - atom: logic.models.compactness
        name: The compactness theorem of logic
        how: a case of this
        says: 'If every finite part of a list of sentences can be made true, so can the whole list. Take as points the complete theories, each being all the sentences that are true in one structure, and as
          open sets the unions of sets given by one sentence. The theorem says that this space is compact.'
      - name: A finitely generated ideal
        how: 'both are cases of one notion, a *compact element*'
        says: 'Take the open sets of $X$, or the ideals of a ring, ordered by inclusion. Both have least upper bounds: unions, and sums of ideals. An element is called compact if, whenever it lies below the least upper bound of a family, it lies below that of
          finitely many members. The space $X$ is compact exactly when it is such an element among its open sets, and an ideal is finitely generated exactly when it is one among the ideals.'
  confused:
    items:
      - atom: top.compact.false-bounded-closed
        name: A closed and bounded set
        says: 'The same in $\mathbb R^n$, and false in general. Measure on the line with the distance $|x - y|$, but write $1$ when it is larger than $1$. The open sets are the old ones. Now the whole line is closed and bounded, and it is not compact.'
      - atom: top.filters.false-subsequence
        name: A space in which every sequence has a convergent subsequence
        says: 'The same where there is a distance. In general a compact space can contain a sequence without any convergent subsequence.'
      - atom: top.sep.closed
        name: A closed set
        says: 'A closed subset of a compact space is compact. A compact subset is closed if any two different points of the space have disjoint open sets around them. Without this it need not be.'
  next:
    items:
      - atom: ana.cont.extreme
        name: A largest value
        says: On a compact space that is not empty, a continuous function to $\mathbb R$ has a largest value. For intervals this is a theorem of the first year.
      - atom: top.compact.heine-cantor
        name: The same room everywhere
        says: 'Let $f$ be continuous, from a compact space with a distance to another space with a distance. For each $\varepsilon > 0$ one $\delta > 0$ serves at all points: points nearer than $\delta$ have values nearer than $\varepsilon$.'
      - atom: top.sep.zones-result
        name: Closed sets can be kept apart
        says: 'If any two different points of a compact space have disjoint open sets around them, so have any two disjoint closed sets.'
      - atom: top.compact.tychonoff
        name: Products
        says: Any product of compact spaces is compact, no matter how many factors there are.
---

## Can the others go home?

:::note
![guards]
*The day of the lighthouse.* Above, the last moment is not on the list, and the shifts creep towards it. Below, somebody has the last moment, and with it the end of the evening. Two shifts are enough.
:::

A lighthouse must not be left alone. There is a list of guards, and it has no end. Each guard has one shift. For every moment of the day somebody on the list is there at this moment, and also a little before and after. (At the first moment only after, at the last only before.) Could one keep finitely many of them and send all the others home?

It depends on something very small. Suppose that the light has to burn at every moment *before* midnight. The first guard stays until one hour before midnight, the second until half an hour before, the third until a third of an hour before, and so on, and all begin at the start of the day. For each moment before midnight somebody is there. But whichever finitely many you keep, one of these stays longest, and leaves before midnight. Then the light is alone.

Now demand one moment more: midnight itself. Somebody must be there at midnight, and has come a little earlier, say at two minutes to twelve. The thirty-first guard of the old list stays until less than two minutes to twelve. So these two are enough. One moment more has made all the others superfluous.

This works for every list, not only for this one: if each moment from the beginning of the day up to midnight is covered, in the same sense, finitely many guards suffice. That is [the theorem of Heine and Borel](/atom/ana.line.heine-borel). The day with both its ends is *compact*, and the day without its last moment is not.

| The space | Compact? | Why |
| --- | --- | --- |
| finitely many points, with any topology | yes | one open set for each point |
| the numbers $1, \tfrac12, \tfrac13, \tfrac14, \dots$ and $0$ | yes | an open set that contains $0$ contains all but finitely many of the others |
| the numbers $1, \tfrac12, \tfrac13, \tfrac14, \dots$ without $0$ | no | each of them has an open set for itself alone |
| the numbers with $0 \le x \le 1$ | yes | Heine and Borel |
| all real numbers | no | the intervals from $-n$ to $n$, for $n = 1, 2, 3, \dots$ |
| the endless strings of $0$ and $1$, where a set is open if for each string in it some finite beginning guarantees that one is in it | yes | see below |

In the lines with “no” a covering is named. In the lines with “yes” one has to speak of all coverings. For the strings this can be done by following what is bad. Suppose that no finitely many sets of some covering suffice. Then they do not suffice for the strings that begin with $0$, or not for those that begin with $1$. Go to such a first sign. In the same way choose a second sign, a third, and so on. This leads to a string. Some set of the covering contains it, and with it all strings that have a certain beginning in common with it. So for this beginning one set suffices, and we had chosen it because no finitely many do.

::drills enough

## The move it allows

:::note
![boxes]
*Six boxes.* Around each point there is an interval on which the function changes only a little. Finitely many of these intervals cover the whole. The highest edge of a box is a bound for all points.
:::

Often one can do something near each point. A continuous function $f : X \to \mathbb R$, for instance, is bounded above near each $x$: the points $z$ for which $f(z)$ is nearer than $1$ to $f(x)$ form an open set $U_x$ that contains $x$, and there $f(z) < f(x) + 1$. But the bound depends on $x$. Is there one bound for all?

If $X$ is compact, yes. (If $X$ is empty, there is nothing to show.) The sets $U_x$ cover $X$. So finitely many of them cover $X$, say those for $x_1, \dots, x_n$. Every point lies in one of these, so the largest of the numbers $f(x_1) + 1, \dots, f(x_n) + 1$ is a bound everywhere. This is the move: **choose at every point, and keep finitely many of the choices**. Among finitely many numbers, if there are any, one is the largest. Finitely many open sets have an open intersection. Of infinitely many neither need be true.

The second form of the move begins with “suppose there were none”.

*Is there a point where $f$ is largest?* Let $X$ be compact and not empty, and suppose that there is none. Then for each $x$ some $y$ has $f(y) > f(x)$. So the open sets

$$V_y = \lbrace x : f(x) < f(y) \rbrace$$

cover $X$. Finitely many suffice, for $y_1, \dots, y_n$. One of these, say $y_1$, has the largest value among $f(y_1), \dots, f(y_n)$. In which $V_{y_i}$ does the point $y_1$ lie? In none. So they do not cover $X$. Hence there is a point where $f$ is largest.

:::pause
Where does this proof break for $f(x) = x$ on the numbers with $0 < x < 1$?
+++
At the word “suffice”. The sets $V_y$ are the numbers between $0$ and $y$. Together they cover everything, and no finitely many of them do.
:::

::drills from-places

## Why this is the right definition

:::write right-one line
What should a space be able to promise, so that what is true near every point is true of the whole? Guess in one line.
:::

The definition speaks of coverings. But what one wants is to pass from places to the whole. Let us write down this wish itself, without any coverings. We have in mind some property of open sets, such as this one: $f$ is bounded on the set. Three things should be known. Each point lies in some open set that has the property. The empty set has it. And if two open sets have it, then so does their union. Does it then hold for $X$?

:::claim places | Compactness is this passage
For a space $X$ the following are equivalent.

(a) $X$ is compact.

(b) Let $\mathcal P$ be any family of open sets such that each point of $X$ lies in a member of $\mathcal P$, the empty set is a member, and the union of any two members is a member. Then $X$ is a member of $\mathcal P$.
+++
*From (a) to (b).* The members of $\mathcal P$ cover $X$, so finitely many of them do. Their union is $X$. It is a member of $\mathcal P$, by adding one set after the other, beginning with the empty set.

*From (b) to (a).* Let some open sets cover $X$. Call an open set *modest* if finitely many of the given sets cover it, and let $\mathcal P$ be the family of all modest sets. Each point lies in one of the given sets, and this set is modest, since it covers itself. The empty set is modest. If two sets are modest, so is their union: put the two finite lists together. By (b) the whole of $X$ is modest. That is what was to be shown.
:::

So compactness is not one tool among others for this purpose. It is exactly the condition under which the passage is always allowed. And the proof shows why the definition speaks of coverings: “finitely many of the given sets are enough” is itself a property of the kind we had in mind.

:::recall right-one
This was your guess.
:::

Now change the words.

| What if one had said … | What one gets |
| --- | --- |
| “finitely many open sets cover the space” | nothing. It is true of every space: $X$ alone covers $X$. The word *every*, before “family”, carries the definition. |
| “sets” in place of “open sets” | only finite spaces, for the points themselves would be allowed as a covering |
| “for every $r > 0$, finitely many balls of radius $r$ cover $X$” (a ball: all points nearer than $r$ to one point), where there is a distance | also the numbers with $0 < x < 1$. Nothing is said about ends that are missing. |
| “from every sequence one can leave out terms so that endlessly many remain and converge” | the same, where there is a distance. In general something else. |
| “closed and bounded”, for sets in $\mathbb R^n$ | the same in $\mathbb R^n$. But this speaks of how the set lies in another one, and of its distance. The definition needs only the open sets of $X$ itself. |

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write image proof | What maps do to compact spaces
Let $X$ be compact and $f : X \to Y$ continuous and onto. Show that $Y$ is compact. Then conclude: there is no continuous map from the numbers with $0 \le x \le 1$ onto the numbers with $0 < x < 1$.
+++ hint
Start with open sets that cover $Y$. What can you do with an open set of $Y$?
+++
Let open sets $V_i$ cover $Y$. The sets $f^{-1}(V_i)$ are open and cover $X$, since each $f(x)$ lies in some $V_i$. So finitely many of them cover $X$, say for $i = 1, \dots, n$. Let $y \in Y$. As $f$ is onto, $y = f(x)$ for some $x$, and $x$ lies in some $f^{-1}(V_i)$ with $i \le n$. Then $y \in V_i$. So $V_1, \dots, V_n$ cover $Y$.

The numbers with $0 \le x \le 1$ are compact. The numbers with $0 < x < 1$ are not: they are covered by the sets of all $x$ with $\tfrac1n < x < 1$, for $n = 2, 3, \dots$, and of finitely many of these the largest is not everything.
:::

:::write sequence-of-sets proof | Boxes in boxes
Let $X$ be compact, and let $F_1 \supseteq F_2 \supseteq F_3 \supseteq \cdots$ be closed subsets of $X$, none of them empty. Show that some point lies in all of them. Give an example on the real line, which is not compact, where no point does.
+++ hint
Suppose that no point lies in all of them. Which open sets cover $X$?
+++
Suppose that there is no such point. Then the open sets $X \setminus F_n$ cover $X$. Finitely many suffice. These sets grow with $n$, so the last one of the finitely many, say $X \setminus F_m$, contains the others. So it is all of $X$, and $F_m$ is empty, against the assumption.

On the line let $F_n$ be the set of all $x \ge n$. Each number is left out sooner or later.
:::

::problem x.top.compact.distance
