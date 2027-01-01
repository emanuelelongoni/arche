---
id: top.most.baire
status: draft
reading:
  - id: dev.top.most.baire.keep-some-room
    says: Why one keeps a whole ball at each step and never a single point, and what counting could not have done.
  - id: dev.top.most.one-bound.hair-wide-targets
    says: How a bound at each point becomes one bound on a whole ball.
  - id: dev.top.most.two-mosts.halving-the-umbrellas
    says: What “most points” means here, and why chance means something else.
says: |-
  Let $X$ be a complete space with a distance, and $U$ an open subset of $X$ that is not empty.

  (a) If $G_1, G_2, \dots$ are open dense subsets of $X$, then **some point of $U$ lies in all of them**.

  (b) If $F_1, F_2, \dots$ are closed subsets of $X$ and together they contain $U$, then some $F_n$ contains a ball of positive radius that lies in $U$.

  (c) If no point of $X$ is isolated, the points of $U$ that lie in all $G_n$ do not fit on a list.
needs: 'What an open and a closed set are in [a space with a distance](/atom/top.base.metric). A set is *dense* if it meets every ball. A space is *complete* if every Cauchy sequence in it converges. The line, the plane, and each closed part of them are complete. A point is *isolated* if some ball around it contains no other point.'
techniques:
  - name: Write the wish as a list of simpler wishes
    says: 'You look for a point with some property. Write the property as countably many conditions such that each one, once it is fulfilled, stays so in a small ball, and can be fulfilled near every point. Then there is such a point, near every point.'
  - name: Find one closed set with a ball in it
    says: 'Something holds at each point with a number $n$ that depends on the point. Let $F_n$ be the set of all points for which $n$ is good enough. If these sets are closed, then on some ball one $n$ serves for all points.'
  - name: Apply it to a closed part
    says: 'A closed part of a complete space is complete. So look at the points where something still goes wrong. If they form a closed set, the theorem holds on this set too, and a ball of it may give the contradiction.'
neighbours:
  same:
    items:
      - atom: top.most.meagre
        name: No open set is meagre, except the empty one
        says: 'A set is *meagre* if it is a union of countably many sets whose closures contain no ball. In a complete space the meagre sets can be neglected: whatever is left after taking one away is still dense.'
  stronger:
    items:
      - atom: logic.games.banach-mazur
        name: A game with open sets
        says: 'Two players choose smaller and smaller open sets. The second can force their common points out of a set exactly if the set is meagre. This holds in every space that is not empty. If the set is not meagre, the second player has no plan that always wins, but the first need not have one either.'
  weaker:
    items:
      - atom: top.most.countable-complete
        name: A countable space without isolated points
        says: 'If it is not empty, it is never complete, whatever distance one takes among those with the same open sets. For its points are countably many closed sets without a ball.'
      - name: The points of an interval do not fit on a list
        says: 'Each point is a closed set without an interval, so countably many do not cover an interval. This is Cantor’s theorem, and his proof with intervals inside each other is the same proof.'
  elsewhere:
    items:
      - atom: top.second-proofs.baire
        name: Spaces made of compact pieces
        how: only alike
        says: 'If any two points have disjoint open sets around them, and each point has a compact neighbourhood, the same conclusion holds. Instead of radii that tend to $0$ one uses that closed sets in a compact one, each in the one before and none empty, have a common point.'
      - atom: top.most.two-mosts
        name: Sets of length zero
        how: only alike
        says: 'Countably many of them do not cover an interval either. But the two kinds of negligible sets are very different: the line is a union of a meagre set and a set of length zero.'
  confused:
    items:
      - atom: top.most.false-converse
        name: The space must be complete
        says: 'It is not necessary. There is a part of the plane for which (a) holds and which has no complete distance with the same open sets.'
      - name: Dense sets have a common point
        says: 'Baire''s theorem promises one if they are open, on a list, and the space is complete and not empty. The rational and the irrational numbers are both dense, and they have nothing in common.'
  next:
    items:
      - atom: top.most.one-bound
        name: One bound for many functions
        says: 'If at each point a family of continuous functions is bounded, by a bound that may depend on the point, then on some ball one bound serves for all points.'
      - atom: top.most.pointwise-limit
        name: Limits of continuous functions
        says: 'A function that is a limit of continuous ones at each point is itself continuous at most points. So is every derivative.'
      - atom: ana.second-proofs.nowhere
        name: Functions without a derivative
        says: 'Most continuous functions on an interval have a derivative at no point. Nobody has to write one down.'
      - atom: ana.measure.open-mapping
        name: Linear maps onto a complete space
        says: 'A continuous linear map from one complete normed space onto another takes open sets to open sets. So if it is also one to one, its inverse is continuous.'
---

## A tent for ever

:::note
![rooms]
*A disc in a disc.* Each time the new disc lies in the old one and off the new line. What has been kept off once stays off.
:::

You want to put up a tent in a large field. Every day a straight wire is drawn right across the field, and you are not told where the next one will be. The tent is as small as a point, and it must never be touched. If you choose the place on the first day, some wire may go through it later. Can you be sure of a place for ever, if you may decide a little more each day?

Yes. Do not choose a place. Fence off a disc that the first wire does not touch. On the second day a wire goes through your disc. It is only a line, so beside it there is room for a smaller disc. Fence this one off, together with its edge. And so on. Each disc lies in the one before, and the radii tend to $0$. Their centres come together, and the field has no holes, so there is a point that lies in all the discs. No wire of any day goes through it.

Nothing about lines was used but this: *a wire is a closed set, and it contains no disc*. The days could bring any such sets, as long as they come one after the other. And nothing about the field was used but this: it is complete.

| The space | The sets that are taken away | What is left |
| --- | --- | --- |
| the plane | the lines through two points with rational coordinates | a point on none of them, in every disc |
| the line | the points of any list | a number that is not on the list, in every interval |
| the continuous functions on $[0, 1]$; the distance is the largest gap | those that are monotone on some interval with rational ends | [a function that is monotone nowhere](/atom/x.top.most.monotone), near every function |
| an infinite-dimensional space with a complete norm | the span of the first $n$ vectors of a list, for each $n$ | a vector that the list does not reach: [no list is a basis](/atom/x.top.most.dimension) |

::drills what-is-left

## The move it allows

Part (b) turns *each point has its own number* into *one number on a ball*. Suppose that $f_1, f_2, \dots$ are continuous functions on the line, and that at each point $x$ the numbers $f_1(x), f_2(x), \dots$ are bounded. The bound may depend on $x$, and in no way that we know. Let

$$F_n = \lbrace x : |f_k(x)| \le n \text{ for all } k \rbrace .$$

This set is closed, since it is an intersection of closed sets, one for each $k$. Each $x$ lies in some $F_n$. So the closed sets $F_1, F_2, \dots$ cover the line, and one of them contains an interval. On this interval the number $n$ is a bound for all functions at all points.

Three things were done, and they are done each time: **give the points for which $n$ is good enough a name, check that they form a closed set, and take the ball**. Where the ball lies nobody says. It can be found in every open set, because (b) may be used for any $U$.

Often the ball is only the beginning. In a space of vectors one can shift it to $0$ and enlarge it, and then one number serves everywhere. This is how one shows that [continuous linear maps on a complete space that are bounded at each vector are bounded together](/atom/ana.fourier.uniform-boundedness).

::drills name-the-sets

## The proof, line by line

This is the argument with the fence, for part (a). Take a condition away, and say which line falls first.

::bench top.most.baire

Part (b) is part (a) for the complements. For the whole space it goes like this: if no $F_n$ contains a ball, then the sets $G_n = X \setminus F_n$ are open and dense, so some point lies in all $G_n$ and in no $F_n$, and the $F_n$ do not cover $X$.

:::pause
Prove (c) from (a). Suppose that the common points in $U$ are on a list $x_1, x_2, \dots$, and make the sets $G_n$ a little smaller.
+++
Take the point $x_n$ out of $G_n$. The set stays open. It stays dense, too: every ball contains a ball in $G_n$, and this has more points than $x_n$, since $x_n$ is not isolated. By (a) some point of $U$ lies in all the smaller sets. It lies in all $G_n$, and it is not on the list.
:::

## What it does not say

- *It does not name a point.* The proof can be followed step by step if the sets are given explicitly, and then it leads to a point. But it leaves infinitely many choices free, and says nothing of what the point is like otherwise.
- *It does not say “with probability one”.* A set whose complement is meagre [can have length zero](/atom/top.most.two-mosts).
- *It does not allow more than a list.* The line is the union of all its points.

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write squares proof | Powers that depend on the point
Let $f : \mathbb R \to \mathbb R$ be continuous, and suppose that for each $x$ there is a whole number $n \ge 2$ with $f(x)^n = f(x)$. Which functions are these? Then drop the word *continuous*, suppose instead that $f$ is a limit of continuous functions at each point, and show that $f$ is constant on some interval.
+++ hint
Let $n \ge 2$. Which numbers $t$ satisfy $t^n = t$?
+++
Each value $f(x)$ is $0$, $1$ or $-1$.

If $f$ is continuous, it takes no other value between two of these, so it is constant.

Now let $f_k(x) \to f(x)$ for each $x$, with continuous $f_k$. Let $F_n$ be the set of all $x$ with $|f_k(x) - f_l(x)| \le \frac14$ for all $k, l \ge n$. It is closed, and each $x$ lies in some $F_n$. So some $F_n$ contains an interval $I$ of positive length. For $x \in I$ we get $|f_n(x) - f(x)| \le \frac14$, by letting $l$ grow. Since $f_n$ is continuous, there is a smaller interval on which its values differ by less than $\frac14$. There two values of $f$ differ by less than $\frac34$. But the values are $0$, $1$ or $-1$. So $f$ is constant there.
:::

:::write open-cover proof | Two kinds of points
Let the line be the union of two sets $A$ and $B$, each of them an intersection of countably many open sets, and suppose that they have no common point. Show that $A$ and $B$ cannot both be dense. Conclude that the set of rational numbers is not an intersection of countably many open sets.
+++ hint
If $A$ is dense, so is each open set that contains it.
+++
Let $A$ be the common part of the open sets $G_1, G_2, \dots$, and $B$ that of $H_1, H_2, \dots$ If $A$ and $B$ are both dense, then all these sets are dense, since they contain $A$ or $B$. They are countably many, so some number lies in all of them. It lies in $A$ and in $B$, but these have no common point.

The irrational numbers are the common part of the open sets $\mathbb R \setminus \lbrace q \rbrace$, one for each rational $q$, and they are dense. The rational numbers are dense too. So they cannot be such an intersection.
:::

::problem x.top.most.disjoint
