---
id: top.most.meagre
status: draft
reading:
  - id: dev.top.most.baire.keep-some-room
    says: Why countably many such sets never cover a ball of a complete space.
  - id: dev.top.most.pointwise-limit.with-more-patience
    says: How the breaks of a limit of continuous functions are found to form a meagre set.
  - id: dev.ana.second-proofs.nowhere.one-more-wish
    says: What it means that most continuous functions have no derivative anywhere.
  - id: dev.top.most.two-mosts.halving-the-umbrellas
    says: How far this word is from “with probability one”.
says: |-
  Let $X$ be a space, for instance one with a distance.

  A subset is **nowhere dense** if its closure contains no open set but the empty one. It is **meagre** if it is a union of countably many nowhere dense sets.

  **Most points** of $X$ have a property if those without it form a meagre set.
needs: 'What an [open set](/atom/top.limits.continuity) is. The *closure* of a set consists of its points and of all points that have points of the set as near as you like. A set is *dense* if its closure is everything.'
techniques:
  - name: Add up countably many reasons
    says: 'To show that most points have a property, look at a point without it. It fails for some reason, and the reason has a number: a place, a size, an interval with rational ends. For each number show that the points that fail for this reason form a nowhere dense set.'
  - name: Close first, then look for room
    says: 'To see whether a set is nowhere dense, replace it by its closure. Then ask whether the closure contains a ball. If you ask before you close, the rational numbers deceive you.'
  - name: Two properties at once
    says: 'If most points have one property and most have another, then most have both. So properties can be collected one by one, even countably many, and at the end there is a point with all of them, if the space is complete and not empty.'
neighbours:
  same:
    items:
      - name: What contains countably many open dense sets
        says: 'Most points have a property exactly if there are open dense sets $G_1, G_2, \dots$ such that all points in their common part have it. For if $A$ is nowhere dense, the complement of its closure is open and dense.'
      - atom: logic.games.banach-mazur
        name: What the second player can avoid
        says: 'Two players choose in turn open sets inside each other. A set is meagre exactly if the second can always bring it about that no point of the set is left at the end. This holds in every space that is not empty.'
  stronger:
    items:
      - name: A set without a ball
        says: 'In a complete space every meagre set is of this kind. The converse is false. The irrational numbers contain no interval, and they are not meagre: with the rational numbers, which are meagre, they would make the whole line meagre.'
  weaker:
    items:
      - name: A nowhere dense set
        says: 'It is meagre. Finitely many together are again nowhere dense. Countably many need not be: the rational numbers are a union of single points, and they are dense.'
  elsewhere:
    items:
      - atom: top.most.two-mosts
        name: Sets of length zero
        how: only alike
        says: 'They obey the same rules: parts and countable unions of negligible sets are negligible, and an interval is not. But the line is the union of one set of each kind.'
      - name: Finite sets
        how: only alike
        says: 'Parts of finite sets are finite, and so are unions of finitely many. “All but finitely many” is another sense of *most*. It does not allow countable unions.'
  confused:
    items:
      - name: A countable set
        says: 'If no point is isolated and single points are closed, countable sets are meagre. The converse is false: Cantor’s dust is nowhere dense, and its points do not fit on a list.'
      - name: A small set
        says: 'A closed set without an interval can have almost the full length of the interval in which it lies. And a meagre set can have a complement of length zero.'
  next:
    items:
      - atom: top.most.baire
        name: Baire’s theorem
        says: 'In a complete space no open set is meagre but the empty one. Only then does the word *most* deserve its name.'
      - atom: top.most.no-share
        name: Sequences without a share
        says: 'For most sequences of zeros and ones, the share of ones comes near to $0$ and near to $1$, again and again.'
      - atom: ana.second-proofs.nowhere
        name: Functions without a derivative
        says: 'Most continuous functions on an interval have a derivative at no point.'
---

## Dust on the floor

:::note
![dust]
*Dust that is not on a list.* Take away the middle third of a stick, then the middle third of each part, and so on. What is left contains no interval. It is closed, and so it is nowhere dense.
:::

How can one say that a set in a space is so thin that it does not matter? Its number of points is a bad measure. A line in the plane has as many points as the plane, and yet it is thin. Here is another way to ask. Think of dust on a floor. The dust is thin if there is clean floor near every place: *in each disc, however small, there is a smaller disc without any dust*.

This is what *nowhere dense* means. Try it: the closure of $A$ contains no ball if and only if each ball contains a smaller one without a point of $A$.

:::pause
Why are these two the same?
+++
Let the closure of $A$ contain no ball. Then a given ball contains a point that is not in the closure. The points outside the closure form an open set. So around this point there is a small ball without points of $A$, and it can be chosen inside the given one.

Conversely, let each ball contain a smaller one that is free of $A$. The centre of the smaller one is not in the closure of $A$. So no ball lies in the closure.
:::

One portion of dust leaves room everywhere. A second portion does so too: look for the clean disc inside a clean disc. And after countably many portions? Then there may be dust in every disc. But there is still a reason to call it negligible, since each single portion was. Such a set is called *meagre*.

| A set in the line | Nowhere dense? | Meagre? |
| --- | --- | --- |
| finitely many points | yes | yes |
| the whole numbers | yes | yes |
| Cantor’s dust | yes | yes |
| the rational numbers | no, its closure is everything | yes, one point after the other |
| the irrational numbers | no | no |
| an interval of positive length | no | no |

The two last lines are not clear from the definition. They need [a theorem](/atom/top.most.baire).

::drills sort

## The move it allows

Do most points of the plane lie on none of the lines $y = ax + b$ with rational $a$ and $b$? A point that fails does so for a reason: it lies on one particular line, and this line has two rational numbers for its name. Each single line is closed and contains no disc. The pairs of rational numbers can be put on a list. So the points that fail form a meagre set.

It is always the same move: **sort the points that fail by their reason, and give each reason a number**. The property may be as wild as it likes. Only the single reasons must be tame. “The function has a derivative somewhere” is a wild condition on a continuous function. But then there are a whole number $n$ and a point $x$ such that no chord from $x$ is steeper than $n$. For fixed $n$ the functions of this kind form a closed set without a ball.

And because countably many meagre sets make a meagre set, properties may be collected. If most points have the first property, most have the second, and so on, then most have all of them.

::drills reasons

## Why this is the right definition

A word for *negligible* must keep three promises. A part of a negligible set is negligible. Countably many negligible sets are negligible together. And the whole is not negligible. The first two hold for meagre sets in every space. Nothing had to be proved for that.

:::pause
Why does a union of countably many meagre sets need countably many nowhere dense sets only?
+++
Each of them is a union of a list of nowhere dense sets. Write the lists in rows, one below the other. All entries of such a table can be put on one list, going along the diagonals.
:::

The third promise is another matter. In the space of the rational numbers, with the usual distance, each single point is nowhere dense, and there are countably many. So the whole space is meagre. There *most points* have every property, even one that no point has. The definition alone does not help. It is Baire’s theorem that makes the word honest: in a complete space no ball is meagre.

What if one changes the words?

| What if one had said … | What one gets |
| --- | --- |
| “contains no ball” in place of “its *closure* contains no ball” | the rational and the irrational numbers would both be thin, and together they are the line |
| “finitely many” in place of “countably many” | only the nowhere dense sets again |
| “any number of” in place of “countably many” | every set in the line, since single points are nowhere dense |
| “countable” in place of “meagre” | too few sets: a line in the plane would not be negligible |

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write two-portions proof | Finitely many portions
Let $A$ and $B$ be nowhere dense sets in a space with a distance. Show that $A \cup B$ is nowhere dense. Where does your proof fail for countably many sets?
+++ hint
In each ball look for a smaller one without points of $A$.
+++
Take any ball. It contains a smaller ball without a point of $A$, since $A$ is nowhere dense. This one contains a still smaller ball without a point of $B$. So it is free of $A \cup B$. Hence $A \cup B$ is nowhere dense.

For countably many sets the balls become smaller for ever, and at the end there may be no ball left. In a complete space there is still a point left. So the union has perhaps points in every ball, but it does not contain any ball.
:::

:::write edges proof | The edge of a set
The *boundary* of a set $A$ consists of the points that are in the closure of $A$ and in the closure of its complement. Show that the boundary of an open set is nowhere dense, and so is the boundary of a closed set. Is it so for every set?
+++ hint
Suppose that a ball lies in the boundary of an open set $A$. Does it contain a point of $A$?
+++
The boundary is an intersection of two closed sets, so it is closed. Let $A$ be open, and suppose that a ball lies in the boundary. Its centre is in the closure of $A$, so the ball contains a point $a$ of $A$. Since $A$ is open, there is a small ball around $a$ in $A$. It contains no point of the complement, so $a$ is not in the closure of the complement. But $a$ lies in the boundary. This is a contradiction.

A closed set has the same boundary as its complement, which is open.

It is not so for every set. The boundary of the rational numbers is the whole line.
:::

::problem x.top.most.shift
