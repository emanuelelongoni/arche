---
id: top.orbits.one-orbit-everywhere
status: draft
reading:
  - id: dev.top.orbits.one-orbit-everywhere.every-word-in-one-number
    says: How a number that contains all words leads to the theorem.
  - id: dev.top.most.baire.keep-some-room
    says: Baire's theorem, on which the proof rests.
  - id: dev.top.orbits.predict.fifty-five-steps
    says: What happens if there are cycles everywhere as well.
says: |-
  Let $T : X \to X$ be a continuous map of a space with a distance that is not empty. We say that *one can get from everywhere to everywhere* if for all open sets $U$ and $V$ that are not empty some step $T^n$ sends some point of $U$ into $V$. The usual name is *topologically transitive*.

  (a) If $X$ is complete and has a countable dense subset, and one can get from everywhere to everywhere, then **one point has an orbit that comes near every place**. Such points lie in every ball.

  (b) If $X$ has no isolated point and some orbit comes near every place, one can get from everywhere to everywhere.
needs: '[Baire’s theorem](/atom/top.most.baire): in a complete space countably many open dense sets have a common point in every ball. A set is *dense* if it meets every ball. A point is *isolated* if some ball around it contains no other point.'
techniques:
  - name: Turn an orbit into a list of wishes
    says: 'You want one orbit that does countably many things, each at some time. For each of them take the set of the starts that do it. Show that this set is open and dense. Then most starts do everything.'
  - name: Follow what you want to reach, then correct the start
    says: 'To get from $U$ to $V$ in a space of sequences or functions, take a point of $U$, and change it far out so little that it stays in $U$, but so that after many steps the change has become a point of $V$.'
neighbours:
  same:
    items:
      - name: From everywhere to everywhere, and never just once
        says: 'If $X$ has no isolated point, there are in the situation of (a) even infinitely many times $n$ at which $T^n$ sends some point of $U$ into $V$. For the points with a dense orbit in $U$ come to $V$ again and again.'
  stronger:
    items:
      - atom: top.dynamics.doubling
        name: Doubling covers the circle
        says: 'Every arc covers the whole circle after some steps. So it meets all sets $V$ at the same time, and from then on for ever. This is much more than one asks for here.'
  elsewhere:
    items:
      - atom: top.most.baire
        name: Most points
        how: this is a case of it
        says: 'The theorem says that the starts with a dense orbit are most points, in the sense of Baire. That almost all starts, in the sense of length, visit each interval is another theorem, with another proof.'
  confused:
    items:
      - atom: top.orbits.false-dense-orbit
        name: A dense orbit is always enough
        says: 'Not if there are isolated points. In $a \mapsto b \mapsto b$ the orbit of $a$ is everything, but one cannot get from $b$ to $a$.'
      - atom: top.orbits.false-unpredictable
        name: Who comes everywhere cannot be predicted
        says: 'Turning the circle by an irrational part has only dense orbits, and no error ever grows.'
      - name: Every orbit is dense
        says: 'One dense orbit says nothing of the others. Under doubling there are points in every arc that end at $0$.'
  next:
    items:
      - atom: top.orbits.dense-cycles
        name: Unpredictable motions
        says: 'If one can get from everywhere to everywhere, and there are points on cycles in every open set of an infinite space, then the motion depends sensitively on the start.'
---

## A number with every telephone number in it

:::note
![cover]
*An arc grows.* Each step doubles the length. After four steps a sixteenth covers the circle. So one gets from this arc to every other.
:::

Is there a number whose decimal digits contain your telephone number? Of course: write it down. Is there one that contains *every* telephone number? Write them all one after another. Every book, written in some code with digits? There are more possible books than anyone could count, but still they can be put on a list, first the short ones. So write them all one after another as well.

Now nobody shows you a list. You are told only this: *whatever digits you have written so far, you can go on so that any given number comes next.* This is clear. But it is all one needs. Each single wish can be granted at any time by going on in a suitable way, and what has been written stays. If the wishes are on a list, one takes them in turn. This is Baire's theorem, and it says more than the construction did. It says that *most* numbers contain every telephone number and every book.

The step behind it is $x \mapsto 10x$ without the whole part. It moves the digits forward by one place. A telephone number occurs in the digits exactly if the orbit visits a certain interval.

| The space | The step | From everywhere to everywhere? | A dense orbit |
| --- | --- | --- | --- |
| the circle | $x \mapsto 10x$ | yes, each arc grows until it covers the circle | the number with all blocks of digits, and most others |
| the circle | $x \mapsto x + \sqrt2$ | yes | every orbit |
| the circle | $x \mapsto x + \frac13$ | no, an arc visits three places | none |
| the interval $[-1, 1]$ | $x \mapsto 2x^2 - 1$ | yes, it is [a shadow of doubling](/read/dev.top.orbits.map-of-systems.shadow-of-a-circle) | those of most points |
| the plane | any linear map | no | none |
| the sequences whose squares have a finite sum | leave out the first member and double the others | yes, see the first problem | those of most sequences |

The last two rows belong together. In the plane, and in every space of finite dimension, no linear map has a dense orbit. In a space of infinitely many dimensions it can happen.

::drills get-there

## The move it allows

*Show that you can get from any region to any other, and forget the orbit.* The point in $U$ may be chosen for this one purpose, and for another $V$ another one is good. You never have to think of one orbit that does everything.

:::pause
Let $T$ be a homeomorphism of a complete space with a countable dense subset, so that $T$ can be undone continuously. Suppose that one can get from everywhere to everywhere with $T$. Show that one can do so with $T^{-1}$, and that some point has a dense orbit in both directions of time.
+++
Let $U$ and $V$ be open and not empty. With $T$ one gets from $V$ to $U$: some $T^n$ sends a point $v$ of $V$ to a point $u$ of $U$. Then $T^{-n}$ sends $u$ to $v$. So one gets from $U$ to $V$ with $T^{-1}$.

For each ball of a list take two sets, the starts that visit it with $T$ and those that visit it with $T^{-1}$. All these sets are open and dense, and there are countably many. A point in all of them has both properties.
:::

## The proof, line by line

This is the argument for (a). Take a condition away, and say which line falls first.

::bench top.orbits.one-orbit-everywhere

:::pause
Prove (b). The orbit of $x$ is dense, no point is isolated, and $U$ and $V$ are given.
+++
The orbit meets $U$, say at the time $i$. It has met $V$ perhaps only before. But $V$ contains infinitely many points, for otherwise its points would be isolated. Take out of $V$ the points of the orbit at the times $0, \dots, i$. What remains is open and not empty. So the orbit meets it, at a time $j > i$. Then $T^{j-i}$ sends the point of the time $i$, which is in $U$, into $V$.
:::

## What it does not say

- *It does not name a point.* For a single number like $\sqrt2$ or $\pi$ nobody knows whether its digits contain every block.
- *It does not say how long one has to wait*, nor how often the orbit visits a place.
- *It does not say anything about the other orbits.* They may rest, or go round in cycles, in every ball.

::drills what-follows

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write linear proof | A linear map that comes near everything
Let $X$ be the space of all sequences $x = (x_1, x_2, x_3, \dots)$ of real numbers for which $x_1^2 + x_2^2 + \cdots$ is finite, with the norm $\|x\| = \sqrt{x_1^2 + x_2^2 + \cdots}$. It is complete. Let $T(x) = (2x_2, 2x_3, 2x_4, \dots)$. Show that $T$ is continuous and linear and has a dense orbit. What happens for $T(x) = (x_2, x_3, \dots)$?
+++ hint
Sequences with only finitely many members different from $0$ come near every point. How can one correct such a sequence, very little and very far out, so that after $n$ steps it is what one wants?
+++
$T$ is linear, and $\|T(x)\| \le 2\|x\|$, so it is continuous. The sequences with finitely many members different from $0$, all of them rational, are countably many and dense.

Let $U$ and $V$ be open and not empty. Take finite sequences $u$ in $U$ and $v$ in $V$. Let $n$ be greater than the length of $u$. Let $z$ be $u$ in the first $n$ places, followed by $2^{-n}v_1, 2^{-n}v_2, \dots$ Then $\|z - u\| = 2^{-n}\|v\|$, so $z$ is in $U$ if $n$ is large. And $T^n$ leaves out the first $n$ members and multiplies the others by $2^n$. So $T^n(z) = v$, which is in $V$. By (a) some orbit is dense.

Without the factor $2$ we have $\|T(x)\| \le \|x\|$. An orbit never leaves the ball around $0$ with the radius $\|x\|$, so none is dense.
:::

:::write plane proof | Never in the plane
Show that for no real numbers $a, b, c, d$ the linear map $T(x, y) = (ax + by, cx + dy)$ of the plane has a dense orbit.
+++ hint
How does $T$ change areas? Look at the area of the parallelogram that two neighbouring points of the orbit span.
+++
Let $v$ be a start, and $D = ad - bc$. For two vectors let $\det(u, w)$ be the signed area of their parallelogram. Then $\det(T(u), T(w)) = D\det(u, w)$. So for $v_n = T^n(v)$
$$\det(v_n, v_{n+1}) = D^n\det(v_0, v_1) .$$
Suppose that the orbit is dense. If $\det(v_0, v_1) = 0$ with $v_0 \ne 0$, then $T(v_0)$ is a multiple of $v_0$, and the whole orbit lies on one line. This is excluded, and so is $v_0 = 0$. So $C = |\det(v_0, v_1)| > 0$.

If $|D| \ge 1$, then $|\det(v_n, T(v_n))| \ge C$ for all $n$. But $\det(w, T(w))$ depends continuously on $w$ and is $0$ for $w = 0$. So the orbit stays away from $0$.

If $|D| < 1$, then $|\det(v_n, T(v_n))| \le C$ for all $n$. As the orbit is dense, $|\det(w, T(w))| \le C$ for all $w$ by continuity. But for $tw$ in place of $w$ the area is $t^2$ times as large. So $\det(w, T(w)) = 0$ for all $w$, in particular for $v_0$, which we have excluded.
:::
