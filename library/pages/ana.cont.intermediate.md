---
id: ana.cont.intermediate
status: draft
reading:
  - id: dev.ana.cont.universal-chord.kilometre-nobody-ran
    says: How one finds the theorem and the proof by the last point, beginning with a runner and a kilometre of exactly five minutes.
says: |-
  Let $a < b$, and let $f$ be a *continuous* function on the interval of all real numbers from $a$ to $b$, both included. If $c$ lies between $f(a)$ and $f(b)$, then **some** $x$ in the interval has $f(x) = c$.
needs: 'What it means that a real function is [continuous](/atom/ana.cont.continuous), and what a [least upper bound](/atom/ana.line.supremum) is. One of the proofs uses the word [connected](/atom/top.trace.connected).'
techniques:
  - name: Make a difference
    atom: tech.look-at-the-difference
    says: 'To show that two functions, both continuous on the same interval, are equal somewhere, subtract them. Then look for a point of the interval where the difference is at most $0$, and for one where it is at least $0$.'
  - name: Halve and keep the change of sign
    says: 'Let $f$ be continuous on an interval, with $f(x) - c$ at most $0$ at one end and at least $0$ at the other. Look at the middle. One of the halves has this property too. Ten steps make the interval about a thousand times shorter.'
  - name: Ask for the last point
    atom: tech.choose-an-extremal-object
    says: 'Let $f$ be continuous on an interval from $a$ to $b$ with $f(a) \le c \le f(b)$. Look at the least upper bound of the places where $f(x) \le c$. At this place the value can be neither greater than $c$ nor smaller.'
neighbours:
  stronger:
    items:
      - atom: top.trace.image
        name: The image of a connected space under a continuous map is connected
        says: 'Take any [connected](/atom/top.trace.connected) space in place of the interval. A continuous map cannot tear it. For real values this is our theorem, since [a connected set of real numbers has no gaps](/atom/top.connected.intervals).'
  weaker:
    items:
      - atom: ana.cont.odd-degree
        name: Real polynomials of odd degree have a root
        says: 'Far to the left and far to the right such a polynomial has values with different signs.'
      - atom: ana.cont.fixed-point
        name: A continuous map of a closed bounded interval into itself leaves a point where it is
        says: 'Let the interval contain a point. Look at $f(x) - x$. At the left end it is at least $0$, at the right end at most $0$. Both ends are needed: on the numbers between $0$ and $1$ without the ends, $\frac x2$ leaves no point where it is.'
  elsewhere:
    items:
      - atom: ana.deriv.darboux
        name: Derivatives skip no value either
        how: only alike
        says: 'A derivative need not be continuous, so our theorem does not give this. The proof looks for the greatest or the least value of another function.'
      - atom: top.loops.borsuk-ulam
        name: Two opposite points with the same temperature and the same pressure
        how: only alike
        says: 'With one quantity on a circle, a change of sign is enough. With two quantities on a sphere there is no “between” any more, and one counts turns instead.'
  confused:
    items:
      - atom: ana.cont.false-converse
        name: A function that skips no value is continuous
        says: 'False. The function with $f(0) = 0$ and $f(x) = \sin\frac1x$ for other $x$ takes on every value between any two of its values, on every interval, and it jumps about near $0$.'
      - atom: ana.cont.extreme
        name: A continuous function on a closed bounded interval has a largest value
        says: 'Let the interval contain a point. This is another promise. It says that there is a highest point, and not that all heights below it occur. The two together say: the values fill exactly one closed interval.'
  next:
    items:
      - atom: ana.cont.injective-monotone
        name: Continuous and one to one on an interval means rising or falling
        says: 'The function rises everywhere, or it falls everywhere. If it rose first and fell later, some value would be taken twice.'
      - atom: ana.cont.universal-chord
        name: Horizontal chords
        says: 'On a walk that ends at the height where it began, some chord of half the length is level. This also holds for a third and a quarter of the length, but not for two thirds.'
---

## Up on Saturday, down on Sunday

:::note
![two-days]
*Both days in one picture.* Time runs to the right, the way from the foot upward, measured along the path. The two lines must cross, however you rest and hurry.
:::

On Saturday you walk up a mountain. You start at eight and arrive at six. You rest where you like, and sometimes you go back a little to look for your hat. On Sunday you walk down on the same path, again from eight to six. Is there a place on the path where you are at the same time of the day on both days?

There is one, and nobody can tell you where. Let $h(t)$ be the way from the foot to where you are at the time $t$ on Saturday, minus the way from the foot to where you are at the same time on Sunday. At eight $h$ is negative, for on Sunday you begin at the top. At six it is positive. You never jump from one place to another: your place depends *continuously* on the time, and so does $h$. A number that is negative at first and positive in the end, and that changes continuously, must be $0$ at some moment. At this moment you are at the same place on both days.

That last step is the theorem. It sounds as if it said nothing. But it gives a solution where nobody has found one, and it is used in many places where there is no path and no clock.

| What changes without a jump | At one end | At the other end | What there is in between |
| --- | --- | --- | --- |
| the place on Saturday minus the place on Sunday | below $0$ | above $0$ | a place where you are at the same time |
| a knife that moves across a cake: the part of the area behind it | $0$ | $1$ | a cut that halves the cake, whatever its shape |
| $x^2$ for the numbers from $1$ to $2$ | $1$ | $4$ | a number with $x^2 = 2$ |
| $f(x) - x$, where $f$ is continuous and maps the numbers from $0$ to $1$ into themselves | at least $0$ | at most $0$ | a number with $f(x) = x$ |
| the temperature at a point of the equator minus the one at the opposite point, while the point goes halfway round | some $d$ | $-d$ | two opposite points with the same temperature |

::drills apply

## The move it allows

You want to know whether $2^x = 3x$ has a solution. There is no way to solve the equation for $x$ by the usual steps. So look at the difference $f(x) = 2^x - 3x$. It is continuous. A few values are easy:

$$\begin{aligned} f(0) &= 1, & f(1) &= -1, \\ f(3) &= -1, & f(4) &= 4 . \end{aligned}$$

Between $0$ and $1$ the sign changes, and between $3$ and $4$ it changes again. So there are at least two solutions, and we know roughly where they are.

Note what was *not* shown. Between $1$ and $3$ both values are negative. The theorem is silent about this part. It does not say that there is no solution there. For each change of sign it promises one solution, and it never says that there are no others.

::drills signs

## Three proofs

In all three let $f(a) \le c \le f(b)$. If it is the other way round, replace $f$ by $-f$ and $c$ by $-c$.

**Halving.** Look at the middle $m$ of the interval. If $f(m) \le c$, keep the right half, and otherwise the left half. In both cases the half that you keep has a value of at most $c$ at its left end and one of at least $c$ at its right end. Do the same with this half, and so on. The intervals lie inside each other, and their lengths tend to $0$. So [exactly one point $x$ lies in all of them](/atom/ana.line.nested). The left ends converge to $x$, and so do the right ends. As $f$ is continuous, the values at the left ends converge to $f(x)$, hence $f(x) \le c$. The values at the right ends converge to $f(x)$ too, hence $f(x) \ge c$.

**The last point.** Let $S$ be the set of all points $x$ of the interval with $f(x) \le c$. It contains $a$. Let $s$ be its least upper bound. If $f(s)$ were greater than $c$, the values would be greater than $c$ on a whole stretch around $s$. Then no point of $S$ would lie in this stretch, and a number smaller than $s$ would be an upper bound of $S$. If $f(s)$ were smaller than $c$, then $s \ne b$, and the values would be smaller than $c$ on a stretch around $s$. So $S$ would contain points to the right of $s$. Both are impossible, and $f(s) = c$.

**Two open parts.** Suppose that $f$ never takes the value $c$. Then the interval falls into two parts, the points with $f(x) < c$ and those with $f(x) > c$. One part contains $a$, and the other contains $b$, so neither is empty. Each of them is open in the interval: if $f(x) < c$, this remains true near $x$, and it is the same for the other part. But [an interval is connected](/atom/top.trace.intervals). It is not the union of two such parts.

::proofs between-three

:::note
*What each of them knows.* One knows where to look next. One knows which solution it has found. One knows neither, and does not even need numbers in the domain.
:::

All three rest on the same two things. One is that $f$ is continuous. The other is that the line has no gaps. It comes in three forms. Closed bounded intervals that lie inside each other, none of them empty, have a common point. A bounded set that is not empty has a least upper bound. An interval is connected. If we allowed only fractions as points of the interval, all three forms would be false, and the theorem as well.

*Halving* is a method. It asks only whether $f(m) \le c$, and you must be able to answer this for each middle. After ten steps you know a solution to within a thousandth of the length of the interval. That is a bound for the error. It need not tell you the digits: if the solution is $\frac1{2000}$, every interval that you reach from the numbers between $0$ and $1$ still contains smaller and larger numbers, and you never learn whether to round up or down. But if there are several solutions, it depends on the places of the middles which of them you reach.

*The last point* knows which solution it has. Every solution lies in $S$, so none is greater than $s$. This proof finds the *greatest* solution, and with the first point where $f(x) \ge c$ one finds the least. But it does not tell you how to come near it.

*The two open parts* find nothing. They only say that without a solution the interval would be torn. In exchange this proof never speaks of left and right. So it holds for every connected space in place of the interval. On the surface of the earth, if the temperature depends continuously on the place, every temperature between that at the North Pole and that on the peak of Kilimanjaro occurs somewhere.

| If one asks for … | halving | the last point | two open parts |
| --- | --- | --- | --- |
| a solution with an error of at most $\frac1{1000}$ | gives one, if each $f(m)$ can be compared with $c$ | gives no method | gives no method |
| the greatest solution | may find another one | finds it | says nothing about it |
| a sphere, or any connected space, as the domain | has no middle to look at | has no last point | holds as it stands |
| a domain with gaps, such as the fractions | the common point may be missing | the least upper bound may be missing | the domain is not connected |

::drills which-proof

## No word can be spared

Here is the proof by the last point, line by line, for $f(a) \le c \le f(b)$. Take a condition away, and say which line falls first.

::bench ana.cont.intermediate

Each condition has its own way of failing.

| Without … | there is |
| --- | --- |
| “continuous” | the number of whole hours that have passed. It is $0$, then $1$, and never $\tfrac12$. |
| “on an interval” | $f(x) = \tfrac1x$ for the numbers from $-1$ to $1$ except $0$. It is continuous, with $f(-1) = -1$ and $f(1) = 1$, and it is never $0$. |
| “all real numbers” | $f(x) = x^2$ on the fractions from $1$ to $2$. It is never $2$. |
| “between” | $f(x) = x$ from $0$ to $1$. It is never $2$. |

The second line looks as if the domain had only a tiny defect. But one missing point is enough to let the function pass from below $0$ to above $0$.

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write only-fractions proof | Only fractions as values
Let $f$ be a continuous function on the numbers from $0$ to $1$, and let every value $f(x)$ be a fraction. Show that $f$ is constant.
+++ hint
What lies between two different fractions?
+++
Suppose that $f(x) \ne f(y)$ for some $x < y$. Between two different numbers there is always an irrational number $c$. By the theorem, used on the interval from $x$ to $y$, there is a $z$ with $f(z) = c$. But $f(z)$ is a fraction. So all values are equal.

Continuity was needed. A function that is $0$ on the left half and $1$ on the right half also has only fractions as values.
:::

:::write one-level proof | Every continuous step has its return
Let $f$ be continuous on the numbers from $0$ to $1$, with $f(0) = f(1) = 0$, and let $f$ have a value $v > 0$ somewhere. Show that $f$ takes every value $c$ with $0 < c < v$ at least twice.
+++ hint
Cut the interval at a point where the value is $v$.
+++
Let $f(m) = v$. Then $0 < m < 1$, since the values at the ends are $0$. On the interval from $0$ to $m$ the number $c$ lies between $f(0) = 0$ and $f(m) = v$. So $f(x) = c$ for some $x \le m$. On the interval from $m$ to $1$ it lies between $f(m)$ and $f(1)$. So $f(y) = c$ for some $y \ge m$. Neither $x$ nor $y$ is $m$, because $c \ne v$. So $x < m < y$, and these are two different points.
:::

::problem x.ana.cont.opposite-points
