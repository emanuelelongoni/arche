---
id: dev.grp.actions.torsor.points-without-origin
title: What can one do with points when none of them is zero?
status: draft
commission: the reading "averages-need-no-origin" of the inquiry "affine" in docs/proposals/levels, written as one of four sample readings (docs/proposals/courses/README.md)
checks: dev.grp.actions.torsor.points-without-origin/checks/
mathematics: dev.grp.actions.torsor.points-without-origin/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Yesterday it was $10$ degrees Celsius, today it is $20$. Is it twice as warm? In Fahrenheit the numbers are $50$ and $68$, and nobody would say so. The *sum* of the temperatures is $30$, which is $86$ in Fahrenheit. But $50 + 68 = 118$. Now take the *mean*: it is $15$, which is $59$ in Fahrenheit, and $\tfrac12(50 + 68) = 59$. [The mean is the same for both][^scales].

[^scales]: ![scales]
  Five temperatures with their two names.

So people who disagree about where zero is, and even about the size of a degree, agree about means, and do not agree about sums. What else do they agree on? Let us ask this for the points of a plane, on which nobody has marked a zero.

::drills degrees

:::note
*Two witnesses.* To see whether a statement is about the thing itself, let two people who describe it differently both check it. If they disagree, it is not. If they agree, ask whether everybody else would: $-40$ degrees is the same number in Celsius and in Fahrenheit, but not in every scale.
:::

:::write guess line
Which calculations with points have a result that does not depend on the zero? Guess in one line, before you read on.
:::

## Points and shifts

Points of the plane cannot be added. But there is something that can: *shifts*. A shift moves every point by the same amount in the same direction. Two shifts, one after the other, are a shift, and a shift can be doubled or halved. The shifts form a vector space $V$. Write $P + v$ for the point to which the shift $v$ takes $P$.

What matters is that from any point to any other there is exactly one shift.

:::atom grp.actions.torsor | Points that a vector space moves
Let $V$ be a vector space. An *affine space* for $V$ is a non-empty set of points, with a point $P + v$ for every point $P$ and every $v$ in $V$, so that $P + 0 = P$ and $(P + v) + w = P + (v + w)$, and such that for any two points $P$ and $Q$ there is exactly one $v$ in $V$ with $P + v = Q$. This $v$ is written $Q - P$.
:::

:::aloud
$P + v$ | P shifted by v
$Q - P$ | Q minus P, the shift from P to Q
:::

The same can be said with any group in place of $V$, and then one speaks of a [torsor](/atom/grp.actions.torsor). What is special here is that shifts can also be multiplied by numbers. We let the numbers be real for now, though they may come from any field.

So a difference of points is a shift, and the shifts obey $(R - Q) + (Q - P) = R - P$. A person who marks an origin $O$ gives each point $P$ the name $P - O$, which is a vector. With names one can calculate. The question is which results survive when [another person has marked another origin][^origins].

[^origins]: ![origins]
  The same $A$ and $B$. The sum $A + B$, as seen from $O$ and from $O'$, gives two points. The midpoint is one.

## Which sums make sense?

Let $P_1, \dots, P_n$ be points and $\lambda_1, \dots, \lambda_n$ numbers. Somebody with the origin $O$ computes the point

$$O + \lambda_1(P_1 - O) + \cdots + \lambda_n(P_n - O) .$$

Somebody else has the origin $O' = O + c$. Since $P_i - O' = (P_i - O) - c$, the second person ends at

$$\begin{aligned} O + c &+ \lambda_1(P_1 - O) + \cdots + \lambda_n(P_n - O) \\ &- (\lambda_1 + \cdots + \lambda_n)\,c . \end{aligned}$$

The two results differ by the shift $\bigl(1 - (\lambda_1 + \cdots + \lambda_n)\bigr)\,c$. So they agree, for all origins, if the numbers add up to $1$. And if they do not, then some $c$ shows the difference, unless the space is a single point. From here on, let it have more than one.

:::aloud
$\lambda_1$ | lambda one
$\bigl(1 - (\lambda_1 + \cdots + \lambda_n)\bigr)\,c$ | one minus the sum of the lambdas, times c
:::

> A sum $\lambda_1P_1 + \cdots + \lambda_nP_n$ is a point, the same for everybody, exactly when $\lambda_1 + \cdots + \lambda_n = 1$.

We call it an *average* of the points with these weights. Weights may be negative. The midpoint $\tfrac12A + \tfrac12B$ is an average, and so is $A + B - C$, the [fourth corner of a parallelogram][^fourth].

[^fourth]: ![fourth]
  $A + B - C$ is where the shift from $C$ to $A$ takes $B$.

If the weights add up to $0$, one leaves out the first $O$, and everybody finds the same *shift*. The simplest case is $Q - P$. All other sums depend on the origin.

::drills weights

::live grp-actions/origins

## The point where the pulls cancel

We defined an average with the help of an origin and then showed that the origin does not matter. It is more satisfying to find a description in which none occurs.

Let $S$ be the average. Everybody may take any origin, so take $S$ itself. Then $S = S + \lambda_1(P_1 - S) + \cdots + \lambda_n(P_n - S)$, and so

$$\lambda_1(P_1 - S) + \cdots + \lambda_n(P_n - S) = 0 .$$

And $S$ is the only point with this property, because the weights add up to $1$, and so the equation becomes $S = O + \lambda_1(P_1 - O) + \cdots + \lambda_n(P_n - O)$ for any origin $O$. If the weights are masses, this is the point in which [the whole can be supported][^balance]: the pulls to all sides cancel.

[^balance]: ![balance]
  One mass on the left, three on the right. The shift to the left is three times as long, and it counts once.

Masses need not add up to $1$. Divide each by the total mass, if that is not $0$, and then they do. The average with these weights is the *balance point*. One can now put masses together step by step. *Replace some of the points by their own average, and give it their total weight, if that is not $0$. The average of the whole stays the same.* For if $M$ is the balance point of the masses $a$ in $A$ and $b$ in $B$, then $M = \frac{a}{a+b}A + \frac{b}{a+b}B$, and inside every average $aA + bB$ may be replaced by $(a + b)M$.

:::pause
Let $A$, $B$, $C$ be the corners of a triangle, with the mass $1$ each. Put $B$ and $C$ together first. What do you learn about the triangle?
+++
$B$ and $C$ together are the mass $2$ in the midpoint $M$ of the side $BC$. So the centre of the three lies on the line from $A$ to $M$, and it divides this line in the ratio $2$ to $1$. But you could have started with $C$ and $A$, or with $A$ and $B$, and the centre is the same. So [the three lines from the corners to the midpoints of the opposite sides pass through one point][^medians].
:::

[^medians]: ![medians]

This is a theorem of geometry, and its proof was that $1 + 1 + 1$ may be added in any order. With other positive masses in the corners the same argument gives other triples of lines through one point. Negative masses need care: with $1$, $1$ and $-2$ there is no balance point, and the three lines are parallel. This is one half of [Ceva's theorem](/atom/geo.plane.ceva).

::drills masses

## Three points instead of a zero

If a zero has to be chosen after all, one point is preferred to all others. There is a fairer way. Take *three* points $A$, $B$, $C$ in the plane that do not lie on one line. The shifts $B - A$ and $C - A$ are a basis of all shifts of the plane. So each point is $P = A + b(B - A) + c(C - A)$ for exactly one pair $b, c$. With $a = 1 - b - c$ this says

$$P = aA + bB + cC , \qquad a + b + c = 1 .$$

Each point has exactly one such triple. None of the three corners is special, and none is zero: their triples are $(1,0,0)$, $(0,1,0)$ and $(0,0,1)$. [The signs tell where the point lies][^signs]. On the line $BC$ one has $a = 0$, on the side of $A$ it is positive, and on the other side negative.

[^signs]: ![signs]
  The signs of $a$, $b$, $c$. Which combination of signs occurs nowhere?

::drills triples

::live grp-actions/origins show=three

## Maps that respect averages

Which maps should we allow between affine spaces? Those that respect what can be done there. Call $f$ *affine* if

$$\begin{aligned} f(\lambda_1P_1 &+ \cdots + \lambda_nP_n) \\ &= \lambda_1f(P_1) + \cdots + \lambda_nf(P_n) \end{aligned}$$

for all points and all weights with the sum $1$. The passage from Celsius to Fahrenheit, $x \mapsto \tfrac95x + 32$, is one. That is why the mean could be taken in either scale.

:::pause
An affine map need not send zero to zero, for there is no zero. But what does it do to shifts? Suppose $f$ is affine, choose $O$, and let $L(v) = f(O + v) - f(O)$. Show that $L$ is linear. *Hint:* write $O + (v + w)$ and $O + \lambda v$ as averages.
+++
$O + (v + w) = (O + v) + (O + w) - O$, with the weights $1, 1, -1$. So $f(O + v + w) = f(O + v) + f(O + w) - f(O)$. Subtract $f(O)$: $L(v + w) = L(v) + L(w)$.

$O + \lambda v = \lambda(O + v) + (1 - \lambda)O$, so $f(O + \lambda v) - f(O) = \lambda\bigl(f(O + v) - f(O)\bigr)$, which is $L(\lambda v) = \lambda L(v)$.

It does not even matter which $O$ was chosen. For a point $P = O + u$ we have $f(P + v) - f(P) = L(u + v) - L(u) = L(v)$.
:::

So every affine map has the form $f(P + v) = f(P) + L(v)$ with one linear map $L$, its *linear part*. Conversely every map of this form is affine: write each $P_i$ as $O + v_i$, and use that $L$ is linear. We asked only that averages be respected, and linear algebra came out by itself.

::drills maps

## Where does the sum live?

The points $A$ and $B$ have no sum in the plane. But the shifts have one, and with the weights in mind one feels that $A + B$ ought to be *something*: a thing of weight $2$. There is a place where it exists.

Take one dimension more. Choose an origin for a moment, and put the plane into space [at the height $1$][^height]: the point with the name $p$ becomes the vector $(p, 1)$. The shift $v$ becomes $(v, 0)$, at the height $0$. Now everything may be added, and the height keeps the account:

- point minus point has the height $0$, and is a shift;
- shift plus point has the height $1$, and is a point;
- point plus point has the height $2$. It is no point, but the line from $0$ to it meets the plane of points, at the midpoint;
- an average has the height $\lambda_1 + \cdots + \lambda_n = 1$, and so it is a point.

[^height]: ![height]
  Seen from the side. The points lie at the height $1$, the shifts at the height $0$, and $A + B$ at the height $2$.

The rule that we found by calculation is now a fact one can see. The set of points is the set of all vectors with the height $1$, and the height is a linear map. This was no accident. If $T$ is any linear map and the equation $T(x) = b$ has a solution, then [its solutions form an affine space](/atom/grp.actions.eg-linear-equation-as-a-torsor) for the vector space of all $v$ with $T(v) = 0$. Averages of solutions are solutions. If $b \ne 0$, none of the solutions is zero, and the sum of two solutions is not a solution. We have been studying the solutions of linear equations all along.

::drills height

:::write whole-proof proof | The rule, with nothing in front of you
Let $P_1, \dots, P_n$ be points of an affine space with more than one point, and let $\lambda_1, \dots, \lambda_n$ be real numbers. Prove that the point $O + \lambda_1(P_1 - O) + \cdots + \lambda_n(P_n - O)$ is the same for every $O$ if and only if $\lambda_1 + \cdots + \lambda_n = 1$.
+++ hint
Let $O' = O + c$ and express $P_i - O'$ by $P_i - O$ and $c$.
+++
Let $s = \lambda_1 + \cdots + \lambda_n$, let $O' = O + c$, and let $S$ and $S'$ be the two results. Since $O + (P_i - O) = P_i = O' + (P_i - O') = O + c + (P_i - O')$, we have $P_i - O' = (P_i - O) - c$. So

$$\begin{aligned} S' &= O + c + \sum\lambda_i(P_i - O) - sc \\ &= S + (1 - s)c . \end{aligned}$$

If $s = 1$, then $S' = S$ for every $c$. If $s \ne 1$, choose $c \ne 0$, which is possible because there are two different points. Then $(1 - s)c \ne 0$, and $S' \ne S$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find what belongs to a thing, change its description in every allowed way, and keep what never changes.
- If a zero has been put in by hand, calculate with it, and check at the end that it has gone.
- Add up the weights before you believe a formula with points. The sum must be $1$ for a point and $0$ for a shift.
- Put masses together in different orders. If their total is not $0$, this can prove that several lines meet.
- When something has no place where you are, a larger space may have one for it.
:::

## Problems

:::write quadrilateral proof | Any four points
Let $A$, $B$, $C$, $D$ be any four points of the plane, or of space. Show that the midpoints of $AB$, $BC$, $CD$, $DA$, in this order, are the corners of a parallelogram, which may be flat. Then show that the line through the midpoints of $AC$ and $BD$, if they are different, passes through its centre.
+++ hint
Four points $K, L, M, N$ are the corners of a parallelogram, in this order, if $L - K = M - N$.
+++ hint
For the second part give each of the four points the mass $1$, and put them together in three ways.
+++
Let $K$, $L$, $M$, $N$ be the midpoints in the given order. Then $L - K = \tfrac12(B + C) - \tfrac12(A + B) = \tfrac12(C - A)$ and $M - N = \tfrac12(C + D) - \tfrac12(D + A) = \tfrac12(C - A)$. They are equal.

Let $S$ be the average of the four points with the weights $\tfrac14$. Putting $A, B$ and $C, D$ together, $S$ is the midpoint of $K$ and $M$. This is the centre of the parallelogram. Putting $A, C$ and $B, D$ together, $S$ is also the midpoint of the midpoints of $AC$ and $BD$.
:::

:::write flat proof | What is closed under averages?
Let $F$ be a non-empty set of points such that every average of points of $F$ lies in $F$. Let $O$ be in $F$, and let $W$ be the set of all shifts $P - O$ with $P$ in $F$. Show that $W$ is a subspace of $V$, so that $F = O + W$. For points of the plane, what are these sets?
+++ hint
You have already met the two averages that you need, in the proof that $L$ is linear.
+++
$0 = O - O$ lies in $W$. Let $v = P - O$ and $w = Q - O$ be in $W$. The average $P + Q - O$ lies in $F$, and it is $O + v + w$, so $v + w \in W$. The average $\lambda P + (1 - \lambda)O = O + \lambda v$ lies in $F$, so $\lambda v \in W$. Hence $W$ is a subspace, and $F$ consists of the points $O + w$ with $w \in W$.

The plane has subspaces of dimension $0$, $1$ and $2$. So $F$ is a single point, a line, or the whole plane. And all of these are closed under averages: if $W$ is a subspace and all $w_i$ lie in $W$, the average of the points $O + w_i$ is $O + \lambda_1w_1 + \cdots + \lambda_nw_n$, which lies in $O + W$.
:::

:::write mod-three proof | A world in which 3 is 0
Let the numbers be the remainders $0, 1, 2$ on division by $3$, and let the points be the $9$ pairs of such numbers. Now $\tfrac12$ is $2$, because $2 \cdot 2 = 1$. Show that on every line, which has three points, each point is the midpoint of the other two. Then let $A$, $B$, $C$ be three points that are not on one line. What becomes of the theorem on the three lines from the corners to the midpoints of the opposite sides, and where does the proof break?
+++ hint
The midpoint of $B$ and $C$ is $2B + 2C$. Compute the shift from $A$ to it, and remember that $-1 = 2$.
+++
The points of a line are $P$, $P + v$ and $P + 2v$, with $v \ne 0$. The midpoint of the last two is $2(P + v) + 2(P + 2v) = 4P + 6v = P$. Since any of the three may be called $P$, each is the midpoint of the other two.

The shift from $A$ to the midpoint $2B + 2C$ is $2B + 2C - A = 2A + 2B + 2C$, because $-1 = 2$. The weights add up to $6 = 0$, as they should for a shift. This expression is the same for all three corners. It is $2(B - A) + 2(C - A)$, which is not $0$, because $A$, $B$, $C$ are not on one line. So the three lines have the same direction. They are also different: if $B$ were on the line through $A$, then $B - A$ would be a multiple of $(B - A) + (C - A)$, which it is not, since $B - A$ and $C - A$ are independent. In the same way for the other corners. So the three lines are *parallel*.

The proof needed the average of $A$, $B$, $C$ with equal weights. These would have to be $\tfrac13$, and one cannot divide by $3 = 0$.
:::
