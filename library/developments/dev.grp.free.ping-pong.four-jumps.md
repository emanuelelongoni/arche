---
id: dev.grp.free.ping-pong.four-jumps
title: How does one see that two matrices satisfy no relation?
status: draft
commission: the reading "when-two-free-generators-appear" of the inquiry "free" in docs/proposals/levels
mathematics: dev.grp.free.ping-pong.four-jumps/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Somebody has taken the two matrices
$$a=\begin{pmatrix}1&2\\0&1\end{pmatrix}, \qquad b=\begin{pmatrix}1&0\\2&1\end{pmatrix}$$
and their inverses, and has multiplied them in some order, each as often as it was wanted. You are shown only the result:
$$\begin{pmatrix}-19&12\\-8&5\end{pmatrix} .$$

:::write guess line | The hidden word
Can you find a word in $a$, $b$ and their inverses with this result? Could another word give it too, if no letter stands beside its inverse?
:::

## Undo the last step

What does a letter do if it is multiplied from the left? The matrix $a$ adds twice the second row to the first one. The matrix $b$ adds twice the first row to the second one. So $a^n$ changes only the first row, and $b^n$ only the second.

It is enough to watch the first column. For a column $(x,y)$
$$a^n \colon (x,y) \mapsto (x + 2ny,\ y), \qquad b^n \colon (x,y) \mapsto (x,\ y + 2nx) .$$

:::pause
The first column is $(-19,-8)$. Was the last step more likely a power of $a$ or of $b$? Undo it so that the entry becomes as small as possible, and go on.
+++
The first entry is the larger one, so it was changed last, by a power of $a$. $a^{-1}$ gives $(-19+16, -8) = (-3,-8)$. Now the second entry is the larger one. $b^{-1}$ gives $(-3,-8+6) = (-3,-2)$. Then $a^{-1}$ gives $(-3+4,-2) = (1,-2)$, and $b$ gives $(1,0)$.
:::

We have multiplied by $b\,a^{-1}b^{-1}a^{-1}$ and come to a matrix with the first column $(1,0)$. Its determinant is $1$, so it is $\begin{pmatrix}1&t\\0&1\end{pmatrix}$. If one does the same steps with the second column $(12,5)$, one gets $(2,5)$, $(2,1)$, $(0,1)$, $(0,1)$. So $t = 0$, and
$$\begin{pmatrix}-19&12\\-8&5\end{pmatrix} = a\,b\,a\,b^{-1} .$$

This is [the algorithm of Euclid](/atom/nt.division.euclid), only with even multiples.

::live grp-free/jump

## Where is the point?

The word was read off without any choice. At each step the larger entry told which letter came last. *So a second word could only exist if the larger entry could lie.* Can it?

Divide the plane into [two parts][^cones],
$$A = \{(x,y) : |x| > |y|\}, \qquad B = \{(x,y) : |x| < |y|\} .$$

[^cones]: ![cones]
  $A$ is the dark part, left and right. The point $(1,0)$ jumps with $b^{-1}$, $a$, $b$, $a$. Its distance from the middle is drawn too small.

:::write jump proof | Every power jumps over
Let $n \neq 0$ be a whole number. Show that $a^n$ carries every point of $B$ into $A$, and $b^n$ every point of $A$ into $B$.
+++ hint
How small can $|x + 2ny|$ be if $|x| < |y|$?
+++
Let $|x| < |y|$. Then
$$|x + 2ny| \ \ge\ 2|n||y| - |x| \ \ge\ 2|y| - |x| \ >\ 2|y| - |y| = |y| .$$
So $(x+2ny, y)$ lies in $A$. For $b^n$ exchange $x$ and $y$.
:::

Now take a reduced word such as $a^{3}b^{-1}a^{2}$, that begins and ends with a power of $a$. Take *any* point of $B$. The last power throws it into $A$, the one before it into $B$, and so on, back and forth as in a game of table tennis. At the end the point is in $A$. *So the point has moved, and the word is not the identity.*

:::pause
And if the word begins or ends with a power of $b$, as $b\,a$ or $b^2ab$ do?
+++
Conjugate it by a power of $a$. If $w = e$, then also $a^rw\,a^{-r} = e$. Choose $r \neq 0$ so that $a^r$ does not cancel with a power of $a$ at the beginning of $w$, nor $a^{-r}$ with one at the end. At most two values of $r$ besides $0$ are forbidden. Then $a^rwa^{-r}$ begins and ends with a power of $a$, and we know that it is not $e$.
:::

:::atom grp.free.sanov-subgroup | Two shears
Let $m$ be a real number with $|m| \ge 2$. Then $\begin{pmatrix}1&m\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\m&1\end{pmatrix}$ obey no relation. They are a free basis of the group that they generate.
:::

For $m$ in place of $2$ the calculation is the same. So matrices with whole numbers contain [a free group on two letters](/read/dev.grp.free.universal-property.two-commands), and with it also [free groups on a hundred letters](/read/dev.grp.free.schreier-index-formula.ten-by-ten).

:::recall guess
The word is $abab^{-1}$, and it is the only one. If two different reduced words gave the same matrix, the one times the inverse of the other would be a relation.
:::

::drills read-word

## With one in place of two

Do $\begin{pmatrix}1&1\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\1&1\end{pmatrix}$ obey no relation either? Call them $S$ and $T$. They do not commute, and all their powers are different. Inside a free group this would be enough: [two elements with a relation are powers of one element there](/read/dev.grp.letters.one-relation.same-twelve), and so they commute.

:::pause no
Is that right? Calculate $S\,T^{-1}S$ and its square.
+++
$$S\,T^{-1}S = \begin{pmatrix}0&1\\-1&0\end{pmatrix}, \qquad (S\,T^{-1}S)^2 = \begin{pmatrix}-1&0\\0&-1\end{pmatrix} .$$
This is a quarter turn. So $(S\,T^{-1}S)^4 = e$, and there is a relation.
:::

:::atom grp.free.false-unipotent-pair-is-free | With the number one
"The matrices $\begin{pmatrix}1&1\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\1&1\end{pmatrix}$ obey no relation."

No. $(S\,T^{-1}S)^4 = e$.
:::

Where does the proof break? With $1$ one has only $|x + ny| \ge |n||y| - |x|$, and for $n = \pm 1$ this can be small. The point $(1,2)$ is in $B$, and $S^{-1}$ carries it to $(-1,2)$, which is still in $B$. *The jump fails.*

## The game in general

We never used that $a$ and $b$ are matrices. We used only two parts and the jumps.

:::atom grp.free.ping-pong | Table tennis
Let a group act on a set, and let $A$ and $B$ be two subsets that are not empty and have no common point. Let $a^n$ carry all of $B$ into $A$ for every whole number $n \neq 0$, and $b^n$ all of $A$ into $B$ for every $n \ne 0$. Then $a$ and $b$ obey no relation.
:::

This is called the [*ping-pong lemma*][^klein]. The whole art is to find the two parts.

[^klein]: *Often there is a part for each letter and one for each inverse*, four in all. If $a$ carries everything outside one of its parts into its other one, one needs to test only $a$ and not its powers. This is [another form of the theorem](/atom/grp.free.ping-pong-on-generators).

The condition has to hold for *all* powers. It would be nice if one could test only $a$, $a^{-1}$, $b$, $b^{-1}$.

:::atom grp.free.false-ping-pong-checked-on-generators-only | Only the letters
"It is enough that $a$ and $a^{-1}$ carry $B$ into $A$, and $b$ and $b^{-1}$ carry $A$ into $B$."

No. Let $B$ be the positive irrational numbers and $A$ the negative ones, with
$$a\colon z \mapsto -\frac{1}{z+1}, \qquad b \colon z \mapsto -\frac1z .$$
All four conditions hold. But $a^3$ and $b^2$ leave every number where it is.
:::

:::pause
Check that $a$ and $a^{-1}$ carry positive numbers to negative ones, and that $a^3$ is the identity.
+++
If $z > 0$, then $-\frac1{z+1} < 0$. Solving $w = -\frac{1}{z+1}$ for $z$ gives $a^{-1}(w) = -\frac{1+w}{w}$, and this is negative for $w > 0$. Next $a(a(z)) = -\frac{1}{1 - \frac1{z+1}} = -\frac{z+1}{z}$, and this is $a^{-1}(z)$. So $a^2 = a^{-1}$ and $a^3$ is the identity.
:::

The point may stay in $A$ after $a\,a$ or come back to $B$. Of that the four conditions say nothing.

::drills play

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that two elements obey no relation, watch a point. If each power of $a$ throws it to one side and each power of $b$ to the other one, no word can bring everything back.
- For the matrices with the number $2$ the two sides are $|x| > |y|$ and $|x| < |y|$. The larger entry tells the last letter, so one can read the word from the matrix.
- With $1$ in place of $2$ there is a relation. Not to commute and to have infinite order is not enough.
- All powers must be tested, not only the letters.
:::

:::write from-memory proof | The game, from memory
Let a group act on a set with two parts $A$ and $B$ that are not empty and have no common point. Let $a^n$ carry $B$ into $A$ and $b^n$ carry $A$ into $B$ for every whole number $n \ne 0$. Show without looking back that no reduced word in $a$ and $b$ except the empty one is $e$.
+++ hint
First take words that begin and end with a power of $a$.
+++
Let $w$ begin and end with a power of $a$, and let $p$ be a point of $B$. The last block carries $p$ into $A$, the next one into $B$, and so on by turns. The first block is a power of $a$, so $wp$ lies in $A$. As $p$ does not, $w \neq e$.

Let $v$ be any other reduced word that is not empty. Choose $r \ne 0$ such that $a^r$ does not cancel completely with a power of $a$ at the beginning of $v$, nor $a^{-r}$ with one at its end. Each end forbids at most one $r$. Then $a^rva^{-r}$ begins and ends with a power of $a$, so it is not $e$. And if $v$ were $e$, it would be $e$ too.
:::

## Problems

:::write stretch proof | Two ways to stretch
The matrix $a = \begin{pmatrix}3&0\\0&\frac13\end{pmatrix}$ stretches along the $x$-axis and presses along the $y$-axis. The matrix $b = \frac13\begin{pmatrix}5&4\\4&5\end{pmatrix}$ does the same with the two diagonals. Show that $a$ and $b$ obey no relation.
+++ hint
For $b$ use the numbers $u = x + y$ and $v = x - y$. What does $b$ do with them?
+++ hint
Let $A$ consist of the vectors that are close to one of the two axes, and $B$ of those that are close to one of the diagonals. How close should that be?
+++
For $b$ one gets $u \mapsto 3u$ and $v \mapsto \frac13v$, since $\frac13(5x + 4y + 4x + 5y) = 3(x+y)$ and $\frac13(5x+4y-4x-5y) = \frac13(x-y)$.

Let $A$ be the set of $(x,y)$ with $|y| < \frac25|x|$ or $|x| < \frac25|y|$, and let $B$ be the set with $|v| < \frac25|u|$ or $|u| < \frac25|v|$. Neither is empty.

*They have no common point.* Let $|y| < \frac25|x|$. Then $|u|$ and $|v|$ both lie between $\frac35|x|$ and $\frac75|x|$. So their quotient is larger than $\frac37$, whichever is on top, and $\frac37 > \frac25$. So the vector is not in $B$. If $|x| < \frac25|y|$, exchange $x$ and $y$.

*The powers of $a$.* Let $(x,y)$ be in $B$. Then it is not in $A$, so $|x|, |y| \neq 0$ and $\frac25 \le \frac{|y|}{|x|} \le \frac52$. The matrix $a^n$ divides this quotient by $9^n$. For $n \ge 1$ it becomes at most $\frac{5}{18} < \frac25$. For $n \le -1$ it becomes at least $9\cdot\frac25 = \frac{18}5 > \frac52$. In both cases the image is in $A$.

*The powers of $b$* carry $A$ into $B$ by the same calculation with $u$ and $v$ in place of $x$ and $y$. So the ping-pong lemma applies.
:::

:::write commuting proof | The remainder four, and what commutes
Let $\Gamma$ be the group that the matrices $a$ and $b$ of the opening generate.

(a) Show that $\Gamma$ does not contain $\begin{pmatrix}-1&0\\0&-1\end{pmatrix}$.

(b) Show that no matrix in $\Gamma$ except the identity has a power, with an exponent other than $0$, that is the identity.

(c) Show that no matrix in $\Gamma$ except the identity commutes with all matrices in $\Gamma$.
+++ hint
You may calculate with remainders, or use that $\Gamma$ is free.
+++
(b) $\Gamma$ is a free group. The powers of $g \ne e$ form a subgroup of it. This is free and not trivial, so it is infinite.

(a) The square of this matrix is the identity, so (b) excludes it. One can also see it with remainders. In $a$, $b$ and their inverses the entries on the diagonal leave the remainder $1$ on division by $4$, and the others are even. If two matrices have this property, so has their product, for in $pp' + qr'$ the second term is divisible by $4$, and in $pq' + qs'$ both are even. But $-1$ leaves the remainder $3$.

(c) Let $g$ in $\Gamma$ commute with all of $\Gamma$. The group is free with the free basis $a$, $b$. [What commutes with $a$ and is not $e$ is a power of the same element as $a$](/read/dev.grp.letters.one-relation.same-twelve), and as $a$ is a letter, it is a power of $a$. So $g$ is a power of $a$. In the same way it is a power of $b$. But no power of $a$ other than $e$ is a power of $b$.
:::

::problem x.grp.free.ping-pong.15
