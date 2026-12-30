---
id: grp.free.ping-pong
status: draft
reading:
  - id: dev.grp.free.ping-pong.four-jumps
    says: Two matrices with the number $2$, and how one reads a word from a matrix.
says: 'Let $A$ and $B$ be two sets that are not empty and have no common point. If $a^n$ throws $B$ into $A$ and $b^n$ throws $A$ into $B$ for every whole number $n \ne 0$, then no reduced word in $a$ and $b$, except the empty one, is the identity.'
needs: 'A group *acts* on a set if each of its elements moves the points of the set, and products act one after the other. A *reduced word* in $a$, $b$ and their inverses is one in which no letter stands beside its inverse. That $a$ and $b$ *obey no relation* means that no reduced word except the empty one has the value $e$.'
techniques:
  - atom: tech.play-ping-pong
    name: Play ping-pong
    says: To show that elements obey no relation, look for sets into which their powers throw each other.
  - atom: tech.conjugate-to-a-convenient-form
    name: Conjugate into a convenient form
    says: A word that begins and ends in the wrong way is put between $a^r$ and $a^{-r}$. This does not change whether it is $e$.
neighbours:
  same:
    items:
      - atom: grp.free.basis-criterion
        name: A free basis
        says: 'That $a$ and $b$ obey no relation, that they are a free basis of the group that they generate, and that the homomorphism from the free group on two letters is injective: these are three ways to say the same.'
  stronger:
    items:
      - atom: grp.free.ping-pong-for-free-products
        name: Two subgroups in place of two elements
        says: 'Instead of the powers of $a$ take all elements of a subgroup $H$, except $e$, and in the same way $K$. Then products taken by turns from $H$ and $K$ are never $e$. Now elements of finite order are allowed. But one of the two subgroups must have more than two elements.'
  weaker:
    items:
      - atom: grp.free.sanov-subgroup
        name: Two shears
        says: 'The matrices $\begin{pmatrix}1&2\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\2&1\end{pmatrix}$, with the parts $|x|>|y|$ and $|x|<|y|$ of the plane.'
  elsewhere:
    items:
      - atom: grp.free.ping-pong-on-generators
        name: Four parts for two letters
        how: only alike
        says: 'Each letter and each inverse has its own part. One tests only the letters and not their powers, but what one tests is more.'
      - atom: grp.free.eg-every-free-basis-plays-ping-pong
        name: Words that move words
        how: a case of this
        says: 'The free group moves its own reduced words by putting letters in front. $A$ consists of the words that begin with $a$ or $a^{-1}$, and $B$ of those that begin with $b$ or $b^{-1}$. So each two elements without a relation can be seen to play the game somewhere.'
  confused:
    items:
      - atom: grp.free.false-ping-pong-checked-on-generators-only
        name: Only the letters
        says: 'That $a$, $a^{-1}$ and $b$, $b^{-1}$ throw the sets into each other is not enough. An element of order three can do this.'
      - atom: grp.free.false-positive-ping-pong-gives-a-free-group
        name: Only positive powers
        says: 'The maps $x \mapsto 2x$ and $x \mapsto 2x+1$ throw the whole numbers to the even and to the odd ones. Still they obey a relation.'
  next:
    items:
      - atom: grp.free.free-subgroup-of-so3
        name: Two rotations of space
        says: 'Also two rotations of the ball can be without a relation. There one calculates with remainders on division by $3$. This is the first step on the way to cut a ball into pieces from which one can build two balls.'
---

## A ball that never comes back

Two people play table tennis with a point. Whenever $a$ or a power of $a$ hits it, it lands on the side $A$. Whenever a power of $b$ hits it, it lands on the side $B$. They hit by turns. *After the last stroke one only has to look on which side the point is.*

This is all that the proof needs. But first look at how much the game knows. Here two matrices act on the directions in the plane, drawn on a circle. The matrix $a$ stretches along one direction by $3$ and presses along the direction at a right angle to it by $3$. The matrix $b$ does the same with two directions half way between. For each letter and each inverse there is an arc into which it throws almost everything.

:::write guess line
Write a word, one letter after the other. Each word gets an arc of its own. How do the arcs of $a$, $ab$ and $aba$ lie? Can two different words get the same arc?
:::

::live grp-free/arcs

:::pause
Why does the arc of $ab$ lie in the arc of $a$?
+++
The arc of $ab$ is what $a$ makes of the arc of $b$. The arc of $b$ is not the one that $a$ could throw back, which is the arc of $a^{-1}$. So $a$ throws it into the arc of $a$.
:::

So a word is an address. The first letter tells in which of the four arcs one is, the second in which of the three arcs inside it, and so on. So the arc of $aba$ lies in the one of $ab$, and this in the one of $a$, and two different words never get the same arc. Different addresses lead to different places. *That is why the two matrices obey no relation: a point outside all arcs is thrown by each word into the arc of this word.*

## The move it allows

*Replace a question about all words by a question about two sets.* There are infinitely many words, and nobody can calculate them all. But whether a set is thrown into another one can be tested with one inequality for each power.

The work is to find the sets. Three pieces of advice help.

- Look where high powers of $a$ send everything. For the matrix that stretches along the $x$-axis these are places near the $x$-axis, and for negative powers places near the $y$-axis. *Both* belong to $A$.
- Do the same for $b$. If the places for $a$ and the places for $b$ are different, take small neighbourhoods of them.
- If the sets have a common point, make them smaller, and take higher powers $a^N$ and $b^N$ in place of $a$ and $b$.

:::pause
For which powers $N$ do $\begin{pmatrix}1&1\\0&1\end{pmatrix}^N$ and $\begin{pmatrix}1&0\\1&1\end{pmatrix}^N$ play the game with the parts $|x|>|y|$ and $|x|<|y|$, where $N \ge 1$?
+++
The powers are the shears with $N$ in place of $1$. For $|x| < |y|$ one has $|x + nNy| \ge N|y| - |x|$ for $n \neq 0$, and for $N \ge 2$ this is larger than $|y|$. For $N = 1$ it fails, and there is a relation.
:::

::drills find-sets

## Why it is true

Take a word that begins and ends with a power of $a$ and follow one point. The other words are conjugated into this form. In the proof each condition is used. Take one away and see which line falls.

::bench grp.free.ping-pong

:::write three-players proof | More players
Let $a_1, a_2, a_3$ be elements of a group that acts on a set, and let $X_1, X_2, X_3$ be subsets that are not empty and of which no two have a common point. For $i \ne j$ let each power $a_i^n$ with $n \neq 0$ carry $X_j$ into $X_i$. Show that $a_1, a_2, a_3$ obey no relation. Why does one not need to conjugate now?
+++ hint
A word begins with a power of one $a_i$ and ends with a power of one $a_k$. Where should the point be at the beginning?
+++
Let the reduced word $w$ begin with a power of $a_i$ and end with a power of $a_k$. There are three sets, so there is a $j$ different from $i$ and $k$. Take a point $p$ in $X_j$. The last block of $w$ throws it into $X_k$, since $j \ne k$. Each further block belongs to another letter than the one before, so it throws the point into its own set. At the end the point is in $X_i$. But $p$ is in $X_j$, and $X_i$ and $X_j$ have no common point. So $w$ moves $p$, and $w \ne e$.

With two players and a word that begins with $a$ and ends with $b$ there is no third set in which the point could begin. This is why one conjugates there.
:::

The same proof works for any larger number of players, also for infinitely many.

## The conditions

The two sets must not be empty, for otherwise there is no point to follow. They must have no common point, for otherwise one cannot see at the end that the point has moved. And the condition must hold for *each* power.

:::pause no
The maps $a\colon x \mapsto 2x$ and $b\colon x \mapsto 2x+1$ throw every whole number into the even numbers or into the odd ones. Do they obey no relation, then?
+++
They do obey one. The map $t = ba^{-1}$ is $x \mapsto x+1$, and $a\,t\,a^{-1}$ is $x \mapsto x + 2$, which is $t^2$. So $a\,t\,a^{-1} = t^2$. The negative powers do not play the game. $a^{-1}$ carries the whole numbers to halves.
:::

If $a$ has finite order, it cannot satisfy the condition at all. Some power $a^n$ with $n \neq 0$ is $e$, and $e$ leaves $B$ where it is. So it does not throw $B$ into $A$, if $B$ is not empty and has no common point with $A$.

::drills conditions

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write high-powers proof | High powers are always free
Let $a = \begin{pmatrix}\lambda&0\\0&\lambda^{-1}\end{pmatrix}$ with $\lambda > 1$, and let $b = g\,a\,g^{-1}$, where $g$ is an invertible matrix that carries neither of the two axes to one of the two axes. Show that for some $N \ge 1$ the matrices $a^N$ and $b^N$ obey no relation.
+++ hint
Let $A_t$ be the set of all $(x,y)$ with $|y| < t|x|$ or $|x| < t|y|$. What is the right set for $b$?
+++ hint
Which vectors lie in $A_t$ for every $t > 0$?
+++
For $0 < t < 1$ let $A_t$ be the set of the $(x,y)$ with $|y| < t|x|$ or $|x| < t|y|$, and let $B_t = g A_t$.

*For small $t$ they have no common point.* If there were for each $t = \frac1k$ a common point, we could choose it with length $1$, since both sets contain with a vector all its multiples except $0$. A subsequence of these points converges to a vector $v$ of length $1$. The points come closer and closer to the axes, so $v$ lies on one of the axes. In the same way $g^{-1}v$ lies on one of the axes. So $g$ carries the axis on which $g^{-1}v$ lies to the axis on which $v$ lies. This was excluded.

*High powers.* Fix such a $t$, and choose $N$ with $\lambda^{2N} t^2 > 1$. Let $(x,y) \neq 0$ be outside $A_t$. Then $x, y \ne 0$ and $t \le \frac{|y|}{|x|} \le \frac1t$. The matrix $a^{nN}$ divides this quotient by $\lambda^{2nN}$. For $n \ge 1$ it becomes at most $\frac{1}{t\,\lambda^{2N}} < t$. For $n \le -1$ it becomes larger than $\frac1t$ in the same way. So $a^{nN}$ carries all of $B_t$ into $A_t$, for each $n \neq 0$.

If one conjugates by $g$, one sees that $b^{nN} = g\,a^{nN}g^{-1}$ carries every vector $\neq 0$ outside $gA_t = B_t$ into $B_t$, and so all of $A_t$. By the theorem $a^N$ and $b^N$ obey no relation.
:::

:::write order-two proof | When both can only strike once
Let $s$ and $t$ be elements of order $2$ in a group that acts on a set, with two parts $A$ and $B$ that are not empty and have no common point. Let $s$ throw $B$ into $A$, and $t$ throw $A$ into $B$.

(a) One would like to say: a word $s\,t\,s\,t\cdots$, taken by turns, is never $e$, except the empty one. Show with two points that this is false.

(b) Now let $H$ and $K$ be subgroups in place of $s$ and $t$. Each element of $H$ except $e$ throws $B$ into $A$, and each element of $K$ except $e$ throws $A$ into $B$. Let $H$ have at least three elements, and $K$ at least two. Show that a product of one or more elements, none of them $e$, taken by turns from $H$ and $K$, is never $e$.
+++ hint
For (a), what if $s = t$?
+++ hint
For (b), where does the proof on the bench use that there are many powers of $a$?
+++
(a) Let the set have the two points $p$ and $q$, with $A = \{q\}$ and $B = \{p\}$. Let $s = t$ be the exchange of the two points. Then $s$ throws $B$ into $A$, and $t$ throws $A$ into $B$. But $st = e$.

(b) Let $w$ be such a product with at least one factor.

*It begins and ends with factors from $H$.* Then it throws a point of $B$ by turns to $A$ and $B$ and at last to $A$. So it moves this point, and $w \ne e$. *It begins and ends with factors from $K$.* The same with a point of $A$.

*It begins with $h$ from $H$ and ends with a factor from $K$.* As $H$ has at least three elements, there is an $h'$ in $H$ other than $e$ and $h$. Then $h'^{-1}w\,h'$ begins with $h'^{-1}h \neq e$ and ends with $h'$. So it is of the first kind and not $e$, and hence $w \neq e$.

*It begins with a factor from $K$ and ends with one from $H$.* Then $w^{-1}$ is of the third kind. So $w^{-1} \ne e$, and $w \ne e$.
:::
