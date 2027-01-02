---
id: top.orbits.tail-and-cycle
status: draft
reading:
  - id: dev.top.orbits.tail-and-cycle.one-by-fifty-six
    says: How one comes to the theorem from the digits of a fraction, and why the remainder counts and not the digit.
  - id: dev.top.orbits.map-of-systems.shadow-of-a-circle
    says: What becomes of the tail and the cycle when points are joined.
says: |-
  Let $T : X \to X$ be any map of a set to itself, and $x$ a point. Follow $x, T(x), T(T(x)), \dots$ Exactly one of these is true.

  (a) All these points are different.

  (b) There are $t \ge 0$ and $p \ge 1$ such that **the times $i < j$ show the same point exactly if $i \ge t$ and $p$ divides $j - i$**.

  In (b) the orbit has $t + p$ points: a *tail* of $t$ points, seen once, and a *cycle* of $p$ points, seen for ever. If $X$ has $N$ points, every orbit is of the second kind, and $t + p \le N$.
needs: 'Nothing but the idea of a map. $T^n(x)$ is the point after $n$ steps, and $T^0(x) = x$. A point is *periodic* if the orbit comes back to it.'
techniques:
  - name: Count states, not signs
    says: 'You see something repeat, like digits or colours. Ask what the next step really depends on. If this *state* can take only $N$ values, everything is periodic after at most $N$ steps.'
  - name: Compare far ahead
    says: 'You know that two times show the same point, and you want to use the least period, which speaks of another time. You cannot walk back. Take more steps instead, until both are on the cycle at the place that you know.'
  - name: Reduce the time
    says: 'To find $T^n(x)$ for an enormous $n$, find $t$ and $p$. Subtract from $n$ a multiple of $p$, but stay at $t$ or above.'
neighbours:
  same:
    items:
      - name: The numbers $0, 1, 2, \dots$ and their quotients
        says: 'The orbit of $x$ is a copy of the counting numbers in which some have been identified. The theorem lists all ways of identifying them that respect the step “add $1$”. For the numbers with addition the list is the same, since adding is stepping again and again.'
  stronger:
    items:
      - atom: top.orbits.no-tail
        name: When there is no tail
        says: 'If $T$ never joins two points, then $t = 0$ in case (b). On a finite set there are only cycles exactly if $T$ is injective, and exactly if $T$ is surjective.'
  weaker:
    items:
      - name: The powers of a group element
        says: 'Multiplying by $g$ can be undone. So if two powers are equal, there is no tail, and $p$ is the order of $g$: $g^i = g^j$ exactly if $p$ divides $j - i$.'
      - atom: top.orbits.fractions
        name: Digits of fractions
        says: 'For $\frac km$ in lowest terms the tail in base two is as long as the exponent of $2$ in $m$. The odd part of $m$ decides the cycle.'
  elsewhere:
    items:
      - atom: top.orbits.limit-set-basics
        name: The limit set
        how: only alike
        says: 'In an infinite space an orbit need not repeat. If the space is compact, the limit set takes the place of the cycle. It is not empty, and the step maps it onto itself.'
  confused:
    items:
      - name: The first point to come again is the start
        says: 'Only if $t = 0$. The smallest example is $a \mapsto b \mapsto b$.'
      - name: Something was seen twice, so everything repeats
        says: 'True for the state, false for a part of it. In $0.017857142\dots$ the digit $7$ is followed first by $8$ and then by $1$.'
  next:
    items:
      - atom: top.orbits.what-maps-keep
        name: What maps keep
        says: 'A map that respects the steps can only shorten the tail, and the new period divides the old one.'
      - atom: top.orbits.counts-decide
        name: Counting returns
        says: 'For a bijection of a finite set the numbers of points that are back after $n$ steps determine all cycles.'
---

## The last two digits

:::note
![rho]
*A tail and a cycle.* The remainders of the division of $1$ by $56$. One can draw every orbit that repeats in this way.
:::

What are the last two digits of $2^{1000}$? The number itself has $302$ digits, and nobody wants to write them down. But the last two digits of the next power depend only on the last two digits of this one. So we can throw away all others: $01, 02, 04, 08, 16, 32, 64, 28, 56, 12, \dots$ There are only a hundred possible pairs. Sooner or later one must come again, and then everything repeats.

Which one comes first? Not $01$, for all later powers are even. The first to come again is $04$, after $2^{22} = 4194304$. So the tail has two points and the cycle twenty. As $1000$ is a multiple of $20$, the last digits of $2^{1000}$ are those of $2^{20} = 1048576$. They are $76$.

| The state | The step | Tail | Cycle |
| --- | --- | --- | --- |
| the last two digits of a number, first $01$ | double | $2$ | $20$ |
| the remainder modulo $17$, first $3$ | square | $4$ | $1$: $3, 9, 13, 16, 1, 1, \dots$ |
| two last digits side by side, first $(0, 1)$ | from $(a, b)$ to $(b, a + b)$ | $0$ | $60$ |
| a whole number, first $0$ | add $1$ | none | nothing repeats |

In the third row the state is a *pair*. The last digits of Fibonacci’s numbers $0, 1, 1, 2, 3, 5, 8, 3, 1, 4, \dots$ show $1$ three times within the first nine places, and each time something else follows. A single digit is not enough to go on.

::drills far-ahead

## The move it allows

In a finite set one can go into the future at no cost: **find $t$ and $p$, and replace the time $n$ by the smallest $m \ge t$ for which $p$ divides $n - m$.** But the theorem allows something else as well, where nothing is calculated. *Some step undoes what you did.* If $T$ is a bijection of a finite set, each $x$ is back after some number of steps, so going forwards long enough is as good as going back. This is how one shows that a part of a finite group that is closed under multiplication is closed under inverses.

How does one find $t$ and $p$? One can write down every point and compare each new one with all the old ones. If the points are too many to be written down, there is a trick with two runners that needs almost no memory. It is the last problem on this page.

## The proof, line by line

This is the argument for a finite set. Take a condition away, and say which line falls first.

::bench top.orbits.tail-and-cycle

:::pause
Line 7 is where most first attempts go wrong. Why can one not simply say: *from the time $t$ on the orbit has the period $p$, so two equal points are a multiple of $p$ apart*?
+++
That the orbit repeats after $p$ steps says that a multiple of $p$ is *enough*. It does not say that nothing else happens in between. For this one needs that $p$ was the least number of steps after which *the point of the time $t$* is back, and so one has to bring the two equal points to this place first.
:::

## What it does not say

- *It does not say when.* Only that $t + p \le N$. If a state has $64$ binary digits, $N$ is greater than $10^{19}$.
- *It does not say that other starts have the same tail.* Each point has its own $t$ and $p$. Two points that meet have the same $p$ from then on, but their tails may differ.
- *It needs a rule that does not change.* If the step depends on the time or on earlier points, the state is larger than you think. Put the time or the earlier points into it.

::drills right-state

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write fibonacci proof | Every number divides a Fibonacci number
Fibonacci’s numbers are $F_0 = 0$, $F_1 = 1$ and $F_{n+2} = F_n + F_{n+1}$. Show that for every $m \ge 1$ there is an $n$ with $1 \le n \le m^2$ for which $m$ divides $F_n$.
+++ hint
What is the state, if one looks only at remainders modulo $m$? How many states are there? Can the step be undone?
+++
Let the state at the time $n$ be the pair of the remainders of $F_n$ and $F_{n+1}$ modulo $m$. There are $m^2$ states. The step sends $(a, b)$ to $(b, a + b)$. It can be undone: from $(b, c)$ one gets back $a = c - b$. So it never joins two states, and there is no tail.

So the first state $(0, 1)$ comes back after $p$ steps, with $1 \le p \le m^2$. Then the remainder of $F_p$ is $0$.
:::

:::write shrinking proof | The picture shrinks
Let $T$ be a map of a set $X$ with $N \ge 1$ points to itself, and let $X_k = T^k(X)$ be the set of all places that can be reached in exactly $k$ steps, with $X_0 = X$. Show that each $X_{k+1}$ is a part of $X_k$. From which $k$ on do these sets not change any more, and what is left?
+++ hint
A point $y$ in $X_k$ has a past of $k$ steps: $y = T^k(x)$. When is the time $k$ on the cycle of $x$?
+++
A place that is reached from $x$ in $k + 1$ steps is reached from $T(x)$ in $k$ steps. So $X_{k+1} \subseteq X_k$.

A periodic point belongs to every $X_k$: if it has the period $p$, go round so often that at least $k$ steps are made, and begin $k$ steps before the end.

Let $m$ be the length of the longest tail in $X$. If $k \ge m$, then for every $x$ the time $k$ is not in the tail, so $T^k(x)$ is on the cycle. So $X_k$ consists of the periodic points only. If $k < m$, take an $x$ whose tail has the length $m$. The point $T^k(x)$ lies in $X_k$ and is still in the tail, so it is not periodic.

So the sets shrink until $k = m$, and what is left are exactly the periodic points. As a tail has at most $N - 1$ points, this has happened after $N - 1$ steps at the latest.
:::

::problem x.top.orbits.two-runners
