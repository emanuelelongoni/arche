---
id: dev.ana.length.no-length-inside.numbered-pieces
title: Which sets have no length?
status: draft
commission: the reading "which-sets-have-no-length" of the inquiry "measure" in docs/proposals/levels, written in the lane "c2" of issue 1645
mathematics: dev.ana.length.no-length-inside.numbered-pieces/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take a circle whose circumference is $1$. Somebody claims to have cut it into infinitely many pieces, numbered $1, 2, 3, \dots$ All pieces are equal: each one is the first piece, turned by some angle. No two pieces have a common point, and together they are the whole circle.

How long is one piece?

:::pause
Try the length $0$. Then try a positive length, however small.
+++
If a piece has the length $0$, all of them have, and the whole circle has the length $0 + 0 + 0 + \cdots = 0$. If a piece has a positive length, the circle is infinitely long. Both are wrong. So there can be no such cut.
:::

But there is one. We are going to make it. And then we have to say what was wrong with the question.

## Classes on the circle

Describe the circle by the numbers $x$ with $0 \le x < 1$, where one starts again at $0$ after a full turn. To turn by $q$ means: add $q$, and if the result is $1$ or more, subtract $1$.

There must be a sequence of turns, one for each piece. Which ones? Take all turns by a fraction $q$ with $0 \le q < 1$. They form a sequence, and turns can be undone and done one after the other [without leaving them][^turns]. So the pieces shall be $V + q$, one for each fraction $q$, and we look for the first piece $V$.

[^turns]: The fractions form a subgroup of the circle, and the classes below are its cosets. [Why do all the cosets of a subgroup have the same size?](/read/dev.grp.cosets.lagrange.equal-cosets)

:::pause
Which points must $V$ contain, so that each point of the circle lies in exactly one of the pieces $V + q$?
+++
A point $x$ lies in $V + q$ exactly if the point that comes to $x$ by the turn $q$ is in $V$. So look at all points that come to $x$ by some of our turns. Exactly one of them has to be in $V$.
:::

Put two points of the circle into one *class* if their difference is a fraction. Each class is [spread over the whole circle][^class], and it can be written as a sequence, for there are only countably many fractions. The set $V$ has to contain exactly one point of each class.

[^class]: ![class]
  Some points of one class. From each of them one comes to each other one by a turn by a fraction. One is chosen for $V$.

So choose one. This is all. But notice what we have done. There are more classes than any sequence can count, and we have no rule that says which point to take. We just say: let one be chosen in each class, in all of them at once. [This is allowed][^choice] in the usual mathematics, and we allow it.

[^choice]: The axiom of choice. [What does a choice function give?](/read/dev.set.maps.choice.hats-in-a-line)

Now the pieces $V + q$, one for each fraction $q$ with $0 \le q < 1$, are the cut of the opening. If $V + q$ and $V + r$ with $q \ne r$ had a common point, two points of $V$ would differ by a fraction and would be different, but $V$ has only one point in each class. And each point $x$ of the circle is in some piece: take the point $v$ of $V$ in its class and turn it by $x - v$.

::drills classes

## Four wishes

So every piece is the first one turned, and there is no length that fits. Let us say exactly what we have used. We wished for a length $\lambda$ with four properties.

1. *Every* set of numbers $A$ has a length $\lambda(A)$, a number from $0$ to $\infty$.
2. The interval $[0, 1)$ has the length $1$.
3. A translation does not change the length.
4. The lengths of a sequence of sets, no two with a common point, add up to the length of the union.

What we call a turn is not a translation. Does it change a length?

:::pause
Turn a set $A$ in $[0, 1)$ by $q$. Which parts of $A$ are translated, and by how much? Which wishes does one need to see that the length stays?
+++
The part of $A$ below $1 - q$ is translated by $q$. The other part is translated by $q - 1$. So wish 3 keeps the length of each part, and the parts add up to the whole before and after. That lengths of two sets add up [follows from wish 4][^two].
:::

[^two]: Take $[0, 1)$ and then the empty set again and again. The sum must be $1$, so the empty set has the length $0$. Then a sequence of two sets and empty sets shows it.

:::atom set.size.vitali | Not every set has a length
There is no $\lambda$ that satisfies all four wishes.
:::

*Proof.* Let $V$ be as above. All pieces $V + q$ have the same length as $V$. They form a sequence, no two have a common point, and their union is $[0, 1)$. So $1$ is a sum $\lambda(V) + \lambda(V) + \cdots$ with infinitely many terms. This sum is $0$ or $\infty$. $\blacksquare$

One of the wishes has to go. Which one? Perhaps the four are not in the way of each other all together, but two of them already?

:::pause
Show that any three of the four can be satisfied. Which $\lambda$ do you take, if you give up the first, the second, the third, the fourth?
+++
- Without the first: the length of measurable sets.
- Without the second: $\lambda(A) = 0$ for all sets.
- Without the third: $\lambda(A) = 1$ if $A$ contains the number $0$, and $\lambda(A) = 0$ if not.
- Without the fourth: the outer length.
:::

So it is a real choice. The third wish is what makes a length a length, and the theorems on limits and integrals rest on the fourth. So one gives up the first and speaks only about measurable sets, those that [cut every set without loss][^measurable]. All sets that one gets from intervals by complements and unions of sequences are among them.

[^measurable]: The *outer length* $\lambda^*(A)$ is the greatest lower bound of the total lengths of the sequences of intervals that cover $A$. A set $A$ is *measurable* if $\lambda^*(T) = \lambda^*(T \cap A) + \lambda^*(T \setminus A)$ for every set $T$. [What is length for a complicated set?](/read/dev.ana.length.dust.half-a-stick)

What about [finitely many pieces][^ball]? If one asks for the fourth wish only for finitely many sets, then on the line all wishes can be satisfied. In space this is no longer possible, if the volume of the unit cube is to be $1$ and rotations shall not change a volume either.

[^ball]: A ball in space can be cut into finitely many pieces, and the pieces can be moved so that they form two balls, each as large as the first. [The theorem](/atom/grp.amenable.banach-tarski) uses a choice as here, and a group of rotations that the line does not have.

## The outer length of the piece

Our $V$ still has an *outer* length, as every set has. Is it perhaps $0$? Then all pieces would have the outer length $0$, and a sequence of such sets has a union of outer length $0$. But the union is $[0, 1)$. So $\lambda^*(V)$ is positive, and the same is true for each piece. The outer lengths of the pieces do not add up: their sum is $\infty$, and the union has the outer length $1$.

So $V$ is not measurable. Something remarkable follows. There is a set $T$ that $V$ cuts with a loss: the two parts of $T$ together have a larger outer length than $T$. Two sets can be so entangled that every sequence of intervals that covers one of them cheaply also covers much of the other.

::drills without

## A look at a single copy

The proof needed all copies at once. Is there something strange that one can see in $V$ itself? Yes. Two different points of $V$ never have a distance that is a fraction. So it has two points at the distance $\sqrt2 - 1$, perhaps, but never at the distance $\frac12$, $\frac13$ or $\frac1{1000}$. Can a set of positive length avoid all these distances?

Think of an interval first. It has two points at each small distance. A dust like [the one of length $\frac12$][^dust] has no interval of positive length in it, and there the question is not so easy.

[^dust]: From the middle of a stick of length $1$ cut $\frac14$, from the two rests $\frac1{16}$ each, then four times $\frac1{64}$, and so on. What remains has the length $\frac12$ and contains no interval of positive length.

But dust is not spread evenly. Somewhere it must be crowded.

:::atom ana.measure.crowded | Somewhere it is crowded
Let $A$ be a Borel set of numbers with positive length, and let $0 < c < 1$. Then there is an interval $I$ of positive length, as short as one likes, with

$$\lambda(A \cap I) > c\,\lambda(I) .$$

:::

:::pause
Prove it. Suppose first that $\lambda(A)$ is finite. Cover $A$ by a sequence of intervals whose total length is only a little larger than $\lambda(A)$. What would happen if $A$ filled at most the part $c$ of each of them?
+++
As $\lambda(A)$ is less than $\frac1c\lambda(A)$, there are intervals $I_1, I_2, \dots$ that cover $A$ and have a total length less than $\frac1c\lambda(A)$. Cut them, so that all are as short as we want, and leave out those that are single points. If $A$ filled at most the part $c$ of each, then $\lambda(A)$ would be at most $c$ times the total length, and so less than $\lambda(A)$. If $\lambda(A)$ is infinite, take first the part of $A$ in some large interval $[-n, n]$ in which $A$ has positive length.
:::

It is the argument of the average: not everybody can be below it. Now let $A$ fill more than three quarters of an interval $I$, and move the picture [a little to the side][^shift].

[^shift]: ![shift]
  The crowded interval and the same picture moved by $t$. In the common interval there is not enough room for both without a common point.

:::atom ana.measure.steinhaus | All small distances occur
Let $A$ be a Borel set of numbers with positive length. Then there is $\delta > 0$ such that for each $t$ with $|t| < \delta$ there are $x$ and $y$ in $A$ with $x - y = t$.
:::

*Proof.* Take an interval $I$ of length $\ell > 0$ of which $A$ fills more than $\frac34$. Let $|t| < \frac\ell2$. Then $I$ and $I + t$ lie in one interval that is shorter than $\frac32\ell$. In it lie the two sets $A \cap I$ and $(A \cap I) + t$, and each of them is longer than $\frac34\ell$. If they had no common point, they would need more than $\frac32\ell$. So there is a common point $x$. It is in $A$, and it is $y + t$ with some $y$ in $A$. $\blacksquare$

Nobody found the points $x$ and $y$. They must exist, because there is no room for the contrary. When objects are more than places, two are in one place; here the objects have lengths.

:::pause
Where does the proof fail if $A$ fills only half of each interval?
+++
Then the two sets have together at least the length $\ell$, and the common interval is longer than $\ell$ for each $t \ne 0$. So there may be room for both. Three quarters is not the best number: any part larger than one half is enough, with a smaller $\delta$.
:::

There is [another proof][^overlap] that uses no crowded interval. It looks at the overlap of $A$ with its shifted copy.

[^overlap]: Let $\lambda(A)$ be positive and finite, and $h(t) = \lambda\bigl(A \cap (A + t)\bigr)$. Then $h(0) > 0$. A small shift changes a finite union of intervals only a little, and such unions are as close to $A$ as one likes. So $h$ is continuous at $0$ and positive near $0$. [The proof](/atom/ana.measure.steinhaus.proof-by-convolution), and [what each proof can do](/atom/ana.measure.steinhaus.comparison)

What about sets of length $0$? They may contain all small distances too. The Cantor set has the length $0$, and each number from $0$ to $1$ is [a distance of two of its points][^cantor]. So the theorem cannot be turned round.

[^cantor]: Its points are the sums $\frac{a_1}3 + \frac{a_2}9 + \frac{a_3}{27} + \cdots$ in which each $a_k$ is $0$ or $2$. [Why all distances occur](/atom/x.ana.length.two-dusts)

::drills distances

::live ana-length/own-strips

## They are everywhere

Now look at $V$ once more. If $V$ were measurable, it would contain [a Borel set of the same length][^inside]. If this length were positive, two different points of $V$ would have the distance $\frac1n$ for each large $n$. They have not. So the length would be $0$. And we know that it is not even the outer length.

[^inside]: A measurable set $A$ lies tightly between closed sets inside and open sets outside. The union of a sequence of the closed sets is a Borel set in $A$, and what is missing has the length $0$. [The theorem](/atom/ana.length.open-outside)

This argument needs only one copy, and so it can do more.

:::atom ana.length.no-length-inside | Every set that is not negligible hides one
Let $A$ be a set of numbers with positive outer length. Then $A$ has a part that is not measurable.
:::

:::pause
Cut $A$ into a sequence of parts, each of which has at most one point in each class. How does the proof go on?
+++
Choose one number from each class of numbers, now on the whole line. Let $W$ be the set of the chosen numbers. For each fraction $q$ let $A_q$ be the part of $A$ in $W + q$. All these parts together are $A$. Two different points of $A_q$ never differ by a fraction. So if $A_q$ is measurable, it has the length $0$, by the argument for $V$. If all parts were measurable, $A$ would be a union of a sequence of sets of length $0$. Then its outer length would be $0$, but it is positive.
:::

So these sets are not a rare accident. They hide in the dust of length $\frac12$ and in every interval of positive length. Only in sets of outer length $0$ there are none, for there every part is measurable.

And still you will never meet one by accident. All that one makes from intervals step by step is measurable. To get out one has to choose without a rule.

## Measurable, but not made step by step

A last question. All sets that one makes from intervals step by step, the Borel sets, are measurable. Are there other measurable sets? Every part of the Cantor set is measurable, for its outer length is $0$. Is every part of it a Borel set?

Here a set without length helps. There is a function that climbs from $0$ to $1$ without a jump and climbs only over the Cantor set: [the devil's staircase][^stairs] $f$. Outside the Cantor set it is constant on each gap. Add the slope of a gentle hill, $g(x) = x + f(x)$.

[^stairs]: ![stairs]
  The devil's staircase over the gaps of the Cantor set. It climbs only over a set of length $0$. [How it is made](/atom/ana.lebesgue.false-staircase.witness)

Now $g$ is continuous, always climbs, and maps $[0, 1]$ onto $[0, 2]$. Each gap is only shifted, so it keeps its length. All gaps together have the length $1$. So for the Cantor set, which had no length, the other $1$ remains! The map $g$ has blown it up.

:::pause
In the blown-up Cantor set there is a part $W$ that is not measurable. Let $N$ be the set of the points that $g$ sends to $W$. Is $N$ measurable? Is it a Borel set?
+++
It lies in the Cantor set, so it is measurable, with the length $0$. Suppose it were a Borel set. The map back, from $[0, 2]$ to $[0, 1]$, is continuous, and the points that a continuous map sends into a Borel set form a Borel set. These points are $W$. So $W$ would be a Borel set, and so measurable. It is not.
:::

:::atom ana.length.not-borel | A measurable set that is no Borel set
The Cantor set has a part that is measurable and not a Borel set.
:::

::drills borel

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sum of infinitely many equal lengths is $0$ or $\infty$. So one cannot cut a circle into a sequence of equal measurable pieces.
- No length for *all* sets gives $[0, 1)$ the length $1$, keeps it under translations, and adds up along sequences. One keeps the last three and speaks only about measurable sets.
- To prove that a set has no length, look at the distances of its points. A Borel set of positive length has all small ones.
- A set of positive length is crowded in some short interval, so that two shifted copies have no room to avoid each other.
- Sets without a length need choices without a rule. Everything made from intervals step by step is measurable.
:::

:::write proof proof | From memory
Let $A$ be a Borel set of numbers that fills more than three quarters of an interval of length $\ell > 0$. Show that each number $t$ with $|t| < \frac\ell2$ is a difference of two points of $A$.
+++ hint
Look at $A \cap I$ and at the same set moved by $t$. In which interval do both lie?
+++
Let $B = A \cap I$, where $I$ is the interval. The sets $B$ and $B + t$ lie in $I \cup (I + t)$, which is an interval of length $\ell + |t| < \frac32\ell$, since $|t| < \ell$. Their lengths are equal and larger than $\frac34\ell$. If they had no common point, their union would be longer than $\frac32\ell$. So there is a point $x$ in both. Then $x$ is in $A$ and $x = y + t$ with $y$ in $A$.
:::

## Problems

:::write additive proof | Functions that respect sums
Let $f$ be a real function on the line with $f(x + y) = f(x) + f(y)$ for all $x$ and $y$. Suppose that for each number $t$ the set of all $x$ with $f(x) > t$ is a Borel set. Show that $f(x) = f(1)\,x$ for all $x$. You may use that such an additive function has this form if it is bounded on some interval of positive length.
+++ hint
For $n = 1, 2, 3, \dots$ look at the set of all $x$ with $|f(x)| \le n$. Can all these sets have the length $0$?
+++
Let $A_n$ be the set of all $x$ with $|f(x)| \le n$. These are Borel sets, because $|f(x)| \le n$ means that $f(x) > n$ is false and that $f(x) > t$ for each fraction $t < -n$. Their union is the line. So some $A_n$ has positive length. By the theorem on distances there is $\delta > 0$ such that each $t$ with $|t| < \delta$ is $x - y$ with $x$, $y$ in $A_n$. Then $|f(t)| = |f(x) - f(y)| \le 2n$. So $f$ is bounded on an interval around $0$. ([The problem on its own](/atom/x.ana.measure.additive).) There are additive functions of another form. [They come from a basis](/read/dev.lin.bases.existence.always-a-basis) of the numbers over the fractions, again by a choice, and none of them passes the test with Borel sets.
:::

:::write other short | Another set of turns
On the circle, two points shall now belong to one class if one comes from the other by turning by $\sqrt2$ several times, forwards or backwards. Choose one point in each class. Does this set have a length?
+++ hint
How many points has a class? Do two different turns by whole multiples of $\sqrt2$ ever give the same result?
+++
No. If turning by $m\sqrt2$ and by $n\sqrt2$ gives the same result, then $(m - n)\sqrt2$ is a whole number, and so $m = n$. The turned copies of the chosen set, one for each whole number $n$, form a sequence of sets, no two with a common point, and their union is the circle. If the set were measurable, its length would be neither $0$ nor positive, as before. The argument needs only this: a countable, infinite group of turns.
:::
