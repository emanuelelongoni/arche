---
id: dev.ring.near.twist.one-for-all
title: If one generator is enough near every point, is one enough?
status: draft
commission: the reading "one-generator-everywhere" of the inquiry "local" in docs/proposals/levels/designs/local.yaml (issue 1632)
mathematics: dev.ring.near.twist.one-for-all/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Calculate with the numbers $x + y\sqrt{-5}$ with whole $x$ and $y$. They form a ring $R$. Let $I$ be the set of all sums

$$2u + (1 + \sqrt{-5})\,v \qquad (u, v \text{ in } R) .$$

It is the ideal that $2$ and $1 + \sqrt{-5}$ generate. Suppose now that you may divide by $3$. Then $1 + \sqrt{-5}$ alone is enough, because

$$2 = \tfrac13 \cdot 6 = \tfrac13\,(1 - \sqrt{-5})(1 + \sqrt{-5}) .$$

And if you may divide by $2$, then $2$ alone is enough. It is a unit then, and every number is a multiple of it.

Together these two cases reach [every point][^points] of the ring. No prime ideal contains both $2$ and $3$, since $3 - 2 = 1$. So near every point one generator is enough.

[^points]: The points are the prime ideals. Near a point one may divide by everything outside the prime ideal. If $2$ lies outside, one may divide by $2$. [What may be checked near each point?](/read/dev.ring.near.checking.bring-a-solution)

:::write guess line
Is there a single number $g$ in $R$ whose multiples are exactly the numbers in $I$? Guess, and try a few candidates.
:::

## Two generators that do not agree

We have two pieces. On one of them $2$ is a generator, on the other $1 + \sqrt{-5}$. We know [how to glue][^glue] elements that are given on pieces, if they agree on the overlap. Do these two agree?

[^glue]: [Can an element be put together from fractions?](/read/dev.ring.spec.glue.three-ways)

:::pause
Where one may divide by $2$ and by $3$, both generate the same ideal. By which factor do they differ? Check that this factor has an inverse there.
+++
$1 + \sqrt{-5} = c \cdot 2$ with $c = \frac{1 + \sqrt{-5}}2$. The inverse is $\frac{1 - \sqrt{-5}}3$, because $(1 + \sqrt{-5})(1 - \sqrt{-5}) = 6$.
:::

So they do not agree. They [differ by a unit of the overlap][^pieces]. One could try to change the two generators. On the first piece one may multiply $2$ by any unit $a$ of that piece, on the second one may multiply $1 + \sqrt{-5}$ by a unit $b$ of that piece. The new generators $2a$ and $(1 + \sqrt{-5})\,b$ agree if $c = \frac ab$. So the question is whether the factor $c$ can be divided between the two pieces in this way. It is not clear at all whether it can.

[^pieces]: ![pieces]
  Two pieces that cover all points, with a generator on each. On the overlap one passes from the one to the other with the factor $c$.

Here [the norm][^norm] decides. Suppose that $g$ generates $I$. Then $2$ and $1 + \sqrt{-5}$ are multiples of $g$, so the norm of $g$ divides their norms $4$ and $6$. So it is $1$ or $2$.

- It is not $2$, because $x^2 + 5y^2 = 2$ has no solution in whole numbers.
- If it is $1$, then $g$ is $1$ or $-1$, and $I$ is the whole ring. But $1$ is not in $I$.

[^norm]: The norm of $x + y\sqrt{-5}$ is $x^2 + 5y^2$. It respects products. [What do ordinary integers know about a larger number?](/read/dev.nt.whole.norm.what-ordinary-integers-know)

:::pause
Why is $1$ not in $I$? Look at the numbers $x + y\sqrt{-5}$ in $I$ and at whether $x$ and $y$ are even or odd.
+++
In a multiple of $2$ both $x$ and $y$ are even. A multiple of $1 + \sqrt{-5}$ is

$$\begin{aligned} & (u + v\sqrt{-5})(1 + \sqrt{-5}) \\ &= (u - 5v) + (u + v)\sqrt{-5} . \end{aligned}$$

Here $u - 5v$ and $u + v$ differ by $6v$. So they are both even or both odd. This remains true for sums. But in $1 = 1 + 0\sqrt{-5}$ one is odd and the other even.
:::

:::recall guess
So there is no such $g$. Two generators are needed, although one is enough near every point.
:::

## A matrix behind it

Can one make more examples of this kind? What did we use? There were two elements that could take turns. Let us look for elements $a, b$ of a domain such that $a$ is enough on one piece and $b$ on another. The pieces have to cover everything. The simplest way is to divide by $a$ on the first and by $d = 1 - a$ on the second, because $a + d = 1$.

Where $a$ is a unit, it is enough. On the other piece $a$ should be a multiple of $b$, and there one may divide by $d$. So we want $ad = bc$ for some $c$. Then $a = \frac cd \cdot b$.

These two equations, $a + d = 1$ and $ad = bc$, look like something known. They say that the matrix

$$E = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$$

has the trace $1$ and the determinant $0$.

:::pause
Calculate the first row of $E^2$ and use the two equations.
+++
The first entry is $a^2 + bc = a^2 + ad = a(a + d) = a$. The second is $ab + bd = b(a + d) = b$. So the first row does not change. The second row does not change either, for the same reason.
:::

So $E^2 = E$. Such a matrix is a projection: it leaves the vectors of its image as they are. The image consists of the sums $x\binom ac + y\binom bd$. Their first coordinates are $ax + by$, and these are the elements of the ideal of $a$ and $b$.

:::atom ring.near.trace-one | One generator near every point
Let $a, b, c, d$ be elements of a domain $R$ with $a + d = 1$ and $ad = bc$, and let $a$ and $b$ not both be $0$. Let $I$ be the ideal that $a$ and $b$ generate, and $E$ the matrix with the rows $a, b$ and $c, d$.

(a) $E^2 = E$. To take the first coordinate is an isomorphism from the image of $E$ to $I$.

(b) Where one may divide by $a$, the ideal is generated by $a$. Where one may divide by $d$, it is generated by $b$. Every point of $R$ lies on one of these two pieces.
:::

Only one thing is still to be shown. Different vectors in the image have different first coordinates. For let $\binom0w$ be in the image. Then $E$ leaves it as it is, so $bw = 0$ and $dw = w$. The second says $aw = 0$. As $a$ or $b$ is not $0$, we get $w = 0$.

Our first ideal is of this kind. Take

$$E = \begin{pmatrix} -2 & 1 - \sqrt{-5} \\ -1 - \sqrt{-5} & 3 \end{pmatrix} .$$

The trace is $1$, and the determinant is $-6 + 6 = 0$. The first row generates $I$ too, since $1 - \sqrt{-5} = 2 - (1 + \sqrt{-5})$. And the pieces are the old ones.

The matrix has a remarkable property. Over a field a matrix with $E^2 = E$ becomes diagonal in a suitable basis, with ones and zeros. *This one does not become diagonal in any basis of $R^2$.* The diagonal would have the trace $1$, and its entries would be equal to their squares, so they would be $1$ and $0$. Then the image would have a basis of one element, and $I$ would have one generator.

::drills matrices

## The line at half the angle

Now something that one can see. Let $T$ be the ring of the functions made of sine and cosine, that is, of all sums of products of $\cos t$, $\sin t$ and real numbers. It is [a domain][^domain]. In $T$ we take

$$E = \frac12 \begin{pmatrix} 1 + \cos t & \sin t \\ \sin t & 1 - \cos t \end{pmatrix} .$$

The trace is $1$, and the determinant is $\frac14(1 - \cos^2 t - \sin^2 t) = 0$. So the ideal of $1 + \cos t$ and $\sin t$ has one generator near every point.

[^domain]: [What is a prime, and what is only irreducible?](/read/dev.ring.circle.degree.three-ways)

For each $t$ this is a matrix of numbers, a projection of the plane to a line. To which line? With $1 + \cos t = 2\cos^2\frac t2$ and $\sin t = 2\sin\frac t2\cos\frac t2$ the first column is $\cos\frac t2$ times the vector

$$v = \begin{pmatrix} \cos\frac t2 \\ \sin\frac t2 \end{pmatrix} .$$

In the same way the second column is $\sin\frac t2 \cdot v$. So it is the line [at half the angle][^strip]. If $t$ goes once around the circle, the line comes back to itself. But $v$ comes back as $-v$. The lines form a strip with a half twist, the Möbius strip.

[^strip]: ![strip]
  At each point of the circle the line at half the angle. Follow the dark end of the line once around, beginning on the right.

::live ring-near/turn

Does the twist show in the ideal? Suppose that one function $g$ in $T$ generates it. Then all of its elements are zero where $g$ is zero, and $g$ is zero where all of them are.

:::pause
Where can $g$ be zero? And what does $g$ look like near this place, compared with $\sin t$?
+++
Both $1 + \cos t$ and $\sin t$ are zero only at $t = \pi$ (and at the angles that differ from it by full turns). So there $g$ is zero, and only there.

The function $\sin t$ is a multiple of $g$. And near $\pi$ the function $g$ is a multiple of $\sin t$ by a continuous function. For $g$ is a combination of $\sin t$ and $1 + \cos t$, and

$$1 + \cos t = \frac{\sin t}{1 - \cos t} \cdot \sin t ,$$

where $1 - \cos t$ is not zero near $\pi$.
:::

So near $\pi$ we have $g = w \sin t$ and $\sin t = k g$ with continuous functions $w$ and $k$. Hence $wk = 1$, first for $t \ne \pi$ and then by continuity at $\pi$ too. So $w$ is not zero near $\pi$ and has one sign there. As $\sin t$ changes its sign at $\pi$, *so does $g$.*

On its way around the circle $g$ would therefore change its sign exactly once. This is impossible. After one turn it is back at [its old value][^once].

[^once]: A function that changes its sign once would come back with the opposite sign. That $\sin t$ alone has two zeros is no accident. [When does a greatest common divisor exist?](/read/dev.ring.circle.gcd.odd-number)

:::atom ring.near.twisted-circle | The line at half the angle
For each real number $t$ the matrix $E$ is the orthogonal projection of the plane to the line at the angle $\frac t2$.

The image of $E$ in $T^2$ is isomorphic to the ideal of $1 + \cos t$ and $\sin t$. This ideal does not have a single generator.
:::

A generator of the ideal would be a vector in each line that changes with $t$ inside $T$ and generates all the others. The strip does not allow it.

## Where there is no twist

In both examples the ring has a defect that we know. In $R$ we have $2 \cdot 3 = (1 + \sqrt{-5})(1 - \sqrt{-5})$, and in $T$ we have $(1 + \cos t)(1 - \cos t) = \sin t \cdot \sin t$. Factorisation into irreducible elements is [not unique][^unique]. And the equation $ad = bc$ says exactly this: one product, written in two ways. What if factorisation is unique?

[^unique]: [Why is factorisation unique on the sphere and not on the circle?](/read/dev.ring.circle.sphere.one-minus-height)

:::pause
Let $R$ be a domain with unique factorisation, $a + d = 1$ and $ad = bc$. Suppose first that $a$ and $b$ have no common factor other than units. Show that $1$ is a combination of $a$ and $b$.
+++
The element $b$ divides $bc = ad$. It has no common factor with $a$. So all its irreducible factors are found in $d$, as often as in $b$, and $b$ divides $d$. (If $b = 0$, then $a$ is a unit, because every element divides $0$. So $d = 0$, and this is a multiple of $b$ too.) Let $d = be$. Then $1 = a + d = a + eb$.
:::

If $a$ and $b$ have a common factor, one takes out the greatest one. Let $a = ga'$ and $b = gb'$. From $ad = bc$ we get $a'd = b'c$. Again $b'$ divides $d$, say $d = b'e$. So $1 = a + d = ga' + eb'$, and $1$ is a combination of $a'$ and $b'$. Multiplying by $g$ we see that $g$ is a combination of $a$ and $b$. So $g$ generates the ideal.

:::atom ring.near.factorial-untwists | Unique factorisation removes the twist
Let $R$ be a domain with unique factorisation, and let $a, b, c, d$ be elements with $a + d = 1$ and $ad = bc$, where $a$ and $b$ are not both $0$. Then the ideal of $a$ and $b$ is generated by one element.
:::

So the twist is what somebody sees of two different factorisations who looks at the points.

::drills untwist

:::write whole-proof proof | No twist with unique factorisation, from memory
Let $R$ be a domain with unique factorisation. Let $a + d = 1$ and $ad = bc$ in $R$, and let $a$ and $b$ not both be $0$. Prove that the ideal of $a$ and $b$ is generated by their greatest common divisor.
+++ hint
Divide $a$ and $b$ by their greatest common divisor. What does the second equation say then?
+++
Let $g$ be a greatest common divisor of $a$ and $b$. It is not $0$. Write $a = ga'$ and $b = gb'$. Then $a'$ and $b'$ have only units as common divisors.

From $ga'd = gb'c$ it follows that $a'd = b'c$. So $b'$ divides $a'd$. If $b' \ne 0$, then no irreducible factor of $b'$ divides $a'$, and as factorisation is unique, $b'$ divides $d$. If $b' = 0$, then $a'$ is a unit, so $d = 0$, and again $b'$ divides $d$. Let $d = b'e$.

Then $1 = a + d = ga' + eb'$. Multiplying by $g$ we get $g = ga + eb$. So $g$ is in the ideal of $a$ and $b$. Conversely $a$ and $b$ are multiples of $g$. So the ideal consists of the multiples of $g$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An ideal can have one generator near every point and still need two altogether.
- Generators on two pieces differ by a unit on the overlap. To glue them one has to divide this unit between the two pieces, and this may be impossible.
- Two equations, $a + d = 1$ and $ad = bc$, make such ideals. They say that a matrix is equal to its square and has the trace $1$.
- To show that there is no single generator, find something that a generator would have to do: have the norm $2$, or change its sign exactly once around a circle.
- If factorisation is unique, ideals of this kind have one generator.
:::

## Problems

::problem x.ring.near.untwist
