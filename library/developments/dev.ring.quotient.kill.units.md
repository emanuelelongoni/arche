---
id: dev.ring.quotient.kill.units
title: What can a ring map do to units and identities?
status: draft
commission: units in docs/proposals/levels/designs/kill.yaml
checks: dev.ring.quotient.kill.units/checks/
raised: 2026-12-27
mathematics-changed: yes
purpose: >-
  For a reader who knows ring maps, ideals and kernels: what a ring map must do to elements with an inverse, why a map
  out of a field loses nothing unless it loses everything, and why a map can be cancelled without being onto.
assumes:
  - {atom: ring.forced.map, capability: apply}
  - {atom: ring.split.ideals, capability: apply}
  - {atom: ring.quotient.ring, capability: apply}
---

Someone has a ring map $f$ from the rational numbers to some ring $T$. They tell you $f(k)$ for every integer $k$, and nothing else. Can you find $f(\frac12)$?

The integers are a small part of the rational numbers, and $\frac12$ is not among them. No sum, difference or product of integers gives $\frac12$ either. It seems that we know nothing about it.

But one thing we do know. Twice $\frac12$ is $1$. So $f(2) \cdot f(\frac12) = f(1) = 1$. Whatever $f(\frac12)$ is, it undoes multiplication by $f(2)$, and the element $f(2)$ is known.

How much does this tell us?

:::write guess short | A guess
Can there be two different ring maps from $\mathbb{Q}$ to the same ring that agree on the integers? Say what you expect, and why.
:::

## Inverses are carried along

An element $u$ of a ring is a *unit* if there is a $v$ with $uv = vu = 1$. There is only one such $v$. For if $v'$ is another, then $v = v(uv') = (vu)v' = v'$. It is written $u^{-1}$.

:::atom ring.maps.units | Units go to units
Let $f \colon R \to S$ be a ring map and $u$ a unit of $R$. Then $f(u)$ is a unit of $S$, and its inverse is $f(u^{-1})$.
:::

:::aloud
$u^{-1}$ | u inverse
:::

For $f(u)f(u^{-1}) = f(uu^{-1}) = f(1) = 1$, and the same in the other order.

So $f(\frac12)$ is the inverse of $f(2)$. We can find it.

:::pause
Is there a ring map from $\mathbb{Q}$ to $\mathbb{Z}$? Is there one from $\mathbb{Q}$ to $\mathbb{Z}/5$?
+++
No and no. A ring map from $\mathbb{Q}$ to $\mathbb{Z}$ sends $2$ to $1 + 1 = 2$, and this would have to be a unit of $\mathbb{Z}$. But only $1$ and $-1$ are.

In $\mathbb{Z}/5$ the number $2$ is a unit, since $2 \cdot 3 = 6 = 1$. But $5$ is a unit in $\mathbb{Q}$, and it would go to $0$. This is no unit of $\mathbb{Z}/5$.
:::

Whether $2$ is a unit, one sees from [the products with $2$][^twice].

[^twice]: ![twice]
  The first table is modulo $5$, and the product $1$ occurs. The second is modulo $6$, and it does not.

The other way round nothing is forced. An element that has no inverse may [get one on the way][^units].

::live ring-quotient/on-the-way

[^units]: ![units]
  From $\mathbb{Z}/12$ to $\mathbb{Z}/4$. The dark elements are units. Each column goes to the element below it. All dark ones go to dark ones. But $3$ and $9$ become units only below.

We used that $f(1) = 1$. Must one ask for this in the definition of a ring map? For groups the corresponding thing need not be asked for.

:::pause
A map between groups that respects products sends $e$ to $e$. Look at the reason, and see where it breaks if a map between rings respects sums and products. Then try $x \mapsto 3x$ from $\mathbb{Z}/6$ to itself.
+++
In a group, $f(e)f(e) = f(e)$, and one cancels $f(e)$. In a ring we get $f(1)f(1) = f(1)$ in the same way, but we may not cancel, for $f(1)$ need not be a unit.

The map $x \mapsto 3x$ respects sums. It respects products too, since $3x \cdot 3y = 9xy$ and $9 = 3$ modulo $6$. But it sends $1$ to $3$. So $f(1) = 1$ must be asked for.
:::

::live ring-quotient/almost

::drills is-there-one

## One unit is enough

Now let us look at what is sent to zero. The kernel of a ring map is an ideal. What happens if there is a unit in it?

:::atom ring.ideals.unit | An ideal that contains a unit
If an ideal $I$ of $R$ contains a unit, then $I = R$.
:::

:::pause
Prove it in one line.
+++
If $u$ lies in $I$, then so does $u^{-1}u = 1$, and then so does $r = r \cdot 1$ for every $r$ in $R$.
:::

:::atom ring.ideals.kernel | When $1$ goes to zero
The kernel of a ring map $f \colon R \to S$ is an ideal of $R$. It contains $1$ exactly when $1 = 0$ in $S$. Then it is all of $R$.
:::

A ring with $1 = 0$ has only one element, since $s = s \cdot 1 = s \cdot 0 = 0$. It is called the zero ring.

A field is a commutative ring with $1 \ne 0$ in which every element except $0$ is a unit. So the only ideals of a field are $\lbrace 0 \rbrace$ and the field itself. For a ring map that starts from a field there is not much left to happen.

::drills unit-inside

The kernel of such a map is the whole field, and then $1 = 0$ in $S$, or it is $\lbrace 0 \rbrace$, and then the map is injective. So a map out of a field into any other ring than the zero ring puts a copy of the field in that ring.

Units are not the only thing that is carried along. There is no ring map from $\mathbb{C}$ to $\mathbb{R}$, for the value at $i$ would be a real number with square $-1$.

If you want to show that an ideal is everything, look for a unit in it. In $\mathbb{Z}/12$ the ideal generated by $8$ and $9$ contains $9 - 8 = 1$. In $\mathbb{Q}$ every element will do, except $0$.

## Known without being reached

Back to the rational numbers. We know $f$ on the integers, and so we know $f(\frac{1}{d}) = f(d)^{-1}$ for every integer $d \ne 0$. Then we also know $f(\frac{m}{d}) = f(m) \cdot f(d)^{-1}$. Nothing is left open.

:::atom ring.maps.epic | Agreeing on the integers is enough
Let $j \colon \mathbb{Z} \to \mathbb{Q}$ send each integer to itself. If $f$ and $g$ are ring maps [from $\mathbb{Q}$ to the same ring $T$][^cancel] with $f \circ j = g \circ j$, then $f = g$. But $j$ does not reach every element of $\mathbb{Q}$.
:::

:::aloud
$f \circ j = g \circ j$ | f after j is g after j
:::

:::recall guess
There are never two. If you expected that something is still free at $\frac12$, which equation did you not think of?
:::

[^cancel]: ![cancel]
  First $j$, and then $f$ or $g$. If the two ways agree, then $f = g$.

One says that $j$ can be *cancelled*: whenever $f \circ j = g \circ j$ for two ring maps $f$ and $g$ to the same ring, then $f = g$. A map that is onto can always be cancelled, for then $f$ and $g$ agree at every element. We now see that a ring map can be cancelled although it is not onto.

:::pause
If we speak only of sets and arbitrary maps, this cannot happen. Let $h \colon A \to B$ miss the element $b$. Find two maps from $B$ to $\lbrace 0, 1 \rbrace$ that agree on everything $h$ reaches, and differ.
+++
Let $f$ send everything to $0$, and let $g$ do the same, except that $g(b) = 1$.

For ring maps we are not free to choose the value at $\frac12$. It must solve $f(2) \cdot y = 1$ and $y \cdot f(2) = 1$, and in any ring there is at most one such $y$.
:::

Not every ring map can be cancelled, even if it is injective. Place $\mathbb{Z}$ in the ring $\mathbb{Z}[x]$ of polynomials. To put $0$ in the place of $x$ is a ring map from $\mathbb{Z}[x]$ to $\mathbb{Z}$, and to put $1$ is another. They agree on the constants, but $x$ goes to $0$ and to $1$. No equation ties $x$ to the integers.

Something similar happens with [the pairs of integers][^pairs]. Add and multiply them entry by entry, and send $n$ to $(n, n)$. To take the first entry is a ring map, and to take the second is another. They agree at every $(n, n)$, and nowhere else. Here there is an equation: $(1, 0)$ is its own square. But in $\mathbb{Z}$ both $0$ and $1$ are their own squares, and so the equation leaves a choice.

[^pairs]: ![pairs]
  Pairs of integers from $-2$ to $2$. The dark ones are the $(n, n)$. Only there the first entry is the same as the second.

::drills cancel

At the beginning we were told what $f$ does to the integers. Did we need this?

:::pause
How many ring maps can there be from $\mathbb{Q}$ to a ring $T$?
+++
At most one. A ring map sends $1$ to $1$, so it sends a positive $k$ to a sum of $k$ ones, and $-k$ to the negative of this. So any two agree on the integers, and then they agree everywhere. There may be none, as we saw for $\mathbb{Z}$ and $\mathbb{Z}/5$.

So the values at the integers told us nothing new.
:::

::drills how-many

## What to take with you

- An equation such as $uv = 1$ is carried along by every ring map. So a solution goes to a solution. An inverse goes to the inverse, because there is only one.
- To show that there is no ring map, find an equation that can be solved in the first ring, and see what it would say in the second. For $2y = 1$ in $\mathbb{Q}$, ask whether $1 + 1$ has an inverse in the second ring.
- To show that an ideal is everything, look for a unit in it.
- That a map misses something does not mean that one is free there. Ask whether an equation ties what is missed to what is reached, and whether that equation can have two solutions. $2y = 1$ cannot, and $y^2 = y$ can.

:::write whole-proof proof | At most one, from memory
Prove that for every ring $T$ there is at most one ring map from $\mathbb{Q}$ to $T$.
+++ hint
Compare two ring maps first at $1$, then at the integers, then at $\frac1d$.
+++
Let $f$ and $g$ be ring maps from $\mathbb{Q}$ to $T$. Both send $1$ to $1$. So they agree at every sum of ones, at $0$, and at the negatives of these sums, that is, at every integer.

Let $d$ be an integer other than $0$. From $d \cdot \frac1d = \frac1d \cdot d = 1$ we see that $f(\frac1d)$ is an inverse of $f(d)$, and $g(\frac1d)$ is an inverse of $g(d) = f(d)$. An element has at most one inverse: if $v$ and $v'$ are inverses of $u$, then $v = v(uv') = (vu)v' = v'$. So $f(\frac1d) = g(\frac1d)$.

Finally $f(\frac md) = f(m)f(\frac1d) = g(m)g(\frac1d) = g(\frac md)$ for every integer $m$. So $f = g$.
:::

## Problems

::problem x.ring.maps.inverse

::problem x.ring.maps.polynomial-rings
