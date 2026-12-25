---
id: dev.grp.extensions.prime-power-class.two-primes
title: What do representations prove about orders?
status: draft
commission: characters in docs/proposals/levels/designs/no-simple-order.yaml
purpose: >-
  For a reader who knows Sylow's theorems and has met characters: why a group whose order has only two prime factors
  is solvable, how a class of prime power size gives an element that acts as a scalar, and what characters do that
  counting does not.
assumes:
  - {atom: grp.pgroups.centre-nontrivial, capability: apply}
  - {atom: grp.actions.class-size-is-centraliser-index, capability: apply}
  - {atom: grp.solvable.closure-properties, capability: apply}
  - {atom: grp.extensions.character-values, capability: apply}
  - {atom: grp.extensions.permutation-character, capability: state}
  - {atom: grp.chars.integers, capability: state}
  - {atom: grp.chars.central-character, capability: state}
  - {atom: grp.chars.average, capability: state}
---

The smallest simple groups that are not abelian have $60$ and $168$ elements. The next ones have $360$, $504$ and $660$. Write these numbers as products of primes:

$$2^2 \cdot 3 \cdot 5, \quad 2^3 \cdot 3 \cdot 7, \quad 2^3 \cdot 3^2 \cdot 5, \quad 2^3 \cdot 3^2 \cdot 7, \quad 2^2 \cdot 3 \cdot 5 \cdot 11 .$$

There are always at least three different primes. Can two be enough?

For single orders one can count elements and Sylow subgroups. But there are infinitely many orders $p^aq^b$, and for some of them the counting becomes very hard. We need a reason that works for all of them at once.

## One special class

Let $G$ be a group of order $p^aq^b$ with two different primes $p$ and $q$ and $a, b \ge 1$. What is special about it?

:::pause
Let $Q$ be a Sylow $q$-subgroup, so that $|Q| = q^b$. A group whose order is a power of a prime and greater than $1$ has a centre that is not $\lbrace e \rbrace$. Let $c \neq e$ lie in the centre of $Q$. What can be said about the size of the conjugacy class of $c$?
+++
The size of the class is the index of the centraliser of $c$ in $G$. [All of $Q$ commutes with $c$][^tower]. So the centraliser contains $Q$, and its index divides the index of $Q$, which is $p^a$. So the class of $c$ has $p^k$ elements for some $k \ge 0$.
:::

[^tower]: ![tower]
  The centraliser $C(c)$ lies between $Q$ and $G$. The index of $Q$ is $p^a$.

If $k = 0$, then $c$ commutes with everything, and $G$ has a centre that is not $\lbrace e \rbrace$. If $k \ge 1$, there is a class whose size is a power of a prime and greater than $1$. We shall see that a simple group has no such class.

:::atom grp.extensions.prime-power-class | A theorem of Burnside
Let $G$ be a finite group with a conjugacy class of $p^k$ elements, where $p$ is a prime and $k \ge 1$. Then $G$ is not simple.
:::

From this the answer to our question follows quickly.

:::atom grp.solvable.burnside-paqb | Two primes are not enough
Let $p$ and $q$ be primes and $a, b \ge 0$. Every group of order $p^aq^b$ is solvable. So if it is simple, it is abelian.
:::

A group $G$ is *solvable* if there are subgroups $\lbrace e \rbrace = G_0 \le G_1 \le \cdots \le G_r = G$, each normal in the next one, such that every quotient $G_{i+1}/G_i$ is abelian. So a simple group that is solvable is abelian. What we need is this: abelian groups are solvable, groups whose order is a power of a prime are solvable, and if a normal subgroup $N$ and the quotient $G/N$ are solvable, then so is $G$.

:::atom grp.solvable.burnside-paqb.proof-prime-power-class | From classes to orders
Suppose that some group of this kind is not solvable. Take one, $G$, of least order.

*It is simple.* Let $N$ be a normal subgroup different from $\lbrace e \rbrace$ and $G$. The orders of $N$ and $G/N$ divide $p^aq^b$ and are smaller than the order of $G$. So $N$ and $G/N$ are solvable. Then $G$ is solvable, against the assumption.

*It has a class that it cannot have.* As $G$ is not solvable, it is not abelian, and both primes divide its order. So its centre is $\lbrace e \rbrace$. Take $c \neq e$ in the centre of a Sylow $q$-subgroup. Its class has $p^k$ elements, and $k \ge 1$, since $c$ is not in the centre of $G$. By the theorem on classes $G$ is not simple. This is a contradiction.
:::

The same proof shows a little more: whatever proof one has for the theorem on classes, the theorem on two primes follows.

:::atom grp.extensions.burnside-deduction-from-prime-power-classes | What the step needs
Suppose that no finite simple group has a conjugacy class whose size is $r^k$ with a prime $r$ and $k \ge 1$. Then every finite group of order $p^aq^b$, with primes $p$ and $q$ and $a, b \ge 0$, is solvable.
:::

So far everything was done with subgroups and classes. The theorem on classes is of another kind. How can the size of one class produce a normal subgroup?

## What a character sees

A *representation* of $G$ is a homomorphism $\rho$ from $G$ to the invertible linear maps of a complex vector space of finite dimension. Its *character* is the function $\chi(g) = \operatorname{tr}\rho(g)$. So $\chi(e)$ is the dimension, also called the degree. The representation is *irreducible* if the space is not $\lbrace 0 \rbrace$ and has no subspace that all $\rho(g)$ keep, except $\lbrace 0 \rbrace$ and itself. The *trivial* one is $\rho(g) = 1$ on a space of dimension one.

A representation gives normal subgroups in two ways. The kernel of $\rho$ is one. And the elements that act as a *scalar*, that is, as a multiple of the identity, form another.

:::pause
Let $\rho$ be injective, and let $\rho(c)$ be a scalar. What follows for $c$?
+++
A scalar commutes with every linear map. So $\rho(c)\rho(g) = \rho(g)\rho(c)$ for all $g$. As $\rho$ is injective, $cg = gc$. So $c$ lies in the centre.
:::

So if a simple group is not abelian, and $\rho$ is irreducible and not trivial, no element except $e$ acts as a scalar. This is what we shall contradict. How can one see from the number $\chi(c)$ that $\rho(c)$ is a scalar?

Let $n$ be the order of $c$. Then $\rho(c)^n$ is the identity. It is known that such a map can be written as a diagonal matrix. Its entries $\zeta_1, \ldots, \zeta_d$, with $d = \chi(e)$, are roots of unity. So

$$\frac{\chi(c)}{\chi(e)} = \frac{\zeta_1 + \cdots + \zeta_d}{d}$$

is the average of $d$ points of [the unit circle][^average]. If the points are not all equal, the average lies inside the circle. If they are all equal, $\rho(c)$ is a scalar.

[^average]: ![average]
  Four points of the unit circle and their average, the light green point. It lies on the circle only if all four are equal.

:::pause
Let $c$ have order $2$ and $\chi(e) = 3$. Which values can $\chi(c)$ have, and for which of them is $\rho(c)$ a scalar?
+++
The entries are $1$ or $-1$. So $\chi(c)$ is $3$, $1$, $-1$ or $-3$. For $3$ and $-3$ all entries are equal, and $\rho(c)$ is a scalar. For $1$ and $-1$ the average is $\pm\frac13$, inside the circle, and $\rho(c)$ is not a scalar.
:::

## Numbers that behave like integers

An average of roots of unity can be any of a great many numbers. Now the arithmetic comes in.

A complex number is an *algebraic integer* if it is a root of a polynomial with integer coefficients whose leading coefficient is $1$. Roots of unity are algebraic integers. For instance $\frac12$ is not one, and this is part of what we use. We take the following facts from algebra and from the theory of characters, without proof.

1. Sums and products of algebraic integers are algebraic integers. A rational number is an algebraic integer only if it is an integer.
2. If the average of some roots of unity is an algebraic integer, it is $0$, or the roots of unity are all equal.
3. If $\chi$ is irreducible and $C$ is the class of $c$, then $\frac{|C|\,\chi(c)}{\chi(e)}$ is an algebraic integer.
4. If $c \neq e$, then $\sum \chi(e)\chi(c) = 0$, where $\chi$ runs through all irreducible characters.

The second fact is the main one. Between $0$ and the unit circle there is much room, but no algebraic integer that is such an average.

The third says that $\frac{\chi(c)}{\chi(e)}$ is nearly an algebraic integer. Only the factor $|C|$ is too much.

:::pause
Let $|C|$ and $\chi(e)$ have no common divisor except $1$. Show that $\frac{\chi(c)}{\chi(e)}$ itself is an algebraic integer.
+++
There are integers $a$ and $b$ with $a|C| + b\chi(e) = 1$. Multiply by $\frac{\chi(c)}{\chi(e)}$:

$$\frac{\chi(c)}{\chi(e)} = a \cdot \frac{|C|\,\chi(c)}{\chi(e)} + b \cdot \chi(c) .$$

By the third fact the first fraction on the right is an algebraic integer. And $\chi(c)$ is a sum of roots of unity. So everything on the right is an algebraic integer.
:::

Here we see why the size of the class should be a power of one prime. If $|C| = p^k$, we only have to avoid the degrees that are divisible by $p$, and the characters with $\chi(c) = 0$, which tell us nothing.

:::atom grp.extensions.prime-power-class.proof | A character that is prime to $p$
Let $C$ be a class with $p^k$ elements, $k \ge 1$, and let $c$ be in $C$. Then $c \neq e$.

*Step 1. There is an irreducible character $\chi$, not the trivial one, with $\chi(c) \neq 0$ whose degree $p$ does not divide.* In the sum of the fourth fact the trivial character gives $1$. So $1 + \sum \chi(e)\chi(c) = 0$, where now $\chi$ runs through the others. Suppose that $p$ divides $\chi(e)$ whenever $\chi(c) \neq 0$. Divide by $p$:

$$-\frac{1}{p} = \sum \frac{\chi(e)}{p}\,\chi(c) .$$

On the right the fractions are integers wherever $\chi(c) \neq 0$. So the right side is an algebraic integer. But $-\frac1p$ is a rational number that is not an integer.

*Step 2. The element $c$ acts as a scalar.* Take this $\chi$, and let $\rho$ be its representation. Then $p^k$ and $\chi(e)$ have no common divisor except $1$. So $\frac{\chi(c)}{\chi(e)}$ is an algebraic integer. It is an average of roots of unity, and it is not $0$. So the roots of unity are all equal, and $\rho(c)$ is a scalar.

*Step 3. $G$ is not simple.* The kernel of $\rho$ is not $G$, since an irreducible representation in which every element acts as the identity is the trivial one. If the kernel were $\lbrace e \rbrace$, then $\rho$ would be injective, and $c$ would commute with everything. Then its class would have only one element. But it has $p^k > 1$. So the kernel is a normal subgroup different from $\lbrace e \rbrace$ and $G$.
:::

The proof does not say which character it is. It says only that not all of them can be bad, for otherwise $\frac1p$ would behave like an integer.

## With three primes

:::atom grp.extensions.false-three-primes-solvable | Three primes
*"A finite group whose order has at most three different prime factors is solvable."*

The group $A_5$ refutes this. Its order is $2^2 \cdot 3 \cdot 5$, and it is simple and not abelian.
:::

:::pause
The classes of $A_5$ have $1$, $12$, $12$, $15$ and $20$ elements. Where does the proof for two primes stop?
+++
None of these sizes is a power of a prime, except $1$. It must be so, since $A_5$ is simple. The element $c$ was taken from the centre of a Sylow subgroup. The size of its class divides the index of this subgroup. With two primes the index is a power of the other prime. With three it is a product of powers of two primes, for example $15 = 3 \cdot 5$.
:::

What has the detour through complex numbers achieved? The statement is about finite groups only, and one can ask for a proof that does not leave them. Burnside published his proof in 1904. It is short once characters are known. Proofs without characters were found only around 1970. They are longer, and they go more deeply into the structure of the group.

Counting excludes one order after another. The characters exclude infinitely many at once, because they turn a question on divisibility into one on the unit circle.

## What to take with you

- To prove something about all groups of a certain kind of order, take a counterexample of least order. Often it is simple, and that is a great deal of information.
- To find a normal subgroup, look for a representation that is not trivial, and for an element that is seen in it as something simple.
- If an average of roots of unity is an algebraic integer, it is $0$, or the roots of unity are all equal.
- To find an object with a good property, assume that all are bad, and add up.

## Problems

In the second problem $[G : Z]$ is the index of the centre. The solution uses the group $D_4$ of the symmetries of a square, in which $r$ is a quarter turn, and the quaternion group $Q_8$ of order $8$. It is known that $\sum_{g \in G} |\chi(g)|^2 = |G|$ for an irreducible character $\chi$, and this may be used. In the last, a *$p$-complement* of a finite group $G$ is a subgroup whose order is the largest divisor of $|G|$ that $p$ does not divide.

::problem x.grp.solvable.orders-and-symmetric-groups.05

::problem x.grp.extensions.characters.08

::problem x.grp.solvable.hall-theorems.13
