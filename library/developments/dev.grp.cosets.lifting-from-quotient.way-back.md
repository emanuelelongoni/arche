---
id: dev.grp.cosets.lifting-from-quotient.way-back
title: When may an argument pass from the quotient to the group?
status: draft
commission: lifting in docs/proposals/levels/designs/quotient-group.yaml
purpose: >-
  For a reader who can calculate in a quotient group: which facts about $N$ and $G/N$ give a fact about $G$, why the
  quotient by the centre is never cyclic unless it is trivial, and when a coset of order $k$ contains an element of
  order $k$.
assumes:
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.cosets.order-in-quotient, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
---

The *centre* $Z(G)$ of a group $G$ consists of the elements that commute with every element of $G$. In the group $D_4$ of the eight symmetries of a square it consists of the identity and the half turn. So it has index $4$. Could the centre of some group have index $7$?

Suppose that there is such a group $G$, and write $Z$ for its centre. It is normal in $G$, since $gzg^{-1} = z$ for $z$ in $Z$. So there is a quotient $G/Z$, and it has seven elements. A group with a prime number of elements consists of the powers of one element. So the [seven cosets][^seven] are

$$Z, \quad gZ, \quad g^2Z, \quad \ldots, \quad g^6Z$$

for some $g$ in $G$. This is a fact about the quotient. What does it say about $G$?

[^seven]: ![seven]
  A group whose centre $Z$ would have index $7$. Each column is a coset.

:::pause
Each element of $G$ lies in one of these cosets. So it is $g^iz$ with $z$ in $Z$. Do two such elements commute?
+++
Yes. The elements $z$ and $w$ of $Z$ commute with everything, and powers of $g$ commute with each other:
$$g^iz \cdot g^jw = g^{i+j}zw = g^jw \cdot g^iz .$$
:::

So $G$ is abelian. But then the centre is the whole group, and its index is $1$ and not $7$. There is no such group.

## A cyclic quotient

We have used that $Z$ is central, and that the quotient consists of the powers of one element. Such a group is called *cyclic*. We did not use the number $7$.

:::atom grp.cosets.cyclic-over-central | Cyclic over central
Let $N$ be a subgroup of $G$ that is contained in the centre $Z(G)$. Then $N$ is normal in $G$. If $G/N$ is cyclic, $G$ is abelian.
:::

:::atom grp.cosets.cyclic-over-central.proof-power-times-central | A power times a central element
For $n$ in $N$ and $g$ in $G$ we have $gng^{-1} = n$. So $N$ is normal.

Let $gN$ generate $G/N$. Then each element of $G$ lies in some $g^iN$. So it is $g^in$ with $n$ in $N$. For two such elements
$$g^in \cdot g^jm = g^{i+j}nm = g^{j+i}mn = g^jm \cdot g^in ,$$
since $n$ and $m$ commute with everything.
:::

So $G/Z(G)$ is cyclic only if $G$ is abelian, and then it has one element. This is a statement about all groups, and it excludes many numbers.

:::atom grp.cosets.central-quotient-not-prime | The index of the centre
1. The index $[G : Z(G)]$ is never a prime.
2. If $G$ is not abelian, this index is at least $4$ or infinite. If it is $4$, then $x^2 = e$ for every $x$ in $G/Z(G)$.
3. Let $p$ and $q$ be primes. If a group of order $pq$ is not abelian, its centre is $\lbrace e \rbrace$.
:::

A group of prime order is cyclic. This gives the first part. So for a group that is not abelian the index is not $1$, $2$ or $3$. In a group with four elements the orders are $1$, $2$ and $4$. If one of them were $4$, the group would be cyclic.

:::pause
Prove the third part. Which orders can the centre have?
+++
The order of the centre divides $pq$. So it is $1$, $p$, $q$ or $pq$. If it were $p$ or $q$, the index would be $q$ or $p$, a prime. If it were $pq$, the group would be abelian. So it is $1$.
:::

:::atom grp.cosets.eg-orders-6-10-15 | Six, ten, fifteen, eight, twelve
A group of order $6$ or $10$ that is not abelian has the centre $\lbrace e \rbrace$, whichever group it is. The same holds for order $15$, but there it says nothing: it is known that every group of order $15$ is cyclic.

The numbers $8$ and $12$ have more than two prime factors, and other centres are possible. The groups $D_4$ and $Q_8$ have a centre with $2$ elements. For order $12$ the centre has one element in $A_4$, and two elements in the group of the regular hexagon.
:::

## Index four

:::atom grp.cosets.pair-d4-and-q8-central-quotients | Three abelian halves
In $D_4$ let $r$ be a quarter turn and $s$ a reflection in a diagonal. The cosets of the centre $Z = \lbrace e, r^2 \rbrace$ are
$$Z, \quad \lbrace r, r^3 \rbrace, \quad \lbrace s, r^2s \rbrace, \quad \lbrace rs, r^3s \rbrace .$$
The square of each element lies in $Z$. So in $D_4/Z$ every element has the square $e$.

$Z$ and one other coset together form [a subgroup with four elements][^petals], and it is abelian.

The same holds for $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ with the centre $\lbrace 1, -1 \rbrace$ and the cosets $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$ and $\lbrace \pm k \rbrace$.
:::

[^petals]: ![petals]
  $D_4$ as three abelian subgroups that share the centre.

In both groups one coset is not enough to reach everything, and here lies the reason why they are not abelian. If $gZ$ generated the quotient, one of the three abelian subgroups would be the whole group.

:::atom grp.pgroups.false-abelian-central-quotient | Abelian is not enough
*"If $G/Z(G)$ is abelian, then $G$ is abelian."*

The quotient of $D_4$ by its centre is abelian. But $rs \neq sr$ in $D_4$.
:::

:::pause
Where does the proof use that the quotient is cyclic, and not only that it is abelian?
+++
It writes all elements with powers of *one* $g$, and these commute with each other. If one needs $g$ and $h$, the quotient only says that $gh$ and $hg$ lie in the same coset. They may differ by an element of $Z$.
:::

:::atom grp.cosets.false-cyclic-over-abelian-normal | Central, and not only abelian
*"If $N$ is an abelian normal subgroup and $G/N$ is cyclic, then $G$ is abelian."*

In $S_3$ let $N$ consist of $e$ and the two cycles of length three. $N$ is abelian and normal, and the quotient has two elements, so it is cyclic. But $S_3$ is not abelian.
:::

Here the elements of $N$ commute with each other, but not with $g$. In the proof one has to carry $n$ past $g^j$.

So both words in the theorem are needed. From "$N$ is abelian and $G/N$ is abelian" one cannot conclude that $G$ is abelian.

## What does pass up

Some facts pass from $N$ and $G/N$ to $G$ without any extra condition.

:::pause
Let $gN$ have order $k$ in $G/N$. Then $g^k$ lies in $N$. Suppose that it has order $l$ there. What is the order of $g$?
+++
It is $kl$. If $g^m = e$, then $(gN)^m = N$, so $k$ divides $m$. Write $m = kq$. Then $(g^k)^q = e$ holds exactly when $l$ divides $q$. So the least $m \ge 1$ is $kl$.
:::

:::atom grp.cosets.lifting-from-quotient | From below and above
Let $N$ be normal in $G$.

1. If $N$ and $G/N$ are finite, then $G$ is finite, and $|G| = |N| \cdot |G/N|$.
2. If $N$ is generated by $n_1, \ldots, n_k$, and $G/N$ is generated by $g_1N, \ldots, g_lN$, then $G$ is generated by $n_1, \ldots, n_k, g_1, \ldots, g_l$.
3. If every element of $N$ and every element of $G/N$ has finite order, so has every element of $G$. If $gN$ has the finite order $k$ and $g$ has finite order, then $|g| = k \cdot |g^k|$.
:::

The first part is Lagrange's theorem. The third one is what we have just calculated. For the second part let $x$ be in $G$. The coset $xN$ is a product of cosets $g_iN$ and their inverses. Let $y$ be the same product of the $g_i$ and their inverses. Then $xN = yN$, so $x = yn$ with $n$ in $N$. And $n$ is a product of the $n_j$ and their inverses.

In each of the three parts the pattern is the same. The quotient brings us into the right coset. Then something is left over, and it lies in $N$. There one needs the second assumption.

:::pause
Let $p$ be a prime. A finite group whose order is a power of $p$ is called a $p$-*group*. If $N$ and $G/N$ are $p$-groups, is $G$ one? And if $N$ and $G/N$ are cyclic, is $G$ cyclic?
+++
The first is true, since $|G| = |N| \cdot |G/N|$ is a product of two powers of $p$. The second is false. The group $S_3$ above has a cyclic $N$ and a cyclic quotient, and it is not even abelian.
:::

## An element of the right order

Let $gN$ have order $k$. Can one choose a member of this coset that has order $k$ itself?

Take the residues modulo $4$ under addition, and $N = \lbrace 0, 2 \rbrace$. The coset $\lbrace 1, 3 \rbrace$ has order $2$ in the quotient. But $1$ and $3$ both have order $4$. So here one cannot.

Take the residues modulo $12$, and $N = \lbrace 0, 4, 8 \rbrace$. The coset of $1$ is $\lbrace 1, 5, 9 \rbrace$. It has order $4$ in the quotient.

:::pause
Find a member of $\lbrace 1, 5, 9 \rbrace$ that has order $4$. What distinguishes this example from the one before?
+++
It is $9$, since $9, 6, 3, 0$ are its multiples. The residues $1$ and $5$ have order $12$. In this example $N$ has $3$ elements, and $3$ and $4$ have no common divisor except $1$. In the first example $N$ had $2$ elements, and the coset had order $2$.
:::

:::atom grp.cosets.coprime-order-lifting | A good member of the coset
Let $N$ be a finite normal subgroup of $G$, and let $gN$ have the finite order $k$. If $k$ and $|N|$ have no common divisor except $1$, the coset $gN$ contains an element of order $k$.
:::

:::atom grp.cosets.coprime-order-lifting.proof-take-a-power-in-the-same-coset | A power of $g$ in the same coset
We look for a power $g^s$ with two properties. It should lie in $gN$, and its $k$-th power should be $e$.

$g^k$ lies in $N$. Let $d$ be its order. It divides $|N|$, so $d$ and $k$ have no common divisor except $1$. So there is an integer $s \ge 1$ that is a multiple of $d$ and leaves the same remainder as $1$ on division by $k$.

*It lies in $gN$.* As $(gN)^k = N$ and $k$ divides $s - 1$, we have $(gN)^s = gN$.

*Its order is $k$.* We have $(g^s)^k = (g^k)^s = e$, since $d$ divides $s$. So the order of $g^s$ divides $k$. It is also a multiple of $k$, since the coset $g^sN = gN$ has order $k$.
:::

In the example $g = 1$, $k = 4$, and $g^k$ is $4$, which has order $d = 3$. So $s$ must be a multiple of $3$ and leave the remainder $1$ on division by $4$. That is $s = 9$, and we have [found $9$ again][^lift].

[^lift]: ![lift]
  The residues modulo $12$. The green dots are the coset $\lbrace 1, 5, 9 \rbrace$ of $N = \lbrace 0, 4, 8 \rbrace$. The steps of $9$ come back after four steps.

## What to take with you

- To carry a fact from $G/N$ to $G$, choose members of the cosets. Then ask what is left over in $N$, and whether you know enough about it.
- That the quotient by the centre is cyclic is a very strong assumption. It makes the group abelian.
- An equation $ghN = hgN$ says only that $gh$ and $hg$ differ by an element of $N$.
- If a member of a coset does not have the property that you want, try its powers that lie in the same coset.

## Problems

A *four-group* is a group with four elements in which $x^2 = e$ for every $x$. $C_n$ is a cyclic group with $n$ elements, and in a product $G \times H$ one multiplies pairs entry by entry. In the third problem you may use that the centre of a $p$-group with more than one element has more than one element.

::problem x.grp.cosets.quotient-by-centre.03

::problem x.grp.cosets.quotient-group.11

::problem x.grp.cosets.quotient-by-centre.08

::problem x.grp.cosets.quotient-by-centre.17

::problem x.grp.cosets.quotient-by-centre.12
