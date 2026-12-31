---
id: dev.mod.scalars.lost.four-goes-missing
title: What does a tensor product keep, and what does it destroy?
status: draft
commission: the reading "what-tensor-product-keep-what" of the inquiry "modules-first" in docs/proposals/levels/designs/modules-first.yaml
mathematics: dev.mod.scalars.lost.four-goes-missing/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Different integers have different six-folds. On a clock with eight hours this is no longer true. The six-folds of $0, 1, 2, \dots, 7$ are

$$0, \ 6, \ 4, \ 2, \ 0, \ 6, \ 4, \ 2 .$$

The hour $4$ goes missing: it is not $0$, but its six-fold is. With five hours nothing goes missing, since the six-folds are $0, 1, 2, 3, 4$. With nine hours it is $3$ and $6$.

So $x \mapsto 6x$ is injective on the integers, and it stays so on some clocks and not on others.

:::write guess line
For which clocks does something go missing under $x \mapsto 6x$, and how many hours? Try to say it with the numbers $6$ and $n$ alone.
:::

Can one see among the integers, before any clock is chosen, what will be lost?

## What a tensor product does to a map

Passing from the integers to the clock is [a tensor product][^clock]. This is why the question is larger than it looks. Let $R$ be a [ring][^ring] and $P$ a right $R$-module. From each left $R$-module $M$ we make the abelian group $P \otimes_R M$, and from each linear map $f : A \to B$ the homomorphism

$$\begin{gathered} 1 \otimes f : P \otimes_R A \to P \otimes_R B , \\ p \otimes a \mapsto p \otimes f(a) . \end{gathered}$$

For $P = \mathbb{Z}/8$ and $f(x) = 6x$ from $\mathbb{Z}$ to $\mathbb{Z}$ this is the multiplication by $6$ on the clock.

[^clock]: $\mathbb{Z}/n \otimes M$ is $M/nM$, that is, $M$ with all $nx$ set equal to $0$. For $M = \mathbb{Z}$ it is the clock with $n$ hours. [More about this](/read/dev.mod.scalars.change.room-for-a-quarter-turn).

[^ring]: With $1$, not necessarily commutative. If it is commutative, one need not distinguish left and right. The elements of $P \otimes_R M$ are sums of products $p \otimes m$, and scalars may cross: $pr \otimes m = p \otimes rm$. [More about the sides](/read/dev.lin.tensors.rings.cube-and-tetrahedron).

What survives? If $f$ is surjective, so is $1 \otimes f$, because each $p \otimes b$ is $p \otimes f(a)$ for some $a$. One can say more. Suppose that $C$ is what remains of $B$ if the image of $f$ is set equal to $0$. In other words, let

$$A \xrightarrow{f} B \xrightarrow{g} C \to 0$$

be [exact][^exact].

[^exact]: The map $g$ is surjective, and it sends to $0$ exactly the elements of $f(A)$. [More about exact sequences](/read/dev.mod.sequences.ends.twice-on-four-hours).

:::atom mod.scalars.right-exact | What every tensor product keeps
Let $P$ be a right $R$-module.

(a) If $A \xrightarrow{f} B \xrightarrow{g} C \to 0$ is an exact sequence of left $R$-modules, then so is
$$P \otimes_R A \xrightarrow{1 \otimes f} P \otimes_R B \xrightarrow{1 \otimes g} P \otimes_R C \to 0 .$$

(b) For left $R$-modules $M_i$, also infinitely many, $P \otimes_R \bigoplus M_i$ is the direct sum of the $P \otimes_R M_i$.

(c) $P \otimes_R R \cong P$ by $p \otimes r \mapsto pr$.
:::

So a tensor product can be calculated from generators and relations. Take $\mathbb{Z}/6 \otimes \mathbb{Z}/4$. The clock with four hours is $\mathbb{Z}$ modulo the multiples of $4$, so $\mathbb{Z} \xrightarrow{4} \mathbb{Z} \to \mathbb{Z}/4 \to 0$ is exact. By (a) and (c)

$$\mathbb{Z}/6 \xrightarrow{4} \mathbb{Z}/6 \to \mathbb{Z}/6 \otimes \mathbb{Z}/4 \to 0$$

is exact too. The first map reaches $0, 2, 4$. So the tensor product is $\mathbb{Z}/6$ modulo $\{0, 2, 4\}$, a group with two elements.

::drills calculate

Why is (a) true? The composite of the two maps is $0$, because $gf = 0$. The point is that $1 \otimes g$ sends *nothing else* to $0$. An element of the kernel is a sum of products, and it is hard to see from such a sum where it comes from. So one takes another way. Let $J$ be the image of $1 \otimes f$. If we can find our way back from $P \otimes_R C$ to $(P \otimes_R B)/J$, then no more than $J$ was sent to $0$.

:::pause
Define the way back. Where should $p \otimes c$ go, and why does it not depend on what you choose?
+++
Choose some $b$ with $g(b) = c$, and send $p \otimes c$ to the class of $p \otimes b$ modulo $J$. If also $g(b') = c$, then $g(b' - b) = 0$, so $b' - b = f(a)$ for some $a$. Then $p \otimes b' - p \otimes b = p \otimes f(a)$ lies in $J$, and the class is the same.

This respects sums in both places: if $b$ is a choice for $c$ and $b_1$ one for $c_1$, then $b + b_1$ is one for $c + c_1$. And $rb$ is a choice for $rc$, so scalars may cross. So we have a homomorphism $h : P \otimes_R C \to (P \otimes_R B)/J$. It sends $p \otimes g(b)$ back to the class of $p \otimes b$. So if $1 \otimes g$ sends an element $z$ to $0$, then the class of $z$ is $h(0) = 0$, and $z$ lies in $J$.
:::

For (b), a product $p \otimes (m_i)$ has only finitely many parts $p \otimes m_i$ other than $0$, and one can take it apart and put it together again. For (c), $p \otimes r = pr \otimes 1$.

:::note
*Another proof.* Over a commutative ring one can also prove (a) [with maps only](/atom/mod.exact.tensor), without choosing elements.
:::

## The same signs, two meanings

There is no $0$ at the left end of the sequence in (a), and the clock with eight hours shows why. Injective maps may stop being injective.

This is easy to overlook. If $A$ is a submodule of $B$, every sum of products $p \otimes a$ with $a$ in $A$ is also a sum of products with elements of $B$. It is the same sum, written with the same signs. So must $P \otimes_R A$ not be a part of $P \otimes_R B$?

:::pause
Let $A = 2\mathbb{Z}$ be the even numbers in $B = \mathbb{Z}$, and $P = \mathbb{Z}/2$. What is $1 \otimes 2$ in $\mathbb{Z}/2 \otimes \mathbb{Z}$? And in $\mathbb{Z}/2 \otimes 2\mathbb{Z}$?
+++
In $\mathbb{Z}/2 \otimes \mathbb{Z}$ the number $2$ can cross: $1 \otimes 2 = 1 \otimes 2 \cdot 1 = 2 \otimes 1 = 0$.

In $\mathbb{Z}/2 \otimes 2\mathbb{Z}$ it cannot. To cross it has to leave $1$ behind, and $1$ is not in $2\mathbb{Z}$. This does not yet prove that $1 \otimes 2$ is not $0$. For that we need a map. Send $p \otimes 2k$ to $kp$ in $\mathbb{Z}/2$. This respects sums in both places, so it is a homomorphism, and it sends $1 \otimes 2$ to $1$.
:::

[The same signs can mean $0$ in one tensor product and not in the other](/atom/mod.scalars.false-inclusion). An element of a tensor product is a class, and in a larger module more things may be set equal, because *a larger module allows more crossings*.

::drills signs

## Who is to blame?

Let us find out what is lost, for a commutative ring $R$ and the module $P = R/rR$ with some $r$ in $R$. Then $P \otimes_R M$ is $M/rM$, so we calculate modulo $r$. Let $A$ be a submodule of $B$. An element $a$ of $A$ is lost if it is $0$ modulo $r$ in $B$ but not in $A$. That is,

$$a = rb \quad\text{for some } b \text{ in } B , \text{ but for no } b \text{ in } A .$$

In the opening $A$ consists of the multiples of $6$, $B = \mathbb{Z}$ and $r = 8$. The missing hour $4$ belongs to the element $a = 6 \cdot 4 = 24$ of $A$. It is $8 \cdot 3$, and $3$ is not a multiple of $6$. So $3$ is [the culprit][^culprit].

[^culprit]: ![culprit]
  The multiples of $6$ among the integers. Eight steps of $6$ lead to $48$, so $24$ is no eight-fold inside $A$. But it is eight times $3$, and $3$ lies between two multiples of $6$.

Where does one have to look for culprits? Not in $A$, for a culprit $b$ lies outside of $A$. But $rb$ lies in $A$. So in the quotient $B/A$ the class of $b$ is not $0$, and $r$ kills it. *What is lost in the submodule is due to an element of the quotient.* In the opening it is the hour $3$ on the clock with six hours, and indeed $8 \cdot 3 = 24$ is $0$ there.

Conversely, not every element of $B/A$ that $r$ kills does harm. If its class contains some $b$ with $rb = 0$, it is innocent.

:::atom mod.scalars.lost | What a submodule loses modulo $r$
Let $R$ be a commutative ring with $1$, $r$ in $R$, and $A$ a submodule of an $R$-module $B$. Let $C = B/A$. For a module $X$ let $X[r]$ be the submodule of all $x$ with $rx = 0$.

(a) The kernel of $A/rA \to B/rB$ is isomorphic to $C[r]$ modulo the image of $B[r]$.

(b) If $r$ kills no element of $C$ except $0$, then $A/rA \to B/rB$ is injective.

(c) For integers $m, n \ge 1$ the multiplication by $m$ on $\mathbb{Z}/n$ sends exactly $\gcd(m, n)$ elements to $0$. They form a group isomorphic to the group of the elements of $\mathbb{Z}/m$ that $n$ kills.
:::

:::pause
Prove (a). Send a lost element $a = rb$ to its culprit, the class of $b$ in $C$. How many culprits can one lost element have?
+++
The kernel consists of the classes modulo $rA$ of the elements $rb$ that lie in $A$. The class $\bar b$ of such a $b$ lies in $C[r]$. Let $rb$ and $rb'$ have the same class modulo $rA$. Then $rb' - rb = ra$ for some $a$ in $A$, so $b' - b - a$ lies in $B[r]$. So $\bar b' - \bar b$ lies in the image $D$ of $B[r]$. This gives a linear map from the kernel to $C[r]/D$.

It is surjective, since each element of $C[r]$ is the class of some $b$ with $rb$ in $A$. It is injective: if $\bar b$ lies in $D$, then $b = b' + a$ with $rb' = 0$ and $a$ in $A$, and so $rb = ra$ lies in $rA$. This is $0$ modulo $rA$.
:::

The second statement, on the $r$ that kills nothing in $C$, follows at once. For (c) take $R = B = \mathbb{Z}$ and $A = m\mathbb{Z}$, with $n$ for $r$. In $\mathbb{Z}$ no element is killed by $n$ except $0$, so nobody is innocent. The culprits are the hours $k$ on the clock with $m$ hours for which $m$ divides $nk$. With $d = \gcd(m, n)$ these are the multiples of $\frac md$, and there are $d$ of them.

:::recall guess
Under $x \mapsto 6x$ exactly $\gcd(6, n)$ hours become $0$ on the clock with $n$ hours, with $0$ among them. So something goes missing exactly if $6$ and $n$ have a common factor larger than $1$.
:::

The answer has a symmetry that one would not have expected from the question. A missing hour $x$ on the clock with $n$ hours and its culprit $k$ on the clock with $m$ hours are bound by [one equation][^pairs], $mx = nk$. Exchange $m$ and $n$, and the missing hours and the culprits change places.

[^pairs]: For whole numbers $0 \le x < n$ and $0 \le k < m$. For $x = 4$, $k = 3$ it is $6 \cdot 4 = 8 \cdot 3$.

::live mod-scalars/blame

::drills culprits

## What to ask next

For every $r$ we now know what $R/rR$ loses, and where to look for the reason. For other modules $P$ the question goes on. For some it has a short answer: over $\mathbb{Q}$ nothing is ever lost, as one of the problems shows. And over the integers the elements of $C$ that $n$ kills, among whom we found the culprits, are the first of a family of groups that measure what tensor products lose. They are called *Tor*, after torsion, an old word for elements of finite order.

:::write whole-proof proof | The missing hours, from memory
Let $m, n \ge 1$. Let $A = m\mathbb{Z}$. Prove without a formula for the kernel: an element $a$ of $A$ is $n$ times an integer but not $n$ times an element of $A$ if and only if $a = nk$ for an integer $k$ that $m$ does not divide, and for which $m$ divides $nk$. Then count the hours $x$ on the clock with $n$ hours for which $mx$ is $0$.
+++ hint
With $d = \gcd(m, n)$, when does $n$ divide $mx$?
+++
If $a = nk$ lies in $A$, then $m$ divides $nk$. And $a$ is $n$ times an element of $A$ exactly if $m$ divides $k$, since $k$ is determined by $a$. This is the first claim.

For the count let $d = \gcd(m, n)$, $m = dm'$ and $n = dn'$. Then $n$ divides $mx$ exactly if $n'$ divides $m'x$, and since $m'$ and $n'$ have no common factor larger than $1$, exactly if $n'$ divides $x$. On the clock with $n = dn'$ hours these are the $d$ hours $0, n', 2n', \dots, (d - 1)n'$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Tensor products keep surjective maps, quotients and direct sums. So one can calculate them from generators and relations.
- They need not keep injective maps. In a larger module more may be set equal.
- That a sum of products is $0$ is shown by calculating. That it is not $0$ is shown by a map.
- To find what a submodule loses modulo $r$, look in the quotient for elements that $r$ kills.
- Such an element is innocent if its class contains an element that $r$ kills already.
:::

## Problems

:::write blame proof | Find who is to blame
(a) Let $A$ in $\mathbb{Z}^2$ be the subgroup of all multiples of $(2, 4)$. For which $n \ge 1$ is $A/nA \to \mathbb{Z}^2/n\mathbb{Z}^2$ injective? Name the elements that are lost for the other $n$.

(b) The same for the multiples of $(2, 3)$.

(c) Let $B = \mathbb{Z}/4$, $A = \{0, 2\}$ and $n = 2$. Is something lost?

(d) Let $A$ be a subgroup of an abelian group $B$ such that $A/nA \to B/nB$ is injective for every $n \ge 1$. Must every element of $B/A$ except $0$ have infinite order?
+++ hint
In (a) the point $(1, 2)$ is not in $A$.
+++ hint
In (d) put a clock with two hours beside the integers.
+++
(a) For the odd $n$. Suppose that $n$ kills the class of $(x, y)$ in $\mathbb{Z}^2/A$, that is, $n(x, y) = k(2, 4)$ for an integer $k$. Then $y = 2x$ and $nx = 2k$. If $n$ is odd, $x$ is even, so $(x, y) = \frac x2(2, 4)$ lies in $A$, and nothing is lost. If $n$ is even, $(1, 2)$ is a culprit, and up to elements of $A$ the only one. So exactly one class other than $0$ is lost, that of $n(1, 2) = \frac n2(2, 4)$.

(b) For all $n$. If $n(x, y) = k(2, 3)$, then $n$ divides $2k$ and $3k$, so it divides $k = 3k - 2k$. So $(x, y)$ is a multiple of $(2, 3)$, and $n$ kills only $0$ in the quotient.

(c) Yes. $2A = 0$, so $A/2A$ has two elements, and $2$ goes to $0$ in $B/2B$, because $2 = 2 \cdot 1$. The culprit is the class of $1$. It contains $1$ and $3$, and neither is killed by $2$.

(d) No. Let $B$ consist of all pairs from $\mathbb{Z}$ and $\mathbb{Z}/2$, and let $A$ consist of the pairs $(a, 0)$. If $(a, 0) = n(x, y)$, then $(a, 0) = n(x, 0)$ too. So nothing is ever lost. But the quotient is $\mathbb{Z}/2$. The class of $(0, 1)$ has order $2$, and it is innocent, since $2(0, 1) = 0$.
:::

:::write rationals proof | Where nothing is lost
Let $A$ be a subgroup of an abelian group $B$. Show that $\mathbb{Q} \otimes A \to \mathbb{Q} \otimes B$ is injective. You may use that $1 \otimes b = 0$ in $\mathbb{Q} \otimes B$ only if $kb = 0$ for some integer $k \ne 0$.
+++ hint
Write a sum of products with one common denominator.
+++
Let $z = q_1 \otimes a_1 + \dots + q_l \otimes a_l$ be an element of $\mathbb{Q} \otimes A$. Let $s \ge 1$ be a common denominator, $q_i = \frac{p_i}s$. Then $z = \frac1s \otimes a$ with $a = p_1a_1 + \dots + p_la_l$, because integers may cross.

Suppose that $z$ goes to $0$ in $\mathbb{Q} \otimes B$. Then $1 \otimes a = s(\frac1s \otimes a) = 0$ there, so $ka = 0$ for some integer $k \ne 0$. This is a statement about $a$, and it does not matter whether we read it in $A$ or in $B$. In $\mathbb{Q} \otimes A$ it gives $z = \frac1{sk} \otimes ka = 0$.
:::

:::write two-factors proof | Two clocks, one tensor product
Let $m, n \ge 1$ and $d = \gcd(m, n)$. Show that $\mathbb{Z}/m \otimes \mathbb{Z}/n \cong \mathbb{Z}/d$. Then show that $\mathbb{Z}/m \otimes M$ and $M$ have the same number of elements if $M$ is a finite abelian group that $m$ kills, and that for a finite $M$ the number of elements of $\mathbb{Z}/m \otimes M$ equals the number of elements of $M$ that $m$ kills.
+++ hint
$\mathbb{Z}/m \otimes M$ is $M/mM$. Compare the kernel and the image of the multiplication by $m$ on $M$.
+++
$\mathbb{Z}/m \otimes \mathbb{Z}/n$ is $\mathbb{Z}/n$ modulo the multiples of $m$, so it is $\mathbb{Z}$ modulo all sums of multiples of $m$ and of $n$. These sums are the multiples of $d$.

If $m$ kills $M$, then $mM = 0$ and $\mathbb{Z}/m \otimes M \cong M$.

For a finite $M$ let $M[m]$ be the kernel of the multiplication by $m$ on $M$, and $mM$ its image. Each element of the image comes from $|M[m]|$ elements, so $|M| = |M[m]| \cdot |mM|$. And $|M| = |M/mM| \cdot |mM|$. So $|M/mM| = |M[m]|$. (The two groups have the same size, but $\mathbb{Z}/m \otimes M$ is not made of the elements that $m$ kills. For $M = \mathbb{Z}$, which is not finite, the first has $m$ elements and the second has one.)
:::
