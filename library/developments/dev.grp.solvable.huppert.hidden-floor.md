---
id: dev.grp.solvable.huppert.hidden-floor
title: What do the maximal subgroups betray of the layers?
status: draft
commission: the reading "what-maximal-subgroups-know" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.huppert.hidden-floor/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

The maximal subgroups of $S_4$ have the indices $2$, $3$ and $4$. Those of $A_5$ have the indices $5$, $6$ and $10$. Now you hear of a finite group $G \ne \{e\}$, and you are told only one thing: *the index of every maximal subgroup is a prime.* Nothing is said about normal subgroups, or whether the group is solvable.

:::write guess line
What would you try to show first? Think of the largest prime $p$ that divides the number of elements, and of the Sylow subgroups for it.
:::

[In a supersolvable group](/read/dev.grp.solvable.supersolvable.every-divisor) all these indices are primes. *Do they betray that the group is supersolvable?* It would be enough to look at the subgroups directly below $G$, and one would know that all its *layers* have prime order. These are the quotients of neighbours in a chain of normal subgroups of $G$ into which no further one fits.

## The largest prime

Let $P$ be a Sylow subgroup for the largest prime $p$. Its conjugates are all Sylow subgroups for $p$. [Their number is the index of the normaliser $N_G(P)$, and it is $1$ more than a multiple of $p$.](/read/dev.grp.sylow.conjugacy.conjugate-and-counted)

:::pause
Suppose that $P$ is not normal. Then $N_G(P)$ lies in a maximal subgroup $M$. Its index $q$ is a prime. Count the Sylow subgroups of $G$ and of $M$ modulo $p$. What is wrong?
+++
$P$ is also a Sylow subgroup of $M$, and its normaliser in $M$ is the same, $N_G(P)$. So the index of $N_G(P)$ in $M$ and the index in $G$ are both $1$ more than a multiple of $p$. The second is $q$ times the first. So modulo $p$ we get $1 = q \cdot 1$. Hence $q$ is $1$ more than a multiple of $p$, and so $q > p$. But $q$ divides $|G|$, and $p$ was the largest prime.
:::

So $P$ is normal. The maximal subgroups of $G/P$ come from maximal subgroups of $G$ and have the same index. So $G/P$ has the same property, and one can go on with the next prime. The group $P$ is solvable, as its order is a power of a prime. If $G/P$ is solvable, then $G$ is.

:::atom x.grp.solvable.supersolvable-groups.14 | The first two gifts
Let $G \ne \{e\}$ be a finite group in which every maximal subgroup has prime index. Then the Sylow subgroup for the largest prime is normal, and $G$ is solvable.
:::

*This was cheap.* From now on one can use everything about solvable groups.

## What a smallest counterexample looks like

Suppose that some group of this kind is not supersolvable, and take one, $G$, with the fewest elements.

:::pause
Let $N \ne \{e\}$ be a normal subgroup of $G$. Why is $G/N$ supersolvable? And why can $G$ not have two different minimal normal subgroups?
+++
The maximal subgroups of $G/N$ have prime index too, and $G/N$ is smaller. So it is no counterexample.

Let $N_1$ and $N_2$ be two of them. $N_1 \cap N_2$ is normal and smaller than one of them, so it is $\{e\}$. Send $g$ to the pair $(gN_1, gN_2)$. This is a homomorphism to $G/N_1 \times G/N_2$, and only $e$ goes to the neutral element. So $G$ is a copy of a subgroup of a supersolvable group, and it is supersolvable itself. This is not so.
:::

So there is exactly one minimal normal subgroup $N$. It is [a vector space over the field with some prime number of elements](/read/dev.grp.solvable.maximal.friends-and-layers). As $P$ is normal and not $\{e\}$, it contains $N$. So the prime is $p$.

:::pause
Why is $|N|$ not a prime? And what follows from this for the maximal subgroups of $G$?
+++
If $|N|$ were a prime, $N$ would be a cyclic normal subgroup with supersolvable quotient. Then $G$ would be supersolvable.

If a maximal subgroup $M$ does not contain $N$, its index is $|N|$. This is not a prime. So every maximal subgroup contains $N$.
:::

If some $M$ missed $N$, one would be done. But all of them contain it. *So $N$ is a [hidden floor][^floor]. There is no maximal subgroup whose index must be $|N|$.*

[^floor]: ![floor]
  Above the floor $N$ all layers have prime order. The group $Q$ acts from the side.

Can such a floor exist at all? Yes. In the quaternion group $\{1, -1\}$ lies in all maximal subgroups. There the floor is small. Now take the pairs of numbers modulo $4$, and the map $A(x, y) = (-y, x - y)$ with $A^3 = 1$. The maps $v \mapsto A^kv + w$ form a group with $16 \cdot 3 = 48$ elements.

:::write floor-example line
The pairs $v$ with $2v = 0$ form a normal subgroup $N$ with four elements. Every maximal subgroup contains it, [as one can show][^contains], so $N$ is hidden. But this group is not a counterexample. Which other layer has four elements, and which maximal subgroups see it?
:::

The layer above consists of the translations modulo those in $N$. [It has four elements too, and $A$ turns its three lines round in the same way.][^double] As $N$ lies in all maximal subgroups, one may divide by it. $G/N$ acts on the four classes of pairs modulo $2$: each of the three translations in $T/N$ other than the identity, where $T$ is the group of all translations, exchanges them in two pairs, and $A$ fixes one class and turns the other three round. So $G/N$ is a copy of $A_4$. Its maximal subgroups are $V$, with the index $3$, and the four that fix a class, with the index $4$. These four miss the layer. So here the layer above betrays the hidden one. *This is the idea of the proof:* what acts on the hidden floor is known from the upper floors.

[^double]: The map $v \mapsto 2v$ carries this layer to $N$, and it respects $A$.

[^contains]: Let $T$ be the group of all translations, so $N = 2T$. The map $A$ turns the three elements of $N$ that are not $0$ round, so $N$ is minimal. If a maximal subgroup $M$ did not contain $N$, then $G = MN$, and each $t$ in $T$ would be a sum of an element of $M \cap T$ and one of $N$. Then $2t$ would lie in $M$, for the elements of $N$ go to $0$ if one doubles them. So $N = 2T$ would lie in $M$ after all. And $N$ is the only minimal normal subgroup. For a normal subgroup $L \ne \{e\}$ contains a translation $t \ne 0$: if $g$ in $L$ is no translation, take $gsg^{-1}s^{-1}$ for a translation $s$ that $A$ does not fix. And $t$ or $2t$ is an element of $N$ that is not $0$.

## A map that moves only within the cosets

Let $Q$ be [a complement of $P$ in $G$](/read/dev.grp.solvable.hall.several-primes). So $G = PQ$, and $p$ does not divide $|Q|$. By conjugating, $Q$ acts on $P$, on $N$ and on the floors between them. When does an element of $Q$ do nothing on $P/N$?

Since $G/N$ is supersolvable, there is a chain $N = P_0 \subset P_1 \subset \cdots \subset P_k = P$ of normal subgroups of $G$, whose [layers have $p$ elements][^refine]. On such a layer an element of $Q$ acts as $x \mapsto x^c$ with a number $c$ that is not a multiple of $p$.

[^refine]: Refine the chain $G \supseteq P \supseteq N$ by normal subgroups of $G$. As $G/N$ is supersolvable, all layers above $N$ get prime order.

:::pause
What do $aba^{-1}b^{-1}$ and $a^{p-1}$, with $a$ and $b$ in $Q$, do on each of these layers?
+++
Nothing. The maps $x \mapsto x^c$ commute with each other. And [$c^{p-1}$ is $1$ modulo $p$](/read/dev.grp.cosets.fermat-euler.what-powers-do).
:::

So these elements do nothing on each single layer. *Do they then do nothing on $P/N$?* A map can move an element within its coset without moving the coset. For instance $(x, y) \mapsto (x + y, y)$ on the pairs modulo $p$ does nothing on the line $y = 0$ and nothing on the cosets of this line. But if one repeats it, it moves on and on, and only after $p$ steps it is back.

:::pause
Let $a$ be an automorphism of a group $H$ with a subgroup $K$, let $a(z) = z$ for all $z$ in $K$, and let $a(x) = xz$ with $z$ in $K$. What is $a^m(x)$? What follows if $a^m = 1$, where $m$ has no common factor with $|H|$?
+++
$a(xz) = a(x)a(z) = xz \cdot z = xz^2$. Going on, $a^m(x) = xz^m$. If this is $x$, then $z^m = e$. The order of $z$ divides $m$ and $|H|$, so it is $1$. So $z = e$ and $a(x) = x$.
:::

One uses this from the bottom to the top, floor by floor.

:::atom grp.nilpotent.stability-group-coprime | It cannot move at all
Let $\{e\} = H_0 \subseteq H_1 \subseteq \cdots \subseteq H_k = H$ be subgroups of a finite group $H$, and let $a$ be an automorphism of $H$ that carries each coset of $H_{i-1}$ in $H_i$ to itself, for each $i$. If the order of $a$ has no common factor with $|H|$, then $a$ is the identity.
:::

As $p$ does not divide $|Q|$, the elements $aba^{-1}b^{-1}$ and $a^{p-1}$ do nothing on $P/N$.

::drills maps

## Nothing acts only on the hidden floor

Let $X$ be the set of all elements of $Q$ that do nothing on $P/N$. We want to show $X = \{e\}$. Here one uses that $N$ is hidden.

$X$ is a normal subgroup of $Q$. For $g$ in $P$ and $x$ in $X$ the element $gxg^{-1}x^{-1}$ lies in $N$, so $gxg^{-1}$ lies in $NX$. So $NX$ is a normal subgroup of $G = PQ$.

:::pause
$NX$ is solvable, and $X$ is a Hall subgroup of it, for the primes different from $p$. [What does this say about $G$?][^frat] Now use that every maximal subgroup contains $N$.
+++
$G = NX \cdot N_G(X) = N \cdot N_G(X)$, because $X$ lies in its normaliser. If $N_G(X)$ were not $G$, it would lie in a maximal subgroup $M$. This contains $N$ too, so it would contain $N \cdot N_G(X) = G$. This is wrong. So $N_G(X) = G$, that is, $X$ is normal in $G$.
:::

[^frat]: [For a solvable normal subgroup $L$ and a Hall subgroup $X$ of it](/read/dev.grp.solvable.hall.several-primes) one has $G = L \cdot N_G(X)$.

So $X$ is normal in $G$. If $X$ were not $\{e\}$, it would contain a minimal normal subgroup of $G$. There is only $N$. But $p$ does not divide $|X|$. So $X = \{e\}$.

*Hence $aba^{-1}b^{-1} = e$ and $a^{p-1} = e$ for all $a, b$ in $Q$.* We have learned something about $Q$ itself, and so also about how it acts on $N$.

## A direction that all maps keep

Now look at $N$, a vector space over the field $K$ with $p$ elements. The elements of $Q$ act on it as linear maps that commute and satisfy $\alpha^{p-1} = 1$. We look for a line that all of them carry to itself.

For one map there is a simple way. In $K$ the numbers $1, 2, \dots, p - 1$ all satisfy $c^{p-1} = 1$. So

$$\alpha^{p-1} - 1 = (\alpha - 1) \cdots (\alpha - (p-1)) .$$

:::pause
Take any $v \ne 0$ in $N$ and apply $\alpha - 1$, then $\alpha - 2$, and so on. Why do you find a vector $w \ne 0$ with $\alpha w = cw$ for a number $c$?
+++
In the end one gets $(\alpha^{p-1} - 1)v = 0$. So at some step the result becomes $0$ for the first time. Let $w$ be the vector just before this step. It is not $0$, and it may be $v$ itself. The next step gives $(\alpha - c)w = 0$, so $\alpha w = cw$.
:::

Such a $w \ne 0$ is called an *eigenvector* of $\alpha$.

::live grp-solvable/direction

For several maps let $W$ be the set of all $w$ in $N$ with $\alpha w = cw$. It is a subspace, and it is not $0$. If $\beta$ commutes with $\alpha$, then $\alpha\beta w = \beta\alpha w = c\beta w$. So $\beta$ carries $W$ to itself. *Now look in $W$ for a direction of $\beta$, and so on.* There are only finitely many elements in $Q$. In the end there is a $w \ne 0$ that every element of $Q$ carries to a multiple of itself.

:::pause
And $P$? It acts on $N$ too, by conjugating. Show that $P$ [does nothing on $N$][^centre]. Then finish the proof.
+++
The elements of $N$ that commute with all of $P$ form a subgroup. It is normal in $G$, because $N$ and $P$ are. It is not $\{e\}$. As $N$ is minimal, it is $N$.

So the line of the multiples of $w$ is carried to itself by $Q$, and $P$ does not move it at all. So it is normal in $G = PQ$. As $N$ is minimal, $N$ is this line, and $|N| = p$. But $|N|$ was not a prime. So there is no counterexample.
:::

[^centre]: *Use this:* $P$ divides $N$ into classes of conjugate elements, whose sizes are powers of $p$. As $|N|$ is a multiple of $p$, the number of classes with one element is too. And $\{e\}$ is one of them.

:::atom grp.solvable.huppert-converse | Huppert's theorem
A finite group is supersolvable if and only if each of its maximal subgroups has prime index.
:::

Bertram Huppert [proved it in $1954$][^older]. That the maps commute would not be enough. In $A_4$ the group with three elements acts on $V$, and all its maps commute, but no line stays. There $p = 2$, and $\alpha^{p-1} = 1$ fails.

[^older]: The usual proof goes through the largest normal subgroup that is a product of Sylow subgroups normal in it, the *Fitting subgroup*.

::drills index

## The intersection of all maximal subgroups

The hidden floor lay in all maximal subgroups. The intersection of all maximal subgroups of a finite group $G$ is called the [*Frattini subgroup*](/atom/grp.nilpotent.frattini-subgroup-definition) $\Phi(G)$. It is normal, since conjugating permutes the maximal subgroups.

:::atom grp.layers.modulo-frattini | What is hidden does no harm
Let $G$ be a finite group. If $G/\Phi(G)$ is supersolvable, then $G$ is supersolvable.
:::

:::write whole-proof proof | Three lines
Prove this with Huppert's theorem. You need both directions.
+++ hint
Compare the maximal subgroups of $G$ with those of $G/\Phi(G)$.
+++
Let $M$ be a maximal subgroup of $G$. It contains $\Phi(G)$, so $M/\Phi(G)$ is a maximal subgroup of $G/\Phi(G)$ with the same index. As $G/\Phi(G)$ is supersolvable, this index is a prime. So every maximal subgroup of $G$ has prime index, and by the other direction $G$ is supersolvable.
:::

:::recall guess
This was what you would have tried first:
:::

The first step was to count the Sylow subgroups for the largest prime. That $G$ is solvable was nowhere among the assumptions, and it came out on the way. What remained was a single layer.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A finite group is supersolvable exactly if all its maximal subgroups have prime index.
- Counting Sylow subgroups modulo the largest prime shows that this one is normal. So the group is solvable for free.
- In a smallest counterexample there is one minimal normal subgroup, and it is hidden in all maximal subgroups.
- Let $a$ be an automorphism of a finite group $H$ whose order has no common factor with $|H|$. If $a$ moves elements only within the cosets of a chain of subgroups from $\{e\}$ to $H$, it is the identity.
- Finitely many commuting linear maps with $\alpha^{p-1} = 1$ of a space $\ne 0$ over the field with $p$ elements have a common direction. One finds it by applying $\alpha - 1, \alpha - 2, \dots$
:::

## Problems

::problem x.grp.solvable.supersolvable-groups.12

:::write flag proof | A chain that all of them keep
Let $V$ be a vector space of dimension $d$ over the field with $p$ elements, and let $Q$ be a finite set of linear maps of $V$ that commute with each other and satisfy $\alpha^{p-1} = 1$. Show that there are subspaces $0 = V_0 \subset V_1 \subset \cdots \subset V_d = V$ with $\dim V_i = i$ that every map in $Q$ carries to itself.
+++ hint
Find $V_1$, and then look at $V/V_1$.
+++
Use induction on $d$. For $d = 0$ there is nothing to show. Let $d \ge 1$. The maps in $Q$ have a common direction, that is, a $w \ne 0$ that each of them carries to a multiple of itself. Let $V_1$ be the line of the multiples of $w$. Each $\alpha$ in $Q$ is invertible, as $\alpha^{p-1} = 1$, so it carries $V_1$ onto itself. Hence it gives a linear map of $V/V_1$. These maps commute with each other, and their powers with the exponent $p - 1$ are $1$. By induction there is a chain of subspaces in $V/V_1$ with the dimensions $0, 1, \dots, d - 1$. They have the form $V_i/V_1$ with subspaces $V_i$ of $V$ of the dimensions $1, \dots, d$. All maps in $Q$ carry $V_i$ to itself. Together with $V_0 = 0$ this is the chain.
:::

::problem x.grp.solvable.mixed-sheet.16
