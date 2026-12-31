---
id: dev.grp.nilpotent.chains.eight-runs
title: What fixes every layer of a chain?
status: draft
commission: the reading "what-fixes-every-layer-chain" of the inquiry "nilpotent" in docs/proposals/levels/designs/nilpotent.yaml
mathematics: dev.grp.nilpotent.chains.eight-runs/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A machine changes a string of eight bits. To each bit it adds, modulo $2$, some of the old bits that stand *before* it. Which ones is fixed by the wiring. The first bit has nothing before it, so it never changes.

::live grp-nilpotent/wiring

Let the machine run again and again on its own result. Choose a wiring, as wild as you like, and count the runs until the first string is back.

:::write guess line
There are $2^{28}$ wirings, more than $268$ million. Is there a number of runs after which *every* string is back, for *every* wiring? If you believe so, write down such a number.
:::

## Eight runs

Think of the string as a column $v$ of eight numbers modulo $2$. The machine takes $v$ to $v + Nv$, where $N$ is a matrix with $8$ rows that has [entries only below the diagonal][^wiring].

[^wiring]: ![wiring]
  A filled square in row $i$ and column $j$ says that the old bit $j$ is added to bit $i$. As only earlier bits are added, there is nothing on the diagonal and above it.

:::pause
Let the machine run twice. What happens to $v$? And after four runs, and after eight? Remember that $2 = 0$.
+++
$(1 + N)^2 = 1 + 2N + N^2 = 1 + N^2$. The same rule with $N^2$ in place of $N$ gives $(1 + N)^4 = 1 + N^4$ and $(1 + N)^8 = 1 + N^8$.

An entry of $N^r$ in row $i$ and column $j$ can be different from $0$ only if one can go from $i$ to $j$ in $r$ steps, each time to a smaller number. So [it lies at least $r$ diagonals below the main one](/read/dev.lin.annihilate.nilpotent.hundredth-power). With eight rows this is impossible for $r = 8$, so $N^8 = 0$. So after eight runs every string is back.
:::

:::recall guess
This was your number:
:::

*So eight runs are always enough*, whatever the wiring is. And there are wirings for which $4$ are too few. For example let each bit add only the bit just before it. Then $N^4 \ne 0$. For any wiring [the number of runs is $1$, $2$, $4$ or $8$][^order].

[^order]: The number of runs after which everything is back for the first time divides $8$.

## Two machines in turn

Now take two machines $a$ and $b$ with different wirings and let them run in turn. This is again a machine of the same kind, for $(1 + M)(1 + N) = 1 + M + N + MN$, and $MN$ has entries only below the diagonal, too. So $a$ and $b$ together are back after eight double runs, although the result of a single double run may look quite mixed up.

Does the order matter? The commutator $[a, b] = aba^{-1}b^{-1}$ measures this. We know from [counting diagonals](/read/dev.grp.nilpotent.depths.first-diagonal) that it leaves the second bit alone too: only from the third bit on something may change. The next commutator with any machine leaves three bits alone, and so on. After seven rounds of commutators all eight bits are left alone.

*So all $2^{28}$ machines together form a nilpotent group of class at most $7$.* And [six rounds are not enough][^seven], so the class is $7$. What is the reason behind this? It should not depend on bits and matrices.

[^seven]: Let $t_i$ be the machine with a single wire, from bit $i$ to bit $i + 1$. One calculates that $[t_1, t_2]$ is the machine with the single wire from bit $1$ to bit $3$. The commutator of this machine with $t_3$ has the single wire from bit $1$ to bit $4$, and so on. After six rounds, with $t_7$, there is still the wire from bit $1$ to bit $8$.

## Layers

Look at the strings that begin with $k$ zeros. They form a subgroup $G_k$ of the group $G = G_0$ of all strings, with

$$G = G_0 \supset G_1 \supset \cdots \supset G_8 = \{0\} .$$

A machine takes each $G_k$ to itself. And for $k < 8$ it does more: *it moves each string of $G_k$ only by a string of $G_{k+1}$.* For if the first $k$ bits are zero, bit $k + 1$ gets nothing added. So on the layer $G_k/G_{k+1}$ the machine does nothing.

This makes sense in every group.

:::atom grp.nilpotent.stability-group-nilpotent | Symmetries that do nothing on each layer
Let $G = G_0 \supseteq G_1 \supseteq \cdots \supseteq G_n = \{e\}$ be a chain of normal subgroups of a group $G$ with $n \ge 1$. The automorphisms $a$ of $G$ with $a(x) \in xG_{k+1}$ for all $k < n$ and all $x \in G_k$ form a group. It is nilpotent of class at most $n - 1$.
:::

$G$ may be infinite and far from commutative. The group of these automorphisms is called the *stability group* of the chain. [That it is a group][^group] has to be shown first.

[^group]: This is [a step of its own](/atom/grp.nilpotent.stability-group-properties), because $G$ may be infinite. One needs that $a$ maps each $G_k$ *onto* itself. For $G_0$ this is so. Suppose it for $G_k$, and let $y \in G_{k+1}$. Then $y = a(x)$ for some $x \in G_k$. As $a(x) \in xG_{k+1}$, also $x \in G_{k+1}$. So $a$ maps $G_{k+1}$ onto itself, and also each coset of $G_{k+1}$ in $G_k$. This is also true for products and inverses of such automorphisms.

For $n = 1$ only the identity is possible, since $a(x) \in x\{e\}$. For $n = 2$ the theorem says that all these automorphisms commute with each other. Let us check this. The chain is $G \supseteq N \supseteq \{e\}$. So $a$ fixes every element of $N$, and $a(x) = xf(x)$ with $f(x) \in N$.

:::pause
Let $m \in N$. Calculate $a(mx)$ in two ways to find out whether $f(x)$ commutes with elements of $N$. Then compare $a(b(x))$ and $b(a(x))$, where $b(x) = xg(x)$.
+++
On the one hand $a(mx) = a(m)a(x) = mxf(x)$. On the other hand $mx = xm'$ with $m' = x^{-1}mx \in N$, so $a(mx) = a(x)a(m') = xf(x)m'$. And $mxf(x) = xm'f(x)$. So $m'f(x) = f(x)m'$. With $m$ also $m'$ runs through all of $N$. So $f(x)$ commutes with all of $N$.

$a(b(x)) = a(x)a(g(x)) = xf(x)g(x)$, since $a$ fixes $g(x) \in N$. In the same way $b(a(x)) = xg(x)f(x)$. As $f(x)$ and $g(x)$ lie in $N$ and commute, the two are equal.
:::

::drills machines

## The proof for any number of layers

Let $A$ be the stability group. One would like to form commutators of elements $x \in G$ with automorphisms $a \in A$. There is a group in which this can be done: the [semidirect product](/read/dev.grp.products.semidirect.conjugation-twist) of $G$ and $A$, in which $axa^{-1} = a(x)$. In it $[a, x] = a(x)x^{-1}$. *So "$a$ does nothing on the layers" simply says that $[A, G_k] \subseteq G_{k+1}$.* [All $G_k$ are normal in this larger group.][^norm]

[^norm]: They are normal in $G$, and each $a \in A$ carries $G_k$ onto itself, as we saw. And $a(x)x^{-1} = x(x^{-1}a(x))x^{-1}$ lies in $G_{k+1}$ exactly if $x^{-1}a(x)$ does.

Let $\gamma_1 = A$ and $\gamma_{j+1} = [\gamma_j, A]$ be the lower central series of $A$. We claim that an element of $\gamma_j$ moves each element of $G_k$ only by something that lies at least $j$ layers deeper:

$$[\gamma_j, G_k] \subseteq G_{k+j} .$$

(For $k + j > n$ let $G_{k+j} = \{e\}$.) If this is true, then for $j = n$ we get $[\gamma_n, G] = \{e\}$. So the elements of $\gamma_n$ move nothing at all, and an automorphism that moves nothing is the identity.

:::pause
The step from $j$ to $j + 1$ is about $[[\gamma_j, A], G_k]$. Use [the lemma on three subgroups](/read/dev.grp.nilpotent.depths.first-diagonal): if two of the ways to nest $\gamma_j, A, G_k$ lie in a normal subgroup, so does the third.
+++
The second way is $[[A, G_k], \gamma_j] \subseteq [G_{k+1}, \gamma_j] \subseteq G_{k+1+j}$, by the claim for $j$ and $k + 1$. The third is $[[G_k, \gamma_j], A] \subseteq [G_{k+j}, A] \subseteq G_{k+j+1}$. Both lie in the normal subgroup $G_{k+j+1}$. So $[[\gamma_j, A], G_k] = [\gamma_{j+1}, G_k]$ lies there too.
:::

*The same lemma that let depths add inside a group works here for symmetries.*

:::atom grp.nilpotent.false-series-preserving-is-nilpotent | Is it enough to keep the chain?
The automorphisms that carry each term of a chain of normal subgroups to itself form a nilpotent group.
:::

This is false. Take the pairs $(u, v)$ of numbers modulo $3$ and the chain with one step between, the pairs $(0, v)$. The maps $(u, v) \mapsto (pu, qu + rv)$ with $p, r \ne 0$ keep it. Among them are $(u, v) \mapsto (u, u + v)$, of order $3$, and $(u, v) \mapsto (u, -v)$, of order $2$, and [they do not commute][^three]. So the group is [not nilpotent](/read/dev.grp.nilpotent.finite.orders-that-multiply). *To keep the terms of a chain is not enough for being nilpotent. To do nothing on its layers is enough.*

[^three]: First the one and then the other gives $(u, -u - v)$. The other way round one gets $(u, u - v)$.

## Must it stay at rest?

Something that does nothing on any layer: is it not the identity? The machines show that it need not be. But there is a condition under which this is true. If $a$ moves $x$ by $z$, and does not move $z$, then after $k$ runs $x$ has become $xz^k$. To get back, $z^k$ has to be $e$.

:::atom grp.nilpotent.finite-chain-stability-prime-support | Only the primes of the group
Let $G$ be finite. Every prime that divides the number of elements of the stability group divides $|G|$. So an automorphism whose order has no common prime with $|G|$ and that does nothing on every layer is the identity.
:::

This is why the numbers of runs were powers of $2$: there are $2^8$ strings. A machine that does nothing on the layers and is back after three runs has never moved. In [the proof of Huppert's theorem](/read/dev.grp.solvable.huppert.hidden-floor) this was used floor by floor.

::drills rest

:::write whole-proof proof | Put together, with nothing in front of you
You may use the lemma on three subgroups. Let $G = G_0 \supseteq \cdots \supseteq G_n = \{e\}$ be a chain of normal subgroups with $n \ge 1$, and $A$ the group of the automorphisms that move each $x \in G_k$ only within $xG_{k+1}$, for all $k < n$. You may use that $A$ is a group and that its elements map each $G_k$ onto itself. Show that $A$ is nilpotent of class at most $n - 1$.
+++ hint
Work in the semidirect product of $G$ and $A$. How far does an element of $\gamma_j(A)$ move an element of $G_k$?
+++
In the semidirect product of $G$ and $A$ one has $[a, x] = a(x)x^{-1}$. So $[A, G_k] \subseteq G_{k+1}$, and all $G_k$ are normal there. Put $G_i = \{e\}$ for $i > n$. We show $[\gamma_j, G_k] \subseteq G_{k+j}$ for all $j \ge 1$ and $k \ge 0$ by induction on $j$, where $\gamma_j$ are the terms of the lower central series of $A$. For $j = 1$ this is known. Let it be true for $j$ and all $k$. Then
$$\begin{aligned} [[A, G_k], \gamma_j] &\subseteq [G_{k+1}, \gamma_j] \subseteq G_{k+j+1}, \\ [[G_k, \gamma_j], A] &\subseteq [G_{k+j}, A] \subseteq G_{k+j+1} . \end{aligned}$$
By the lemma $[\gamma_{j+1}, G_k] = [[\gamma_j, A], G_k] \subseteq G_{k+j+1}$.

For $j = n$ and $k = 0$ we get $[\gamma_n, G] = \{e\}$, so $a(x) = x$ for all $a \in \gamma_n$ and $x \in G$. So $\gamma_n = \{e\}$, and $A$ has class at most $n - 1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- All symmetries that do nothing on each layer of a normal chain with $n \ge 1$ steps form a nilpotent group of class at most $n - 1$. So nilpotent groups arise as groups of symmetries.
- An element of the $j$th term of the lower central series of this group moves each $x \in G_k$ only by an element of $G_{k+j}$, that is, at least $j$ layers deeper, or not at all.
- For two layers any two of them commute.
- It is not enough to keep the terms of the chain: such symmetries need not form a nilpotent group.
- If $G$ is finite, a symmetry that does nothing on every layer is the identity if its order has no common prime with $|G|$.
:::

*What comes next?* For the strings of bits one can take all possible chains with eight steps in which each term is smaller than the one before. [Each has its own group of machines, written in bits that fit the chain, and these groups are exactly the Sylow subgroups for the prime $2$](/read/dev.grp.sylow.flags.what-each-one-belongs-to) of the group of all invertible matrices with eight rows modulo $2$.

## Problems

:::write inner proof | Conjugating is an example
Let $G$ be nilpotent of class $c \ge 1$. Show that conjugating with an element of $G$ does nothing on every layer of the lower central series. What does the theorem say now?
+++
The chain is $G = \gamma_1 \supseteq \gamma_2 \supseteq \cdots \supseteq \gamma_{c+1} = \{e\}$, with $c$ steps. For $x \in \gamma_k$ and $g \in G$ one has $gxg^{-1} = [g, x]\,x$, and $[g, x] \in \gamma_{k+1}$. As $\gamma_{k+1}$ is normal, $gxg^{-1}$ lies in the coset $x\gamma_{k+1}$. So conjugating does nothing on the layers.

The maps of this form are a subgroup $H$ of the stability group $A$. By the theorem $A$ has class at most $c - 1$. As $\gamma_j(H) \subseteq \gamma_j(A)$ for all $j$, the same is true for $H$. And $H$ is isomorphic to $G/Z$, where $Z$ is the centre, because an element that conjugates like $e$ is one that commutes with everything. So $G/Z$ has class at most $c - 1$.

It is exactly $c - 1$. For $c = 1$ the group $G/Z$ is trivial. For $c \ge 2$ suppose that the class of $G/Z$ is smaller. Then $\gamma_{c-1}(G) \subseteq Z$, and so $\gamma_c(G) = \{e\}$. But $G$ has class $c$.
:::

::problem x.grp.nilpotent.stability-groups.14
