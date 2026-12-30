---
id: dev.mod.glue.towers.three-layers
title: If the lower two of three layers are stuck together, and the upper two, can all three be built?
status: draft
commission: the reading "when-does-tower-stop-growing" of the inquiry "extensions-modules" in docs/proposals/levels/designs/extensions-modules.yaml
mathematics: dev.mod.glue.towers.three-layers/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take three layers with two elements each. Stick the lower two together, so that they become a clock with four hours. Stick the upper two together in the same way. What stands there is a clock with eight hours: the multiples of $4$ are the lowest layer, the multiples of $2$ are the lower two layers, and [modulo $4$ one sees the upper two][^tower].

[^tower]: ![tower]
  Three layers of $\mathbb Z/8$. The lower bracket is the submodule $\{0,2,4,6\}$. The upper bracket is what one sees modulo $\{0,4\}$.

Now build under a rule: *four times anything is $0$.* The lower two layers obey it, for they are a clock with four hours. So do the upper two.

:::write guess line
Can you build three layers under this rule, in which each two neighbours are stuck together as before? Guess, and try to say why.
:::

## Follow one element

Let $E$ be such a building, and let $e$ be an element over the top, one that is not $0$ in the top layer.

:::pause
Look at the upper two layers alone. What do you know about $2e$ there? Then look at the lower two layers. What do you know about $4e$?
+++
In a clock with four hours, twice an odd hour is $2$, and this is not $0$. So $2e$ lies in the lower two layers, but not in the lowest one. Now the lower two layers are a clock with four hours as well, and $2e$ is one of its odd hours. So $4e$ is the hour $2$ there, and not $0$.
:::

:::recall guess
So it is impossible under the rule. *Each single joint obeys the rule, and both together break it.* The rule is not broken at one place. One sees it only if one follows an element through all three layers.
:::

:::pause no
"The group $\mathbb Z/2\oplus\mathbb Z/2\oplus\mathbb Z/2$ has three layers with two elements each, and four times anything is $0$ in it. So there is a building under the rule." Is this right?
+++
No. It has the right layers and obeys the rule, but the neighbours do not stick as they should. The lower two layers would be $\mathbb Z/2\oplus\mathbb Z/2$, side by side, and not a clock with four hours. *The question is not how large the layers are, but how they are stuck together.*
:::

::live mod-glue/tower

Say the question in general. Given are three modules $A$, $B$, $C$, a module $X$ in which $B$ stands on $A$, and a module $Y$ in which $C$ stands on $B$. So

$$\begin{aligned}0&\to A\to X\to B\to0 ,\\ 0&\to B\to Y\to C\to0 .\end{aligned}$$

A *tower* for them is a module $E$ with $X$ inside, such that $C$ stands on $X$, and such that one sees the extension $Y$ if one divides by $A$. When is there one?

It is tempting to begin with $Y$ and to push something under it. Begin with $E$ instead. It is an extension of $C$, and at its bottom lies all of $X$. If one divides by $A$, this [changes the bottom](/read/dev.mod.glue.sum.where-did-they-go) along $q:X\to B$. So we ask:

*Which extensions of $C$ by $B$ come from an extension of $C$ by $X$?*

::drills towers

## The relations have to climb

Describe $C$ by generators and relations, $C=P/K$, where $P$ has a basis. Then $Y$ is described by [what the relations become](/read/dev.mod.glue.one-rule.sixfold-is-two), a linear map $u:K\to B$. An extension of $C$ by $X$ is described by a linear map $\hat u:K\to X$. If one divides by $A$, it becomes $q\hat u$.

:::pause
So when is there a tower? Take care: $q\hat u$ and $u$ need not be equal, they only have to give equivalent extensions.
+++
The difference $q\hat u-u$ has to be the restriction of some linear map $v:P\to B$. As $P$ has a basis, $v$ can be lifted to $\hat v:P\to X$. Take $\hat u-\hat v|_K$ in place of $\hat u$. This gives an equivalent extension by $X$, and now $q\hat u=u$. *So there is a tower exactly if $u:K\to B$ can be lifted to $X$.*
:::

This is a surprise. The question on three layers has become a question on one map, and [we know what stops a map from being lifted](/read/dev.mod.glue.six.spiral-staircase). It is an extension, this time one of $K$ by $A$. It consists of the pairs of an element of $X$ and a relation $k$ that lie over the same element of $B$.

*What stands in the way of a tower is an extension of the relations of $C$ by the lowest layer.*

:::pause
Work over the ring $\mathbb Z/4$, with $C=\mathbb Z/2$ and $X=Y=\mathbb Z/4$. What are $P$, $K$ and $u$? Why can $u$ not be lifted?
+++
$P=\mathbb Z/4$, and $K=\{0,2\}$. The map $u$ sends $2$ to $1\in B=\mathbb Z/2$. Twice the relation $2$ is $0$. So a lift would have to send $2$ to an element of $X=\mathbb Z/4$ that is odd and whose double is $0$. There is none.
:::

And over $\mathbb Z$? There $K=2\mathbb Z$, and this has a basis. The relation $2$ obeys no further relation, so one may send it to any odd element of $X$. *It is a relation between the relations that forbids the tower.*

:::atom mod.glue.towers | When can three layers be built?
Let $A\subseteq X$ with $X/A=B$, let $Y$ be an extension of $C$ by $B$, and let $C=P/K$, where $P$ has a basis. Let $Y$ be described by $u:K\to B$.

- A tower for $X$ and $Y$ exists exactly if $u$ can be lifted to a linear map $K\to X$. This is so exactly if a certain element of $\operatorname{Ext}(K,A)$ is $0$.
- If $K$ has a basis, there is always a tower. So over $\mathbb Z$, and over the polynomials in one variable over a field, every such tower with finitely generated $C$ can be built.
:::

The last sentence uses that over such rings [every submodule of $R^n$ has a basis](/atom/mod.pid.submodule-free).

::drills relations

## Relations between relations

The group $\operatorname{Ext}(K,A)$ gets its own name, for it speaks of $C$ and $A$. One writes

$$\operatorname{Ext}^2(C,A)=\operatorname{Ext}(K,A)$$

and $\operatorname{Ext}^1$ for the $\operatorname{Ext}$ that we had. To calculate it one needs the relations of $K$, that is, the relations between the relations. And so one may go on: generators, relations, relations between them, and so forth. Such a list of modules $P_0,P_1,P_2,\ldots$ with bases, each one mapped onto the relations of the one before,

$$\cdots\to P_2\to P_1\to P_0\to C\to0 ,$$

is called a [*resolution*](/atom/mod.homological.resolution) of $C$. One can read off $\operatorname{Ext}^n(C,A)$ at the $n$th place. *A linear map $P_n\to A$ is counted if its composition with $P_{n+1}\to P_n$ is $0$. It counts as $0$ if it is the composition of $P_n\to P_{n-1}$ with some linear map $P_{n-1}\to A$.*

:::pause
Check that for $n=1$ this is $\operatorname{Ext}(C,A)$.
+++
The image of $P_1\to P_0$ is $K$, and $P_1$ modulo the image of $P_2$ is $K$ as well. So the maps $P_1\to A$ that become $0$ on $P_2$ are the maps $K\to A$. Those that come from $P_0$ are the restrictions of maps $P_0\to A$ to $K$. The quotient is $\operatorname{Ext}(C,A)$.
:::

That another resolution gives the same groups, up to isomorphism, is [a theorem on resolutions](/atom/mod.homological.lifting). Its proof is not told here.

Over $\mathbb Z/4$ something remarkable happens. The relations of $C=\mathbb Z/2$ are $\{0,2\}$, and this is again a copy of $\mathbb Z/2$. So its relations are the same once more, and [the list never ends][^ladder]:

$$\cdots\xrightarrow{2}\mathbb Z/4\xrightarrow{2}\mathbb Z/4\xrightarrow{2}\mathbb Z/4\to\mathbb Z/2\to0 .$$

[^ladder]: ![ladder]
  Each step doubles. What is killed at one place, $\{0,2\}$, is what arrives from the place before.

:::pause
Calculate $\operatorname{Ext}^n(\mathbb Z/2,\mathbb Z/2)$ over $\mathbb Z/4$ for all $n\ge0$.
+++
There are two linear maps $\mathbb Z/4\to\mathbb Z/2$, namely $0$ and the reduction. Composed with the doubling each becomes $0$. So every map is counted, and only the map $0$ counts as $0$. Each of the groups has two elements.
:::

:::pause no
"The ring $\mathbb Z/4$ and the module $\mathbb Z/2$ are finite. So there are only finitely many relations between relations, and sooner or later one can choose a resolution that ends." Is this right?
+++
No. If there were a resolution that ends, with $P_n=0$ from some place on, then $\operatorname{Ext}^n(\mathbb Z/2,\mathbb Z/2)$ would be $0$ from there on. But it has two elements for every $n$, and it does not depend on the resolution. *A finite thing may need an endless description.*
:::

Over $\mathbb Z$ it always ends after one step, since the relations have a basis. There $\operatorname{Ext}^2=0$, and this is once more the reason why all towers can be built.

## One long sequence

The [sequence with six terms](/read/dev.mod.glue.six.spiral-staircase) began with maps and went on with extensions. Now it goes on without end.

:::atom mod.homological.long | The long sequence
Let $A$ be a submodule of $X$ and $B=X/A$. For every module $C$ over the same commutative ring there is an exact sequence
$$\begin{aligned}\cdots&\to\operatorname{Ext}^1(C,X)\to\operatorname{Ext}^1(C,B)\\ &\xrightarrow{\ \delta\ }\operatorname{Ext}^2(C,A)\to\operatorname{Ext}^2(C,X)\\ &\to\operatorname{Ext}^2(C,B)\xrightarrow{\ \delta\ }\operatorname{Ext}^3(C,A)\to\cdots\end{aligned}$$
It begins with $0\to\operatorname{Hom}(C,A)$.
:::

There the theorem on towers takes one line. *A tower is a preimage of $Y$ in $\operatorname{Ext}^1(C,X)$, and it exists exactly if $\delta(Y)=0$.*

:::write long-step proof | One step of the long sequence
Prove that the sequence is exact at $\operatorname{Ext}^2(C,A)$ and at $\operatorname{Ext}^2(C,X)$. Use $\operatorname{Ext}^2(C,A)=\operatorname{Ext}(K,A)$ and the sequence with six terms.
+++ hint
Write the six terms for the module $K$ in place of $C$.
+++ hint
$\operatorname{Ext}^1(C,B)$ is $\operatorname{Hom}(K,B)$ modulo the maps that extend to $P$. Where does $\delta$ send these?
+++
For the module $K$ the sequence with six terms contains the exact piece
$$\begin{aligned}\operatorname{Hom}(K,X)&\to\operatorname{Hom}(K,B)\xrightarrow{\delta_K}\operatorname{Ext}(K,A)\\ &\to\operatorname{Ext}(K,X)\to\operatorname{Ext}(K,B) .\end{aligned}$$
At $\operatorname{Ext}(K,X)=\operatorname{Ext}^2(C,X)$ this is already the claim.

A map $K\to B$ that extends to $P\to B$ can be lifted to $X$, because $P$ has a basis. So $\delta_K$ sends it to $0$. So $\delta_K$ gives a map on the quotient, $\delta:\operatorname{Ext}^1(C,B)\to\operatorname{Ext}^2(C,A)$, with the same image. This image is the kernel of $\operatorname{Ext}(K,A)\to\operatorname{Ext}(K,X)$. That is the claim at $\operatorname{Ext}^2(C,A)$.
:::

The next steps are the same, with the relations of $K$ in place of those of $C$. For [the tensor product](/read/dev.mod.glue.common.twenty-four) there is such a sequence too. It goes on to the left, with groups $\operatorname{Tor}_2,\operatorname{Tor}_3,\ldots$, and they too are symmetric.

::drills resolution

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the lower two layers and the upper two are given, there need not be a building with all three.
- It exists exactly if the map that describes the upper joint can be lifted from the relations of the top to the lower two layers.
- What stands in the way are relations between relations. Over $\mathbb Z$ there are none, and so all such towers with a finitely generated top exist.
- $\operatorname{Ext}^2$ of $C$ is $\operatorname{Ext}$ of the relations of $C$. Over $\mathbb Z/4$ the relations of $\mathbb Z/2$ are $\mathbb Z/2$ again, and the list never ends.
:::

## Problems

::problem x.mod.glue.three-layers

:::write many-layers proof | A tower with many layers
Let $E$ be an abelian group with subgroups $0=E_0\subset E_1\subset\cdots\subset E_n=E$, where each $E_i/E_{i-1}$ has two elements. Suppose that each two neighbours stick: $E_{i+1}/E_{i-1}\cong\mathbb Z/4$ for $1\le i\le n-1$.

1. Show that $E$ is cyclic with $2^n$ elements.
2. For which $n$ is there such a tower among the modules over $\mathbb Z/2^k$?
3. The group $\mathbb Z/4\oplus\mathbb Z/2$ also has three layers. Find all chains $E_1\subset E_2$ in it, and see which joints stick.
+++ hint
Take $e$ outside of $E_{n-1}$. Where does $2e$ lie, and where does it not lie?
+++ hint
For the third part, $E_2$ has four elements and is one of three subgroups.
+++
1. For $n=1$ this is clear, so let $n\ge2$. We show by induction that every $e\in E_i$ outside of $E_{i-1}$ has the order $2^i$. For $i=1$ this is clear. Let $i\ge2$ and let $e\in E_i$ lie outside of $E_{i-1}$. In $E_i/E_{i-2}\cong\mathbb Z/4$ its class lies outside of the only subgroup with two elements, so it is odd, and its double is not $0$. So $2e$ lies in $E_{i-1}$ and outside of $E_{i-2}$. By assumption $2e$ has the order $2^{i-1}$, so $e$ has the order $2^i$. For $i=n$ we find an element of order $2^n$, and $E$ has $2^n$ elements.

2. Exactly for $n\le k$. Over $\mathbb Z/2^k$ every element is killed by $2^k$. So $n\le k$ by the first part. And $\mathbb Z/2^n$ is a module over $\mathbb Z/2^k$ for $n\le k$, with the layers from the multiples of $2^{n-i}$.

3. The subgroups with four elements are $\langle(1,0)\rangle$, $\langle(1,1)\rangle$ and the group $V$ of all elements whose double is $0$. In each of the first two the only subgroup with two elements is $\langle(2,0)\rangle$. Then the lower joint sticks, and $E/\langle(2,0)\rangle\cong\mathbb Z/2\oplus\mathbb Z/2$, so the upper joint does not. For $E_2=V$ the lower joint does not stick. For $E_1=\langle(2,0)\rangle$ the upper one does not stick either. For $E_1=\langle(0,1)\rangle$ or $\langle(2,1)\rangle$ the quotient is generated by the class of $(1,0)$, whose double $(2,0)$ is not in $E_1$. So it is $\mathbb Z/4$, and the upper joint sticks. *Never do both stick*, as the first part says.
:::

:::write squarefree proof | Rules that never stand in the way
Over the ring $\mathbb Z/4$ a tower may be missing. For which $m\ge2$ does this not happen over $\mathbb Z/m$?

1. Let $m$ be a product of different primes. Show that every extension of $\mathbb Z/m$-modules splits. So all towers exist.
2. Let $m$ be divisible by the square of a prime $p$. Find three layers and two joints for which there is no tower.
+++ hint
For the first part one may multiply by $p$ and by $\frac mp$. Which of these numbers have no common factor?
+++ hint
For the second part look for a module over $\mathbb Z/m$ with the longest possible chain in which each element outside of the layer below is sent into the next layer by $p$.
+++
1. Let $E$ be an extension of $C$ by $A$. For each prime $p\mid m$ the numbers $p$ and $\frac mp$ are coprime. The greatest common divisor of all the numbers $\frac mp$ is $1$. So $1=\sum_pc_p\frac mp$ with whole numbers $c_p$, and it is enough to show that $\frac mp$ times the class of $E$ is $0$ for each $p$. Multiply by $\frac mp$ on top. What comes out splits if the map $c\mapsto\frac mpc$ from $C$ to $C$ can be lifted to $E$. In $E$ the submodule $\frac mpE$ is killed by $p$. So it is a vector space over $\mathbb Z/p$, and it is mapped onto $\frac mpC$. Between vector spaces there is a section $\frac mpC\to\frac mpE$, and it is linear over $\mathbb Z/m$. Its composition with $C\to\frac mpC$, $c\mapsto\frac mpc$, is the lift.

2. Let $p^a$ be the highest power of $p$ that divides $m$, so $a\ge2$. Put $A=\mathbb Z/p$, $B=\mathbb Z/p^{a-1}$, $C=\mathbb Z/p$ with $X=\mathbb Z/p^a$, where $B=X/p^{a-1}X$, and with $Y=\mathbb Z/p^a$, where $B=pY$. Both are modules over $\mathbb Z/m$. Let $E$ be a tower and $e\in E$ over a generator of $C$. In $E/A\cong Y$ the element $pe$ generates $B$. So in $X$ the element $pe$ lies over a generator of $X/p^{a-1}X$ and, as $a\ge2$, it generates $X$. So $pe$ has the order $p^a$, and $e$ has the order $p^{a+1}$. But $me=0$, and $p^{a+1}$ does not divide $m$.
:::
