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

Take three layers with two elements each. All groups on this page are commutative. If $H\subseteq G$ are two subgroups, the *layer* between them is the quotient $G/H$. Stick the lower two together, so that they become a clock with four hours. Stick the upper two together in the same way. What stands there is a clock with eight hours: the multiples of $4$ are the lowest layer, the multiples of $2$ are the lower two layers, and [modulo $4$ one sees the upper two][^tower].

[^tower]: ![tower]
  Three layers of $\mathbb Z/8$. In the top layer all odd numbers together are one element, and in the middle layer $2$ and $6$ are one. The other element of these layers is $0$. The lower bracket is the submodule $\{0,2,4,6\}$. The upper bracket is what one sees modulo $\{0,4\}$.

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

It is tempting to begin with $Y$ and to push something under it. Begin with $E$ instead. It is an extension of $C$, and at its bottom lies all of $X$. Divide by $A$. Then $E/A$ is an extension of $C$ by $X/A=B$, and it is to be $Y$. Let $q:X\to B$ be the projection. One says that [the bottom has been changed](/read/dev.mod.glue.sum.where-did-they-go) along $q$. So we ask:

*Which extensions of $C$ by $B$ come from an extension of $C$ by $X$?*

::drills towers

## The relations have to climb

Describe $C$ by generators and relations, $C=P/K$, where $P$ has a basis. Then $Y$ is described by [what the relations become](/read/dev.mod.glue.one-rule.sixfold-is-two), a linear map $u:K\to B$. An extension of $C$ by $X$ is described by a linear map $\hat u:K\to X$. If one divides by $A$, it becomes $q\hat u$.

:::pause
So when is there a tower? First suppose that $q\hat u=u$. Then take care: $q\hat u$ and $u$ need not be equal, they only have to give equivalent extensions.
+++
If $q\hat u=u$, then $\hat u$ is a lift of $u$. Conversely each lift of $u$ gives a tower.

Now let $q\hat u$ and $u$ only give equivalent extensions. Then they differ by a map that comes from all of $P$, so $q\hat u-u=v|_K$ with $v:P\to B$. As $P$ has a basis, $v$ has a lift $\hat v:P\to X$. Replace $\hat u$ by $\hat u-\hat v|_K$. This gives an equivalent extension by $X$, and now $q$ sends it exactly to $u$. *So there is a tower exactly if $u:K\to B$ can be lifted to $X$.*
:::

This is a surprise. The question on three layers has become a question on one map, and [we know what stops a map from being lifted](/read/dev.mod.glue.six.spiral-staircase). It is an extension, this time one of $K$ by $A$. It consists of the pairs of an element of $X$ and a relation $k$ that lie over the same element of $B$.

*What stands in the way of a tower is an extension of the relations of $C$ by the lowest layer.*

:::pause
Work over the ring $\mathbb Z/4$, with $C=\mathbb Z/2$ and $X=Y=\mathbb Z/4$. Describe $C$ by its one generator $1$, and lift it to $1\in Y$. What are $P$, $K$ and $u$? Why can $u$ not be lifted?
+++
$P=\mathbb Z/4$, and $K=\{0,2\}$. The generator goes to $1\in Y$. Its double is $2\in Y$, the element of $B$ that is not $0$. So $u$ sends the relation $2$ to $1\in B=\mathbb Z/2$. Twice the relation $2$ is $0$. So a lift would have to send $2$ to an element of $X=\mathbb Z/4$ that is odd and whose double is $0$. There is none.
:::

And over $\mathbb Z$? There the same generator gives $K=2\mathbb Z$, and this has a basis. The relation $2$ obeys no further relation, so one may send it to any odd element of $X$. *It is a relation between the relations that forbids the tower.*

:::atom mod.glue.towers | When can three layers be built?
Let $A\subseteq X$ with $X/A=B$, let $Y$ be an extension of $C$ by $B$, and let $C=P/K$, where $P$ has a basis. Let $Y$ be described by $u:K\to B$.

- A tower for $X$ and $Y$ exists exactly if $u$ can be lifted to a linear map $K\to X$. This is so exactly if a certain element of $\operatorname{Ext}(K,A)$ is $0$, namely the class of the pairs of an element of $X$ and a relation over the same element of $B$.
- If $K$ has a basis, there is always a tower. So over $\mathbb Z$, and over the polynomials in one variable over a field, every such tower with finitely generated $C$ can be built.
:::

The last sentence uses that over such rings [every submodule of $R^n$ has a basis](/atom/mod.pid.submodule-free).

::drills relations

## Relations between relations

The group $\operatorname{Ext}(K,A)$ gets its own name, for it speaks of $C$ and $A$. One writes

$$\operatorname{Ext}^2(C,A)=\operatorname{Ext}(K,A)$$

and $\operatorname{Ext}^1$ for the $\operatorname{Ext}$ that we had. To calculate it one needs the relations of $K$, that is, the relations between the relations. And so one may go on: generators, relations, relations between them, and so forth. Such a list of modules $P_0,P_1,P_2,\ldots$ with bases, each one mapped onto the relations of the one before,

$$\cdots\to P_2\to P_1\to P_0\to C\to0 ,$$

is called a [*resolution*](/atom/mod.homological.resolution) of $C$. One can read off $\operatorname{Ext}^n(C,A)$ at the $n$th place. It is again a quotient:

$$\begin{aligned}&\{\text{linear maps }P_n\to A\text{ that are }0\\ &\ \text{ on the image of }P_{n+1}\}\\ &\big/\,\{\text{those that come from }P_{n-1}\} .\end{aligned}$$

To come from $P_{n-1}$ means to be the composition of $P_n\to P_{n-1}$ with a linear map $P_{n-1}\to A$. For $n=0$ there is no $P_{-1}$, and nothing is divided out. What remains are the linear maps $C\to A$, so $\operatorname{Ext}^0(C,A)=\operatorname{Hom}(C,A)$.

:::pause
Check that for $n=1$ this is $\operatorname{Ext}(C,A)$.
+++
The image of $P_1\to P_0$ is $K$, and $P_1$ modulo the image of $P_2$ is $K$ as well. So the maps $P_1\to A$ that become $0$ on $P_2$ are the maps $K\to A$. Those that come from $P_0$ are the restrictions of maps $P_0\to A$ to $K$. The quotient is $\operatorname{Ext}(C,A)$. If one leaves out $P_0$, the list is a resolution of $K$. So for $n=2$ the same argument gives $\operatorname{Ext}(K,A)$, as it should.
:::

That another resolution gives the same groups, up to isomorphism, is [a theorem on resolutions](/atom/mod.homological.lifting). Its proof is not told here.

Over $\mathbb Z/4$ something remarkable happens. For the generator $1$ the relations of $C=\mathbb Z/2$ are $\{0,2\}$, and this is again a copy of $\mathbb Z/2$. So for its generator $2$ the relations are the same once more, and [the list never ends][^ladder]:

$$\cdots\xrightarrow{2}\mathbb Z/4\xrightarrow{2}\mathbb Z/4\xrightarrow{2}\mathbb Z/4\to\mathbb Z/2\to0 .$$

[^ladder]: ![ladder]
  Each step doubles. What is killed at one place, $\{0,2\}$, is what arrives from the place before.

:::pause
Calculate $\operatorname{Ext}^n(\mathbb Z/2,A)$ over $\mathbb Z/4$ for $n\ge1$, first for $A=\mathbb Z/2$ and then for $A=\mathbb Z/4$.
+++
There are two linear maps $\mathbb Z/4\to\mathbb Z/2$, namely $0$ and the reduction. Composed with the doubling each becomes $0$. So both are allowed, and only $0$ comes from the place before. Each of the groups has two elements.

A linear map $\mathbb Z/4\to\mathbb Z/4$ is a multiplication by some $a$, and composed with the doubling it is the multiplication by $2a$. This is $0$ for $a=0$ and $a=2$. And exactly these two come from the place before. So all these groups are $0$. *Under the rule $\mathbb Z/2$ never sticks on top of $\mathbb Z/4$. This is once more why there is no such building under the rule.*
:::

:::pause no
"The ring $\mathbb Z/4$ and the module $\mathbb Z/2$ are finite. So there are only finitely many relations between relations, and sooner or later one can choose a resolution that ends." Is this right?
+++
No. If there were a resolution that ends, with $P_n=0$ from some place on, then $\operatorname{Ext}^n(\mathbb Z/2,\mathbb Z/2)$ would be $0$ from there on. But it has two elements for every $n$, and it does not depend on the resolution. *A finite thing may need an endless description.*
:::

Over $\mathbb Z$ one can end after one step if $C$ is finitely generated. For then the relations have a basis, and one may choose this basis as the generators of $K$. So there $\operatorname{Ext}^2(C,A)=0$, and this is once more the reason why such towers can be built.

## One long sequence

The [sequence with six terms](/read/dev.mod.glue.six.spiral-staircase) began with maps and went on with extensions. Now it goes on without end.

:::atom mod.homological.long | The long sequence
Let $A$ be a submodule of $X$ and $B=X/A$. For every module $C$ over the same commutative ring there is an exact sequence
$$\begin{aligned}\cdots&\to\operatorname{Ext}^1(C,X)\to\operatorname{Ext}^1(C,B)\\ &\xrightarrow{\ \delta\ }\operatorname{Ext}^2(C,A)\to\operatorname{Ext}^2(C,X)\\ &\to\operatorname{Ext}^2(C,B)\xrightarrow{\ \delta\ }\operatorname{Ext}^3(C,A)\to\cdots\end{aligned}$$
It begins with $0\to\operatorname{Hom}(C,A)\to\operatorname{Hom}(C,X)\to\operatorname{Hom}(C,B)\to\operatorname{Ext}^1(C,A)$.
:::

In this sequence the theorem on towers takes one line. *A tower is a preimage of $Y$ in $\operatorname{Ext}^1(C,X)$, and it exists exactly if $\delta(Y)=0$.*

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

The next steps are the same, with the relations of $K$ in place of those of $C$. For [the tensor product](/read/dev.mod.glue.common.twenty-four) there is such a sequence too, and it goes on to the left.

::drills resolution

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the lower two layers and the upper two are given, there need not be a building with all three.
- It exists exactly if the map that describes the upper joint can be lifted from the relations of the top to the lower two layers.
- What stands in the way are relations between relations. If the top is a finitely generated module over $\mathbb Z$, one can choose generators of the relations that have none, and the tower exists.
- $\operatorname{Ext}^2$ of $C$ is $\operatorname{Ext}$ of the relations of $C$. Over $\mathbb Z/4$ the relations of $\mathbb Z/2$, for one generator, are $\mathbb Z/2$ again, and no resolution ends.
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

3. The subgroups with four elements are $\langle(1,0)\rangle$, $\langle(1,1)\rangle$ and the group $V$ of all elements whose double is $0$. In the first two $(2,0)$ is the only element of order $2$. So there are five chains.

| $E_2$ | $E_1$ | lower joint | upper joint |
|---|---|---|---|
| $\langle(1,0)\rangle$ | $\langle(2,0)\rangle$ | sticks | loose |
| $\langle(1,1)\rangle$ | $\langle(2,0)\rangle$ | sticks | loose |
| $V$ | $\langle(2,0)\rangle$ | loose | loose |
| $V$ | $\langle(0,1)\rangle$ | loose | sticks |
| $V$ | $\langle(2,1)\rangle$ | loose | sticks |

The lower joint sticks if $E_2$ is cyclic. For the upper one look at $E/E_1$. Modulo $(2,0)$ every double is $0$. Modulo $(0,1)$ or $(2,1)$ the double of $(1,0)$ is not $0$, so there the quotient is $\mathbb Z/4$. *Never do both stick*, as the first part says.
:::

:::write squarefree proof | Rules that never stand in the way
Over the ring $\mathbb Z/4$ a tower may be missing. For which $m\ge2$ does this not happen over $\mathbb Z/m$?

1. Let $m$ be a product of different primes. Show that every extension of $\mathbb Z/m$-modules splits. So all towers exist.
2. Let $m$ be divisible by the square of a prime $p$. Find three layers and two joints for which there is no tower.
+++ hint
For the first part take the numbers $\frac mp$, one for each prime $p\mid m$. What is their greatest common divisor? Use it to write each element as a sum of elements that are killed by one prime each.
+++ hint
For the second part begin with $m=p^2$ and repeat the example $X=Y=\mathbb Z/4$ with $p$ in place of $2$.
+++
1. The numbers $\frac mp$ have no common prime factor, for $p$ does not divide $\frac mp$. So $1=\sum_pc_p\frac mp$ with some $c_p\in\mathbb Z$, which may be negative. Let $E$ be a module over $\mathbb Z/m$, and let $E_p$ consist of the elements that $p$ kills. Each $e\in E$ is the sum of the $c_p\frac mpe$, and this summand lies in $E_p$, since $me=0$.

   There is only one way to write $e$ as a sum of elements $e_p\in E_p$. For let $\sum_pe_p=0$. Multiply by $\frac mq$. This kills all $e_p$ with $p\ne q$, so $\frac mqe_q=0$. Also $qe_q=0$. As $q$ and $\frac mq$ are coprime, $e_q=0$.

   Now let $A$ be a submodule of $E$. If $a\in A$, its parts $c_p\frac mpa$ lie in $A$ too, so they lie in $A_p=A\cap E_p$. Each $E_p$ is a vector space over $\mathbb Z/p$, and so $A_p$ has a complement $D_p$ in it. The sum of all $D_p$ is a complement of $A$ in $E$. So the extension splits.

2. Let $p^a$ be the highest power of $p$ that divides $m$, so $a\ge2$. Put $A=\mathbb Z/p$, $B=\mathbb Z/p^{a-1}$, $C=\mathbb Z/p$ with $X=\mathbb Z/p^a$, where $B=X/p^{a-1}X$, and with $Y=\mathbb Z/p^a$, where $B=pY$. Both are modules over $\mathbb Z/m$. Let $E$ be a tower and $e\in E$ over a generator of $C$. In $E/A\cong Y$ the element $pe$ generates $B$. So in $X$ the element $pe$ lies over a generator of $X/p^{a-1}X$ and, as $a\ge2$, it generates $X$. So $pe$ has the order $p^a$, and $e$ has the order $p^{a+1}$. But $me=0$, and $p^{a+1}$ does not divide $m$.
:::
