---
id: dev.grp.nilpotent.depths.first-diagonal
title: How fast do nested commutators sink?
status: draft
commission: the reading "what-commutators-commutators-obey" of the inquiry "nilpotent" in docs/proposals/levels/designs/nilpotent.yaml
mathematics: dev.grp.nilpotent.depths.first-diagonal/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take four matrices $a, b, c, d$ with four rows, with ones on the diagonal and zeros below it. Above the diagonal you may put any integers, negative ones too. Now form commutators, with $[a, b] = aba^{-1}b^{-1}$, in two ways. *In pairs*: first $[a, b]$ and $[c, d]$, then the commutator of these two. *One by one*: first $[a, b]$, then the commutator of this with $c$, then of that with $d$.

::live grp-nilpotent/depth

In pairs you always end with the identity matrix after two rounds. One by one it may take three rounds, and three are always enough.

:::write guess line
Now take matrices with *eight* rows. After how many rounds is one surely at the identity, first in pairs and then one by one? Write down two numbers.
:::

## Count the diagonals

Write a matrix of this kind as $1 + A$. The diagonals above the main one get the numbers $1, 2, 3, \dots$ We say that $1 + A$ has [*depth* at least $i$][^diag] if the diagonals of $A$ with numbers less than $i$ are all zero. So every matrix of our kind has depth at least $1$. With $n$ rows there are only $n - 1$ diagonals above the main one, so depth at least $n$ means that the matrix is $1$.

[^diag]: ![diagonals]
  An entry in row $r$ and column $s$ stands on the diagonal with the number $s - r$. The coloured places show these numbers. On the main diagonal there are ones, and the empty places below it are zero.

:::pause
Let the diagonals of $A$ with numbers less than $i$ and those of $B$ with numbers less than $j$ be zero. Which diagonals of $AB$ are surely zero?
+++
All with numbers less than $i + j$. The entry of $AB$ in row $r$ and column $s$ is the sum of the products $A_{rt}B_{ts}$. Such a product is not zero only if $t - r \ge i$ and $s - t \ge j$. Then $s - r \ge i + j$.
:::

Now let $x = 1 + A$ and $y = 1 + B$. Then $xy - yx = AB - BA$. So

$$[x, y] = xy(yx)^{-1} = 1 + (AB - BA)(yx)^{-1} .$$

The factor $(yx)^{-1}$ [is again of our kind][^inverse], and [multiplying by it brings nothing up][^up]. So $[x, y]$ has depth at least $i + j$. *Depths add.*

[^inverse]: Let there be $n$ rows, and let $yx = 1 + D$. Only places above the main diagonal of $D$ can be different from zero. By the pause $D^n = 0$. So $1 - D + D^2 - \dots \pm D^{n-1}$ is the inverse, and its entries are integers.

[^up]: It is $1 + C$, and $(AB - BA)(1 + C) = (AB - BA) + (AB - BA)C$. In the first summand the diagonals with numbers less than $i + j$ are zero. By the pause, in the second one those with numbers less than $i + j + 1$ are zero.

This explains what we saw. We follow a number that the depth surely reaches. In pairs we know the same for both entries, so this bound *doubles* in each round: $2, 4, 8, \dots$ One by one we only know of the new matrix that its depth is at least $1$, so the bound grows *by one*: $2, 3, 4, \dots$ The depth itself may be larger, and a commutator may already be $1$.

:::recall guess
These were your two numbers:
:::

With eight rows the depth has to reach $8$. In pairs three rounds are enough, one by one seven. And these numbers are needed. If $e_k$ has a single $1$ above the diagonal, in row $k$ and column $k + 1$, then $[e_1, e_2]$ has its single entry in row $1$ and column $3$, the next commutator with $e_3$ in row $1$ and column $4$, and after six rounds [there is still an entry in the corner][^corner]. In pairs $[e_1, e_2]$ has its entry in row $1$ and column $3$, and $[e_3, e_4]$ in row $3$ and column $5$. So after two rounds $[[e_1, e_2], [e_3, e_4]]$ still has an entry in row $1$ and column $5$.

[^corner]: So the group of these matrices has class $n - 1$ for $n$ rows. The class says [how many rounds are always enough](/read/dev.grp.nilpotent.two-series.eight-lamps).

::drills diagonals

## Does this hold in every group?

In any group $G$ let us measure depth with the lower central series: $\gamma_1 = G$ and $\gamma_{i+1} = [\gamma_i, G]$. An element of $\gamma_i$ has depth at least $i$. By definition a commutator of an element of $\gamma_i$ with any element of $G$ lies in $\gamma_{i+1}$. *But what if both entries have already sunk?* Let $a, b, c, d$ be elements of any group. Is $[[a, b], [c, d]]$ in $\gamma_4$? It is a commutator of an element of $\gamma_2$ with an element of $G$, so at first we only know that it is in $\gamma_3$.

It would be easy if one could move brackets, as in a product: $[[a,b],[c,d]]$ would become $[[[a,b],c],d]$.

:::atom grp.nilpotent.false-commutator-of-subgroups-associative | Moving brackets
For subgroups $H, K, L$ of a group, $[[H, K], L] = [H, [K, L]]$.
:::

This is false. In the group of the symmetries of an equilateral triangle let $H = K = \{e, s\}$ with a reflection $s$, and let $L$ be the group of the three turns. Then $[H, K] = \{e\}$, and so the left side is $\{e\}$. But $[K, L] = L$, and $[H, L] = L$. So the right side is $L$.

## A law with three terms

What is true instead is a law about *three* nested commutators, in which $x, y, z$ go round in a circle. Write ${}^{g}a = gag^{-1}$.

:::atom grp.nilpotent.hall-witt | The identity of Hall and Witt
For all elements $x, y, z$ of a group
$${}^{y}[[y^{-1}, x], z] \cdot {}^{z}[[z^{-1}, y], x] \cdot {}^{x}[[x^{-1}, z], y] = e .$$
:::

It looks like something that nobody can remember. [But its proof can be remembered][^other-books]. Write out the first factor. With $[y^{-1}, x] = y^{-1}xyx^{-1}$ one gets

$$\begin{aligned} & y \cdot y^{-1}xyx^{-1} \cdot z \cdot xy^{-1}x^{-1}y \cdot z^{-1} \cdot y^{-1} \\ &\quad = \underbrace{x\,y\,x^{-1}z\,x}_{u} \cdot \underbrace{y^{-1}x^{-1}y\,z^{-1}y^{-1}}_{v^{-1}} \end{aligned}$$

with $u = xyx^{-1}zx$ and $v = yzy^{-1}xy$.

[^other-books]: Other books write $[a, b] = a^{-1}b^{-1}ab$ and put the exponents in other places. Write $[a, b]_r$ for this one, and $a^b = b^{-1}ab$. There the law is $[[x, y^{-1}]_r, z]_r^{\,y} \cdot [[y, z^{-1}]_r, x]_r^{\,z} \cdot [[z, x^{-1}]_r, y]_r^{\,x} = e$. Put $x^{-1}, y^{-1}, z^{-1}$ in the places of $x, y, z$, and it becomes ours, factor by factor. No subgroup $[H, K]$ depends on this choice.

:::pause
Replace $x$ by $y$, $y$ by $z$ and $z$ by $x$. What becomes of $u$? What does this say about the three factors?
+++
$u$ becomes $yzy^{-1}xy$, and this is $v$. And $v$ becomes $w = zxz^{-1}yz$. Once more, and $w$ becomes $u$. The second factor comes from the first by this replacement, so it is $vw^{-1}$. The third is $wu^{-1}$. The product is
$$uv^{-1} \cdot vw^{-1} \cdot wu^{-1} = e .$$
:::

*Three words stand in a circle, and each factor leads from one to the next.* Who goes once round is back at the start.

What does one use it for? If two of the three factors are $e$, so is the third.

:::atom grp.nilpotent.three-subgroups-lemma | The lemma on three subgroups
Let $H, K, L$ be subgroups of $G$, and let $N$ be a normal subgroup of $G$. If $[[H, K], L]$ and $[[K, L], H]$ lie in $N$, then so does $[[L, H], K]$.
:::

One may divide by $N$, so let $N = \{e\}$.

:::pause
Let $[[H, K], L] = \{e\}$ and $[[K, L], H] = \{e\}$. Show that $[[L, H], K] = \{e\}$. Which elements do you put into the identity?
+++
Let $h \in H$, $k \in K$, $l \in L$. Put $x = h$, $y = k$, $z = l$. The first factor is a conjugate of $[[k^{-1}, h], l]$, and $[k^{-1}, h]$ lies in $[K, H] = [H, K]$. So it is $e$. The second is a conjugate of $[[l^{-1}, k], h]$, and this is $e$ in the same way. So the third is $e$, and $[[h^{-1}, l], k] = e$.

So each $k \in K$ commutes with all $[h^{-1}, l]$. These elements generate $[H, L]$, since $h^{-1}$ runs through all of $H$. The elements that commute with $k$ form a subgroup, so $k$ commutes with all of $[H, L] = [L, H]$.
:::

Let $H, K, L$ be normal, and let $A = [[H, K], L]$, $B = [[K, L], H]$ and $C = [[L, H], K]$. For $N$ one may take [the product $BC$][^prod]. Then the lemma says that $A$ lies in $BC$. In the same way $B$ lies in $CA$, and $C$ in $AB$.

[^prod]: For normal subgroups $H, K$ the subgroup $[H, K]$ is normal too, because conjugation takes commutators to commutators. And the product of two normal subgroups is a normal subgroup.

::drills three

## Depths add in every group

:::atom grp.nilpotent.commutators-of-series-terms | Depths add
For every group and all $i, j \ge 1$: $[\gamma_i, \gamma_j] \subseteq \gamma_{i+j}$.
:::

The idea: $\gamma_{j+1}$ is itself a commutator, $[\gamma_j, G]$. So $[\gamma_{j+1}, \gamma_i]$ has three entries, $\gamma_j$, $G$ and $\gamma_i$, and we may use the other two ways to nest them.

:::pause
Suppose that $[\gamma_i, \gamma_j] \subseteq \gamma_{i+j}$ holds for some $j$ and *every* $i$. Take the other two ways to nest $\gamma_j, G, \gamma_i$ and find their depths.
+++
The first is $[[G, \gamma_i], \gamma_j]$. Here $[G, \gamma_i] = \gamma_{i+1}$, and $[\gamma_{i+1}, \gamma_j] \subseteq \gamma_{i+1+j}$ by assumption, used for $i + 1$. The second is $[[\gamma_i, \gamma_j], G]$. Here $[\gamma_i, \gamma_j] \subseteq \gamma_{i+j}$ by assumption, and one more commutator with $G$ leads into $\gamma_{i+j+1}$.

So both lie in $\gamma_{i+j+1}$. By the lemma the third way lies there too, and this is $[[\gamma_j, G], \gamma_i] = [\gamma_{j+1}, \gamma_i]$. For $j = 1$ the statement is the definition of $\gamma_{i+1}$. So it holds for all $j$.
:::

So $[[a, b], [c, d]]$ lies in $\gamma_4$, in every group. Now compare the two games. In pairs one plays in the derived series $G^{(0)} = G$, $G^{(k+1)} = [G^{(k)}, G^{(k)}]$, and there the bound for the depth doubles in each round: from $G^{(k)} \subseteq \gamma_{2^k}$ it follows that $G^{(k+1)} \subseteq [\gamma_{2^k}, \gamma_{2^k}] \subseteq \gamma_{2^{k+1}}$.

:::atom grp.nilpotent.derived-length-bound | Pairs are fast
For every group $G$ and $k \ge 0$: $G^{(k)} \subseteq \gamma_{2^k}$. So a nilpotent group of class $c \ge 1$ is solvable, and its derived length is at most $\lfloor \log_2 c \rfloor + 1$.
:::

After $k$ rounds one is in $\gamma_{2^k}$. As soon as $2^k > c$, nothing is left there. For class $1$ one round is enough, for $2$ and $3$ two rounds, for $4$ to $7$ three rounds. *A group whose class is a million is finished after twenty rounds in pairs.* In the other direction there is no such bound. [There are solvable groups that are not nilpotent][^s3]. And there are nilpotent groups of derived length $2$ with any class $c \ge 2$, such as the group of the symmetries of the regular polygon with $2^c$ corners.

[^s3]: The symmetries of an equilateral triangle. In pairs they need two rounds, one by one there is no end.

:::atom grp.nilpotent.false-series-commutator-equality | Exactly?
For every group $[\gamma_i, \gamma_j] = \gamma_{i+j}$.
:::

This is false. "Depth at least" is all that one gets. In the group of the symmetries of the regular polygon with $16$ corners $\gamma_2$ consists of turns, and turns commute. So $[\gamma_2, \gamma_2] = \{e\}$. But $\gamma_4$ still has two elements. For the triangular matrices with ones on the diagonal and entries in a field [there is equality][^equal], and this makes it easy to believe the false sentence.

[^equal]: Let $E_{ab}$ have a single $1$, in row $a$ and column $b$. [One can show](/atom/grp.nilpotent.unitriangular-nilpotent) that $\gamma_k$ consists of the matrices of depth at least $k$, and that the matrices $1 + tE_{ab}$ with $b - a \ge k$ generate it. For $b - a \ge i + j$ the matrix $1 + tE_{ab}$ is the commutator of $1 + tE_{a,a+i}$, which lies in $\gamma_i$, and $1 + E_{a+i,b}$, which lies in $\gamma_j$.

::drills rounds

:::write whole-proof proof | Put together, with nothing in front of you
You may use the lemma on three subgroups in this form: for normal subgroups $H, K, L$ one has $[[H, K], L] \subseteq [[K, L], H] \cdot [[L, H], K]$. Prove that $[\gamma_i, \gamma_j] \subseteq \gamma_{i+j}$ for all $i, j \ge 1$.
+++ hint
Induction on $j$. The assumption must be made for all $i$ at the same time.
+++
All $\gamma_i$ are normal, and $[H, K] = [K, H]$. For $j = 1$ we have $[\gamma_i, \gamma_1] = [\gamma_i, G] = \gamma_{i+1}$.

Let $j \ge 1$, and let the statement hold for $j$ and every $i$. Take $H = \gamma_j$, $K = G$, $L = \gamma_i$. Then
$$[\gamma_{j+1}, \gamma_i] = [[\gamma_j, G], \gamma_i] \subseteq [[G, \gamma_i], \gamma_j] \cdot [[\gamma_i, \gamma_j], G] .$$
The first factor is $[\gamma_{i+1}, \gamma_j] \subseteq \gamma_{i+1+j}$ by the assumption for $i + 1$. The second lies in $[\gamma_{i+j}, G] = \gamma_{i+j+1}$ by the assumption for $i$. As $\gamma_{i+j+1}$ is a subgroup, it contains the product. So the statement holds for $j + 1$ and every $i$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Depths add: $[\gamma_i, \gamma_j] \subseteq \gamma_{i+j}$. For triangular matrices one sees it on the diagonals.
- In pairs the bound for the depth doubles, one by one it grows by one. The depth itself may be larger. So a group of class $c \ge 1$ needs at most $\lfloor \log_2 c \rfloor + 1$ rounds in pairs.
- Brackets of commutators cannot be moved. In place of this there is a law with three terms, the identity of Hall and Witt.
- If two of the three subgroups $[[H,K],L]$, $[[K,L],H]$, $[[L,H],K]$ lie in a normal subgroup, so does the third.
:::

*What comes next?* The lemma on three subgroups also works when one of the three is a group of symmetries. [Then it bounds machines that change strings of bits](/read/dev.grp.nilpotent.chains.eight-runs). For matrices the difference $AB - BA$ was the heart of the commutator. For such differences there is a law with three terms too, without any inverses. It is called the identity of Jacobi.

## Problems

:::write centre-meets proof | Below against above
Let $Z_0 = \{e\}$ and let $Z_{j+1}/Z_j$ be the centre of $G/Z_j$. Show that every element of $\gamma_2$ commutes with every element of $Z_2$.
+++ hint
You want $[[G, G], Z_2] = \{e\}$. What are the other two ways to nest $G$, $G$ and $Z_2$?
+++
Both other ways are $[[G, Z_2], G]$, up to the order of the entries. As $[Z_2, G] \subseteq Z_1$ and $Z_1$ is the centre, $[[G, Z_2], G] \subseteq [Z_1, G] = \{e\}$. So two of the three subgroups are trivial, and by the lemma $[[G, G], Z_2] = [\gamma_2, Z_2]$ is trivial.
:::

:::write perfect proof | A group that is its own derived subgroup
Let $G = [G, G]$. Show that the centre of $G/Z_1$ has only one element, where $Z_1$ is the centre of $G$. You may use the last problem.
+++
An element of $G$ whose coset lies in the centre of $G/Z_1$ lies in $Z_2$. By the last problem it commutes with every element of $\gamma_2 = [G, G] = G$. So it lies in $Z_1$, and its coset is trivial.
:::

::problem x.grp.nilpotent.commutator-calculus.17
