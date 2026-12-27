---
id: dev.lin.det.unique.twenty-seven-terms
title: Why are all volumes multiples of one?
status: draft
commission: the reading "why-there-only-one-alternating" of the inquiry "determinant" in docs/proposals/levels (issue 1297)
checks: dev.lin.det.unique.twenty-seven-terms/checks/
mathematics: dev.lin.det.unique.twenty-seven-terms/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Three vectors $u, v, w$ in space span a slanted box. Its volume $\omega(u, v, w)$, with a sign, shall follow the rules that [we found for areas](/read/dev.lin.det.sign.two-squares): it is linear in each of the three vectors, and it is $0$ if two of them are equal.

:::aloud
$\omega(u, v, w)$ | omega of u, v and w
:::

Let $b_1, b_2, b_3$ be a basis, and write each of the three vectors as a combination of it. Now multiply out. From each vector one picks one of three parts. So there are $3 \cdot 3 \cdot 3 = 27$ terms, and each contains a value such as $\omega(b_2, b_1, b_2)$.

:::write guess line
How many of the 27 terms can be different from $0$? And how many values of $\omega$ must one know in order to know all of them?
:::

## Multiply out

In the first reading we worked with real numbers and with fields. What comes now needs no division, until we come back to slides. So let $R$ be [a commutative ring][^ring], and $V$ an $R$-module with a basis $b_1, \dots, b_n$. If $R$ is a field, this is a vector space of dimension $n$.

[^ring]: Its elements can be added, subtracted and multiplied like numbers, with $ab = ba$ and with a $1$. Examples are the integers and every field. A [module](/read/dev.mod.first.action.what-a-ring-does) is a vector space whose scalars come from a ring. It [need not have a basis](/read/dev.mod.free.basis.exactly-one-way). Here it always has a finite one.

:::atom lin.volume.volume | Volume
A *volume* on $V$ is a map $\omega : V^n \to R$ with two properties.

(a) It is *multilinear*: $\omega(v_1, \dots, v_n)$ is linear in each argument when the others are kept fixed.

(b) It is *alternating*: $\omega(v_1, \dots, v_n) = 0$ whenever $v_i = v_j$ for some $i \ne j$.
:::

Note that the number of arguments is the number of basis vectors in our basis. (Another finite basis has the same number, if $1 \ne 0$. This will come out below.) We say *multilinear* and *alternating* also for maps with another number of arguments.

:::pause
Go back to the 27 terms. Which of the values $\omega(b_i, b_j, b_k)$ are $0$ by (b)? How many are left?
+++
If two of the indices are equal, the value is $0$. So $i, j, k$ must be three different numbers from $1, 2, 3$, that is, the numbers $1, 2, 3$ in some order. There are $3 \cdot 2 \cdot 1 = 6$ orders. [Six cells of 27][^cube] are left.
:::

[^cube]: ![cube]
  The cell in the square $i$, row $j$ and column $k$ stands for $\omega(b_i, b_j, b_k)$. Only the marked cells can hold a value other than $0$. The mark $+$ says that the value is $\omega(b_1, b_2, b_3)$, and the mark $-$ that it is the negative of it.

And these six are almost the same. We know from two vectors that an exchange changes the sign, and with more vectors nothing is different: keep the others fixed, and look only at two places. So we can bring $b_2, b_3, b_1$ into the order $b_1, b_2, b_3$ by exchanges, and count them.

:::atom lin.volume.exchange | Equal arguments and exchanged arguments
Let $f : V^k \to N$ be multilinear, with values in an $R$-module $N$.

(a) If $f$ is $0$ whenever two *neighbouring* arguments are equal, then $f$ is alternating.

(b) If $f$ is alternating, then for every permutation $\sigma$ of $\lbrace 1, \dots, k \rbrace$

$$f(v_{\sigma(1)}, \dots, v_{\sigma(k)}) = \operatorname{sgn}(\sigma)\, f(v_1, \dots, v_k) .$$
:::

Here [$\operatorname{sgn}(\sigma)$][^sign] is $1$ if $\sigma$ is made of an even number of exchanges, and $-1$ if it is made of an odd number. Each exchange of two arguments gives a factor $-1$, and this is (b).

[^sign]: Every permutation is a product of exchanges of two things, in many ways. But the number of exchanges is always even or always odd. This is [a theorem on permutations](/read/dev.grp.permutations.sign.twenty-five-exchanges), and we use it here.

:::pause
Prove (a). Let $f$ be $0$ for equal neighbours, and let two equal arguments stand far apart.
+++
As for two vectors, $0 = f(\dots, x + y, x + y, \dots)$ shows that an exchange of two neighbours changes the sign. Now move one of the two equal arguments step by step, until it stands beside the other. At the end the value is $0$. On the way only the sign has changed. So the value was $0$ at the beginning.
:::

So one value decides everything: *who knows $\omega(b_1, b_2, b_3)$, knows $\omega$.*

::live lin-det/own-terms

::drills terms

## Is there a volume at all?

Let us write down what is left after multiplying out, for any $n$. Let $v_j = a_{1j}b_1 + \dots + a_{nj}b_n$. So the $j$th column of the matrix $A = (a_{ij})$ holds the coordinates of $v_j$. Then

$$\omega(v_1, \dots, v_n) = s \cdot \omega(b_1, \dots, b_n)$$

with

$$s = \sum_\sigma \operatorname{sgn}(\sigma)\, a_{\sigma(1)1} \cdots a_{\sigma(n)n} ,$$

where $\sigma$ runs through all permutations of $\lbrace 1, \dots, n \rbrace$. The sum $s$ does not contain $\omega$. It deserves a name.

:::aloud
$\sum_\sigma$ | the sum over all sigma
$\operatorname{sgn}(\sigma)$ | the sign of sigma
$a_{\sigma(1)1}$ | a, sigma of one, one
:::

:::atom lin.exterior.determinant | Determinant
The *determinant* of an $n$ by $n$ matrix $A = (a_{ij})$ over $R$ is

$$\det A = \sum_\sigma \operatorname{sgn}(\sigma)\, a_{\sigma(1)1}a_{\sigma(2)2} \cdots a_{\sigma(n)n} .$$
:::

But be careful. We have shown: *if* there is a volume, it looks like this. Perhaps the two rules contradict each other as soon as a value is not $0$. Then the zero function would be the only volume, and our formula would be a formula about nothing. So we have to check that the determinant is itself a volume, as a function of the columns.

Each product contains exactly one entry from each column. So the determinant is linear in each column.

:::pause
Let the columns $j$ and $k$ of $A$ be equal, with $j \ne k$. Why is the sum $0$? Hint: let $\tau$ be the exchange of $j$ and $k$, and compare the terms for $\sigma$ and for $\sigma\tau$, where $\tau$ acts first.
+++
In the term for $\sigma\tau$ the columns $j$ and $k$ have exchanged their rows: it contains $a_{\sigma(k)j}\,a_{\sigma(j)k}$ instead of $a_{\sigma(j)j}\,a_{\sigma(k)k}$. Since the two columns are equal, this is the same product. But $\sigma\tau$ has the opposite sign. So the two terms cancel. Now $\sigma\tau \ne \sigma$, and $\sigma\tau\tau = \sigma$. So the permutations fall into such pairs, and nothing is left.
:::

::live lin-det/own-terms show=pairs

Here we have used that the sign of a permutation is well defined. If some permutation were even and odd, every volume would satisfy $x = -x$ for its value $x$ at a basis, and over the integers all would be $0$. *So over the integers there can be a volume other than $0$ only because that theorem is true.*

:::atom lin.exterior.characterised | Every volume is a multiple of the determinant
The determinant is an alternating multilinear function of the $n$ columns, and it is $1$ at the unit columns $e_1, \dots, e_n$, where $e_i$ has a $1$ in place $i$ and $0$ elsewhere. If $f$ is any alternating multilinear function of $n$ columns of length $n$ with values in $R$, then

$$\begin{aligned} &f(a_1, \dots, a_n) \\ &= \det(a_1, \dots, a_n)\, f(e_1, \dots, e_n) . \end{aligned}$$
:::

With coordinates this holds on $V$ as well: all volumes on $V$ are multiples of one, just as all areas were. One may choose the value at one basis, and any element of $R$ is allowed.

::drills one

## Compare at one place

The theorem is also a method. *If two functions of $n$ columns are both volumes, then they are equal as soon as they agree at the unit columns.* One need not compare a single sum over permutations.

:::atom lin.exterior.block-triangular | The determinant of a block triangular matrix
Let $A$ be an $m$ by $m$ matrix, $D$ an $n$ by $n$ matrix and $C$ an $m$ by $n$ matrix over $R$. Then

$$\det\begin{pmatrix} A & C \\ 0 & D \end{pmatrix} = \det A \cdot \det D .$$
:::

:::pause
Prove it with the method. First keep $C$ and $D$ fixed, and look at the left side as a function of the columns of $A$. What is left to show?
+++
The columns of $A$ are only made longer by zeros. So the left side is a volume in the $m$ columns of $A$, and it is $\det A$ times its value for $A = 1$. Here $1$ is the identity matrix, with the columns $e_1, \dots, e_m$.

For $A = 1$ subtract multiples of the first $m$ columns from the others, so that $C$ becomes $0$. This does not change the determinant, because by linearity one only adds determinants with two proportional columns. Now the left side is a volume in the $n$ columns of $D$. For $D = 1$ its value is $1$. So it is $\det D$.
:::

Use this again and again with blocks of size $1$, and you see: if all entries below the diagonal are $0$, the determinant is the product of the diagonal.

What about the rows? In $a_{\sigma(1)1} \cdots a_{\sigma(n)n}$ one can order the factors by their rows. Then one reads the inverse permutation. It is made of the same exchanges in the opposite order, so it has the same sign. So $\det A^{\mathsf T} = \det A$, and *the determinant is also a volume in the rows*.

::drills blocks

## Slides are enough

For areas we did not ask for addition. We asked only for stretching and sliding, and the addition came out. Does this remain true with more vectors? Over a field it does.

:::atom lin.volume.shears | Sliding and stretching already determine volume
Let $V$ be a vector space over a field $K$ with a basis $b_1, \dots, b_n$, $n \ge 1$, and let $F : V^n \to K$ be any map with two properties.

(a) *Stretching*: a factor $c \in K$ of one argument can be taken out.

(b) *Sliding*: the value does not change when a multiple of one argument is added to another.

Then $F$ is a volume.
:::

One could follow the slides and keep account of all factors and signs. There is a better way: *compare $F$ with a function that we know.* Let $\Delta(v_1, \dots, v_n)$ be the determinant of the matrix of coordinates. It is a volume, so it obeys (a) and (b) too. Now put

$$E = F - F(b_1, \dots, b_n) \cdot \Delta .$$

Then $E$ obeys (a) and (b), and it is $0$ at the basis. We show that $E$ is $0$ everywhere. Then $F$ is a multiple of $\Delta$, and so it is a volume.

:::pause
First let $v_1, \dots, v_n$ be dependent. Why is $E(v_1, \dots, v_n) = 0$?
+++
One of the vectors is a combination of the others. Subtract the parts of this combination by slides, one after the other. The value stays the same, and at the end one argument is $0 = 0 \cdot 0$. By (a) one can take out the factor $0$.
:::

Now let the vectors be independent. An exchange of two arguments is made of three slides and the factor $-1$, [as in the plane](/read/dev.lin.det.sign.two-squares). So we may exchange and slide, and look only at whether the value is $0$. This is elimination. Some vector has a part at $b_1$, since otherwise all $n$ vectors would be combinations of $b_2, \dots, b_n$, and [more than $n - 1$ combinations of $n - 1$ vectors are dependent](/read/dev.lin.dimension.size.changing-places). Bring it to the first place, and use it to remove the part at $b_1$ from all others. Slides and exchanges can be undone, so the vectors stay independent. Go on in the same way with $b_2$, among the vectors at the places $2, \dots, n$, and so on. At the end the vectors are $d_1b_1, \dots, d_nb_n$. Take out the factors: the value is $d_1 \cdots d_n\, E(b_1, \dots, b_n) = 0$, up to a sign.

We never had to say what the factors and the signs were. Whatever they are, they are multiplied by $0$.

## One vector too many

What happens if there are more vectors than basis vectors? Take $m > n$ vectors in $R^n$, and a map $f$ that is multilinear and alternating in all $m$ of them. Multiply out. Now each term has $m$ basis vectors chosen from $n$, so *in every term* one of them occurs twice. No term is left, and $f = 0$.

This looks like nothing, but it has a strong consequence.

:::atom lin.volume.size | A surjective linear map cannot raise the number of basis vectors
Let $R$ be a commutative ring with $1 \ne 0$. If there is a surjective linear map $R^n \to R^m$, then $m \le n$. So if a module has a basis of $m$ elements and a basis of $n$ elements, then $m = n$.
:::

:::pause
Let $S : R^n \to R^m$ be linear and surjective, and suppose that $m > n$. Use the determinant of size $m$ to make an alternating function on $R^n$. Where is the contradiction?
+++
Put $f(u_1, \dots, u_m) = \det(Su_1, \dots, Su_m)$ for $u_1, \dots, u_m$ in $R^n$. It is multilinear, because $S$ is linear, and it is alternating, because equal vectors have equal images. Since $m > n$, it is $0$. But $S$ is surjective. So there are $u_i$ with $Su_i = e_i$, and for them the value is $\det(e_1, \dots, e_m) = 1$. So $1 = 0$, and this was excluded.
:::

For vector spaces we knew this from [changing one basis into another](/read/dev.lin.dimension.size.changing-places), where one divides. For modules there is [a proof that looks at the ring through a field](/read/dev.mod.free.rank.how-many). Here is a third one, and it needs neither: *a volume in dimension $m$ has no room in a smaller dimension.*

::drills size

## What rests on what

[Look back][^map]. Apart from the section on slides, everything stands on two things: one can multiply out, and every permutation is even or odd, but not both.

[^map]: The section on slides is left out. It also needs elimination over a field, and a count of dimensions.

::proofs one-expansion

:::write whole-proof proof | One volume up to a factor
Let $R$ be a commutative ring and $n \ge 1$. Prove without looking back:

(a) If $f$ is multilinear and alternating in $n$ columns of length $n$, then $f(a_1, \dots, a_n) = \det(a_1, \dots, a_n)\, f(e_1, \dots, e_n)$.

(b) The determinant is $0$ if two columns are equal.
+++ hint
For (a) multiply out. For (b) put the permutations into pairs.
+++
(a) We have $a_j = \sum_i a_{ij}e_i$. Multiply out: $f(a_1, \dots, a_n)$ is the sum of all $a_{s(1)1} \cdots a_{s(n)n}\, f(e_{s(1)}, \dots, e_{s(n)})$, where $s$ runs through all maps from $\lbrace 1, \dots, n \rbrace$ to itself. If $s$ takes a value twice, two arguments are equal, and the term is $0$. Otherwise $s$ is a permutation. By exchanges the arguments come into the order $e_1, \dots, e_n$, and each exchange changes the sign. So the value is $\operatorname{sgn}(s)\, f(e_1, \dots, e_n)$. The sum of these terms is $\det(a_1, \dots, a_n)\, f(e_1, \dots, e_n)$.

(b) Let the columns $j \ne k$ be equal, and let $\tau$ exchange $j$ and $k$. The products for $\sigma$ and $\sigma\tau$ are equal, and the signs are opposite. The permutations fall into pairs $\sigma, \sigma\tau$, and in each pair the terms cancel.
:::

:::recall guess
This was your guess about the 27 terms:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Multiply out. Terms with a repeated basis vector are $0$, and in the others the values of the volume differ only by a sign. So one value decides a volume.
- That there is a volume other than $0$, if $1 \ne 0$, has to be proved. Our proof uses the sign of a permutation.
- Two volumes that agree at one basis are equal. This is often the shortest proof that two determinants are equal.
- More than $n$ vectors in $R^n$ leave no term at all. So a surjective linear map from $R^n$ to $R^m$ needs $m \le n$, over every commutative ring with $1 \ne 0$.
:::

## Problems

:::write many-zeros proof | People, tasks and zeros
Let $A$ be an $n$ by $n$ matrix over a commutative ring. Choose $r$ rows and $s$ columns, and suppose that all entries where they cross are $0$.

(a) Let $r + s > n$. Prove that $\det A = 0$.

(b) Let $r + s = n$. What can one say about $\det A$?

(c) There are $n$ people and $n$ tasks, and a list of who can do which task. Each person shall get one task that they can do, and each task shall be given to one person. Suppose that some $r$ people together can do fewer than $r$ tasks. Then this is clearly impossible. Put a matrix beside the list, and find this again in (a).
+++ hint
For (a): each term takes one entry from each of the $s$ columns, in different rows. Which rows are allowed?
+++
(a) Look at one term of the determinant. From each of the $s$ columns it takes one entry, and these stand in $s$ different rows. If the term is not $0$, none of them is one of the $r$ rows. So there are $s$ different rows among the other $n - r$. But $s > n - r$. So every term is $0$.

(b) Bring the $s$ columns to the left and the $r$ rows to the bottom. This changes at most the sign. Now the matrix has the form $\begin{pmatrix} A' & C \\ 0 & D \end{pmatrix}$, where $D$ has $r$ rows and $r$ columns, and $A'$ has $n - r = s$ rows and $s$ columns. So $\det A = \pm \det A' \cdot \det D$.

(c) Work with integers. Put $a_{ij} = 1$ if person $i$ can do task $j$, and $a_{ij} = 0$ if not. If $r$ people together can do only $t < r$ tasks, then their rows have zeros in the other $s = n - t$ columns. And $r + s = n + r - t > n$. So by the proof of (a) every term is $0$. Each way to give out the tasks would be a permutation whose term is $1$, up to the sign. So there is none.

The other direction is also true: if there is no such group of people, the tasks can be given out. This is [a theorem of Hall](https://doi.org/10.1112/jlms/s1-10.37.26), and it needs a new idea.
:::

:::write fewer-vectors proof | Fewer vectors than the dimension
Let $V$ be a real vector space with the basis $b_1, b_2, b_3$.

(a) Let $f : V \times V \to \mathbb{R}$ be bilinear and alternating. How many numbers does one need to know $f$, and can one choose them freely?

(b) Now let $V$ have dimension $n$, and let $f$ be multilinear and alternating in $k \le n$ vectors. How many numbers are needed?

(c) Show that each bilinear $f : V \times V \to \mathbb{R}$ is the sum of an alternating map and a *symmetric* one, where symmetric means $g(v, w) = g(w, v)$.

(d) Is each map $f(u, v, w)$ that is linear in each of three vectors of $V$ the sum of an alternating map and one that does not change when the vectors are permuted? Count, with $\dim V = 3$.
+++ hint
For (d): the values at the 27 triples of basis vectors can be chosen freely. How many of them can one choose freely for a symmetric map?
+++
(a) Three: $f(b_1, b_2)$, $f(b_1, b_3)$ and $f(b_2, b_3)$. All other values at pairs of basis vectors are $0$ or the negative of one of these. They can be chosen freely. For $v = \sum x_ib_i$ and $w = \sum y_ib_i$ the map $x_iy_j - x_jy_i$ with $i < j$ is bilinear and alternating, it is $1$ at $(b_i, b_j)$, and it is $0$ at the two other pairs. Now take a combination of the three maps.

(b) One needs the values $f(b_{i_1}, \dots, b_{i_k})$ with $i_1 < \dots < i_k$, one for each choice of $k$ of the $n$ basis vectors. These are $\binom nk$ numbers. They can be chosen freely too: write the coordinates of $k$ vectors as an $n$ by $k$ matrix and take the determinant of the rows $i_1, \dots, i_k$. For $k = n$ this is the one number of this page.

(c) $f(v, w) = \frac12\big(f(v, w) - f(w, v)\big) + \frac12\big(f(v, w) + f(w, v)\big)$. The first summand is alternating, since it is $0$ for $v = w$.

(d) No. All trilinear maps form a space of dimension $27$. The alternating ones have dimension $1$. A symmetric one is known from its values at $(b_i, b_j, b_k)$ with $i \le j \le k$, and there are $10$ such triples. So the sums of the two kinds form a space of dimension at most $11$. So some trilinear maps are not such a sum.
:::
