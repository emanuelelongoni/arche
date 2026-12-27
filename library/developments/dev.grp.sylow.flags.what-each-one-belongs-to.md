---
id: dev.grp.sylow.flags.what-each-one-belongs-to
title: What does a Sylow subgroup belong to?
status: draft
commission: the entry "see" in docs/vision/maps/one-prime.md (inquiry "one prime at a time", the spine)
checks: dev.grp.sylow.flags.what-each-one-belongs-to/checks/
purpose: >-
  For a reader who can state Sylow's theorems and has not yet seen a Sylow subgroup: in groups of
  matrices and of permutations each one belongs to something visible, a line, a flag, a way of
  pairing things off, and the group moves these things as it conjugates the subgroups. So one counts
  Sylow subgroups by counting things. Then every finite group borrows a Sylow subgroup from a group of
  matrices, which is a proof that they exist.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.sylow.sylow-subgroup, capability: read}
  - {atom: grp.sylow.conjugacy, capability: apply}
  - {atom: grp.sylow.counting, capability: state}
  - {atom: grp.actions.fixed-point-congruence, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.coset-action, capability: read}
  - {atom: grp.permutations.cayley, capability: state}
---

Take the plane with nine points, whose coordinates are integers modulo $3$, and the matrix

$$s = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad s\,(x, y) = (x + y,\ y) .$$

It leaves the points with $y = 0$ where they are. The other two horizontal lines slide along themselves, one of them by one step and the other by two, which modulo $3$ is one step back. [After three slides everything is back][^shear], so $s$ has order $3$.

How large is the group it lives in? An invertible matrix is a choice of two columns: any of the $8$ vectors other than $0$, and then any of the $6$ vectors off the line of the first. So $GL_2(\mathbb{F}_3)$ has $48 = 3 \cdot 16$ elements, and $3$ is the highest power of $3$ that divides the order. So the powers of $s$ are a Sylow $3$-subgroup. We did not look for it. It was there as soon as we looked at the plane.

:::aloud
$GL_2(\mathbb{F}_3)$ | G L two of F three
$gP_Lg^{-1} = P_{gL}$ | g P L g inverse is P of g L
:::

[^shear]: ![shear]
  The points of the horizontal line through $0$ stay. The others slide in its direction.

:::write guess short | A guess
How many subgroups of order $3$ do you expect in this group of $48$ matrices? What could help you to count them?
:::

Nothing singles out the horizontal direction. The plane has four lines through $0$, and each has slides of its own. For a line $L$, let $P_L$ consist of the matrices $g$ that fix every point of $L$ and move every other point in the direction of $L$, so that $gw - w$ lies in $L$ for all $w$. These are the *slides* along $L$. Fix a vector $w$ outside $L$. A slide is determined by $gw - w$, which can be any of the three vectors of $L$. So $P_L$ has three elements, and a slide along $L$, unless it is the identity, fixes nothing outside $L$. Products and inverses of slides along $L$ are slides along $L$, so $P_L$ is a group. So these are four different Sylow $3$-subgroups.

:::pause
Are there any others? The counting theorem allows $1$, $4$ or $16$. Try to decide without listing the elements of order $3$.
+++
Any two Sylow $3$-subgroups are conjugate, so ask what a conjugate of $P_L$ is. Let $g$ slide along $L$, and let $h$ be any invertible matrix. For $v$ in $L$,

$$(hgh^{-1})(hv) = h(gv) = hv ,$$

so $hgh^{-1}$ fixes the points of the line $hL$. In the same way it moves any point $hw$ by $h(gw - w)$, which lies in $hL$. So $hP_Lh^{-1}$ lies in $P_{hL}$. Both have three elements, and they are equal: again one of the four. There are no others.
:::

::drills slides

::live grp-sylow/own-matrix show=lines

## The things and their subgroups

The way we found the number is worth more than the number. Fix the prime $p$. There is a set of things, here lines, that the group moves about, and there is at least one of them. Each thing $x$ has a Sylow $p$-subgroup $P_x$ of its own, and different things have different ones. And [when $g$ moves the thing, conjugation by $g$ moves the subgroup][^moves]:

$$g P_x g^{-1} = P_{gx} .$$

Whenever that is so, the theorem that Sylow subgroups are conjugate does the rest.

- Every Sylow $p$-subgroup is some $P_x$, because it is a conjugate of one of them. So there are as many Sylow subgroups as things.
- An element $g$ normalises $P_x$ exactly when $P_{gx} = P_x$, which is to say, when $gx = x$. So the normaliser of $P_x$ is the stabiliser of $x$.

[^moves]: ![moves]
  Above, the group moves things. Below, it conjugates subgroups. It is one motion seen twice.

There are four lines, so the matrices that keep a given line form a group of order $48/4 = 12$, and that is the normaliser of its three slides.

Now try a group in which no geometry has been put. The order of $S_4$ is $24 = 8 \cdot 3$, so a Sylow $2$-subgroup has eight elements. A square has eight symmetries. Write $1, 2, 3, 4$ at its corners, and they become eight permutations: a Sylow $2$-subgroup.

What does it belong to? Not quite to the labelled square, since turning the square changes the labels and not the group. What stays the same is [which labels are opposite][^squares]. So the thing is a way of splitting the four labels into two pairs, and there are three of those:

$$12 \mid 34, \qquad 13 \mid 24, \qquad 14 \mid 23 .$$

Each has eight permutations that carry its pairs to its pairs. The eight are different for different splittings: for $12 \mid 34$ the only transpositions among them are $(1\,2)$ and $(3\,4)$. So $S_4$ has three Sylow $2$-subgroups, and each is its own normaliser, since $24/3 = 8$.

[^squares]: ![squares]
  Three squares, with three different pairs of diagonals. Any other labelling has the diagonals of one of these.

::drills things

## One dimension up

What takes the place of a line when the matrices are larger? Count $GL_3(\mathbb{F}_p)$ by columns, as before: first any vector but $0$, then any vector off a line, then any vector off a plane. That makes

$$(p^3 - 1)(p^3 - p)(p^3 - p^2)$$

matrices. The three factors contain $p^0$, $p^1$ and $p^2$, and no more, so the full power is $p^3$. And there are $p^3$ matrices of the form

$$\begin{pmatrix} 1 & a & b \\ 0 & 1 & c \\ 0 & 0 & 1 \end{pmatrix} .$$

They form a group $U$, so $U$ is a Sylow $p$-subgroup. To see what it belongs to, look for what it keeps. The first column says that $e_1$ is fixed. The second says that $e_2$ is moved only by a multiple of $e_1$, so the plane of $e_1$ and $e_2$ goes to itself. $U$ keeps a line, and a plane around it.

:::atom grp.linear.complete-flag | A flag
A *complete flag* in a space of dimension three is a line through $0$ together with a plane that contains it. In dimension $n$ it is a chain of subspaces, each inside the next, one of each dimension from $1$ to $n - 1$.
:::

In the plane a flag is just a line, so nothing has changed there. But is it an accident of the way we wrote $U$ that it keeps a flag? Let $P$ be any group of matrices whose order is a power of $p$, and let it act on the $p^3$ vectors. When such a group acts, the number of points it fixes agrees with the number of all points, modulo $p$. So the number of fixed vectors is a multiple of $p$. It is not $0$, because the vector $0$ is fixed. So [some other vector is fixed too][^zero], and $P$ keeps the line through it.

Now let $P$ move the planes that contain this line. There are $p + 1$ of them, because [they divide the vectors outside the line][^planes]. This number is $1$ modulo $p$. So one of them is kept, and we have a flag.

[^planes]: Outside the line there are $p^3 - p$ vectors. Each plane around the line contains $p^2 - p$ of them, and each vector lies in exactly one such plane. The quotient is $p + 1$.

[^zero]: The fixed point one has for nothing is what makes the count work. Without $0$, a multiple of $p$ could be none at all.

The same steps, one dimension at a time, show in general that $P$ keeps a flag. And $U$ keeps [only one][^only-one]. So each Sylow subgroup, being a conjugate of $U$, keeps only one flag as well.

[^only-one]: For $n = 3$: a matrix of $U$ adds $ay + bz$ to the first coordinate of $(x, y, z)$. If this is $0$ for all $a$ and $b$, then $y = z = 0$. So a vector fixed by all of $U$ is a multiple of $e_1$. On a line that $U$ keeps, it fixes some vector other than $0$, by the count above. So the line is that of $e_1$. A plane around it that $U$ keeps contains some $(0, y, z)$ other than $0$. If $z \neq 0$, the matrix with $c = 1$ and $a = b = 0$ moves it by $ze_2$, so $e_2$ lies in the plane. If $z = 0$, it is a multiple of $e_2$. So the plane is that of $e_1$ and $e_2$.

:::atom grp.sylow.sylow-of-gl | One Sylow subgroup for each flag
Every Sylow $p$-subgroup of $GL_n(\mathbb{F}_p)$ keeps exactly one complete flag. Every complete flag is kept by exactly one Sylow $p$-subgroup, and the normaliser of that subgroup consists of all the matrices that keep the flag.
:::

So let us count flags. In dimension three there are $1 + p + p^2$ lines to choose from, and then $1 + p$ planes around the line. In general

$$n_p = (1 + p)(1 + p + p^2) \cdots (1 + p + \dots + p^{n-1}) .$$

Sylow's theorem says that $n_p$ is $1$ modulo $p$. Here one need not be told: [it is written on every factor][^fano].

[^fano]: ![fano]
  The seven lines through $0$ in $\mathbb{F}_2^3$, drawn as points, and the seven planes, drawn as lines, one of them as a circle. A flag is a point together with a line through it. One point is marked: around it there are three planes.

::drills flags

## Every group borrows one

To find $U$ we needed no theorem about existence. We counted, and wrote it down. Could a group of which we know nothing borrow its Sylow subgroups from a group in which they can be seen?

It certainly sits inside one. A finite group permutes its own elements by multiplication, and a permutation of $N$ things becomes a matrix [when the things are the vectors of a basis][^basis]. So every group of order $N$ is isomorphic to a group of matrices in $GL_N(\mathbb{F}_p)$, where we have a Sylow $p$-subgroup $U$ before our eyes.

[^basis]: The matrix of the permutation $\sigma$ sends the basis vector $e_i$ to $e_{\sigma(i)}$. Only the identity fixes them all, so nothing is lost.

What such a group $H$ has in common with $U$ is a group of order a power of $p$. But is it large enough to be a Sylow subgroup of $H$? Try it in $S_4$ with $H = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ and the three squares.

::drills the-right-square

For this $H$ one of the three serves, and the other two are too small. That is the right thing to expect: $H$ has no reason to be well placed for the flag, or the square, that we happened to write down. We have to find the right one, and for that we let $H$ move them about.

Let $G$ be the large group, and $P$ a Sylow subgroup of $G$ that we can see. Then $H$ acts on the cosets $gP$, and there are $|G|/|P|$ of them, a number that $p$ does not divide. So not every orbit can have a multiple of $p$ elements. Take a coset $gP$ whose orbit does not. An element of $H$ keeps $gP$ exactly when it lies in $gPg^{-1}$, so

$$|H| = |\text{orbit}| \cdot |H \cap gPg^{-1}| .$$

None of the factors $p$ of $|H|$ is in the first number. All of them are in the second.

:::atom grp.sylow.sylow-descends-to-subgroup | Passing a Sylow subgroup down
Let $P$ be a subgroup of a finite group $G$ whose order is the full power of $p$ in $|G|$, and let $H$ be any subgroup of $G$. Then for some $g$ in $G$ the order of

$$H \cap gPg^{-1}$$

is the full power of $p$ in $|H|$.
:::

:::atom grp.sylow.existence.proof-embed-in-gl | So Sylow subgroups exist
Every finite group $H$ has a subgroup whose order is the full power of $p$ in $|H|$. For let $N$ be the order of $H$. Place $H$ inside $GL_N(\mathbb{F}_p)$ by letting it permute a basis. There $U$ has the full power of $p$ for its order, so some conjugate of $U$ meets $H$ in a subgroup whose order is the full power of $p$ in $|H|$.
:::

This proves Sylow's first theorem again, and it also says what the subgroup is. The conjugates of $U$ are the Sylow subgroups that belong to flags. So some Sylow $p$-subgroup of $H$ is the part of $H$ that lies in the subgroup of a flag. The others are its conjugates by elements of $H$, and so they are [of the same kind][^kind]. The flag may be hard to recognise in terms of $H$, but it is there.

[^kind]: For $h$ in $H$ and a conjugate $V$ of $U$ we have $h(H \cap V)h^{-1} = H \cap hVh^{-1}$.

:::pause
What does the statement about $H \cap gPg^{-1}$ say when the order of $H$ is itself a power of $p$?
+++
Then the full power of $p$ in $|H|$ is $|H|$, so $H \cap gPg^{-1}$ is all of $H$. Every group of order a power of $p$ is, up to isomorphism, a group of matrices with $1$ on the diagonal and $0$ below it. And if $H$ is a $p$-subgroup of any finite $G$, it lies in a conjugate of $P$. Take for $H$ a second Sylow subgroup, and this is the theorem that any two are conjugate.
:::

## The other prime

The same group can have a different picture for each prime. In $GL_2(\mathbb{F}_3)$ we saw the prime $3$ in the lines of the plane. The other prime is $2$, and since $48 = 16 \cdot 3$ its Sylow subgroups have sixteen elements. The matrices that keep a line are only twelve, so no such subgroup can keep a line. What do they belong to?

The matrices permute the four lines. A matrix that keeps all four is [$1$ or $-1$ times the identity][^scalars], so the $48$ matrices give $48/2 = 24$ permutations of four things, and that is all of them. The matrices $1$ and $-1$ form a normal subgroup of order $2$, and it lies in every Sylow $2$-subgroup. So these correspond to the Sylow $2$-subgroups of $S_4$, and there we know the answer.

[^scalars]: It multiplies $e_1$, $e_2$ and $e_1 + e_2$ by numbers. As $a e_1 + b e_2$ is a multiple of $e_1 + e_2$ only for $a = b$, the numbers are equal, and then all vectors are multiplied by the same number.

:::atom grp.sylow.eg-gl2-f3 | The same group at the prime two
The Sylow $2$-subgroups of $GL_2(\mathbb{F}_3)$ belong to the ways of splitting the four lines of the plane into two pairs. There are three such subgroups, each of order $16$, and each is its own normaliser.
:::

So the lines carry the one prime, and [the pairings of the lines][^lines] carry the other.

[^lines]: ![lines]
  The nine points, with $0$ in the middle and the coordinates $-1, 0, 1$. The four lines through $0$ are split into two pairs, thick and thin. There are two more ways to do it.

::drills other-prime

::live grp-sylow/own-matrix show=pairs

:::recall guess
How did you want to count the subgroups of order $3$? Which things did the counting for us here, and what must be true of such things?
:::

## What to take with you

- To understand a Sylow subgroup, ask what it belongs to. If the group moves these things as it conjugates the subgroups, and different things have different subgroups, then the normaliser is what keeps the thing in place, and there are as many Sylow subgroups as things.
- A group of order a power of $p$ cannot move everything in a set whose size $p$ does not divide. Offer it such a set, and it will show you something it keeps.
- If a Sylow subgroup can be seen in a large group, each smaller group inside has one too, but one may first have to conjugate.
- The things to look for depend on the prime. Another prime is another picture of the same group.

:::write whole-proof proof | Counting things, from memory
Let a finite group $G$ act on a set $X$ that is not empty, and let $p$ be a prime. For each $x$ in $X$ let $P_x$ be a Sylow $p$-subgroup of $G$. Suppose that different $x$ have different $P_x$, and that $gP_xg^{-1} = P_{gx}$ for all $g$ and $x$. Prove that every Sylow $p$-subgroup of $G$ is $P_x$ for exactly one $x$, and that the normaliser of $P_x$ is the stabiliser of $x$.
+++ hint
Any two Sylow $p$-subgroups are conjugate.
+++
There is some $x$ in $X$. Let $Q$ be a Sylow $p$-subgroup of $G$. It is conjugate to $P_x$, so $Q = gP_xg^{-1} = P_{gx}$ for some $g$. So $Q$ belongs to the thing $gx$, and to no other, because different things have different subgroups.

An element $g$ normalises $P_x$ exactly when $gP_xg^{-1} = P_x$. This says $P_{gx} = P_x$. As different things have different subgroups, it is the same as $gx = x$.
:::

## Problems

The second contains a mistake for you to find. The last is harder than the others.

::problem x.grp.sylow.sylow-in-concrete-groups.02

::problem x.grp.sylow.sylow-in-concrete-groups.08

::problem x.grp.sylow.sylow-in-concrete-groups.19

::problem x.grp.sylow.sylow-in-concrete-groups.15
