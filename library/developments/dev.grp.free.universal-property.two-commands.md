---
id: dev.grp.free.universal-property.two-commands
title: What may one choose freely?
status: draft
commission: the reading "which-maps-free-group-allow" of the inquiry "free" in docs/proposals/levels
mathematics: dev.grp.free.universal-property.two-commands/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A machine knows two commands, $a$ and $b$, and for each of them "undo", $a^{-1}$ and $b^{-1}$. A program is a word in these four signs, and it is carried out from right to left, like maps that are written one before the other. What the commands do is not fixed yet. That is up to you.

Before a program runs, a small helper shortens it. *Whenever a command and its "undo" stand side by side, the helper strikes out both.* The shortened program must do the same as the long one.

Let the machine turn a square of cardboard, and let $a$ be a quarter turn and $b$ a reflection. Or let it mix cards. Or let it calculate with rational numbers, where $a$ adds $3$ and $b$ multiplies by $2$.

:::write guess line | Which meanings are allowed?
Which conditions must your two commands fulfil, so that the helper never does any harm? And if the helper is also allowed to exchange the neighbours $a$ and $b$?
:::

## The helper does no harm

Each command must be something that can be undone, and in both orders: the helper strikes out $a\,a^{-1}$ and also $a^{-1}a$. With whole numbers only, doubling would not do. It can be taken back, but there is no halving of $1$ that a doubling could take back. Let us collect everything that the machine can do in a group $G$, for example the group of the eight motions of the square. Choose an element $g$ of $G$ for $a$ and an element $h$ for $b$. *Is there any further condition?*

A word gets a *value* in $G$: write $g$ for $a$, $h$ for $b$, $g^{-1}$ for $a^{-1}$, $h^{-1}$ for $b^{-1}$, and multiply. If the helper strikes out $a\,a^{-1}$ somewhere, then in the product $g\,g^{-1}$ is left out, and this is the identity. *So the value does not change.* This holds in every group and for all $g$ and $h$.

:::pause
So what is the value of a word and of [its reduced form](/read/dev.grp.free.reduced-words.dead-ends)?
+++
The same. One comes from the word to its reduced form by striking out pairs, and no step changes the value.
:::

Now take the free group $F(a,b)$. Its elements are the reduced words, and the product of two of them is the reduced form of the one after the other. The value of $uv$ is the value of $u$ times that of $v$. And for the reduced form the value is the same. So the value is a homomorphism $F(a,b) \to G$. And no other homomorphism sends $a$ to $g$ and $b$ to $h$, because it must send each word to the product of the values of its letters.

:::atom grp.free.universal-property | Free choice
Let $X$ be a set and $G$ a group. For *each* map $\varphi \colon X \to G$ there is exactly one homomorphism $f \colon F(X) \to G$ with $f(x) = \varphi(x)$ for all $x$ in $X$. It sends each word to its value. Its image is the subgroup that the elements $\varphi(x)$ generate.
:::

This is called the *universal property* of the free group. There is the same sentence for vector spaces over one field: [each choice of images for the vectors of a basis comes from a linear map](/atom/lin.maps.existence), and [from only one](/atom/lin.maps.agreement). There the images of the basis vectors can be chosen freely, here the images of the letters.

## The second helper

What if the helper may also exchange $a$ or $a^{-1}$ with $b$ or $b^{-1}$ when they are neighbours? Then it can bring all $a^{\pm1}$ to the left and strike out, and every word becomes $a^mb^n$. Here $m$ is the number of the $a$ minus the number of the $a^{-1}$, and $n$ is the same for $b$. No move changes these two numbers. So each word has only one such form, and if one writes two words one after the other, the pairs $(m,n)$ are added. *The group is now $\mathbb Z^2$*, and $a$ and $b$ stand for $(1,0)$ and $(0,1)$. Choose two motions of the square and see what the two helpers do.

::live grp-free/commands

:::write commuting proof | The condition for $\mathbb Z^2$
Let $g$ and $h$ be elements of a group $G$. Show that there is a homomorphism $\mathbb Z^2 \to G$ with $(1,0) \mapsto g$ and $(0,1) \mapsto h$ exactly if $gh = hg$.
+++ hint
In one direction, look at $(1,0) + (0,1)$. In the other direction, write down what the homomorphism must be.
+++
If there is such a homomorphism $f$, then $gh = f((1,0) + (0,1)) = f((0,1) + (1,0)) = hg$.

Now let $gh = hg$. Then all powers of $g$ and $h$ commute as well. Put $f(m,n) = g^m h^n$. Then $f(m,n)\,f(m',n') = g^m h^n g^{m'} h^{n'} = g^{m+m'} h^{n+n'} = f(m+m', n+n')$.
:::

:::atom grp.free.false-z-squared-is-free | One relation is enough to spoil it
"$\mathbb Z^2$ is free on $(1,0)$ and $(0,1)$, since each element is $m(1,0) + n(0,1)$ in exactly one way."

No. If one sends the two to motions of the square that do not commute, no homomorphism of $\mathbb Z^2$ does this. That each element can be written in one way as a *sum in a fixed order* is not enough.
:::

So one can count. Into a finite group $G$ there are exactly $|G|^2$ homomorphisms from $F(a,b)$, one for each pair. For the motions of the square these are $8^2 = 64$. From $\mathbb Z^2$ there are only as many as there are pairs that commute, and these are $40$. For the identity and the half turn commute with all $8$ motions. A quarter turn commutes only with the $4$ turns. And a reflection commutes with $4$ motions: the identity, the half turn, itself and the reflection in the perpendicular line. This gives $2\cdot8 + 2\cdot4 + 4\cdot4 = 40$.

:::atom grp.free.homs-from-a-free-group | Counting
Let $G$ be a finite group and $F_n$ the free group on $n$ letters. There are exactly $|G|^n$ homomorphisms $F_n \to G$. The surjective ones belong to the lists of $n$ elements that generate $G$.
:::

:::recall guess
The first helper is harmless for all commands that can be undone, in both orders. The second one is harmless exactly if the two commands commute.
:::

::drills choose

## Meanings that say nothing

One may also give a letter the meaning "do nothing". Then this letter vanishes from every word. *Striking out a letter everywhere is a homomorphism*, $F(a,b) \to F(a,b)$ with $a \mapsto \epsilon$ and $b \mapsto b$.

This solves a puzzle. Which word is not empty, but becomes empty if one of the two letters is struck out, no matter which? The word $aba^{-1}b^{-1}$ does it. It is called the *commutator* of $a$ and $b$. It is the cord of [the picture on two nails that falls when either nail is pulled out][^nails]. In the language of homomorphisms, the word lies in two kernels at once.

[^nails]: *The cord.* Read $a$ as "once around the first nail" and $b$ as "once around the second". [There](/read/dev.top.turns.two-nails.picture-on-two-nails) one can see why the picture really hangs. To pull out a nail is to give its letter the meaning "do nothing".

:::pause no
In $aba^{-1}b^{-1}$ the exponents of $a$ have the sum $0$, and those of $b$ too. For two letters this is just what is needed. Does a word in *three* letters vanish with each letter that is struck out, if all three sums are $0$?
+++
No. Look at $aba^{-1}b^{-1}$ as a word in $a$, $b$ and $c$. All three sums are $0$. But if $c$ is struck out, nothing changes. When one of two letters is gone, only one is left, and for words in one letter the sum decides. When one of three is gone, two are left, and there it does not.
:::

Take the word $w = aba^{-1}b^{-1}$, and use it like a single letter: $w\,c\,w^{-1}c^{-1}$. If $a$ or $b$ is struck out, $w$ becomes empty, and $c\,c^{-1}$ is left. If $c$ is struck out, $w\,w^{-1}$ is left. This goes on. Suppose that $w_n$ is a reduced word in $n$ letters, not empty, that vanishes with each of them, and take a new letter $x$. In $w_n\,x\,w_n^{-1}x^{-1}$ no pair stands side by side, for $x$ occurs in neither $w_n$ nor $w_n^{-1}$. If one of the old letters is struck out, $x\,x^{-1}$ is left, and without $x$ it is $w_nw_n^{-1}$. If $w_n$ has $L_n$ letters, the new word has $L_{n+1} = 2L_n + 2$. So $L_{n+1} + 2 = 2(L_n + 2)$, and from $L_1 = 1$ we get $L_n + 2 = 3\cdot2^{n-1}$.

:::atom grp.letters.nails | For any number of letters
Put $w_1 = x_1$ and $w_{n+1} = w_n\,x_{n+1}\,w_n^{-1}\,x_{n+1}^{-1}$. The word $w_n$ is reduced and has $3 \cdot 2^{n-1} - 2$ letters. If any one of its $n$ letters is struck out everywhere, the empty word is left.
:::

So a picture can be hung on $n$ nails so that it falls as soon as any one of them is pulled out. And it really hangs before. For $w_n$ is reduced and not empty, so it is not $e$, and [no reduced word in the loops once around each nail, except the empty one, can be pulled together][^plane].

[^plane]: Let there be at least one nail. Turn the plane so that no two nails stand one above the other. Draw a rectangle round all nails, with upright sides, and cut it by upright lines between neighbouring nails. Then each of the $n$ small rectangles has one nail inside. Pull everything outside the large rectangle straight to the nearest point of its border, and in each small rectangle pull everything away from the nail to the edges. On the edges nothing moves, so the motions fit together. What is left is the net of all edges. The lower edges and the upright ones form a tree that contains all corners. Each of the $n$ upper edges closes one loop, and this loop goes once around one nail. By [the theorem on nets](/read/dev.top.coverings.graph-free.spider-on-a-cube) these $n$ loops form a free basis. If a nail is pulled out, its small rectangle is filled, so its loop can be pulled together to a point. The remaining loops still form a free basis. For take a point a little above the middle of the upper edge of this rectangle, and push the rectangle along the rays from this point to its lower edge and its two upright ones. This moves nothing on these three edges. What is left is the net without this one upper edge. The same tree contains all its corners, and the other upper edges close the other loops.

::drills strike

## Every group is a picture of a free one

Now turn the question round. A group $G$ is given, and some elements $g_1, \dots, g_n$ generate it. Take $n$ letters and send $x_i$ to $g_i$. *That is allowed*, for everything is allowed. The image is the subgroup generated by the $g_i$, so it is all of $G$.

:::atom grp.free.every-group-a-quotient | Every group is a quotient
If $G$ is generated by $n$ elements, there is a surjective homomorphism $F_n \to G$. If $N$ is its kernel, then $G \cong F_n/N$.
:::

By [dividing out the kernel](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel) one gets every group from a free one, also if no finite list generates it. Then one can take one letter $x_g$ for each element $g$ of $G$, and send $x_g$ to $g$. A word whose value in $G$ is $e$ is called a *relation* between the chosen generators. So the kernel consists of the reduced words that are relations. One can also go the other way, and [define a group by its relations](/read/dev.grp.free.von-dyck.two-short-rules).

The empty word is always in the kernel. If one takes all elements of $G$ as generators, the word $x_e$ is in it too. With other generators it can happen that the empty word is the only reduced word in the kernel, as for the letters of a free group.

:::atom grp.free.basis-criterion | Free basis
Elements of a group are a *free basis* of the subgroup that they generate, if no reduced word in them, except the empty one, is the identity. Then this subgroup is a free group with these elements as letters.
:::

How can one know this, if there are infinitely many words to test? For two certain matrices it is enough to [watch one point](/read/dev.grp.free.ping-pong.four-jumps).

:::pause
Let $f \colon G \to F(a,b)$ be a surjective homomorphism from any group onto the free one. Why does $G$ contain a copy of $F(a,b)$?
+++
Choose an element $g$ with $f(g) = a$ and an element $h$ with $f(h) = b$. There is a homomorphism $s \colon F(a,b) \to G$ with $a \mapsto g$ and $b \mapsto h$. Then $f \circ s$ sends $a$ to $a$ and $b$ to $b$, so it is the identity. So $s$ is injective, and its image is a copy.
:::

For $\mathbb Z^2$ in place of the free group this can fail, because $g$ and $h$ need not commute. For instance $F(a,b) \to \mathbb Z^2$ with $a \mapsto (1,0)$ and $b \mapsto (0,1)$ is surjective. But [two elements of a free group commute only if they are powers of one element](/atom/grp.free.commuting-elements), so $F(a,b)$ contains no copy of $\mathbb Z^2$. *Who is free can be found again wherever they appear as an image.*

::drills images

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To give a homomorphism from a free group, choose the images of the letters. There is nothing to check.
- The reason is small. Striking out a letter beside its partner never changes a value.
- For other groups one must check the relations between the generators, as $gh = hg$ for $\mathbb Z^2$.
- To strike out a letter everywhere is a homomorphism too.
- A group with $n$ generators is a quotient of the free group on $n$ letters. The kernel holds the relations.
:::

## Problems

:::write any-two proof | Any two of three
Find a reduced word in $a$, $b$, $c$ with the following property. If *one* letter is struck out everywhere, no matter which, something is left. If *two* letters are struck out, no matter which, nothing is left.
+++ hint
What must hold for the sums of the exponents?
+++ hint
For two letters there is $aba^{-1}b^{-1}$. Make use of it for each pair of letters.
+++
Write $[x,y]$ for $xyx^{-1}y^{-1}$ and take
$$w = [a,b]\,[a,c]\,[b,c] = aba^{-1}b^{-1}\;aca^{-1}c^{-1}\;bcb^{-1}c^{-1} .$$
In this word no letter stands beside its partner, so it is reduced. If $x$ or $y$ becomes $\epsilon$, then $[x,y]$ becomes $\epsilon$. So if $a$ is struck out, $[b,c]$ is left, if $b$ is struck out, $[a,c]$, and if $c$ is struck out, $[a,b]$. None of these is empty. If two letters are struck out, in each of the three brackets at least one letter is missing, and nothing is left.

(The word in the text does not do it. For $[[a,b],c]$ already one missing letter is too many.)
:::

:::write onto-s3 proof | How often is $S_3$ an image?
(a) How many homomorphisms $F(a,b) \to S_3$ are there, and how many of them are surjective?

(b) How many normal subgroups $N$ of $F(a,b)$ have a quotient $F(a,b)/N \cong S_3$?
+++ hint
In (a), which pairs do not generate $S_3$? Such a pair lies in a smaller subgroup.
+++ hint
In (b), when do two surjective homomorphisms have the same kernel? How many automorphisms has $S_3$?
+++
(a) There are $6^2 = 36$. A pair does not generate $S_3$ exactly if both elements lie in a proper subgroup. The subgroup with three elements has $9$ pairs. Each of the three subgroups with two elements has $4$ pairs, and the pair $(e,e)$ lies in all of them. So there are $9 + 3 \cdot 3 = 18$ such pairs, and $18$ surjective homomorphisms are left.

(b) *$S_3$ has exactly six automorphisms.* An automorphism permutes the three elements of order $2$. These generate $S_3$, so it is known from this permutation, and there are at most six. If one conjugates with $\pi$, the exchange $(i\,j)$ becomes $(\pi(i)\,\pi(j))$. So the six elements $\pi$ give all six permutations of the three exchanges.

Each such $N$ is the kernel of a surjective homomorphism. Let $f$ and $f'$ be surjective with the same kernel $N$. Then both make an isomorphism from $F(a,b)/N$ to $S_3$, and $f' = \alpha \circ f$ with an automorphism $\alpha$ of $S_3$. Conversely $\alpha \circ f$ has the same kernel as $f$, and for different $\alpha$ these homomorphisms are different, because $f$ is surjective. So each $N$ belongs to $6$ homomorphisms, one for each automorphism of $S_3$, and there are $18 : 6 = 3$ such subgroups.
:::

::problem x.grp.letters.shorter-cord
