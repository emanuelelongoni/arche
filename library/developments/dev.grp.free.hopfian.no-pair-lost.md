---
id: dev.grp.free.hopfian.no-pair-lost
title: When can two words replace the two letters?
status: draft
commission: the reading "how-one-tell-rank-free" of the inquiry "free" in docs/proposals/levels
mathematics: dev.grp.free.hopfian.no-pair-lost/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

In [the free group](/read/dev.grp.free.reduced-words.dead-ends) on $a$ and $b$ take the two words
$$x = abbab, \qquad y = bab .$$
Try to write $a$ and $b$ as products of $x$, $y$ and their inverses.

It works. First $xy^{-1} = ab$. Then $y\,y\,x^{-1} = b$. So $x$ and $y$ generate everything, and one could use them in place of the letters. *But could they still obey some long relation that nobody has seen yet?* The letters $a$ and $b$ obey none. For $x$ and $y$ we do not know it.

Before you answer, look at something small. In $S_3$ there are $36$ pairs $(g,h)$. Replace each pair by the pair $(ghhgh,\ hgh)$.

:::write guess line | Pairs and relations
Does every pair come out again in some place, or are some lost? And what could this have to do with relations between $x$ and $y$?
:::

## It is not as with vectors

For vectors one would argue as follows. Two vectors that generate the plane are a basis. For if they obeyed a relation, one could solve it for one of them, and the other one alone would generate the plane.

In a group a relation need not let us write one generator with the others. Already in $\mathbb Z$ this breaks. The numbers $2$ and $3$ generate $\mathbb Z$, for $3 - 2 = 1$. Neither can be left out. And still they obey the relation $2 + 2 + 2 = 3 + 3$.

:::atom grp.free.false-generating-set-of-free-group-is-a-basis | Generators with a relation
"If elements of a free group generate it, they are a free basis."

No. The group $\mathbb Z$ is free on one letter, and $2$ and $3$ generate it.
:::

Here there are more generators than letters, two in place of one. In our question their number is right. This will turn out to be what matters.

## No pair is lost

Let $G$ be any group, and write $x(g,h)$ for the value of the word $x$ if one puts $g$ for $a$ and $h$ for $b$. From a pair $(g,h)$ we make the pair $(x(g,h),\ y(g,h))$.

*From the new pair one can calculate the old one.* For $b = y\,y\,x^{-1}$ holds for the letters, so it holds for [everything that is put in their place](/read/dev.grp.free.universal-property.two-commands). In the same way one gets $a = x\,y^{-1}\,b^{-1}$. So two different pairs never give the same new pair.

:::pause
Let $G$ be finite. Why does every pair come out?
+++
There are $|G|^2$ pairs, and different ones give different new pairs. An injective map from a finite set to itself is surjective.
:::

In the drawing each small square is a pair of elements of $S_3$. Its row is $g$ and its column is $h$. Press a pair to see what it becomes.

::live grp-free/pairs

Try other words too. If a pair is lost, the two words cannot generate the free group. If none is lost in $S_3$, it does not follow that they generate it, as $a$ and $b^7$ show. In $S_3$ the seventh power of each element is the element itself, so every pair stays where it is. But send $a$ to $0$ and $b$ to $1$ in $\mathbb Z/7$. Then both words go to $0$ and $b$ does not, so they do not generate $b$.

::drills pairs

## What finite groups can lend

Now suppose that $x$ and $y$ obey a relation. This is a reduced word $R$ in two letters, not empty, with $R(x,y) = e$ in $F(a,b)$.

Then in every group $R(x(g,h),\,y(g,h)) = e$ for all $g$ and $h$. In a *finite* group every pair $(g',h')$ has the form $(x(g,h),\,y(g,h))$, since no pair is lost. *So $R(g',h') = e$ for all pairs in all finite groups.*

That sounds very unlikely. There are so many finite groups, and one word $R$ would have to be the identity for all their pairs. Is there such a word?

## A point walks along a row

Take the word $aba^{-1}b^{-1}$. We look for permutations $\alpha$ and $\beta$ of finitely many points for which $\alpha\beta\alpha^{-1}\beta^{-1}$ is not the identity. One point that moves is enough.

[Draw five points in a row][^row], $0, 1, 2, 3, 4$. The four letters shall carry the point $0$ along the row, one step for each letter. Permutations are carried out from right to left. So $\beta^{-1}$ carries $0$ to $1$, then $\alpha^{-1}$ carries $1$ to $2$, then $\beta$ carries $2$ to $3$, and $\alpha$ carries $3$ to $4$. For $\alpha$ and $\beta$ themselves this means
$$\beta\colon 1 \mapsto 0,\ 2 \mapsto 3, \qquad \alpha\colon 2 \mapsto 1,\ 3 \mapsto 4 .$$

[^row]: ![row]
  The word $aba^{-1}b^{-1}$, read from right to left. An arrow to the left belongs to an inverse letter.

:::pause
Do these prescriptions contradict each other? And how does one make permutations of them?
+++
No point gets two images, and no two points get the same image. So for $\beta$ three points have no image yet, and three points are not used as an image yet. Pair them in any way. The same works for $\alpha$. Then both are permutations, and $\alpha\beta\alpha^{-1}\beta^{-1}$ carries $0$ to $4$.
:::

:::write row-proof proof | Every word can be seen in a finite group
Let $y_1y_2\cdots y_\ell$ be a reduced word with $\ell \ge 1$ letters. Show that there are a finite group and a choice of elements for the letters, for which the value of the word is not the identity.
+++ hint
Take the points $0, \dots, \ell$. When could the prescriptions for one letter contradict each other?
+++
The last letter $y_\ell$ shall carry $0$ to $1$, the one before it $1$ to $2$, and so on, until $y_1$ carries $\ell - 1$ to $\ell$. If a letter in the word is an inverse $x^{-1}$, this prescribes for $x$ a step back.

For the letter $x$ a point $j$ could get two images only if they are $j-1$ and $j+1$. Then the two letters that belong to the steps between $j-1$ and $j$ and between $j$ and $j+1$ are $x^{-1}$ and $x$. They stand side by side in the word and are inverse to each other. That does not happen in a reduced word. In the same way two points could have the same image $j$ only if they are $j-1$ and $j+1$. Again a letter would stand beside its inverse.

So for each letter the prescriptions are an injective map from some of the points to some of them. As many points have no image yet as are not used as an image, so one can complete the map to a permutation. The group of all permutations of the $\ell + 1$ points is finite, and the value of the word carries $0$ to $\ell$.
:::

:::atom grp.free.residually-finite | Finite groups see every word
For each element $g \neq e$ of a free group there is a homomorphism to a finite group that does not send $g$ to $e$.
:::

[Three roots of an equation overlook the cord $a^2ba^{-2}b^{-1}$](/read/dev.top.turns.two-nails.picture-on-two-nails), which hangs on two nails. A row of seven points sees it, and for every reduced word that is not empty there is such a row.

Groups with this property are called [*residually finite*][^resid].

[^resid]: *Residually finite* groups are those in which each element other than $e$ can be told from $e$ in some finite image. The integers are another example: $n \ne 0$ is not $0$ in $\mathbb Z/m$ if $m > |n|$. Not all groups are so. There is [an infinite group with no finite image but the trivial one](/read/dev.grp.free.higman-relations-no-finite-quotients.four-in-a-circle).

So there is no relation $R$. Everything fits together.

:::atom grp.free.hopfian | The right number of generators
If $n$ elements generate the free group on $n$ letters, they are a free basis. In other words, every surjective homomorphism $F_n \to F_n$ is an isomorphism.
:::

A group in which every surjective homomorphism to itself is an isomorphism is called *Hopfian*. The same count works for every group that has finitely many generators and is residually finite. But in general one may not put any elements in the place of the generators, so one counts homomorphisms to a finite group instead of pairs. The last problem does this. *Every group with these two properties is Hopfian.*

:::recall guess
Every pair comes out again. A relation between $x$ and $y$ would have to hold for all pairs in all finite groups, and no reduced word except the empty one does that.
:::

::drills finite

## The number is right

Could fewer words do it? *Count homomorphisms to the group with two elements.* From the free group on $n$ letters there are $2^n$, because each letter may go to either element. If $k$ words generate this group, a homomorphism is known from what it does with these $k$ words. So there are at most $2^k$, and $2^n \le 2^k$.

:::atom grp.free.free-group-needs-rank-generators | Never fewer
The free group on $n$ letters is generated by $n$ elements and by no fewer.
:::

:::atom grp.free.rank | Rank
All free bases of a free group have the same number of elements. It is called the *rank*.
:::

And with *more* than $n$ words? They may generate $F_n$, as $2$ and $3$ generate $\mathbb Z$. But then they always obey a relation. For if they obeyed none, they would be a free basis with the wrong number of elements.

[Three cases][^three] are left for $k$ words that generate $F_n$. If $k < n$, there are none. If $k = n$, they are a free basis. If $k > n$, they obey a relation.

[^three]: *With vectors* it is the same: too few do not generate, the right number is a basis, too many are dependent. But the proof is another one. For vectors one divides by a coefficient that is not $0$. In a group there need not be anything like it: in $\mathbb Z$ one cannot divide $3$ by $2$.

With infinitely many letters this breaks down. Send the first of the letters $x_1, x_2, x_3, \dots$ to $e$ and each other one to the letter before it. This homomorphism is surjective, but $x_1$ goes to $e$.

::drills how-many

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $n$ words generate the free group on $n$ letters, there is no relation between them. One need not look for one.
- The reason is a count in finite groups. An injective map from a finite set to itself loses nothing.
- Finite groups can lend this to a group with finitely many generators, if each element other than $e$ can be told from $e$ in some finite image. Then every surjective homomorphism of the group to itself is injective.
- To see a reduced word in a finite group, let a point walk along a row, one step for each letter.
- Fewer than $n$ words never generate the free group on $n$ letters. More than $n$ words that generate it always obey a relation.
:::

## Problems

:::write lists proof | Which lists can replace the letters?
Decide for each pair whether it is a free basis of $F(a,b)$.

(a) $ab,\ ab^2$

(b) $a^2,\ b$

(c) $aba^{-1},\ b$

(d) $a,\ b\,ab\,a^{-1}b^{-1}$
+++ hint
If you believe in a pair, write $a$ and $b$ with it. If not, look for a homomorphism that shows that the pair does not generate everything. Sums of exponents often help.
+++ hint
In (d) the sums of exponents do not help. Look for two pairs in $S_3$ that give the same new pair. Take reflections.
+++
(a) Yes. $(ab)^{-1}ab^2 = b$, and then $a = ab \cdot b^{-1}$. They generate, and their number is right.

(b) No. Send $a$ to $1$ and $b$ to $0$ in $\mathbb Z/2$. Then $a^2$ and $b$ both go to $0$, but $a$ does not.

(c) No. Send $a$ to $1$ and $b$ to $0$ in $\mathbb Z$. Both go to $0$, but $a$ does not.

(d) No. Here the sums of the exponents are $(1,0)$ and $(0,1)$ as for the letters, so in commutative groups one sees nothing. Take $S_3$ and calculate $y(g,h) = h\,(ghg^{-1}h^{-1})$. Let $g$ and $h$ be two different reflections. Each is its own inverse, so $ghg^{-1}h^{-1} = (gh)^2$. As $gh$ has the order $3$, $(gh)^2 = (gh)^{-1} = hg$, so $y(g,h) = h\,h\,g = g$. For a fixed $g$ both other reflections $h$ give the same pair $(g,g)$, and $h = g$ gives it too. So pairs are lost, and $x$, $y$ do not generate $F(a,b)$.
:::

:::write squares proof | A group for one word
(a) Show that $a^2b^2a^{-2}b^{-2}$ has the value $e$ for all pairs in $S_3$.

(b) Find a finite group and a pair for which it is not $e$.

(c) Is there a single finite group in which every reduced word except the empty one has a value other than $e$ for some pair?
+++ hint
Which elements of $S_3$ are squares?
+++
(a) The squares in $S_3$ are $e$ and the two turns by a third. They commute with each other.

(b) In $A_4$ each cycle of length three is a square, for $g = (g^{-1})^2$ if $g^3 = e$. Take $g = (1\,2\,3)$ and $h = (1\,2\,4)$. Then $g^2 = g^{-1}$ and $h^2 = h^{-1}$ do not commute, since $g$ and $h$ do not: with the right factor first, $gh$ carries $1$ to $2$ to $3$, and $hg$ carries $1$ to $2$ to $4$. So the value is not $e$.

(c) No. If the group has $m$ elements, then $g^m = e$ for all its elements. So the word $a^m$ has the value $e$ for each pair.
:::

:::write hopf proof | Any group with these two properties
Let $G$ be generated by finitely many elements, and for each $g \neq e$ in $G$ let there be a homomorphism to a finite group that does not send $g$ to $e$. Show without looking back: every surjective homomorphism $\varphi \colon G \to G$ is injective.
+++ hint
Fix a finite group $Q$. How many homomorphisms $G \to Q$ are there? What does $\varphi$ do with them?
+++
Let $\varphi(g) = e$ and suppose $g \neq e$. There are a finite group $Q$ and a homomorphism $f \colon G \to Q$ with $f(g) \neq e$. A homomorphism $G \to Q$ is known from the images of the finitely many generators, so there are only finitely many. Send each such $\psi$ to $\psi \circ \varphi$. If $\psi \circ \varphi = \psi' \circ \varphi$, then $\psi = \psi'$ on $\varphi(G) = G$. So this map from a finite set to itself is injective, and so it is surjective. So $f = \psi \circ \varphi$ for some $\psi$. But then $f(g) = \psi(e) = e$, a contradiction.
:::
