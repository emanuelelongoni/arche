---
id: dev.grp.homs.kernel.which-subgroups
title: Which subgroups are kernels?
status: draft
commission: kernels in docs/proposals/levels/designs/homs.yaml
checks: dev.grp.homs.kernel.which-subgroups/checks/
purpose: >-
  For a reader who knows what a homomorphism and a quotient group are: the kernel, how it determines every other
  fibre, why it is normal, and why every normal subgroup is a kernel.
raised: 2026-12-27
assumes:
  - {atom: grp.homs.homomorphism, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
---

The [sign][^sign] sends the six permutations of three letters, which form the group $S_3$, to $1$ and $-1$. Three of them go to $1$, namely $e$, $(1\,2\,3)$ and $(1\,3\,2)$. The sign is a [homomorphism][^hom], and $1$ is the identity of the group in which it takes its values.

[^sign]: It is $1$ for a product of an even number of swaps, and $-1$ for a product of an odd number.

[^hom]: A homomorphism $f$ satisfies $f(ab) = f(a)f(b)$ for all $a$ and $b$. It then sends $e$ to $e$, and $a^{-1}$ to $f(a)^{-1}$. We write $e$ for the identity of every group.

Now let us wish for another one. Is there a homomorphism $f$ from $S_3$ to some group that sends $e$ and $(1\,2)$ to the identity, and nothing else?

:::pause
Suppose that there is one. What does it do to $(1\,3)(1\,2)(1\,3)^{-1}$?
+++
Write $t$ for $(1\,3)$. The value is $f(t) \cdot e \cdot f(t)^{-1} = e$. But [$(1\,3)(1\,2)(1\,3)^{-1}$ is $(2\,3)$][^conjugate]. So $f$ sends $(2\,3)$ to the identity as well, and we did not want that.
:::

The wish cannot be fulfilled, in whatever group we look for the values. So the elements that a homomorphism sends to the identity cannot be chosen at will. Which sets of elements can occur?

[^conjugate]: ![conjugate]
  Exchange $1$ and $3$, then exchange $1$ and $2$, and then exchange $1$ and $3$ back. The result exchanges $2$ and $3$. The arrow exchanges $1$ and $3$. It carries the strong line, which joins the two numbers that are exchanged. Products are read from right to left.

:::write guess short | A guess
What must be true of a set of elements of a group $G$, if it consists of exactly those elements that some homomorphism sends to the identity? Write down all the properties that you can think of. Do you believe that your list is complete?
:::

::drills products

:::atom grp.homs.kernel-image-subgroups | Kernel and image
Let $f \colon G \to H$ be a homomorphism. Its *kernel* $\ker f$ is the set of the elements of $G$ that are sent to $e$. It is a subgroup of $G$.

Its *image* $\operatorname{im} f$ is the set of all values. It is a subgroup of $H$.
:::

Both contain $e$, since $f(e) = e$. If $f(a) = e$ and $f(b) = e$, then $f(ab) = e$ and $f(a^{-1}) = e$. And for two values, $f(a)f(b) = f(ab)$ and $f(a)^{-1} = f(a^{-1})$ are values again.

:::aloud
$\ker f$ | the kernel of f
$\operatorname{im} f$ | the image of f
:::

::drills two-subgroups

What we did with $S_3$ can be done in every group. If $f(k) = e$, then

$$f(gkg^{-1}) = f(g)\,e\,f(g)^{-1} = e .$$

So if $k$ lies in the kernel, so does every conjugate $gkg^{-1}$. In other words, the kernel is normal.

## All fibres from one

Suppose that we know the kernel of $f$, and the value of $f$ at one element $a$. Where else does $f$ take this value?

For each value that $f$ takes, the elements that go to it form a *fibre* of $f$. If $f(b) = f(a)$, then $f(a^{-1}b) = f(a)^{-1}f(b) = e$, and so $a^{-1}b$ lies in the kernel. This can be read backwards. And one may do the same on the other side, with $ba^{-1}$.

:::atom grp.homs.fibres-of-homomorphism | The fibres of a homomorphism
Let $f$ be a homomorphism with kernel $N$. Then

$$f(a) = f(b) \quad\text{exactly when}\quad a^{-1}b \in N .$$

So the elements that have the same value as $a$ form the coset $aN$. It is also the coset $Na$.
:::

The sign has two fibres on $S_3$. One is the kernel $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$, and the other consists of the three swaps. It is the coset of $(1\,2)$, and also the coset of $(1\,3)$.

The kernel is only one of the fibres. But it knows all the others, for they are [its translates][^fibres]. It does not say which elements of the group of values are reached. It says which elements of $G$ are sent to the same place. And that each fibre is a left coset and a right coset of the kernel gives a second reason for the kernel to be normal. The first reason takes one element of the kernel and calculates a conjugate. The second conjugates nothing. It describes one set, the elements with the same value as $a$, in two ways.

[^fibres]: ![fibres]
  The map $x \mapsto 8x$ from $\mathbb{Z}/12$ to itself takes three values. Above each value stand the elements that go there. The kernel is the dark column.

::live grp-homs/own-map

::drills one-fibre

To see whether an arbitrary map is injective, one has to show that $f(a) = f(b)$ forces $a = b$, whatever the common value is. For a homomorphism it is enough to look at the elements that go to $e$. If there is only one, every other fibre has only one element too. And if $f$ is injective, only $e$ can go to $e$.

:::atom grp.homs.injective-iff-trivial-kernel | Injective homomorphisms
A homomorphism is injective exactly when its kernel is $\lbrace e \rbrace$.
:::

We have used inverses all the time. A collision $f(a) = f(b)$ was carried to the identity by multiplying with $a^{-1}$. Without inverses this argument is not at hand, and the statement can fail.

:::atom grp.homs.false-trivial-kernel-monoid | Where there are no inverses
*"A map that respects an associative multiplication and the identity is injective if it sends only the identity to the identity."*

Take the numbers $0, 1, 2$, and let the product of two of them be the larger one. The identity is $0$. Send $0$ to $0$, and $1$ and $2$ to $1$. This respects the product, and only $0$ goes to $0$. But $1$ and $2$ [have the same value][^larger].
:::

[^larger]: ![larger]
  Only one arrow ends at $0$, but two end at $1$. A product with the factor $1$ or $2$ is never $0$, so nothing carries these two arrows back to $0$.

::drills one-value-once

## Every normal subgroup

A kernel is normal. Now let $N$ be any normal subgroup of a group $G$. Is it the kernel of something? We need a group, and a homomorphism into it, and all that we are given is $G$ and $N$.

:::pause
Which group can be made from $G$ and $N$? And which map goes from $G$ to it?
+++
The quotient group $G/N$, and the map that sends $a$ to its coset $aN$. It is a homomorphism, since $abN = (aN)(bN)$: this is how cosets are multiplied. And $aN$ is the identity of $G/N$ exactly when $a$ lies in $N$.
:::

:::atom grp.homs.canonical-projection | The projection
Let $N$ be a normal subgroup of $G$. The map

$$\pi \colon G \to G/N, \qquad \pi(a) = aN$$

is a homomorphism, it reaches every element of $G/N$, and its kernel is $N$.
:::

So we have the answer.

:::atom grp.homs.kernel-normal | Kernels are the normal subgroups
A subgroup of $G$ is normal exactly when it is the kernel of a homomorphism from $G$ to some group.
:::

:::recall guess
Compare your list with this one: a subgroup, and normal. Was something missing, or was something on it that follows from the rest?
:::

::live grp-homs/wish

Normal subgroups are usually met when one tries to multiply cosets. Here they have turned up from a different question. When several questions lead to the same condition, it is a good sign that the condition deserves a name.

:::atom grp.homs.false-every-subgroup-is-a-kernel | Not every subgroup
*"Every subgroup $H$ of $G$ is the kernel of a homomorphism, namely of $a \mapsto aH$."*

For $H = \lbrace e, (1\,2) \rbrace$ in $S_3$ this fails, as we saw at the beginning. One can form the cosets, but [the left ones are not the right ones][^sides]. So no multiplication of the left cosets makes $a \mapsto aH$ a homomorphism.
:::

[^sides]: ![sides]
  The six elements of $S_3$, cut into the left cosets of $\lbrace e, (1\,2) \rbrace$ above and into the right ones below. Joined elements lie in the same coset, and the dark ones form the subgroup. The fibres of a homomorphism would have to be both. A swap is named by two digits, and $123$ stands for $(1\,2\,3)$. Products are read from right to left.

With images it is quite different. [Every subgroup of $G$ is an image](/atom/grp.homs.subgroups-are-images): send each of its elements to itself.

::drills recognise

If you want to show that a subgroup is normal, look for a homomorphism of which it is the kernel.

:::atom grp.homs.eg-sign-on-s3 | Normal without a computation
The subgroup $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ of $S_3$ is the kernel of the sign. So it is normal, and we have not conjugated anything.
:::

In the group of invertible $n \times n$ matrices, with real entries, those with determinant $1$ are another example. They are the kernel of the determinant.

Finally, let us look at all the fibres of a map at once. They divide $G$ into parts, none of them empty. Of a homomorphism we know that the parts are the cosets of a normal subgroup. If only this division is given, and not the group in which the values lie, can you tell whether a homomorphism could have made them?

::drills cuts

You can tell. It is so exactly when the parts are the cosets of a normal subgroup, and then the group of cosets can serve as the group of values. More is not possible: if the points can be multiplied so that $f$ respects products, they form a group, because $f$ reaches each of them and carries the laws over.

## What to take with you

- If a homomorphism has the same value at two places, compare the two by $a^{-1}b$. The collision is then seen in the kernel.
- To solve $f(x) = c$, find one solution, if there is any, and multiply it by the elements of the kernel. These are all.
- To show that a subgroup is normal, try to see it as a kernel.

:::write whole-proof proof | Both directions from memory
Let $N$ be a subgroup of a group $G$. Prove that $N$ is normal in $G$ if and only if it is the kernel of a homomorphism from $G$ to some group. You may use that the cosets of a normal subgroup form a group with $(aN)(bN) = abN$.
+++ hint
For one direction calculate $f(gkg^{-1})$. For the other the group has to be made from $G$ and $N$.
+++
Let $N$ be the kernel of a homomorphism $f$. If $k$ lies in $N$ and $g$ in $G$, then $f(gkg^{-1}) = f(g)\,e\,f(g)^{-1} = e$. So $gkg^{-1}$ lies in $N$, and $gNg^{-1} \subseteq N$ for every $g$. With $g^{-1}$ in the place of $g$ this says $N \subseteq gNg^{-1}$. So $gNg^{-1} = N$, and $N$ is normal.

Let $N$ be normal. Then the cosets of $N$ form a group $G/N$, and $\pi(a) = aN$ is a homomorphism, since $abN = (aN)(bN)$. The identity of $G/N$ is $N$. And $aN = N$ if and only if $a$ lies in $N$. So the kernel of $\pi$ is $N$.
:::

## Problems

::problem x.grp.homs.homomorphisms.01

::problem x.grp.homs.kernels-and-projections.04

::problem x.grp.homs.homomorphisms.13

::problem x.grp.homs.kernels-and-projections.12
