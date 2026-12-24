---
id: dev.grp.homs.kernel.which-subgroups
title: Which subgroups are kernels?
status: draft
commission: kernels in docs/proposals/levels/designs/homs.yaml
checks: dev.grp.homs.kernel.which-subgroups/checks/
purpose: >-
  For a reader who knows what a homomorphism and a quotient group are: the kernel, how it determines every other
  fibre, why it is normal, and why every normal subgroup is a kernel.
assumes:
  - {atom: grp.homs.homomorphism, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
---

The sign sends the six permutations of three letters to $1$ and $-1$. Three of them go to $1$, namely $e$, $(1\,2\,3)$ and $(1\,3\,2)$. The sign is a [homomorphism][^hom], and $1$ is the identity of the group in which it takes its values.

[^hom]: A homomorphism $f$ satisfies $f(ab) = f(a)f(b)$ for all $a$ and $b$. It then sends $e$ to $e$, and $a^{-1}$ to $f(a)^{-1}$.

Now let us wish for another one. Is there a homomorphism $f$ from $S_3$ to some group that sends $e$ and $(1\,2)$ to the identity, and nothing else?

:::pause
Suppose that there is one. What does it do to $(1\,3)(1\,2)(1\,3)^{-1}$?
+++
The value is $f(1\,3) \cdot e \cdot f(1\,3)^{-1} = e$. But $(1\,3)(1\,2)(1\,3)^{-1}$ is $(2\,3)$. So $f$ sends $(2\,3)$ to the identity as well, and we did not want that.
:::

The wish cannot be fulfilled, in whatever group we look for the values. So the elements that a homomorphism sends to the identity cannot be chosen at will. Which sets of elements can occur?

::check check-01

:::atom grp.homs.kernel-image-subgroups | Kernel and image
Let $f \colon G \to H$ be a homomorphism. Its *kernel* $\ker f$ is the set of the elements of $G$ that are sent to $e$. It is a subgroup of $G$.

Its *image* $\operatorname{im} f$ is the set of all values. It is a subgroup of $H$.
:::

::check check-02

What we did with $S_3$ can be done in every group. If $f(k) = e$, then

$$f(gkg^{-1}) = f(g)\,e\,f(g)^{-1} = e .$$

So with $k$ the kernel contains all its conjugates. This is what it means to be normal.

## All fibres from one

Suppose that we know the kernel of $f$, and the value of $f$ at one element $a$. Where else does $f$ take this value?

If $f(b) = f(a)$, then $f(a^{-1}b) = f(a)^{-1}f(b) = e$, and so $a^{-1}b$ lies in the kernel. This can be read backwards.

:::atom grp.homs.fibres-of-homomorphism | The fibres of a homomorphism
Let $f$ be a homomorphism with kernel $N$. Then

$$f(a) = f(b) \quad\text{exactly when}\quad a^{-1}b \in N .$$

So the elements that have the same value as $a$ [form the coset][^fibres] $aN$. It is also the coset $Na$.
:::

[^fibres]: ![fibres]
  The map $x \mapsto 8x$ from $\mathbb{Z}/12$ to itself takes three values. Above each value stand the elements that go there. The kernel is the dark column.

::check check-03

The kernel is only one of the fibres. But it knows all the others, for they are its translates. And that each fibre is a left coset and a right coset of the kernel gives a second reason for the kernel to be normal.

::check check-04

To see whether an arbitrary map is injective, one has to compare all values with each other. For a homomorphism one looks over a single point.

:::atom grp.homs.injective-iff-trivial-kernel | Injective homomorphisms
A homomorphism is injective exactly when its kernel is $\lbrace e \rbrace$.
:::

::check check-07

We have used inverses all the time. A collision $f(a) = f(b)$ was carried to the identity by multiplying with $a^{-1}$. Without inverses this cannot be done.

:::atom grp.homs.false-trivial-kernel-monoid | Where there are no inverses
*"A map that respects an associative multiplication and the identity is injective if it sends only the identity to the identity."*

Take the numbers $0, 1, 2$, and let the product of two of them be the larger one. The identity is $0$. Send $0$ to $0$, and $1$ and $2$ to $1$. This respects the product, and only $0$ goes to $0$. But $1$ and $2$ have the same value.
:::

## Every normal subgroup

A kernel is normal. Now let $N$ be any normal subgroup of a group $G$. Is it the kernel of something? Somebody has to give us a group, and a homomorphism into it.

:::pause
There is a group that has been made from $G$ and $N$ and nothing else. Which one is it, and which map goes from $G$ to it?
+++
The quotient group $G/N$, and the map that sends $a$ to its coset $aN$. It is a homomorphism, since $abN = (aN)(bN)$: this is how cosets are multiplied. And $aN$ is the identity of $G/N$ exactly when $a$ lies in $N$.
:::

:::atom grp.homs.canonical-projection | The projection
Let $N$ be a normal subgroup of $G$. The map

$$\pi \colon G \to G/N, \qquad \pi(a) = aN$$

is a homomorphism, it reaches every element of $G/N$, and its kernel is $N$.
:::

::check check-05

So we have the answer.

:::atom grp.homs.kernel-normal | Kernels are the normal subgroups
A subgroup of $G$ is normal exactly when it is the kernel of a homomorphism from $G$ to some group.
:::

Normal subgroups were found when we wanted to multiply cosets. Now they have turned up again, from a different question. This is a good sign for a definition.

:::atom grp.homs.false-every-subgroup-is-a-kernel | Not every subgroup
*"Every subgroup of $G$ is the kernel of a homomorphism, namely of $a \mapsto aH$."*

For $H = \lbrace e, (1\,2) \rbrace$ in $S_3$ this fails, as we saw at the beginning. One can form the cosets, but there is no group of cosets for the map to go to.
:::

With images it is quite different. [Every subgroup of $G$ is an image](/atom/grp.homs.subgroups-are-images): send each of its elements to itself.

::check check-06

The theorem can be used in both directions. If you want to show that a subgroup is normal, look for a homomorphism of which it is the kernel.

:::atom grp.homs.eg-sign-on-s3 | Normal without a computation
The subgroup $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ of $S_3$ is the kernel of the sign. So it is normal, and we have not conjugated anything.
:::

The matrices with determinant $1$ are another example. They are the kernel of the determinant.

Finally, let us look at all the fibres of a map at once. Of a homomorphism we know that they are the cosets of a normal subgroup. If only the fibres are given, and not the group in which the values lie, can you tell whether a homomorphism could have made them?

::check check-09

## What to take with you

- Whatever happens to a homomorphism at some point can be carried to the identity and seen there.
- To find all solutions of $f(x) = c$, find one, and multiply it by the kernel.
- To show that a subgroup is normal, look for a homomorphism that sends exactly its elements to the identity.

## Problems

::problem x.grp.homs.homomorphisms.01

::problem x.grp.homs.kernels-and-projections.04

::problem x.grp.homs.homomorphisms.13

::problem x.grp.homs.kernels-and-projections.12
