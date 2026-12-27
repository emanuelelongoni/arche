---
id: grp.homs.correspondence
status: draft
reading:
  - id: dev.grp.homs.correspondence.subgroups-of-a-quotient
    says: 'How subgroups travel down to a quotient and up again, and what becomes of those that do not contain $N$.'
says: |-
  Let $N$ be a normal subgroup of $G$. The subgroups of $G/N$ are exactly the sets
  $$H/N = \lbrace hN : h \in H \rbrace,$$
  where $H$ is a subgroup of $G$ that *contains* $N$, and each comes from exactly one such $H$. This is the union of the cosets in the given subgroup.

  Going down from $H$ to $H/N$ and up again keeps inclusions, intersections, the subgroups that are generated together, indices, and whether one subgroup is normal in another.
needs: 'What a [normal subgroup](/atom/grp.cosets.normal-subgroup) is, and how one calculates in the [quotient](/atom/grp.cosets.quotient-group) $G/N$.'
techniques:
  - atom: tech.lift-from-a-quotient
    name: Find it below and lift it
    says: 'A quotient by a normal subgroup other than $\lbrace e \rbrace$ is a smaller group, if $G$ is finite. Find a subgroup there, by induction for instance, and take the union of its cosets.'
  - atom: tech.work-in-a-quotient
    name: Forget what does not matter
    says: 'If all subgroups in question contain $N$, divide by $N$. Nothing about their position is lost.'
  - atom: tech.fibres-are-cosets
    name: Ask for the coset, not for the element
    says: 'For a subgroup $H$ that contains $N$, whether $x$ lies in $H$ depends only on the coset $xN$.'
neighbours:
  stronger:
    items:
      - atom: grp.homs.correspondence-for-surjections
        name: The same for a homomorphism onto a group
        says: 'If $f \colon G \to Q$ reaches every element of $Q$, then the subgroups of $Q$ correspond to the subgroups of $G$ that contain the kernel.'
  elsewhere:
    items:
      - atom: ring.quotient.ideals
        name: Ideals of a quotient ring
        how: carried over word for word
        says: 'The ideals of $R/I$ correspond to the ideals of $R$ that contain $I$.'
      - atom: fld.galois.correspondence
        name: The Galois correspondence
        how: only alike
        says: 'There, too, two ordered families fit together. But fields correspond to groups, and the order is turned around: the larger the group, the smaller the field.'
  confused:
    items:
      - atom: grp.homs.false-correspondence-all-subgroups
        name: Different subgroups of $G$ have different images
        says: 'False without the condition that they contain $N$. The image of $H$ is the same as the image of $HN$.'
      - atom: grp.homs.false-quotient-embeds
        name: The quotient is a subgroup of $G$
        says: 'It need not be, not even up to isomorphism. The subgroups of $G/N$ correspond to subgroups of $G$ with the same position. They are not the same groups.'
  next:
    items:
      - atom: grp.homs.third-isomorphism
        name: The quotient of a quotient
        says: 'If $N$ and $H$ are normal in $G$ and $N \le H$, then $(G/N)/(H/N)$ is isomorphic to $G/H$.'
---

## What does the last digit know?

:::note
![last-digit]
*Sorted by the last digit.* The multiples of $5$ are dark. They fill whole columns, and so one digit is enough to find them.
:::

Is $73\,914\,528$ divisible by $2$? You look at the last digit and say yes. Divisible by $5$? No. By $10$? No. For divisibility by $3$ the last digit does not help: $13$ and $33$ have the same one, but only $33$ is divisible by $3$.

So the last digit knows the divisibility by $1$, $2$, $5$ and $10$. Does it know anything else, some divisor that we have overlooked? Try $4$: the numbers $4$ and $14$ show that it fails. One can go on trying. Is there a reason why the list is complete?

The last digit of a number $n \ge 0$ is its class modulo $10$. So it is an element of the group $\mathbb Z / 10\mathbb Z$, and to look at the last digit only is to pass from $\mathbb Z$ to this quotient. The multiples of $d$ are a subgroup $d\mathbb Z$ of $\mathbb Z$. The last digit can recognise them if they consist of *whole classes*. If two numbers have the same last digit, then both are multiples of $d$ or neither is. In particular $0$ and $10$ have the same last digit. So $10$ must be a multiple of $d$. That is all: $d$ divides $10$, or in other words, $d\mathbb Z$ contains $10\mathbb Z$.

And now look from the other side. The group of the ten digits has four subgroups: $\lbrace 0 \rbrace$, $\lbrace 0, 5 \rbrace$, $\lbrace 0, 2, 4, 6, 8 \rbrace$, and all. Each of them is one rule of divisibility. Nothing is missing in the quotient, and nothing is there that does not come from above.

| The group and $N$ | what one sees in $G/N$ | the subgroups that contain $N$ |
| --- | --- | --- |
| $\mathbb Z$ and $10\mathbb Z$ | the last digit | four: for $1$, $2$, $5$ and $10$ |
| $\mathbb Z$ and $100\mathbb Z$ | the last two digits | nine, one for each divisor of $100$ |
| all permutations of four points, and $N$ with $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ | how the three ways to form two pairs are permuted | six, as many as $S_3$ has: $N$, three with $8$ elements, $A_4$ and $S_4$ |
| the invertible real matrices of size $n \ge 1$, and those with determinant $1$ | the determinant | one for each group of real numbers other than $0$, with multiplication |

::drills apply

## The move it allows

If you are looking for a subgroup, look for it in a smaller group, and lift it.

Here is an example. Let $G$ have $p^n$ elements, where $p$ is a prime number and $n \ge 1$. Does $G$ have a normal subgroup with $p^k$ elements for *every* $k$ from $0$ to $n$? For $n = 1$ it is clear. For larger $n$ use that [some element other than $e$ commutes with everything](/atom/grp.pgroups.centre-nontrivial). A power $z$ of it has order $p$. The powers of $z$ are a normal subgroup $N$ with $p$ elements, since $z$ commutes with everything. Now $G/N$ has $p^{n-1}$ elements. By induction it has a normal subgroup with $p^{k-1}$ elements for each $k$ from $1$ to $n$. The union of its cosets is a normal subgroup of $G$. It consists of $p^{k-1}$ cosets with $p$ elements each, so it has $p^k$ elements.

We have never said what the elements of these subgroups are. They were found in a smaller group, and there again in a smaller one.

The theorem also works in the other direction. To know whether there is anything strictly between $N$ and $G$, one looks at the quotient. If $G/N$ has a prime number of elements, it has only two subgroups. So there is no subgroup strictly between $N$ and $G$.

::drills between

## Two proofs

**Whole cosets.** Let $H$ be a subgroup that contains $N$. Then for every $x$ in $G$
$$x \in H \iff xN \in H/N .$$
From left to right this is clear. If on the other hand $xN = hN$ with $h \in H$, then $x = hn$ with some $n \in N$, and $N \subseteq H$, so $x \in H$. So one can recover $H$ from $H/N$: it is the union of its cosets. Now let $\mathcal S$ be any subgroup of $G/N$, and $U$ the union of its cosets. It contains $N$, the neutral element of $G/N$. If $x$ and $y$ are in $U$, then $xyN = xN \cdot yN$ and $x^{-1}N = (xN)^{-1}$ are in $\mathcal S$, so $xy$ and $x^{-1}$ are in $U$. Hence $U$ is a subgroup, and $U/N = \mathcal S$.

**Down and up.** Let $\pi \colon G \to G/N$ send $x$ to $xN$. It respects products. So images of subgroups are subgroups, and inverse images of subgroups are subgroups. An inverse image $\pi^{-1}(\mathcal S)$ contains the kernel $N$. What happens if one goes there and back? The map reaches every coset, so $\pi(\pi^{-1}(\mathcal S)) = \mathcal S$. In the other direction $\pi^{-1}(\pi(H))$ consists of all $x$ that differ from some $h \in H$ by an element of the kernel. This is $HN$, and it is $H$ if $H$ contains $N$. So the two ways undo each other.

::proofs correspondence-two

:::note
*One place for the condition.* Both proofs use $N \subseteq H$ once, to see that $H$ is made of whole cosets.
:::

The first proof looks at the elements. All it needs is the one line with $x \in H \iff xN \in H/N$. With this line you can check everything else that the theorem says. For instance, $H \cap K$ goes to $H/N \cap K/N$, because $x$ lies in both exactly when $xN$ lies in both.

The second proof does not know what a coset is. It uses a map that respects the operation and reaches everything. So it holds for each homomorphism onto a group, and after a change of words for rings and ideals, or for vector spaces and subspaces.

What is carried along, and what is not? Let $N \le H \le K \le G$.

| Above | Below | |
| --- | --- | --- |
| $H \subseteq K$ | $H/N \subseteq K/N$ | equivalent |
| $H$ is normal in $K$ | $H/N$ is normal in $K/N$ | equivalent, and then $K/H \cong (K/N)/(H/N)$ |
| the index of $H$ in $K$ | the index of $H/N$ in $K/N$ | equal |
| the number of elements of $H$ | the number of elements of $H/N$ | for finite $H$ divided by $\lvert N \rvert$ |
| $H$ is commutative, or cyclic | $H/N$ is commutative, or cyclic | only from above to below |

The first three lines speak of the *position* of the subgroups. The last two speak of what is inside them, and there $N$ itself plays a part.

::drills inside

## No word can be spared

Here is the second proof for any map $f \colon G \to Q$ between groups. Let $N$ consist of all elements that $f$ sends to $e$.

::bench grp.homs.correspondence

If $H$ does not contain $N$, it still has an image, but one cannot get it back. The last digits of the multiples of $3$ are all ten digits. Going up again from them, one finds all integers.

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write nothing-between proof | Nothing between
Let $N$ be a normal subgroup of $G$ and $N \ne G$. Show that there is no subgroup strictly between $N$ and $G$ if and only if $G/N$ has a prime number of elements.
+++ hint
Which groups with more than one element have only two subgroups?
+++
By the theorem there is nothing strictly between $N$ and $G$ exactly when $Q = G/N$ has no subgroups except $\lbrace e \rbrace$ and $Q$. And $Q \ne \lbrace e \rbrace$.

If $|Q|$ is prime, the number of elements of a subgroup divides it, so it is $1$ or $|Q|$. Hence there are only these two subgroups.

Now let there be only these two. Take $q \ne e$ in $Q$. Its powers form a subgroup other than $\lbrace e \rbrace$, so they are all of $Q$. If $q$ had infinite order, the powers of $q^2$ would be a third subgroup. So $Q$ is finite and cyclic. If $|Q| = ab$ with $a, b > 1$, the powers of $q^a$ would be a subgroup with $b$ elements, again a third one. So $|Q|$ is prime.
:::

:::write index-two proof | How many subgroups of index two?
Let $G$ be a finite group. Show that the number of subgroups of index $2$ in $G$ is $2^d - 1$ for some $d \ge 0$. So it is never $2$, and never $4$.
+++ hint
A subgroup of index $2$ contains the square of every element. Divide by all squares.
+++
Let $H$ have index $2$. It is normal, and $G/H$ has two elements, so $x^2 \in H$ for each $x$. Let $N$ be the subgroup generated by all squares. It is normal, because a conjugate of a square is a square. So the subgroups of index $2$ all contain $N$, and by the theorem they correspond to the subgroups of index $2$ in $V = G/N$.

In $V$ each element is its own inverse. So $xy = (xy)^{-1} = y^{-1}x^{-1} = yx$, and $V$ is commutative. It is a vector space over the field with two elements, and its subgroups are its subspaces. Let $d$ be its dimension. A subspace of index $2$ is the kernel of a linear map from $V$ onto the field, and different maps other than $0$ have different kernels, since such a map is $0$ on its kernel and $1$ elsewhere. There are $2^d$ linear maps from $V$ to the field, and $2^d - 1$ of them are not $0$.
:::

::problem x.grp.homs.correspondence.09
