---
id: dev.ring.quotient.kill.what-else-is-zero
title: What else becomes zero when one element does?
status: draft
commission: issue 714; the entry "kill" in docs/vision/maps/ring-forcing.md (inquiry "forcing", the spine; the map is on pull request 664 and is not on this branch)
checks: dev.ring.quotient.kill.what-else-is-zero/checks/
purpose: >-
  Declare that some elements of a ring are zero and keep the laws of arithmetic. Two computations,
  one in the integers and one in the rationals, show how other elements are then forced to be zero.
  What they have in common is taken as the definition of a two-sided ideal. The reader builds a ring in which a given
  ideal, and nothing outside it, has become zero; sees that no weaker condition would have allowed
  the cosets to be multiplied through their members; and learns that the ring maps out of this quotient are the ring maps
  out of the first ring that send the ideal to zero.
assumes:
  - {atom: grp.cosets.quotient-group, capability: state}
  - {atom: grp.homs.quotient-universal-property, capability: state}
  - {atom: grp.cosets.abelian-all-normal, capability: state}
  - {atom: grp.homs.kernel-normal, capability: read}
  - {atom: grp.foundations.subgroups-of-z, capability: state}
  - {atom: grp.order.congruence-on-group, capability: read}
  - {atom: tech.check-well-definedness, capability: apply}
  - {atom: ring.divisors.ring, capability: state}
  - {atom: ring.divisors.laws, capability: apply}
  - {atom: ring.forced.map, capability: apply}
  - {atom: ring.divisors.rows, capability: apply}
  - {atom: ring.witt.field, capability: read}
  - {atom: ring.seq.roman, capability: read}
  - {atom: cat.quotients.triangle, capability: read}
  - {atom: cat.quotients.bijection, capability: read}
---

Arithmetic modulo $6$ is the arithmetic of the integers with one equation added: $6 = 0$. Once that equation is imposed, others follow from it. We get $12 = 0$, because $12 = 2 \cdot 6$, and $8 = 2$, because $8 = 2 + 6$. The equation $3 = 0$ does not follow, since $3$ is not zero modulo $6$.

This development is about the same step in any ring. Choose some elements of a ring and declare them to be zero, while keeping the laws by which one computes. Which other elements become zero as a consequence? And is there a ring in which those elements have become zero and no others?

For groups you know a pair of theorems of this kind. The elements that a homomorphism sends to the identity form a normal subgroup, and every normal subgroup $N$ of $G$ arises in this way, from the projection of $G$ onto $G/N$ ([[grp.homs.kernel-normal]]). A ring is an abelian group under addition, so part of the answer is in your hands already. The new part will come from multiplication.

A word on conventions. A ring here has an identity $1$, and its multiplication need not be commutative ([[ring.divisors.ring]]). A **ring map** $f : R \to S$ preserves sums and products, and it sends $1$ to $1$. It follows that it sends $0$ to $0$ and differences to differences ([[ring.forced.map]]). In any ring $r \cdot 0 = 0 = 0 \cdot r$ ([[ring.divisors.laws]]). Nothing in the definition forbids $1 = 0$. If that happens, then every element $r$ equals $r \cdot 1 = r \cdot 0 = 0$, and the ring has one element only. This **zero ring** ([[ring.witt.zero]]) is allowed, and we shall meet it soon.

You are assumed to know the definitions just recalled, and to have met rings such as $\mathbb{Z}$, $\mathbb{Q}$ and the ring of $2 \times 2$ integer matrices, whose elements you can multiply. From group theory you should be able to state the theorem on the quotient group and the theorem on homomorphisms out of it, know the subgroups of $\mathbb{Z}$, and be used to checking that a rule on cosets does not depend on the members chosen ([[tech.check-well-definedness]]).

## 1. Two declarations

What can it mean to declare that $6$ is zero? In $\mathbb{Z}$ it is not, and no declaration will change that. The equation has to hold somewhere else. So we go to another ring $S$ by a ring map $f : \mathbb{Z} \to S$ with $f(6) = 0$, and there we look at the values of $f$.

The same can be done with any ring $R$ and any set $X$ of its elements. Consider all the ring maps $f$ from $R$ to any ring whatever that satisfy $f(x) = 0$ for every $x \in X$. We say that an element $y$ of $R$ **must become zero** when the elements of $X$ do, if $f(y) = 0$ for every one of these maps.

*In the integers, declare $6 = 0$ and $10 = 0$.* Let $f : \mathbb{Z} \to S$ be a ring map with $f(6) = 0$ and $f(10) = 0$. Since $2 = 2 \cdot 6 - 10$,

$$f(2) = f(2)\,f(6) - f(10) = f(2) \cdot 0 - 0 = 0 .$$

So $2$ must become zero, and with it every even integer, since $f(2k) = f(2) f(k) = 0$.

Must $1$ become zero as well? One map is enough to show that it need not. Let $S$ be the ring with two elements $0$ and $1$ in which $1 + 1 = 0$, the arithmetic of "even" and "odd". Send every even integer to $0$ and every odd integer to $1$. A sum of two odd integers is even, as $1 + 1 = 0$ in $S$; a product of two odd integers is odd, as $1 \cdot 1 = 1$; and the cases with an even integer agree in the same way. So the map preserves sums and products. It sends $1$ to $1$. It sends $6$ and $10$ to $0$, and it sends no odd integer to $0$. So the integers that must become zero are the even ones, and no others.

*In the rationals, declare $2 = 0$.* Let $f : \mathbb{Q} \to S$ be a ring map with $f(2) = 0$. Then

$$1 = f(1) = f\bigl(\tfrac12 \cdot 2\bigr) = f\bigl(\tfrac12\bigr)\,f(2) = f\bigl(\tfrac12\bigr) \cdot 0 = 0$$

in $S$. So $S$ is the zero ring, and $f$ sends every rational number to $0$. There is no contradiction here. There is a ring map from $\mathbb{Q}$ to the zero ring, and it does satisfy $f(2) = 0$. But the price of making $2$ zero is that everything becomes zero.

The number $2$ became zero in both computations. In the first the odd integers were left standing, and in the second nothing was. The difference lies in what $2$ may be multiplied by. The number $\tfrac12$ is available in $\mathbb{Q}$ and not in $\mathbb{Z}$.

::check check-01

## 2. What a ring map sends to zero

The two computations used the same two moves. If two elements become zero, so does their difference. If one element becomes zero, so does its product with any element of the ring, whether or not that other element becomes zero.

Let us say this for an arbitrary ring map $f : R \to S$. As for groups, the **kernel** of $f$ is the set $\ker f = \lbrace a \in R : f(a) = 0 \rbrace$ ([[ring.forced.kernel]]). Since $f$ preserves sums, it is a homomorphism from the group $(R, +)$ to the group $(S, +)$, and its kernel is a subgroup of $(R, +)$. So far this is group theory. Now let $f(a) = 0$ and let $r$ be any element of $R$. Then

$$f(ra) = f(r) \cdot 0 = 0 \qquad \text{and} \qquad f(ar) = 0 \cdot f(r) = 0 .$$

Zero absorbs whatever it is multiplied by, on either side. So the set of elements that $f$ sends to zero has to absorb as well. There are two conditions, because $ra$ and $ar$ may be different elements. Subsets with these properties have a name.

::atom ring.split.ideals

All our rings have an identity, so the remark about rings without one can be passed over. In a commutative ring the three notions coincide. In a ring that is not commutative the word "ideal" on its own always means a two-sided ideal, and we shall see in section 5 why the two-sided notion is the one we need.

In this language, what we have found is the following.

::atom ring.ideals.kernel

::atom ring.ideals.kernel.proof

The last step quotes a statement that we come to in the next section. What it needs from it is short: if $1$ lies in the ideal, then so does $r = r \cdot 1$ for every $r \in R$.

It is worth comparing the conditions on a kernel for groups and for rings. The kernel of a group homomorphism is a subgroup that contains all conjugates of its elements. In the abelian group $(R, +)$ that condition says nothing, since a conjugate of $a$ is $a$ itself. What a ring map adds is the condition on products.

::check check-02

## 3. How far the consequences reach

Let $X$ be a set of elements of $R$ that we declare to be zero. If $f$ is a ring map that sends every element of $X$ to zero, then $\ker f$ is an ideal that contains $X$. We do not know which ideal it is, because we do not know $f$. But whatever lies in *every* ideal that contains $X$ lies in $\ker f$. So the elements to look for are those of the smallest ideal that contains $X$.

::atom ring.chains.span

In the definition $S$ is any set of elements of $R$; it is our $X$. A least ideal always exists. The whole ring $R$ is one ideal that contains $S$. The intersection of all the ideals that contain $S$ is again an ideal, because each of the conditions, if it holds for every ideal in the family, holds for their intersection, and it is contained in every one of them ([[ring.ideals.generated]]).

So every element of $(X)$ must become zero when the elements of $X$ do. Whether anything else must is a question we leave open until section 6. First let us find out which elements $(X)$ has.

::atom ring.ideals.elements

::atom ring.ideals.elements.proof

The formula can be read as a computation with zeros. In a term $r_i x_i s_i$ the factor $x_i$ has become zero, so the term has, and so has the sum. The proof shows that such computations produce the whole ideal.

Why sums, and not only single products $rxs$? With several generators the reason is plain: $2 = 2 \cdot 6 - 10$ is not a multiple of $6$ or of $10$. When the multiplication is not commutative, sums can be needed even for one generator.

::atom ring.ideals.repeated-generator

So in the ring of $2 \times 2$ integer matrices, declaring $E = 0$ makes the identity matrix zero, and with it every matrix. A ring map that sends $E$ to $0$ has the zero ring as its target.

### In a commutative ring

When the multiplication is commutative the formula becomes simpler. In a term $r_i x_i s_i$ the factor $s_i$ can be moved to the left and joined with $r_i$.

::atom ring.ideals.linear

If there is only one generator $a$, all the terms can be collected into one, since $r_1 a + r_2 a = (r_1 + r_2)a$.

::atom ring.ideals.principal

So in a commutative ring, making $a$ zero makes the multiples of $a$ zero. In $\mathbb{Z}$ the equation $2 = 2 \cdot 6 - 10$ puts $2$ in the ideal $(6, 10)$, and every number $6x + 10y$ is even. Hence $(6, 10) = (2)$, the set of even integers, as we found in section 1.

The same can be done for any two integers $a$ and $b$ that are not both $0$. An ideal of $\mathbb{Z}$ is a subgroup of $(\mathbb{Z}, +)$, so $(a, b) = n\mathbb{Z}$ for an integer $n \ge 0$ ([[grp.foundations.subgroups-of-z]]), and $n \neq 0$ because the ideal contains a nonzero number. Both $a$ and $b$ are in $n\mathbb{Z}$, so $n$ divides them both. And $n = ax + by$ for some integers $x$ and $y$, so every common divisor of $a$ and $b$ divides $n$. So $n$ is the greatest common divisor of $a$ and $b$. In $\mathbb{Z}$, declaring two numbers to be zero amounts to declaring their greatest common divisor to be zero.

### When everything becomes zero

The computation in $\mathbb{Q}$ turned on the equation $\tfrac12 \cdot 2 = 1$. In general, a **unit** of a ring is an element $u$ with an inverse, an element $v$ such that $uv = vu = 1$.

::atom ring.ideals.unit

This is the same computation. If $u \in I$ and $vu = 1$, then $1 \in I$ by absorption, and then $r = r \cdot 1 \in I$ for every $r \in R$. The last sentence of the statement uses the convention that a subring contains the identity of the ring around it ([[ring.seq.roman]]). In a field every nonzero element is a unit, so there are only two possibilities.

::atom ring.ideals.field

An ideal has to absorb multiplication by *every* element of the ring it is an ideal of, and it is easy to test too few multipliers. Here is a set of rational numbers that looks promising. Let $T$ consist of the fractions with even numerator and odd denominator. A sum of two of them is again one, since

$$\frac{m}{d} + \frac{m'}{d'} = \frac{md' + m'd}{dd'}$$

has an even numerator and an odd denominator, and the product of one of them with a fraction of odd denominator is again one.

::atom ring.quotient.false-rational

::atom ring.quotient.false-rational.witness

The classification of the ideals of a field gives the same verdict at once: $T$ contains $2$ and does not contain $1$, so it is neither $\lbrace 0 \rbrace$ nor $\mathbb{Q}$.

::check check-03

## 4. A ring in which the ideal is zero

We know that the elements of the ideal $(X)$ must become zero. To show that no others must, we need a ring map that sends to zero the elements of $(X)$ and nothing else. So let $I$ be any two-sided ideal of $R$, and let us look for a ring map with kernel $I$.

Suppose for a moment that we had one, $f : R \to S$ with $\ker f = I$. Then $f(a) = f(b)$ exactly when $f(a - b) = 0$, which is to say exactly when $a - b \in I$. The elements with the same value as $a$ would be the elements $a + i$ with $i \in I$. As with groups, the values of $f$ would correspond to the cosets of the kernel. This suggests taking the cosets themselves as the elements of the new ring.

::atom ring.quotient.congruence

### What comes free from the group theorem

Under addition $R$ is an abelian group, and every subgroup of an abelian group is normal ([[grp.cosets.abelian-all-normal]]). So $I$ is a normal subgroup of $(R, +)$, and the theorem on the quotient group ([[grp.cosets.quotient-group]]) applies to it, in additive notation. It says that the cosets of $I$ form a group $R/I$ under

$$(a + I) + (b + I) = (a + b) + I,$$

that the coset $I = 0 + I$ is its zero, and that $-a + I$ is the negative of $a + I$. It says that $a + I = b + I$ exactly when $-a + b \in I$, or, what is the same since $I$ contains the negative of each of its elements, when $a - b \in I$. And if $R$ is finite, it says that $R/I$ has $|R| / |I|$ elements. The group is abelian, because $a + b = b + a$.

For all of this $I$ only has to be a subgroup of $(R, +)$. Absorption has not been used, and none of it has to be proved again.

### What does not

It remains to multiply. The rule that suggests itself is

$$(a + I)(b + I) = ab + I,$$

and it computes with names. A coset has as many names as it has elements, and the rule has to give one answer for all of them. Let $a + i$ and $b + j$ be other names of the two cosets, with $i, j \in I$. By the distributive laws

$$(a + i)(b + j) = ab + aj + ib + ij .$$

This lies in the coset $ab + I$ if the last three terms lie in $I$. The term $aj$ does, because $I$ absorbs multiplication on the left. The term $ib$ does, because $I$ absorbs multiplication on the right. The term $ij$ does for either reason. So the product of two cosets does not depend on the names.

In a group the corresponding computation went differently. There an element $n$ of the subgroup stood between $a$ and $b$, it had to be carried past $b$, and it arrived as $b^{-1}nb$. That is why the condition was about conjugates. Here the distributive laws separate the errors from $ab$, and each error is an element of $I$ multiplied by an element of $R$, from the left or from the right. That is why the condition is about products, and why there are two of them.

::atom ring.quotient.ring

::atom ring.quotient.ring.proof

The ring $R/I$ is called the **quotient ring** of $R$ by $I$. The proof is complete in itself, and so Steps 1 and 2 prove once more what the group theorem gave us. Step 3 is the one place where absorption is used. It is our computation in a tidier form: the two names are changed one at a time, and there are two error terms and not three. Step 4 is the argument you know from the quotient group. Once names do not matter, each law for cosets is the same law for their members.

Two extreme cases. If $I = R$ there is only one coset, and $R/R$ is the zero ring. Conversely, if $R/I$ is the zero ring then $1 + I = 0 + I$, so $1 \in I$ and $I = R$. At the other end, if $I = \lbrace 0 \rbrace$ then each coset has one element, and the projection is an isomorphism from $R$ onto $R/\lbrace 0 \rbrace$.

And the case we began with. For $n \ge 1$ the set $n\mathbb{Z}$ is an ideal of $\mathbb{Z}$, and $\mathbb{Z}/n\mathbb{Z}$, which you know as a group with $n$ elements, is now a ring. Its multiplication is that of residues modulo $n$. We shall write $\mathbb{Z}/n$ for it, and write $a$ for the class of $a$ where no confusion can arise.

::check check-04

## 5. Was the condition forced?

We asked for absorption because kernels have it, and it turned out to be enough for multiplying cosets. Suppose we had not thought of kernels. We might have started from a subgroup $H$ of $(R, +)$ and asked only that its cosets can be multiplied through their names. Would a weaker condition have been enough?

You can answer this yourself, with the method that settled the question for groups: look at one product under two names. Remember that $H$ is itself a coset, and that $0$ is one of its names. Try it before you open the solution.

::problem x.ring.maps.coset-test

The solution uses very little of what is given. It takes one coset, $H$, under two names, $i$ and $0$, and multiplies it by a coset with a fixed name $r$, first with $r$ on the left and then with $r$ on the right. This is the counterpart of what happened for groups, where the coset $H$ under its names $e$ and $h$ was enough to force normality.

Together with section 4 this says: for a subgroup $H$ of $(R, +)$, the rule $(a + H)(b + H) = ab + H$ is well defined if and only if $H$ is a two-sided ideal. The definition of an ideal was not a matter of taste.

What happens if only half of the condition holds?

::atom ring.quotient.false-left

::atom ring.quotient.false-left.witness

The matrices are written out, and nothing more is needed from the witness they are taken from.

Set this beside the expansion $(a + i)(b + j) = ab + aj + ib + ij$. For a left ideal $L$ and $i, j \in L$, the terms $aj$ and $ij$ lie in $L$. So nothing goes wrong when only the second name is changed. The term $ib$ is the one that can fall outside, and in the witness it does, with $i = Q$ and $b = N$.

We can now say which sets of elements can be made zero. The kernel of a ring map is a two-sided ideal, by section 2. Each two-sided ideal is the kernel of a ring map, by section 4. So a subset of $R$ is the set of elements that some ring map sends to zero if and only if it is a two-sided ideal of $R$.

::check check-05

## 6. The answer

We can return to the question that was left open. Let $X$ be a set of elements of a ring $R$.

**The elements of $R$ that must become zero when the elements of $X$ do are exactly the elements of the ideal $(X)$.**

One half was seen in section 3. If a ring map $f$ sends the elements of $X$ to zero, then $\ker f$ is an ideal that contains $X$, and so it contains $(X)$. For the other half, take the projection $\pi : R \to R/(X)$. It is a ring map with kernel $(X)$. So it sends the elements of $X$ to zero, and it sends no element outside $(X)$ to zero.

This also answers the second question of the opening. In the ring $R/(X)$ the elements of $X$ have become zero, together with what that forces, and nothing else has. In $\mathbb{Z}/(6, 10) = \mathbb{Z}/2$ the even integers are zero and the odd ones are not. The quotients $\mathbb{Q}/(2)$ and $M_2(\mathbb{Z})/(E)$ are zero rings, and there was no way to avoid that.

::check check-06

A field $F$ gives the declarations least room. It has the ideals $\lbrace 0 \rbrace$ and $F$ and no others, and they are different, because $1 \neq 0$ in a field. So it has two quotients: $F/\lbrace 0 \rbrace$, which is a copy of $F$, and $F/F$, which is the zero ring. If we declare a nonzero element of $F$ to be zero, everything becomes zero.

The same fact can be read as a statement about maps. Let $f : F \to S$ be a ring map from a field to a ring in which $1 \neq 0$. Its kernel is an ideal of $F$, and it does not contain $1$, since $f(1) = 1 \neq 0$. So the kernel is $\lbrace 0 \rbrace$. If $f(a) = f(b)$ then $f(a - b) = 0$, so $a - b = 0$ and $a = b$. Therefore $f$ is injective.

::check check-07

## 7. Maps out of the quotient

The ring $R/I$ was built out of cosets. To use it one seldom has to look at a coset, because the ring maps out of $R/I$ can be described in terms of $R$ alone.

For groups you know the description. A homomorphism on $G/N$ is the same thing as a homomorphism on $G$ that sends $N$ to the identity ([[grp.homs.quotient-universal-property]]). Let us see how much of this carries over.

Let $f : R \to S$ be a ring map, and suppose there is a ring map $g : R/I \to S$ with $g(r + I) = f(r)$ for all $r$, that is, with $g \circ \pi = f$. If $i \in I$ then $i + I$ is the zero of $R/I$, so $f(i) = g(i + I) = 0$. So $f$ has to send $I$ to zero.

Now suppose that it does. The group theorem, applied to $(R, +)$ and its subgroup $I$, says that there is exactly one map $g$ on the cosets with $g(r + I) = f(r)$, and that $g$ preserves sums. Only the multiplication and the identity are left, and they can be read off the names:

$$g\bigl((r + I)(s + I)\bigr) = g(rs + I) = f(rs) = f(r)f(s) = g(r + I)\,g(s + I), \qquad g(1 + I) = f(1) = 1 .$$

So $g$ is a ring map. Here is the theorem.

::atom ring.forced.descent

::atom ring.forced.descent.proof

The proof does the additive part again and does not quote the group theorem. Steps 2 and 3 show that $g$ is well defined, that is, that $g([r])$ does not depend on the representative $r$. This is the only place where the hypothesis $I \subseteq \ker f$ is used. Step 5 is the uniqueness: every element of $R/I$ is a coset $[r]$, and there the value has to be $f(r)$.

So the ring maps out of $R/I$ correspond to the ring maps out of $R$ that send $I$ to zero. A map $g$ on the quotient gives the map $g \circ \pi$ on $R$. A map $f$ on $R$ that sends $I$ to zero gives the one $g$ with $g \circ \pi = f$.

When $I$ is given by generators there is even less to check. If $I = (X)$ and $f(x) = 0$ for every $x \in X$, then $\ker f$ is an ideal that contains $X$, so it contains $(X)$. Hence **a ring map out of $R/(X)$ is a ring map out of $R$ that sends each element of $X$ to zero.** To define a map on the quotient, define it on $R$, and check the generators.

### Maps out of $\mathbb{Z}/n$

Let $S$ be any ring. There is exactly one ring map $f : \mathbb{Z} \to S$. It must send $1$ to $1$. So it must send a positive integer $k$ to the sum of $k$ copies of $1$, which we write $k \cdot 1$, and it must send $0$ to $0$ and $-k$ to $-(k \cdot 1)$. This rule does define a ring map. It preserves sums because it is the rule for the multiples of an element in a group. It preserves products because, by the distributive laws, a sum of $k$ copies of $1$ times a sum of $l$ copies of $1$ is a sum of $kl$ copies of $1$, and signs come out of a product.

The ideal $n\mathbb{Z}$ is generated by $n$. So there is a ring map from $\mathbb{Z}/n$ to $S$ if and only if $n \cdot 1 = 0$ in $S$, and in that case there is only one.

Take $n = 12$. In $\mathbb{Z}/4$ we have $12 \cdot 1 = 12 = 0$, so there is a ring map $\mathbb{Z}/12 \to \mathbb{Z}/4$, and it sends the class of $x$ to the class of $x$. In $\mathbb{Z}/5$ we have $12 \cdot 1 = 2 \neq 0$. So there is no ring map from $\mathbb{Z}/12$ to $\mathbb{Z}/5$ at all.

The condition $f(1) = 1$ matters here. The rule $x + 4\mathbb{Z} \mapsto 2x + 8\mathbb{Z}$ is a homomorphism of additive groups from $\mathbb{Z}/4$ to $\mathbb{Z}/8$. It is not a ring map, since it sends $1$ to $2$. There is no ring map from $\mathbb{Z}/4$ to $\mathbb{Z}/8$, because $4 \cdot 1 \neq 0$ in $\mathbb{Z}/8$.

::check check-08

### Making zero exactly what a map makes zero

Let $f : R \to S$ be a ring map. The theorem allows us to divide by any two-sided ideal contained in $\ker f$, and the largest of these is $\ker f$ itself. If we divide by the whole kernel, the induced map is injective, as it was for groups.

::atom ring.forced.image

::atom ring.forced.image.proof

Regarded as a map from the additive group $R/K$ onto the additive group $f(R)$, this is the isomorphism of the first isomorphism theorem for groups. The theorem on maps out of the quotient adds that it preserves products and the identity.

Here is a use of it in a ring that is not commutative. Let $U$ be the set of integer matrices

$$\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} .$$

It contains the identity matrix, it is closed under sums and negatives, and

$$\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} \begin{pmatrix} a' & b' \\ 0 & d' \end{pmatrix} = \begin{pmatrix} aa' & ab' + bd' \\ 0 & dd' \end{pmatrix} .$$

So $U$ is a ring under the matrix operations. The same formula shows that taking the upper left entry is a ring map from $U$ to $\mathbb{Z}$. It is onto. Its kernel $K$ consists of the matrices in $U$ with $a = 0$, those whose first column is zero. So $K$ is a two-sided ideal of $U$, and $U/K$ is isomorphic to $\mathbb{Z}$.

Compare this with the witness of section 5. In the ring of all $2 \times 2$ integer matrices, the matrices whose first column is zero form a left ideal that is not a two-sided ideal. The multiplier $N$ that showed this does not belong to $U$. Whether a set is an ideal depends on the ring in which the multipliers are taken, as it did for the fractions $T$ in section 3.

## Looking back

We declared some elements of a ring to be zero and asked what else becomes zero. The elements that a ring map sends to zero form a subgroup under addition, and they absorb multiplication by every element of the ring, on both sides. That is the definition of a two-sided ideal. So if the elements of $X$ become zero, all elements of the ideal $(X)$ do. These are the finite sums of products $rxs$ with $x \in X$, or, in a commutative ring, the linear combinations of elements of $X$.

Nothing else has to become zero, because there is a ring in which nothing else does. Its elements are the cosets of the ideal. That they form a group under addition was free from the theorem on quotient groups. That they can be multiplied needed both kinds of absorption, and if the cosets of a subgroup can be multiplied through their names, then the subgroup is a two-sided ideal. How much is lost depends on the ring as well as on the element: making $2$ zero spares the odd integers in $\mathbb{Z}$, and spares nothing in $\mathbb{Q}$.

Last, a ring map out of the quotient $R/(X)$ is a ring map out of $R$ that sends the elements of $X$ to zero. This says what the quotient is for. To map out of it, one maps out of $R$ and checks the equations that were imposed.

## Work

The problems are in increasing order of demand. The first asks whether a familiar function is a ring map; its solution cites a statement about traces that is not assumed here, and what is needed from it can be checked by adding diagonal entries. The second asks you to verify the definition of an ideal in a case not treated above. The third connects the ring of cosets $\mathbb{Z}/n\mathbb{Z}$ with arithmetic on remainders. The fourth looks at an ideal inside a quotient ring, and section 7 helps with it. The last concerns the same ideals and the role of the identity.

::problem x.ring.maps.trace

::problem x.ring.ideals.annihilator

::problem x.ring.quotient.residues

::problem x.ring.maps.quotient-ideal

::problem x.ring.maps.quotient-identity
