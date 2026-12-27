---
id: dev.fld.extensions.finite-domain.room-to-divide
title: What does a small field see in a larger one?
status: draft
commission: the reading "a-space-with-a-product" of the inquiry "seen-from-below" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.extensions.finite-domain.room-to-divide/checks/
mathematics: dev.fld.extensions.finite-domain.room-to-divide/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: lin.coords.basis, capability: apply}
  - {atom: lin.dimension.injective-iff-surjective, capability: state}
---

At school one learns to clear a root from a denominator:

$$\frac1{1+\sqrt2}=\frac{\sqrt2-1}{(\sqrt2+1)(\sqrt2-1)}=\sqrt2-1 .$$

Now try $\frac1{1+\sqrt2+\sqrt3}$. It takes [two such tricks][^tricks], one after the other. And what about this one?

$$\frac1{3-\sqrt2+5\sqrt3-7\sqrt6}$$

[^tricks]: Multiply above and below by $1+\sqrt2-\sqrt3$. The denominator becomes $(1+\sqrt2)^2-3=2\sqrt2$, and one more root has to go. The result is $\frac{2+\sqrt2-\sqrt6}4$.

Here is a promise, made before anything is calculated. There are rational numbers $w,x,y,z$ for which this is $w+x\sqrt2+y\sqrt3+z\sqrt6$. And the same is true for $1$ divided by *any* number of this form, except $0$.

No trick will be needed to keep the promise. We shall not even look at the numbers.

:::write guess line
What could one know about all these numbers together that makes such a promise safe? Guess in one line, before you read on.
:::

## What the rational numbers see

Let $L$ be the set of all real numbers $w+x\sqrt2+y\sqrt3+z\sqrt6$ with rational $w,x,y,z$. The sum of two of them is another, and so is the product, because $\sqrt2\sqrt3=\sqrt6$, $\sqrt2\sqrt6=2\sqrt3$ and $\sqrt3\sqrt6=3\sqrt2$. So $L$ is a ring. Can one also divide in it?

Look at $L$ with the eyes of the rational numbers. Its elements can be added to one another, and each can be multiplied by a rational number. That is a vector space over $\mathbb{Q}$. Two elements of $L$ can also be multiplied by each other, and of this the word "vector" says nothing. Let us forget it for a moment.

:::atom fld.tower.degree-notation | A larger field as a space
Let $L$ be a field, and let $K$ be a subset of it that is a field with the same sums and products. Then $L$ is called an *extension* of $K$, written $L/K$. It is a vector space over $K$. If it has [a basis][^basis] with finitely many elements, their number is the *degree* of the extension, written $[L:K]$, and the extension is called *finite*.
:::

[^basis]: A family of vectors such that every vector is a combination of them in exactly one way: the coefficients are its *coordinates*. If one basis has $n$ elements, so has every other, and $n$ is the dimension of the space. [When does a family give every vector exactly one name?](/read/dev.lin.bases.basis.one-name)

For example, every complex number is $a+bi$ for exactly one pair of real numbers. So $1,i$ is a basis of $\mathbb{C}$ over $\mathbb{R}$, and $[\mathbb{C}:\mathbb{R}]=2$. What is finite is the number of coordinates, not the number of elements.

:::aloud
$L/K$ | L over K
$[L:K]$ | the degree of L over K
:::

How much did we forget? The number $\sqrt2$ is not rational, so $a+b\sqrt2=a'+b'\sqrt2$ with rational coefficients only if $a=a'$ and $b=b'$. The same holds for $\sqrt3$. Let $\mathbb{Q}(\sqrt2)$ be the set of the numbers $a+b\sqrt2$ with rational $a$ and $b$, and $\mathbb{Q}(\sqrt3)$ that of the numbers $a+b\sqrt3$. As spaces they are the same: send $a+b\sqrt2$ to $a+b\sqrt3$, and sums and rational multiples are respected. But in the first some element has the square $2$. In the second there is none. For

:::aloud
$\mathbb{Q}(\sqrt2)$ | Q of root two
:::

$$(a+b\sqrt3)^2=a^2+3b^2+2ab\sqrt3$$

can be $2$ only if $ab=0$, since $\sqrt3$ is not rational. Then $a^2=2$ or $3b^2=2$, and no rational number does that. So the space does not know which numbers its vectors are. The products know.

::drills coordinates

## Multiplying without loss

Let us bring the products back, one element at a time. Fix an $a$ in $L$, and multiply everything by it. The map $v\mapsto av$ respects sums, and $a(cv)=c(av)$ for every rational $c$. So it is linear. Seen from $\mathbb{Q}$, each element of $L$ has become [a linear map][^turn].

[^turn]: ![turn]
  Multiplication by $1+i$ in the plane of complex numbers. It sends $1$ and $i$ (hollow) to $1+i$ and $-1+i$. Every corner of the pale grid goes to a corner of the dark one.

To find an inverse of $a$ is to solve $av=1$. So the question is whether this map reaches the vector $1$. It is hard to say something about one particular vector. It is easier to ask what the map reaches *at all*.

When does a linear map from a space to itself reach everything? If the dimension is finite, there is a simple test. It is enough that the map [loses nothing][^loses]: that it never sends two different vectors to the same one.

[^loses]: Let $T$ be such a map and $v_1,\dots,v_n$ a basis. If $c_1Tv_1+\dots+c_nTv_n=0$, then $T$ sends $c_1v_1+\dots+c_nv_n$ to $0$, as it does with the vector $0$. So all $c_i$ are $0$. The $n$ vectors $Tv_i$ are independent, and in a space of dimension $n$ they are a basis. So every vector is a combination of them, and it is reached. [What does equal dimension buy?](/read/dev.lin.dimension.equal.two-for-one)

For a multiplication this is quickly seen. If $av=aw$, then $a(v-w)=0$. A product of real numbers is $0$ only if one of the factors is. So if $a\ne0$, then $v=w$.

Hence multiplication by $a$ loses nothing. The four numbers $1,\sqrt2,\sqrt3,\sqrt6$ span $L$, so its dimension is at most four, and the map reaches everything. In particular it reaches $1$, and the promise is kept.

What did we use? Once we knew that $L$ is closed under products, not a word about $\sqrt2$ or $\sqrt3$. We used that all elements of $L$ are combinations of one finite list, and that a product is $0$ only if a factor is $0$.

:::atom fld.extensions.finite-domain | Room to divide
Let $A$ be a commutative ring that contains a field $K$, with the same $1$. Suppose that

- a product of two elements of $A$ is $0$ only if one of them is $0$;
- $A$ has finite dimension as a vector space over $K$.

Then $A$ is a field.
:::

:::note
*The same idea with counting.* A map of a *finite set* into itself that loses nothing reaches everything. So a finite commutative ring in which $1\ne0$, and in which a product is $0$ only if a factor is, is a field too. In our case the elements may be infinitely many, but one finite list spans them all.
:::

When a proof is this short, it is worth trying it where the conclusion is false.

:::pause
The polynomials $K[X]$ fulfil the first condition. The pairs $K\times K$, added and multiplied entry by entry, fulfil the second: they contain $K$ as the pairs $(c,c)$. Neither is a field. Find in each an element $a\ne0$ for which multiplication by $a$ does not reach $1$. Which sentence of the proof is no longer true?
+++
In $K[X]$ take $a=X$. Different polynomials have different multiples, so nothing is lost. But the sentence "it reaches everything" is false: [everything has moved up by one place][^shift], and $1$ is not reached. In infinite dimension there is room to move.

In $K\times K$ take $a=(1,0)$. Then $a(v,w)=(v,0)$, and [the second entry is lost][^fold]. The sentence "a product is $0$ only if one of the factors is" is false here, for $(1,0)(0,1)=(0,0)$.
:::

[^shift]: ![shift]
  Multiplication by $X$. Each power moves up by one, and the first place stays empty.

[^fold]: ![fold]
  Multiplication by $(1,0)$, for $K=\mathbb{R}$, at twelve points. It presses the plane onto a line.

::drills hypotheses

## The inverse, worked out

The proof does not tell us the inverse. But it tells us how to find it: $av=1$ is a system of linear equations. Take $a=1+\sqrt2+\sqrt3$. It sends the four numbers $1,\sqrt2,\sqrt3,\sqrt6$ to

$$\begin{aligned}
a\cdot1&=1+\sqrt2+\sqrt3,\\
a\cdot\sqrt2&=2+\sqrt2+\sqrt6,\\
a\cdot\sqrt3&=3+\sqrt3+\sqrt6,\\
a\cdot\sqrt6&=3\sqrt2+2\sqrt3+\sqrt6 .
\end{aligned}$$

Let $v=w+x\sqrt2+y\sqrt3+z\sqrt6$. Then $av=1$ if the parts without a root add up to $1$, and those with $\sqrt2$, with $\sqrt3$ and with $\sqrt6$ to $0$:

$$\begin{aligned}
w+2x+3y&=1,\\
w+x+3z&=0,\\
w+y+2z&=0,\\
x+y+z&=0 .
\end{aligned}$$

The solution is $w=\frac12$, $x=\frac14$, $y=0$, $z=-\frac14$. So

$$\frac1{1+\sqrt2+\sqrt3}=\frac{2+\sqrt2-\sqrt6}4 .$$

Four equations with four unknowns may have no solution at all. Must these have one, and every system that comes from another $a\ne0$? We know that an inverse of the right form exists. It must solve the four equations if no number in $L$ has a second description, for then comparing the parts is the same as comparing the numbers. Is that so?

::drills inverse

## Coordinates of coordinates

So we have to ask whether $w+x\sqrt2+y\sqrt3+z\sqrt6$ can be $0$ when the four rational numbers are not all $0$. Put it in brackets:

$$(w+x\sqrt2)+(y+z\sqrt2)\sqrt3=0 .$$

Now there are only two coefficients, but they lie in $M=\mathbb{Q}(\sqrt2)$, which is a field, since it too has room to divide. If the second bracket were not $0$, we could divide by it, and $\sqrt3$ would lie in $M$. But $(a+b\sqrt2)^2=a^2+2b^2+2ab\sqrt2$ is $3$ only if $ab=0$ and then $a^2=3$ or $2b^2=3$, which no rational number fulfils. So the second bracket is $0$, and then the first is too. And $w+x\sqrt2=0$ only for $w=x=0$, because $\sqrt2$ is not rational.

So $1,\sqrt2,\sqrt3,\sqrt6$ is a basis of $L$, and $[L:\mathbb{Q}]=4$. Comparing the parts *is* comparing the numbers. For every $a\ne0$ in $L$ the four equations have exactly one solution. For the second fraction from the beginning they give

$$-\frac{333+127\sqrt2+533\sqrt3+743\sqrt6}{22466} .$$

Nobody would have guessed this. But we knew before that there is something of this form.

::live fld-extensions/own-inverse

The brackets show what happened: a number in $L$ has two coordinates in $M$, and [each of these has two coordinates in $\mathbb{Q}$][^grid].

[^grid]: ![grid]
  Two choices for the column, two for the row. In each place stands the product.

:::atom fld.extensions.product-basis | Degrees multiply
Let $K\subseteq M\subseteq L$ be fields. If $x_1,\dots,x_m$ is a basis of $M$ over $K$ and $y_1,\dots,y_n$ is a basis of $L$ over $M$, then the $mn$ products $x_iy_j$ are a basis of $L$ over $K$. So

$$[L:K]=[L:M]\cdot[M:K] .$$

And if $L/K$ is finite, then so are $L/M$ and $M/K$.
:::

The proof is what we have just done. An element of $L$ is $c_1y_1+\dots+c_ny_n$ for exactly one choice of the $c_j$ in $M$, and each $c_j$ is a combination of the $x_i$ with exactly one choice of coefficients in $K$. For the last sentence, note that $M$ is a subspace of $L$, and that a finite family that spans $L$ over $K$ also spans it over $M$.

:::note
*Have you seen this before?* For subgroups $U\subseteq H\subseteq G$ one has [$[G:U]=[G:H]\,[H:U]$](/read/dev.grp.cosets.lagrange.equal-cosets). There the sign $[G:H]$ stands for the number of pieces, the cosets of $H$, into which $G$ is cut. One finds the large piece first, and then the small piece inside it. But there one counts pieces, and here coordinates.
:::

This has consequences that need no calculation. Let $M$ be a field with $\mathbb{R}\subseteq M\subseteq\mathbb{C}$. Then $2=[\mathbb{C}:M]\cdot[M:\mathbb{R}]$, so one of the factors is $1$. An extension of degree $1$ is no larger than the field it begins with, for $1$ alone is then a basis. So between the real and the complex numbers there is no other field.

::drills towers

## Two coordinates

The smallest extensions, after $K$ itself, are those of degree $2$. What can they look like?

Let $[L:K]=2$. Take any $a$ in $L$ that is not in $K$. Then $1$ and $a$ are independent, since $c+da=0$ with $d\ne0$ would put $a$ into $K$. Two independent vectors in a space of dimension $2$ are a basis. So $a^2$, like everything else, is a combination of them:

$$a^2=pa+q,\qquad p,q\in K .$$

This is a quadratic equation, and if one can divide by $2$ in $K$, we treat it as at school. [Complete the square][^middle]: let $s=a-\frac p2$. Then

$$s^2=a^2-pa+\frac{p^2}4=q+\frac{p^2}4 .$$

So $s^2$ lies in $K$, while $s$ does not, and $1,s$ is a basis. All of $L$ comes from one square root.

[^middle]: ![middle]
  The two solutions of $x^2=x+1$. Seen from the middle, $\frac12$, they are $s$ and $-s$, with $s^2=\frac54$.

For an element $s$ of an extension of $K$, let $K(s)$ be the smallest field in this extension that contains $K$ and $s$.

:::atom fld.extensions.quadratic | Two coordinates are one square root
Let $K$ be a field in which $1+1\ne0$.

- If $[L:K]=2$, then $L=K(s)$ for some $s$ whose square lies in $K$ and is not the square of an element of $K$.
- If $d$ in $K$ is not a square in $K$, and $s^2=d$ in some extension of $K$, then $[K(s):K]=2$, and $1,s$ is a basis.
- Let $d$ and $e$ in $K$ not be squares in $K$, and let $s^2=d$ and $t^2=e$ in one extension of $K$. Then $K(s)=K(t)$ exactly when $\frac de$ is a square in $K$.
:::

The first part is what we did, except for one thing. If $s^2$ were $c^2$ with $c$ in $K$, then $(s-c)(s+c)=0$, and $s$ would be $c$ or $-c$, and so lie in $K$.

For the second, look at the elements $x+ys$ with $x,y$ in $K$. Products of them have this form again, because $s^2=d$. So they are a ring inside a field, of dimension at most two, and hence a field. Every field that contains $K$ and $s$ contains them, so this field is $K(s)$. Since $d$ is not a square in $K$, the element $s$ is not in $K$. So $1$ and $s$ are independent, and the degree is $2$.

:::pause
Prove the third part. One direction is short. For the other, write $s=x+yt$ with $x,y$ in $K$, and square it.
+++
If $\frac de=c^2$ with $c$ in $K$, then $s^2=(ct)^2$, so $s=ct$ or $s=-ct$. Here $c\ne0$, because $d$ is not the square of $0$. So each of $s$ and $t$ is a multiple of the other by an element of $K$, and $K(s)=K(t)$.

Now let $K(s)=K(t)$. Then $s=x+yt$, and $d=s^2=x^2+ey^2+2xy\,t$. The coordinate of $t$ must be $0$. As $2\ne0$, one of $x$ and $y$ is $0$. If $y=0$, then $s$ would lie in $K$. So $x=0$ and $d=ey^2$, that is, $\frac de=y^2$.
:::

So $\mathbb{Q}(\sqrt8)=\mathbb{Q}(\sqrt2)$, since $\frac82=2^2$. And $\mathbb{Q}(\sqrt2)\ne\mathbb{Q}(\sqrt3)$, which we know already.

::drills roots

## Where nothing can be halved

To complete the square we halved $p$. In $\mathbb{Z}/2$, the field with the elements $0$ and $1$, we have $1+1=0$, and nothing except $0$ can be halved. Is the first part of the statement false there, or does it only need another proof?

There is [a field with four elements][^four] $0,1,w,w+1$, in which $1+1=0$ and $w^2=w+1$. [How it is made](/read/dev.ring.quotient.kill.adjoin-root) does not matter now. It is an extension of $\mathbb{Z}/2$ with the basis $1,w$, so its degree is $2$. Does it come from a square root? The squares are

$$\begin{gathered}0^2=0,\qquad 1^2=1,\\ w^2=w+1,\qquad (w+1)^2=w^2+1=w .\end{gathered}$$

[^four]: ![four]
  Multiplication by $w$ turns the triangle and fixes $0$. The sum of two different corners is the third.

The only elements whose square lies in $\mathbb{Z}/2$ are $0$ and $1$, and these generate nothing new. So the first part is false without its condition. No square root of an element of $\mathbb{Z}/2$ generates this field, and the proof stops exactly where it halves.

One says that a field in which $1+1=0$ has *characteristic* $2$. When you read "let the characteristic not be $2$", look for the place where somebody divides by two.

::drills halves

:::recall guess
This is what you guessed at the beginning. Is it one of the two conditions, both, or something else?
:::

:::write whole-proof proof | Room to divide, with nothing in front of you
Let $A$ be a commutative ring that contains a field $K$, with the same $1$. Suppose that $A$ has finite dimension over $K$, and that a product of two elements of $A$ is $0$ only if one of them is. Prove that every $a\ne0$ in $A$ has an inverse in $A$. Mark the place where each of the two conditions is used.
+++ hint
You want to solve $av=1$. Which map should reach $1$?
+++
Let $a\ne0$, and let $T(v)=av$ for $v$ in $A$. This map from $A$ to $A$ is linear over $K$: $a(v+w)=av+aw$, and $a(cv)=c(av)$ for $c$ in $K$.

$T$ is injective: if $av=aw$, then $a(v-w)=0$, and since $a\ne0$, we get $v=w$. **Here it is used that a product is $0$ only if a factor is.**

An injective linear map of a space of finite dimension to itself is surjective. **Here the finite dimension is used.** So there is a $v$ in $A$ with $av=1$, and this is the inverse.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An element is also a map: multiplication by it. Questions about the element become questions about the map.
- To see that a map reaches one particular thing, it may be easier to show that it reaches everything.
- A linear map of a space to itself that loses nothing reaches everything, if the dimension is finite. In infinite dimension it may not.
- Coordinates can themselves have coordinates, and then the degrees multiply.
- When a proof divides by two, ask where that is impossible, and try the statement there.
:::

## Problems

::problem x.fld.extensions.denominator

:::write matrices proof | Numbers as matrices
Let $a$ and $b$ be rational numbers. Write multiplication by $a+b\sqrt2$ on $\mathbb{Q}(\sqrt2)$ as a matrix in the basis $1,\sqrt2$. Let $R$ be the set of all these matrices. Without calculating a single product, explain why the product of two matrices in $R$ lies in $R$, why they commute, and why each of them except the zero matrix is invertible with an inverse in $R$. Which fact about rational numbers do you learn from the determinants?
+++ hint
The columns of the matrix are the images of $1$ and of $\sqrt2$.
+++ hint
Multiplication by $a'+b'\sqrt2$ after multiplication by $a+b\sqrt2$ is again a multiplication. By what?
+++
We have $(a+b\sqrt2)\cdot1=a+b\sqrt2$ and $(a+b\sqrt2)\cdot\sqrt2=2b+a\sqrt2$. So the matrix is

$$\begin{pmatrix}a&2b\\b&a\end{pmatrix} .$$

Two multiplications, one after the other, are multiplication by the product of the two numbers. Therefore the product of the matrices is the matrix of the product, and it lies in $R$. The order does not matter, because it does not matter for numbers. The matrix is zero only if $a=b=0$. In every other case $a+b\sqrt2\ne0$, because $\sqrt2$ is not rational. The number then has an inverse in the field $\mathbb{Q}(\sqrt2)$, and the matrix of this inverse is the inverse matrix.

An invertible matrix has a determinant other than $0$. So $a^2-2b^2\ne0$ for all rational $a$ and $b$ that are not both $0$. This says once more that $2$ is not the square of a rational number. And among the matrices with rational entries there is one whose square is twice the identity matrix: the one with $a=0$ and $b=1$.
:::

:::write sizes proof | How many elements can a finite field have?
Let $L$ be a field with finitely many elements, and let $K$ be a field inside it, with $q$ elements.

(a) Show that $L$ has $q^n$ elements, where $n=[L:K]$. Can a field with $8$ elements contain one with $4$?

(b) Show that no field has exactly $6$ elements. *Hint:* look at the sums $1$, $1+1$, $1+1+1$, and so on.
+++ hint
In (a), count the possible coordinates.
+++ hint
In (b), the sums of ones form a finite ring. Why does multiplication by an element other than $0$ reach everything in it?
+++
(a) $L$ is finite, so it is spanned by finitely many elements and has a finite basis, with $n$ elements. Each element of $L$ is described by exactly one choice of $n$ coordinates, and for each of them there are $q$ possibilities. So $L$ has $q^n$ elements. Since $8$ is not a power of $4$, a field with $8$ elements contains no field with $4$.

(b) Let $L$ be a finite field. Among the sums $1,1+1,\dots$ two must be equal, and their difference is a sum of ones that is $0$. Let $m$ be the least number of ones with the sum $0$. Then the sums of ones are $m$ different elements. They are closed under sums and products, and they contain $-1$, which is the sum of $m-1$ ones. So they form a commutative ring in which a product is $0$ only if a factor is. A finite ring of this kind is a field $K$, for multiplication by an element other than $0$ loses nothing, and so reaches everything.

Here $m\ne1$, because $1\ne0$. If $m=kl$ with $k,l<m$, the sum of $k$ ones times the sum of $l$ ones would be $0$, but neither factor is. So $m$ is a prime number, and by (a) the number of elements of $L$ is a power of $m$. But $6$ is not a power of a prime number.
:::
