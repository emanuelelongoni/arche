---
id: dev.fld.extensions.finite-domain.room-to-divide
title: What does a small field see in a larger one?
status: draft
commission: the reading "a-space-with-a-product" of the inquiry "seen-from-below" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.extensions.finite-domain.room-to-divide/checks/
mathematics: dev.fld.extensions.finite-domain.room-to-divide/mathematics.yaml
raised: 2027-01-02
mathematics-changed: yes
assumes:
  - {atom: lin.coords.basis, capability: apply}
  - {atom: lin.dimension.injective-iff-surjective, capability: state}
---

At school one learns to clear a square root from a denominator. One changes a sign, and multiplies:

$$\frac1{1+\sqrt2}=\frac{\sqrt2-1}{(\sqrt2+1)(\sqrt2-1)}=\sqrt2-1 .$$

Now let $c=\sqrt[3]2$, the real number with $c^3=2$. What about this fraction?

$$\frac1{5-3c+2c^2}$$

Which sign should one change? Already $(1+c)(1-c)=1-c^2$ has not got rid of the root. [Now and then one is lucky][^lucky]. Here no luck is in sight.

[^lucky]: For example, $(1+c+c^2)(c-1)=c^3-1=1$. So $\frac1{1+c+c^2}=c-1$.

Here is a promise, made before anything is calculated. There are rational numbers $p,q,r$ for which this fraction is $p+qc+rc^2$. And the same is true for $1$ divided by *any* number of this form, except $0$.

To keep the promise we shall not look for a trick. We shall not even look at the numbers $5$, $-3$ and $2$.

:::write guess line
What could one know about all these numbers together that makes such a promise safe? Guess in one line, before you read on.
:::

## What the rational numbers see

Let $A$ be the set of all real numbers $p+qc+rc^2$ with rational $p,q,r$. The sum of two of them is another, and so is the product, because $c\cdot c^2=2$ and $c^2\cdot c^2=2c$. So $A$ is a ring. Can one also divide in it?

Look at $A$ with the eyes of the rational numbers. Its elements can be added to one another, and each can be multiplied by a rational number. That is a vector space over $\mathbb{Q}$. Two elements of $A$ can also be multiplied by each other, and of this the word "vector" says nothing. Let us forget it for a moment.

:::atom fld.tower.degree-notation | A larger field as a space
Let $L$ be a field, and let $K$ be a subset of it that is a field with the same sums and products. Then $L$ is called an *extension* of $K$, written $L/K$. It is a vector space over $K$. If it has [a basis][^basis] with finitely many elements, their number is the *degree* of the extension, written $[L:K]$, and the extension is called *finite*.
:::

[^basis]: A family of vectors such that every vector is a combination of them in exactly one way: the coefficients are its *coordinates*. If one basis has $n$ elements, so has every other, and $n$ is the dimension of the space. [When does a family give every vector exactly one name?](/read/dev.lin.bases.basis.one-name)

For example, every complex number is $a+bi$ for exactly one pair of real numbers. So $1,i$ is a basis of $\mathbb{C}$ over $\mathbb{R}$, and $[\mathbb{C}:\mathbb{R}]=2$. What is finite is the number of coordinates, not the number of elements. Only if $K$ itself is finite, with $q$ elements, can one count them all: each of the $n$ coordinates has $q$ possible values, so $L$ has $q^n$ elements. For example, a field with $8$ elements contains no field with $4$, for $8$ is not a power of $4$.

How much did we forget? The number $\sqrt2$ is not rational, so $a+b\sqrt2=a'+b'\sqrt2$ with rational coefficients only if $a=a'$ and $b=b'$. The same holds for $\sqrt3$. Let $\mathbb{Q}(\sqrt2)$ be the set of the numbers $a+b\sqrt2$ with rational $a$ and $b$, and $\mathbb{Q}(\sqrt3)$ that of the numbers $a+b\sqrt3$. As spaces they are the same: send $a+b\sqrt2$ to $a+b\sqrt3$, and sums and rational multiples are respected. But in the first some element has the square $2$. In the second there is none. For

$$(a+b\sqrt3)^2=a^2+3b^2+2ab\sqrt3$$

can be $2$ only if $ab=0$, since $\sqrt3$ is not rational. Then $a^2=2$ or $3b^2=2$, and no rational number does that. So the space cannot tell the two fields apart. The products can.

## Multiplying without loss

Let us bring the products back, one element at a time. Fix an $a\ne0$ in $A$, and multiply everything by it. The map $v\mapsto av$ respects sums, and $a(tv)=t(av)$ for every rational $t$. So it is linear. Seen from $\mathbb{Q}$, each element of $A$ has become a linear map.

To find an inverse of $a$ is to solve $av=1$. So the question is whether this map reaches the vector $1$. It is hard to say something about one particular vector. It is easier to ask what the map reaches *at all*.

The three numbers $1,c,c^2$ span $A$. So $A$ has a basis $v_1,\dots,v_n$ with $n\le3$. The map sends it to $av_1,\dots,av_n$.

:::pause
Can a combination $t_1av_1+\dots+t_nav_n$ with rational coefficients be $0$ without all $t_i$ being $0$? And what does your answer say about the vectors that the map reaches?
+++
The combination is $a(t_1v_1+\dots+t_nv_n)$, a product of two real numbers. Since $a\ne0$, it is $0$ only if the bracket is $0$. Then all $t_i$ are $0$, because the $v_i$ are a basis.

So the $n$ images are independent, and the dimension is $n$. Then they span $A$. Every vector is a combination of $av_1,\dots,av_n$, and so it is $a$ times something in $A$.
:::

Multiplication by $a$ loses nothing: if $av=aw$, then $a(v-w)=0$, and so $v=w$. That is why a basis, multiplied by $a$, stays independent. And $n$ independent vectors in a space of dimension $n$ [reach everything][^full]. In particular they reach $1$, and the promise is kept.

[^full]: If they did not reach some vector, one could add it. Then $n+1$ vectors would be independent in a space that is spanned by $n$, and there is no room for that. [How is one basis exchanged for another?](/read/dev.lin.dimension.size.changing-places)

With two coordinates one can watch it. Take all $x+y\sqrt2$ with rational $x,y$, and multiply by $1+\sqrt2$.

:::figure reach
Each number *x* + *y*√2 is the point (*x*, *y*). Multiplication by *a* = 1 + √2 sends the upright grid to the slanted one. Nothing is pressed together, so the slanted grid has a place for every number, also for 1: one step back along *a*, and one step forward along *a*√2. So 1 is the image of −1 + √2.
:::

What did we use? Not the numbers $5$, $-3$ and $2$. Of $c$ we used only that $A$ is closed under products and that finitely many numbers span it. And we used that a product is $0$ only if a factor is $0$. The rest is a sentence about all linear maps of a space to itself: *if the dimension is finite and nothing is lost, then nothing is missed.*

:::recall guess
Is this one of the two conditions, both, or something else? Finitely many coordinates alone are not enough, as you will see in a moment, and neither is the other condition alone. If you thought of a formula for the right factor: for $c$ there is one, and it comes with the calculation below. But another root would need another formula. The two conditions serve them all.
:::

:::atom fld.extensions.finite-domain | Room to divide
Let $A$ be a commutative ring that contains a field $K$, with the same $1$. Suppose that

- a product of two elements of $A$ is $0$ only if one of them is $0$;
- $A$ has finite dimension as a vector space over $K$.

Then $A$ is a field.
:::

A commutative ring with $1\ne0$ that fulfils the first condition is called an *integral domain*.

:::note
*The same idea with counting.* A map of a *finite set* into itself that loses nothing reaches everything. So a finite commutative ring in which $1\ne0$, and in which a product is $0$ only if a factor is, is a field too. In our case the elements may be infinitely many, but one finite list spans them all.
:::

When a proof is this short, it is worth trying it where the conclusion is false.

:::pause
The polynomials $K[X]$ fulfil the first condition. The pairs $K\times K$, added and multiplied entry by entry, fulfil the second: they contain $K$ as the pairs $(t,t)$. Neither is a field. Find in each an element $a\ne0$ for which multiplication by $a$ does not reach $1$. Which sentence of the proof is no longer true?
+++
In $K[X]$ take $a=X$. Different polynomials have different multiples, so nothing is lost. But the sentence "it reaches everything" is false: [everything has moved up by one place][^shift], and $1$ is not reached. In infinite dimension there is room to move.

In $K\times K$ take $a=(1,0)$. Then $a(v,w)=(v,0)$, and [the second entry is lost][^fold]. The sentence "a product is $0$ only if one of the factors is" is false here, for $(1,0)(0,1)=(0,0)$.
:::

So neither condition can be left out. $K[X]$ loses nothing and still misses $1$, because there is always one more place. $K\times K$ has only two places, but there a multiplication can press the plane onto a line.

[^shift]: ![shift]
  Multiplication by $X$. Each power moves up by one, and the first place stays empty.

[^fold]: ![fold]
  Multiplication by $(1,0)$, for $K=\mathbb{R}$, at twelve points. It presses the plane onto a line.

::drills hypotheses

## The inverse, worked out

The proof does not tell us the inverse. But it tells us how to find it: $av=1$ is a system of linear equations. Take $a=5-3c+2c^2$ from the beginning. With $c^3=2$ [the images][^matrix] of $1,c,c^2$ are

$$\begin{aligned}
a\cdot1&=5-3c+2c^2,\\
a\cdot c&=4+5c-3c^2,\\
a\cdot c^2&=-6+4c+5c^2 .
\end{aligned}$$

[^matrix]: Write the three coordinates of each image into a column. The three columns are the *matrix* of multiplication by $a$.

Let $v=p+qc+rc^2$. Then $av=1$ if the rational parts add up to $1$, and those with $c$ and with $c^2$ to $0$:

$$\begin{aligned}
5p+4q-6r&=1,\\
-3p+5q+4r&=0,\\
2p-3q+5r&=0 .
\end{aligned}$$

The last two say $3p=5q+4r$ and $2p=3q-5r$. So $2(5q+4r)=3(3q-5r)$, which gives $q=-23r$, and then $p=-37r$. The first equation becomes $-283r=1$. So

$$\frac1{5-3c+2c^2}=\frac{37+23c-c^2}{283} .$$

Nobody would have guessed $283$. But we knew before that there is [an answer of this form][^formula].

[^formula]: *If you want a formula.* Solving the equations with letters gives
  $$\begin{gathered}(p+qc+rc^2)\,(P+Qc+Rc^2)\\=p^3+2q^3+4r^3-6pqr\end{gathered}$$
  with $P=p^2-2qr$, $Q=2r^2-pq$ and $R=q^2-pr$.

Three equations with three unknowns may have no solution at all. Must these have one, and every system that comes from another $a\ne0$? An inverse $p+qc+rc^2$ exists. It must solve the three equations if no number in $A$ has a second description, for then comparing the parts is the same as comparing the numbers.

So suppose that $p+qc+rc^2=0$ with rational $p,q,r$ that are not all $0$. If $r=0$, then $q\ne0$, and $c=-\frac pq$ would be rational. But [no rational number has the cube $2$][^cube]. So $r\ne0$, and we can divide by $r$ and get $c^2=s+tc$ with rational $s$ and $t$. Multiply by $c$:

$$2=sc+tc^2=st+(s+t^2)\,c .$$

Since $c$ is not rational, $s+t^2=0$ and $2=st=-t^3$. Then the rational number $-t$ has the cube $2$, and this is impossible.

[^cube]: Suppose $m^3=2n^3$ with integers $m$ and $n$ other than $0$. On the left the prime $2$ occurs $0,3,6,\dots$ times, on the right $1,4,7,\dots$ times.

So $1,c,c^2$ is a basis, and for every $a\ne0$ in $A$ the three equations have exactly one solution. The field $A$ is the smallest one that contains the rational numbers and $c$. It is written $\mathbb{Q}(c)$, and $[\mathbb{Q}(c):\mathbb{Q}]=3$.

## Coordinates of coordinates

Let us go back to square roots, and take two of them. Let $L$ be the set of all real numbers $w+x\sqrt2+y\sqrt3+z\sqrt6$ with rational $w,x,y,z$. Products stay inside, because $\sqrt2\sqrt3=\sqrt6$, $\sqrt2\sqrt6=2\sqrt3$ and $\sqrt3\sqrt6=3\sqrt2$. Four numbers span $L$, and in the real numbers a product is $0$ only if a factor is. So $L$ is a field too. But does it really need four coordinates? Can $w+x\sqrt2+y\sqrt3+z\sqrt6$ be $0$ when the four rational numbers are not all $0$? Put it in brackets:

$$(w+x\sqrt2)+(y+z\sqrt2)\sqrt3=0 .$$

Now there are only two coefficients, but they lie in $M=\mathbb{Q}(\sqrt2)$, which is a field for the same reason. If the second bracket were not $0$, we could divide by it, and $\sqrt3$ would lie in $M$. But $(a+b\sqrt2)^2=a^2+2b^2+2ab\sqrt2$ is $3$ only if $ab=0$ and then $a^2=3$ or $2b^2=3$, which no rational number fulfils. So the second bracket is $0$, and then the first is too. And $w+x\sqrt2=0$ only for $w=x=0$, because $\sqrt2$ is not rational.

So $1,\sqrt2,\sqrt3,\sqrt6$ is a basis of $L$, and $[L:\mathbb{Q}]=4$.

::drills coordinates

The brackets show what happened: a number in $L$ has two coordinates in $M$, and [each of these has two coordinates in $\mathbb{Q}$][^grid].

[^grid]: ![grid]
  Two choices for the column, two for the row. In each place stands the product.

:::atom fld.extensions.product-basis | Degrees multiply
Let $K\subseteq M\subseteq L$ be fields. If $x_1,\dots,x_m$ is a basis of $M$ over $K$ and $y_1,\dots,y_n$ is a basis of $L$ over $M$, then the $mn$ products $x_iy_j$ are a basis of $L$ over $K$. So

$$[L:K]=[L:M]\cdot[M:K] .$$

And if $L/K$ is finite, then so are $L/M$ and $M/K$.
:::

The proof is what we have just done. An element of $L$ is $t_1y_1+\dots+t_ny_n$ for exactly one choice of the $t_j$ in $M$, and each $t_j$ is a combination of the $x_i$ with exactly one choice of coefficients in $K$. For the last sentence, note that $M$ is a subspace of $L$, and that a finite family that spans $L$ over $K$ also spans it over $M$.

:::note
*Have you seen this before?* For subgroups $U\subseteq H\subseteq G$ one has [$[G:U]=[G:H]\,[H:U]$](/read/dev.grp.cosets.lagrange.equal-cosets). There the sign $[G:H]$ stands for the number of pieces, the cosets of $H$, into which $G$ is cut. One finds the large piece first, and then the small piece inside it. But there one counts pieces, and here coordinates.
:::

This has a consequence that needs no calculation. Let $M$ be a field with $\mathbb{R}\subseteq M\subseteq\mathbb{C}$. Then $2=[\mathbb{C}:M]\cdot[M:\mathbb{R}]$, so one of the factors is $1$. An extension of degree $1$ is no larger than the field it begins with, for $1$ alone is then a basis. So between the real and the complex numbers there is no other field.

## As close as one likes

Here are two numbers, one from $L$ and one from the beginning:

$$\begin{aligned}
6\sqrt2-7\sqrt3+2\sqrt6&=1.25990\ldots\\
\sqrt[3]2&=1.25992\ldots
\end{aligned}$$

They part at the fifth decimal. Larger whole numbers do better: $13-42\sqrt2+36\sqrt3-6\sqrt6$ differs from $\sqrt[3]2$ by less than one ten-millionth. And [one can come as close as one likes][^dense]. So no pocket calculator settles the next question.

[^dense]: The powers of $\sqrt2-1$ are all of the form $m+n\sqrt2$ with integers $m,n$, and they become as small as one likes. The multiples of a very small one lie as close together on the line as one likes.

:::pause no
Is $\sqrt[3]2$ equal to $w+x\sqrt2+y\sqrt3+z\sqrt6$ for some rational numbers $w,x,y,z$?
+++
No. Otherwise $L$ would be a space over $\mathbb{Q}(c)$, with $n$ coordinates, say. Each of them is worth three rational ones, so $4=3n$.
:::

With $c$ the field $L$ would contain all of $\mathbb{Q}(c)$, and $3$ would have to divide $4$. So $\sqrt[3]2$ is not in $L$. We did not cube a sum of four terms, and we compared no coefficients.

As a space, $L$ would have enough room. It has many subspaces of dimension $3$, for example all $w+x\sqrt2+y\sqrt3$. But if one of them were a *field* $F$, then $L$ would also be a space over $F$, and each coordinate in $F$ is worth three rational ones. Four cannot be handed out in threes. To see which fields lie inside $L$ one needs the products, but to see that a field does *not* lie there, counting may be enough.

In the same way one shows that [no ruler and compass can double a cube](/read/dev.fld.draw.required.out-of-reach). Every length that they make out of the length $1$ lies in a field whose degree over $\mathbb{Q}$ is a power of $2$, and $3$ divides no power of $2$.

::drills towers

## Two coordinates

With $\sqrt[3]2$ the change of a sign did not help. With $\sqrt2$ it never fails: $(x+y\sqrt2)(x-y\sqrt2)=x^2-2y^2$ is rational. What is so good about $\sqrt2$?

Put any rational number $d$ in the place of $2$. Calculate with all $x+ys$, where $x$ and $y$ are rational and the only new rule is $s^2=d$. Whatever $d$ is, this gives a commutative ring with two coordinates. So multiplication by $a=x+ys$ moves a plane, and one can look at it. Try to lose something: find a $d$ and an $a\ne0$ for which the whole plane is pressed onto a line.

::live fld-extensions/press-flat

:::pause
For which rational $d$ is there such an $a$?
+++
For those that are squares of rational numbers, and for no others. If $d=k^2$, take $a=k+s$: it is not $0$, and it sends $k-s$ to $0$. For every other $d$ each $a\ne0$ has an inverse, which the trick from school finds, and what has an inverse loses nothing.
:::

The reason is the trick from school. Always

$$(x+ys)(x-ys)=x^2-dy^2 .$$

Suppose that the right side is $0$. If $y\ne0$, then $d=\left(\frac xy\right)^2$. If $y=0$, then $x=0$ too. So if $d$ is not the square of a rational number, the right side is $0$ only for $a=0$. Then the trick gives every other $a$ its inverse, and the numbers $x+ys$ form a field. But if $d=k^2$, then $(k+s)(k-s)=0$, and they do not. Nothing in this is special to the rational numbers: $d,x,y$ may come from any field $K$.

So if $K$ has an element that is not a square in $K$, we can make an extension of degree $2$. Are there others? Let $L/K$ now be any extension with $[L:K]=2$, and take an $a$ in $L$ that is not in $K$. Then $1$ and $a$ are independent, since $t+ua=0$ with $u\ne0$ would put $a$ into $K$. Two independent vectors in a space of dimension $2$ are a basis. So $a^2$, like everything else, is a combination of them:

$$a^2=pa+q,\qquad p,q\in K .$$

This is a quadratic equation, and if one can divide by $2$ in $K$, we treat it as at school. Complete the square: let $s=a-\frac p2$. Then

$$s^2=a^2-pa+\frac{p^2}4=q+\frac{p^2}4 .$$

So $s^2$ lies in $K$, while $s$ does not, and $1,s$ is a basis. All of $L$ comes from [one square root][^middle], and the trick from school works everywhere in $L$.

[^middle]: ![middle]
  The two solutions of $x^2=x+1$. Seen from the middle, $\frac12$, they are $s$ and $-s$, with $s^2=\frac54$.

For an element $s$ of an extension of $K$, let $K(s)$ be the smallest field in this extension that contains $K$ and $s$.

:::atom fld.extensions.quadratic | Two coordinates are one square root
Let $K$ be a field in which $1+1\ne0$.

- If $[L:K]=2$, then $L=K(s)$ for some $s$ whose square lies in $K$ and is not the square of an element of $K$.
- If $d$ in $K$ is not a square in $K$, and $s^2=d$ in some extension of $K$, then $[K(s):K]=2$, and $1,s$ is a basis.
- Let $d$ and $e$ in $K$ not be squares in $K$, and let $s^2=d$ and $t^2=e$ in one extension of $K$. Then $K(s)=K(t)$ exactly when $\frac de$ is a square in $K$.
:::

The first part is what we did, except for one thing. If $s^2$ were $k^2$ with $k$ in $K$, then $(s-k)(s+k)=0$, and $s$ would be $k$ or $-k$, and so lie in $K$.

For the second, look at the elements $x+ys$ with $x,y$ in $K$. They are closed under products, because $s^2=d$. So they are a ring inside a field, spanned by two elements, and there is room to divide: they form a field. Every field that contains $K$ and $s$ contains them, so this field is $K(s)$. Since $d$ is not a square in $K$, the element $s$ is not in $K$. So $1$ and $s$ are independent, and the degree is $2$.

:::write same-field proof | One field, two roots
Prove the third part: let $d$ and $e$ in $K$ not be squares in $K$, and let $s^2=d$ and $t^2=e$ in one extension of $K$, where $1+1\ne0$. Show that $K(s)=K(t)$ exactly when $\frac de$ is a square in $K$.
+++
If $\frac de=u^2$ with $u$ in $K$, then $s^2=(ut)^2$, so $s=ut$ or $s=-ut$. Here $u\ne0$, because $d$ is not the square of $0$. So each of $s$ and $t$ is a multiple of the other by an element of $K$, and $K(s)=K(t)$.

Now let $K(s)=K(t)$. Then $s=x+yt$ with $x,y$ in $K$, and $d=s^2=x^2+ey^2+2xy\,t$. The coordinate of $t$ must be $0$. As $2\ne0$, one of $x$ and $y$ is $0$. If $y=0$, then $s$ would lie in $K$. So $x=0$ and $d=ey^2$, that is, $\frac de=y^2$.
:::

The third part says that two such square roots give the same field exactly when each is a multiple of the other by an element of $K$: for $s=ut$ or $s=-ut$ with $u$ in $K$ says the same as $\frac de=u^2$. If they are multiples, each field contains the other root. If the fields are equal, then $s=x+yt$ with $x,y$ in $K$. In its square $d$ the term $2xy\,t$ has to vanish, and $y=0$ would put $s$ into $K$. So $x=0$. For example, $\mathbb{Q}(\sqrt8)=\mathbb{Q}(\sqrt2)$, since $\frac82=2^2$. And $\mathbb{Q}(\sqrt2)\ne\mathbb{Q}(\sqrt3)$, which we know already.

::drills roots

## Where nothing can be halved

To complete the square we halved $p$. In $\mathbb{Z}/2$, the field with the elements $0$ and $1$, we have $1+1=0$, and nothing except $0$ can be halved. Is the first part of the statement false there, or does it only need another proof?

There is [a field with four elements][^four] $0,1,w,w+1$, in which $1+1=0$ and $w^2=w+1$. [How it is made](/read/dev.ring.quotient.kill.adjoin-root) does not matter now. It is an extension of $\mathbb{Z}/2$ with the basis $1,w$, so its degree is $2$.

Does it come from a square root? The squares are

$$\begin{gathered}0^2=0,\qquad 1^2=1,\\ w^2=w+1,\qquad (w+1)^2=w^2+1=w .\end{gathered}$$

[^four]: ![four]
  Multiplication by $w$ turns the triangle and fixes $0$. The sum of two different corners is the third.

The only elements whose square lies in $\mathbb{Z}/2$ are $0$ and $1$, and these generate nothing new. So the first part is false without its condition. No square root of an element of $\mathbb{Z}/2$ generates this field, and the proof stops exactly where it halves.

One says that a field in which $1+1=0$ has *characteristic* $2$. When you read "let the characteristic not be $2$", look for a place where somebody divides by two, or needs $1\ne-1$.

::drills halves

So the square root is lost. Is the trick from school lost with it? Look once more at $a^2=pa+q$, over any field $K$, and put $b=p-a$. Then

$$a+b=p,\qquad ab=pa-a^2=-q .$$

Both lie in $K$. So for all $x,y$ in $K$

$$(x+ya)(x+yb)=x^2+pxy-qy^2$$

lies in $K$ too, and $x+yb$ is the right factor for $x+ya$. In the field with four elements $w$ has the partner $1-w=w+1$, and indeed $w(w+1)=w^2+w=1$. For $a=\sqrt2$ the partner is $-\sqrt2$.

So the trick was never about signs. The partner $b$ solves [the same equation][^two] as $a$, and one multiplies by the number in which the one solution is exchanged for the other. The equation $x^3=2$ has [three solutions](/read/dev.fld.extensions.one-element.one-equation-or-none), and two of them are not even real. There one partner is not enough. The right factor for $5-3c+2c^2$ is the product of *two* numbers: put first the one and then the other of these two solutions in the place of $c$. This product is $37+23c-c^2$.

[^two]: $b^2=(p-a)b=pb-ab=pb+q$. The two are equal only if $2a=p$, and for an $a$ outside $K$ this needs $1+1=0$. Why nobody can tell such partners apart from below: [Why is there no preferred square root of minus one?](/read/dev.fld.embeddings.splitting-unique.no-preferred-root)

## Add, subtract, and then?

Early in October 1843, whenever William Rowan Hamilton came down to breakfast, his sons used to ask him: "Well, Papa, can you multiply triplets?" He shook his head: ["No, I can only add and subtract them."][^papa] The complex numbers are pairs of real numbers, and one can multiply them, and divide by all except $0$. He was looking for the same with three.

[^papa]: So he wrote to his son Archibald on 5 August 1865. The letter is printed in R. P. Graves, *Life of Sir William Rowan Hamilton*, volume II, p. 434.

So he had a space, and no product for it. But we have one. The triplets $p+qc+rc^2$ can be multiplied, and one can divide by each of them except $0$. Could we have helped him?

Our $p,q,r$ are rational, and his were real. Let us give him our rule all the same. Take all $p+qs+rs^2$ with *real* $p,q,r$, where $s$ is a new letter and the only new rule is $s^3=2$.

:::pause
Find such a triplet that is not $0$ and has no inverse.
+++
Now $c=\sqrt[3]2$ may itself be a coefficient. So $s-c$ is a triplet, and

$$(s-c)(s^2+cs+c^2)=s^3-c^3=0 .$$

Neither factor is $0$. So multiplication by $s-c$ loses something, and what has an inverse loses nothing.
:::

The triplet $s-c$ is not $0$, but its product with $s^2+cs+c^2$ is $s^3-c^3=0$. How many others have no inverse? [Only the multiples][^bad] of $s^2+cs+c^2$, and the triplets with $p+qc+rc^2=0$. Here are those with $r=1$.

:::figure gaps
The point (*p*, *q*) is the triplet *p* + *qs* + *s*². The triplets on the line have no inverse, and neither has the single point beside it. All the others have one. The small dots are the points with whole *p* and *q*. The line and the single point miss them, and they miss every other point with rational *p* and *q* too.
:::

[^bad]: The formula beside the fraction with $283$ holds for $s$ as it does for $c$. So there is an inverse if $N=p^3+2q^3+4r^3-6pqr$ is not $0$. And $N$ is the product of $p+qc+rc^2$ and
  $$\begin{gathered}\tfrac12\bigl((p-qc)^2+(qc-rc^2)^2\\+\,(rc^2-p)^2\bigr) ,\end{gathered}$$
  which is $0$ only if $p=qc=rc^2$. Then the triplet is $r(s^2+cs+c^2)$. And if $p+qc+rc^2=0$, put $c$ in the place of $s$: every multiple of the triplet becomes $0$, so none of them is $1$.

If $p,q,r$ are rational and not all $0$, then $p+qc+rc^2\ne0$, because $1,c,c^2$ are independent over $\mathbb{Q}$. And no multiple of $s^2+cs+c^2$ except $0$ has rational coefficients, because $c$ is not rational. So Hamilton would have met triplets that spoil the division, and our rational ones, except $0$, lie between them and never touch one.

Perhaps Hamilton only needed a better rule than $s^3=2$? Suppose that there is a rule with which one can multiply as usual and divide by everything except $0$, and that a real number still multiplies a triplet entry by entry. Then the triplets form a field $A$ that contains $\mathbb{R}$, and $[A:\mathbb{R}]=3$. Take an $a$ in $A$ that is not in $\mathbb{R}$. The four elements $1,a,a^2,a^3$ do not have room to be independent in three dimensions. So $f(a)=0$ for a polynomial $f\ne0$ with real coefficients and of degree at most $3$.

If the degree is $3$, then $f$ has [a real root][^sign] $t$, and $f(X)=(X-t)\,g(X)$. Now $(a-t)\,g(a)=0$ and $a\ne t$, so $g(a)=0$. So in any case $a$ solves an equation of degree at most $2$. The degree is not $1$, since $a$ is not real. Hence $a^2=ya+x$ with real $x$ and $y$.

[^sign]: For large $x$ the values $f(x)$ and $f(-x)$ have different signs. In between the graph must cross the axis.

But then all $u+va$ with real $u$ and $v$ are closed under products. They have two coordinates, and in $A$ a product is $0$ only if a factor is. So they form a field $F$ with $[F:\mathbb{R}]=2$, and

$$3=[A:F]\cdot2 .$$

*Three cannot be handed out in twos.* [There is no such rule][^order]. With rational numbers this proof stops where it asks for the root $t$: $X^3-2$ has no rational one.

[^order]: Not even one with $ab\ne ba$, as long as $(xy)z=x(yz)$ and real numbers commute with everything. The $u+va$ still form a field $F$. And to count the coordinates of $A$ over $F$ one only needs to write the coefficients on the left.

Four is $2\cdot2$, and counting does not forbid it. On 16 October 1843, on a walk along a canal in Dublin, Hamilton found a product for quadruples of real numbers in which one can divide by everything except $0$. [The price][^price] was that $ab$ and $ba$ may differ. [His quaternions](/read/dev.ring.witt.wedderburn.no-finite-quaternions) are the sums $x+yi+zj+wk$ with real $x,y,z,w$, where $i^2=j^2=k^2=-1$ and $ij=k=-ji$.

[^price]: It had to be paid. If real numbers commute with everything in a ring of finite dimension over $\mathbb{R}$, and one can divide in it by everything except $0$, then [it is $\mathbb{R}$, $\mathbb{C}$ or the quaternions](/atom/ring.noncomm.frobenius), up to the names of the elements.

## What to take with you

What does a small field see in a larger one? A space, and how many coordinates it has. It does not see which numbers the vectors are. But if the number of coordinates is finite, it alone decides a good deal. A field in between can only have a degree that divides it. That keeps $\sqrt[3]2$ out of $\mathbb{Q}(\sqrt2,\sqrt3)$, and it is the last step of the proof that no field has three coordinates over the real numbers. And one need not be told that the larger thing is a field. If a commutative ring has finitely many coordinates over a field inside it, and a product in it is $0$ only if a factor is, then one can divide in it by everything except $0$.

:::write whole-proof proof | Room to divide, with nothing in front of you
Let $A$ be a commutative ring that contains a field $K$, with the same $1$. Suppose that $A$ has finite dimension over $K$, and that a product of two elements of $A$ is $0$ only if one of them is. Prove that every $a\ne0$ in $A$ has an inverse in $A$. Mark the place where each of the two conditions is used.
+++
Let $a\ne0$, and let $T(v)=av$ for $v$ in $A$. This map from $A$ to $A$ is linear over $K$: $a(v+w)=av+aw$, and $a(tv)=t(av)$ for $t$ in $K$.

Let $v_1,\dots,v_n$ be a basis of $A$ over $K$. **Here the finite dimension is used.** If $t_1av_1+\dots+t_nav_n=0$ with $t_i$ in $K$, then $a(t_1v_1+\dots+t_nv_n)=0$, and since $a\ne0$, the bracket is $0$. **Here it is used that a product is $0$ only if a factor is.** So all $t_i$ are $0$, and $av_1,\dots,av_n$ are independent.

These are $n$ independent vectors in a space of dimension $n$, so they span it. In particular $1=t_1av_1+\dots+t_nav_n=a(t_1v_1+\dots+t_nv_n)$ for some $t_i$ in $K$, and the bracket is the inverse of $a$.
:::

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An element is also a map: multiplication by it. Questions about the element become questions about the map.
- To see that a map reaches one particular thing, it may be easier to show that it reaches everything.
- A linear map of a space to itself that loses nothing misses nothing, if the dimension is finite. In infinite dimension it may miss something.
- Coordinates can themselves have coordinates, and then the degrees multiply. So the degree of a field in between divides the whole, if the whole is finite.
- When a proof divides by two, ask where that is impossible, and try the statement there.
:::

## Problems

:::write another-root short | Another root
Let $u$ be the real number with $u^3=u+1$. It is about $1.32$. Find a set of real numbers that contains $u$ and the rational numbers, in which one can add, subtract, multiply and divide by everything except $0$, and whose elements can all be written with three rational numbers. Say why it has these properties. Then write $\frac1{2+u}$ as an element of it.
+++
Take all $p+qu+ru^2$ with rational $p,q,r$. Products stay inside, because $u^3=u+1$ and $u^4=u^2+u$. So this is a ring. It lies in the real numbers, where a product is $0$ only if a factor is, and three numbers span it over $\mathbb{Q}$. So it is a field.

Let $v=p+qu+ru^2$. Then

$$\begin{aligned}(2+u)v={}&(2p+r)+(p+2q+r)u\\&+(q+2r)u^2 .\end{aligned}$$

This is $1$ if $2p+r=1$, $p+2q+r=0$ and $q+2r=0$. So $q=-2r$, then $p=3r$, and $7r=1$. Hence

$$\frac1{2+u}=\frac{3-2u+u^2}7 .$$

And indeed $(2+u)(3-2u+u^2)=u^3-u+6=7$. We did not need to know whether $1,u,u^2$ are independent. If the three equations have a solution, it gives the inverse.
:::

:::write all-roots proof | All square roots at once
Let $R$ be the set of all sums of finitely many rational multiples of square roots of positive integers. For example, $3-\sqrt2+5\sqrt{10}$ is in $R$. Is $R$ a field?
+++
Yes. Sums and products stay inside, because $\sqrt m\sqrt n=\sqrt{mn}$. But there are infinitely many roots, and one sees no finite list that spans $R$. So we cannot use the theorem for $R$ itself. What helps is that each single number uses only finitely many roots.

Let $a\ne0$ be in $R$, a combination of $\sqrt{m_1},\dots,\sqrt{m_k}$. For each part $S$ of the list $m_1,\dots,m_k$ let $r_S$ be the product of the roots that belong to $S$, and $1$ if $S$ is empty. Let $A$ be the set of all rational combinations of these $2^k$ numbers. In $r_Sr_T$ each root occurs at most twice, and where it occurs twice, it gives the integer $m_i$. So $r_Sr_T$ is an integer times another $r_U$, and $A$ is a ring. It is spanned by finitely many numbers and lies in the real numbers. So $A$ is a field, and $\frac1a$ lies in $A$. Since every $r_S$ is the square root of a positive integer, $A$ lies in $R$.

To ask whether $a$ has an inverse, one does not need the whole of $R$. A small ring around $a$ is enough, and there the dimension is finite.
:::

:::write matrices proof | Numbers as matrices
Let $a$ and $b$ be rational numbers. Write multiplication by $a+b\sqrt2$ on $\mathbb{Q}(\sqrt2)$ as a matrix in the basis $1,\sqrt2$: the coordinates of the images of $1$ and of $\sqrt2$ are its two columns. Let $R$ be the set of all these matrices. Without calculating a single product of matrices, explain why the product of two matrices in $R$ lies in $R$, why they commute, and why each of them except the zero matrix is invertible with an inverse in $R$. Which fact about rational numbers do you learn from the determinants?
+++
We have $(a+b\sqrt2)\cdot1=a+b\sqrt2$ and $(a+b\sqrt2)\cdot\sqrt2=2b+a\sqrt2$. So the matrix is

$$\begin{pmatrix}a&2b\\b&a\end{pmatrix} .$$

Two multiplications, one after the other, are multiplication by the product of the two numbers. Therefore the product of the matrices is the matrix of the product, and it lies in $R$. The order does not matter, because it does not matter for numbers. The matrix is zero only if $a=b=0$. In every other case $a+b\sqrt2\ne0$, because $\sqrt2$ is not rational. The number then has an inverse in the field $\mathbb{Q}(\sqrt2)$, and the matrix of this inverse is the inverse matrix.

An invertible matrix has a determinant other than $0$. So $a^2-2b^2\ne0$ for all rational $a$ and $b$ that are not both $0$. This says once more that $2$ is not the square of a rational number. And among the matrices with rational entries there is one whose square is twice the identity matrix: the one with $a=0$ and $b=1$.
:::

:::write sizes proof | Six elements
Is there a field with exactly $6$ elements? Which other numbers of elements can you rule out?
+++
No, there is none. A field with $q$ elements inside $L$ would give $|L|=q^n$. So one looks for a small field inside. All that one has in every field is $1$, and what can be made from it.

Let $L$ be any finite field. Among the sums $1,\ 1+1,\ 1+1+1,\dots$ two must be equal, and their difference is a sum of ones that is $0$. Let $m$ be the least number of ones with the sum $0$. Then the sums of ones are $m$ different elements. Here $m\ne1$, because $1\ne0$. They are closed under sums and products, and they contain $-1$, which is the sum of $m-1$ ones. So they form a commutative ring $K$ in which a product is $0$ only if a factor is.

Is $K$ a field? There is no smaller field over which one could count coordinates. But $K$ is finite. Multiplication by an element other than $0$ loses nothing, so it takes $m$ different values in $K$, and $1$ is among them. So $K$ is a field with $m$ elements.

If $m=kl$ with $k,l<m$, the sum of $k$ ones times the sum of $l$ ones would be $0$, but neither factor is. So $m$ is a prime number. And $L$ is spanned over $K$ by finitely many elements, since it is finite. So $L$ has $m^n$ elements.

This rules out $6$, and every other number that is not a power $m^n$ of a prime number with $n\ge1$: $1,10,12,14,15,18,20,\dots$ Whether there is a field for each of the remaining numbers is [another question](/read/dev.fld.power.one-field.eight-elements).
:::

:::write quotients proof | Quotients from three coordinates
Let $L$ again be the field of all $w+x\sqrt2+y\sqrt3+z\sqrt6$ with rational $w,x,y,z$. Choose any subspace $V$ of $L$ of dimension $3$ over $\mathbb{Q}$, for example all $p+q\sqrt2+r\sqrt3$, or all $p+q(\sqrt2+\sqrt3)+r\sqrt6$. Which numbers in $L$ are quotients $\frac vu$ of two elements of $V$?
+++
All of them, whichever $V$ you chose.

One begins with examples. In the first $V$ there is no $\sqrt6$, but $\sqrt6=\frac{3\sqrt2}{\sqrt3}$ and $1+\sqrt6=\frac{\sqrt2+2\sqrt3}{\sqrt2}$. For this $V$ one can even find a formula. For another $V$ it would be another formula, and for an unknown $V$ there is nothing to calculate with. So do not ask for the two numbers. Ask whether there is room for them.

Let $a\ne0$ be in $L$. We look for $v$ and $u\ne0$ in $V$ with $v=au$. So $V$ and its image under multiplication by $a$ must have more than $0$ in common. Let $v_1,v_2,v_3$ be a basis of $V$. The six numbers

$$v_1,\ v_2,\ v_3,\ av_1,\ av_2,\ av_3$$

lie in a space of dimension $4$, so they are not independent. Hence $v+au=0$ for some $v$ and $u$ in $V$ whose six coordinates are not all $0$. If $u$ were $0$, then $v$ would be $0$ too, and all six would be $0$. So $u\ne0$, and $a=\frac{-v}u$. And $0=\frac0{v_1}$.

Here $3+3>4$ was used. With two coordinates it can fail: the quotients of numbers in $\mathbb{Q}(\sqrt2)$ all stay in $\mathbb{Q}(\sqrt2)$.
:::
