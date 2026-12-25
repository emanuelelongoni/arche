---
title: The missing number
question: What repairs factoring when it breaks?
subject: Rings
treatise: ideals-as-numbers
needs: >-
  You need complex numbers: to multiply by $\alpha$ is to turn the plane and to stretch it by $|\alpha|$. We write $N(\alpha)=|\alpha|^2$ and call this the norm. So $N(\alpha\beta)=N(\alpha)N(\beta)$.
---

The dots are the numbers $a+bi$ with integers $a$ and $b$. One of them is golden. *Drag it to another dot.*

The dark dots are its multiples. They are the whole grid once more, turned and stretched. So one sees at once what the golden number divides: whatever lies on the dark grid.

With these numbers one can calculate and factor as with the integers. But not every grid is so kind. If one takes $\sqrt{-5}$ for $i$, then
$$6=2\cdot3=(1+\sqrt{-5})(1-\sqrt{-5}),$$
and none of the four factors can be split any further. In the nineteenth century this was a disaster for some proofs. It looks as if numbers were missing. **They are missing, and one can see their multiples all the same.** On this page we find out how many kinds of missing numbers there are, by drawing circles.

## Circles
@ Why does factoring work at all?

Around each multiple of $\alpha$ we draw a disc with the radius $|\alpha|$. *Drag the golden $\alpha$ and the red $\beta$.*

[[#circles]]The discs cover everything. For the multiples form a net of squares with the side $|\alpha|$, and even the middle of a square is only $\frac{\sqrt2}2|\alpha|$ away from a corner. So for each $\beta$ there is a multiple $\kappa\alpha$ that is nearer to it than $|\alpha|$:
$$\beta=\kappa\alpha+\rho,\qquad |\rho|<|\alpha|.$$
This is division with remainder, and all the rest follows from it.

Call a set of numbers of the grid an *ideal* if it contains $0$, all sums of its elements, and all multiples of its elements by any number of the grid. The multiples of $\alpha$ are an example. We write $(\alpha)$ for it, and $(\alpha,\beta)$ for the smallest ideal with $\alpha$ and $\beta$.

*Here every ideal consists of the multiples of one number.* For take a shortest $\alpha\ne0$ in it. If $\beta$ is in the ideal, then so is $\rho=\beta-\kappa\alpha$. It is shorter than $\alpha$, so it is $0$.

*And if $\pi$ cannot be split and divides $\beta\gamma$, then it divides $\beta$ or $\gamma$.* For $(\pi,\beta)=(\delta)$, and $\delta$ divides $\pi$. If $\delta$ is $\pi$ up to a factor $1,-1,i,-i$, then $\pi$ divides $\beta$. Otherwise $\delta$ is one of these four, so $1=\pi x+\beta y$. Hence $\gamma=\pi\gamma x+\beta\gamma y$ is divisible by $\pi$. From this it follows, as for the integers, that one can factor in only one way.

## The primes of the plane
@ Which prime numbers fall apart?

These are the numbers $a+bi$ that cannot be split. *Touch a dot*, and you see how it factors.

[[#gauss]]On the axis stand $3$, $7$, $11$, $19$, but not $5$, $13$ and $17$, for $5=(2+i)(2-i)$. If $p=\alpha\beta$ is split, then $p^2=N(\alpha)N(\beta)$, so $p=N(\alpha)=a^2+b^2$.

*A prime number that leaves the remainder $3$ on division by $4$ does not fall apart*, for squares leave $0$ or $1$, and so $a^2+b^2$ never leaves $3$.

*One that leaves $1$ always falls apart.* For there is an $n$ such that $p$ divides $n^2+1$ [as one shows with a factorial](R:dev.nt.whole.gaussian-table.when-i-is-admitted). So $p$ divides $(n+i)(n-i)$, but neither of the two factors. By the last section a number that cannot be split does not do that. So $p$ can be split, and $p=a^2+b^2$. The discs have proved a theorem of Fermat.

## Holes
@ What is different with √−5?

Now let $s=\sqrt{-5}$. The grid of all $a+bs$ has rectangles with the sides $1$ and $\sqrt5$.

[[cover|The discs]] [[split|The factors of 6]]

[[#holes]]The discs do not cover the plane any more. The middle of a rectangle is $\sqrt{\frac14+\frac54}=1.22\dots$ away from the corners. *There are holes, and whoever falls into one cannot divide.*

And the holes are not only a fault of the proof. The norm is $a^2+5b^2$. The numbers $2$, $3$, $1+s$, $1-s$ have the norms $4$, $9$, $6$, $6$. If one of them could be split into two factors, neither of them $1$ or $-1$, there would be a number with the norm $2$ or $3$. There is none. So $6$ is factored in two ways that have nothing in common.

Suppose that there were a common factor of $2$ and $1+s$. Its multiples would contain both, and all of $(2,1+s)$. This ideal is there, though the number is not. We call it $P$. It consists of all $a+bs$ for which $a+b$ is even, and [one can calculate with it](R:dev.nt.whole.splitting.no-number-to-divide) as with a number.

## Two shapes
@ How many kinds of missing numbers are there?

*Drag the two golden numbers.* You see the ideal that they generate.

[[#shapes]]Many ideals are the whole grid, turned and stretched. Others are not. But look at the cell. *Whatever you try, there are only two shapes.*

*Proof.* Let $\alpha\ne0$ be a shortest number in the ideal $I$, let $\beta$ be another number in it, and look at the point $z=\beta/\alpha$.

*Is $z$ in a disc*, that is, nearer than $1$ to a number $\kappa$ of the grid? Then $\beta-\kappa\alpha$ is in $I$ and shorter than $\alpha$. So it is $0$, and $z=\kappa$.

*Is $z$ in a hole?* If we move it by a number of the grid and reflect it, it lies in the left half of the rectangle with the corners $0,1,1+s,s$. Its height differs from the middle by at most $\frac{\sqrt5-\sqrt3}2=0.25\dots$, for otherwise it would be in a disc. And it is at most $\frac14$ to the side of one of the points $\frac s2$ and $\frac{1+s}2$. So its distance from this point is less than $\frac12$. Hence there is a $\kappa$ in the grid for which
$$\begin{aligned}\left|\,2z-s-2\kappa\,\right|&<1\quad\text{or}\\[2pt] \left|\,2z-1-s-2\kappa\,\right|&<1 .\end{aligned}$$
Multiplied by $\alpha$, this is again a number in $I$ that is shorter than $\alpha$. So it is $0$, and $z=\frac s2+\kappa$ or $z=\frac{1+s}2+\kappa$.

The first cannot be. For then $\frac s2\alpha$ would be in $I$, and so would $s$ times this, which is $-\frac52\alpha$. Together with $3\alpha$ that gives $\frac12\alpha$, which is too short.

So either $I$ consists of the multiples of $\alpha$, or the middles of the rectangles belong to it as well, and all of them. In the second case $I=\frac\alpha2\,(2,1+s)$. **Every ideal is the grid or $P$, turned and stretched.** The holes had been filled long ago.

## The shapes multiply
@ Does it repair the factoring?

The product $IJ$ of two ideals consists of all sums of products of an element of $I$ and one of $J$. For multiples of numbers $(\alpha)(\beta)=(\alpha\beta)$.

[[pp|P · P]] [[pq|P · Q]] [[qq|Q · Q′]]

[[#product]]Let $Q=(3,1+s)$ and $Q'=(3,1-s)$. One calculates with the generators. In $P\cdot P$ there are $4$, $2(1+s)$ and $(1+s)^2=-4+2s$. All are divisible by $2$, and $2=2(1+s)-(1+s)^2-4$. So
$$\begin{aligned}P\cdot P&=(2),&Q\cdot Q'&=(3),\\[2pt] P\cdot Q&=(1+s),&P\cdot Q'&=(1-s).\end{aligned}$$
*Both ways to factor $6$ are the same,* $(6)=P\cdot P\cdot Q\cdot Q'$, only joined in other pairs.

And this holds for all numbers here. Since $P\cdot P=(2)$, the product of two ideals of the second shape has the first. So for each ideal $I\ne0$ there is a $J$ (namely $(1)$ or $P$) such that $IJ=(\delta)$ consists of the multiples of one number. Two things follow.

*One can cancel.* From $IA=IB$ it follows that $\delta A=JIA=JIB=\delta B$, so $A=B$.

*What is contained is divided.* If $A$ lies in $I$, then $JA$ lies in $(\delta)$. So $C=\frac1\delta JA$ is an ideal, and from $IC=\frac1\delta(\delta)A=A$ one sees that $I$ is a factor of $A$.

Now let $A\ne0$ be an ideal other than the whole grid. It contains the integer $m=N(\alpha)$ for some $\alpha\ne0$ in it, and hence there are only finitely many ideals between $A$ and the whole. So $A$ lies in a largest one, $M$, that is not the whole. Then $A=MC$, and $C$ is larger than $A$, for otherwise one could cancel and $M$ would be the whole. We go on with $C$, and it ends after finitely many steps. *So $A$ is a product of largest ideals.* And if such an $M$ contains a product $BC$, it contains $B$ or $C$. (Otherwise $1$ would be a sum of an element of $M$ and one of $B$, and also of one of $M$ and one of $C$. Multiply the two sums, and $1$ is in $M$.) So with two products for the same $A$ one can cancel one factor after another.

**Every ideal other than $0$ is a product of largest ideals, in only one way.** What the numbers have lost, the ideals have kept.

## What a shape knows
@ Can one see the shapes in the ordinary primes?

Let $p$ be a prime number other than $2$ and $5$, and suppose that $p$ divides $n^2+5$ for some $n$. Then the ideal $(p,\,n+s)$ contains one in $p$ of all numbers of the grid. It has one of the two shapes.

In the first shape it is $(\alpha)$, and that has one in $N(\alpha)$ of all numbers. So
$$p=x^2+5y^2 .$$
In the second it is $\frac\alpha2P$, and that has one in $\frac12N(\alpha)$. So
$$2p=x^2+5y^2 .$$

[[#twenty]]The table has $20$ numbers in each row. *Touch a prime number.* The green ones are of the first kind, the red ones of the second, and grey are those that divide no $n^2+5$. **The shape is always the same in a column.**

*Why?* If $p=x^2+5y^2$, then $p$ leaves the same remainder as $x^2$ on division by $5$, so $1$ or $4$. And one of $x,y$ is odd and the other even, so on division by $4$ the remainder is $1$. Together that is $1$ or $9$ modulo $20$. If $2p=x^2+5y^2$, then $2p$ leaves $1$ or $4$ on division by $5$, so $p$ leaves $3$ or $2$. And $x$ and $y$ are both odd, for if both were even, $4$ would divide $2p$. So $2p$ leaves the remainder $6$ on division by $8$, and $p$ leaves $3$ on division by $4$. That is $3$ or $7$ modulo $20$.

{T0: And every prime number that leaves $1$, $3$, $7$ or $9$ divides some $n^2+5$. This is a case of quadratic reciprocity.}

## Forty primes
@ How much does it help if there is only one shape?

Calculate $x^2+x+41$ for $x=0,1,2,\dots$ One gets $41$, $43$, $47$, $53$, and so on. *Touch a tile.*

[[#forty]]*For all $x$ from $0$ to $39$ this is a prime number.* Leonhard Euler knew that. It is no accident, and one can see it from a grid.

Let $\omega=\frac{1+\sqrt{-163}}2$ and take the grid of all $a+b\omega$. Its norm is
$$\begin{aligned}N(a+b\omega)&=a^2+ab+41b^2\\[2pt] &=\left(a+\tfrac b2\right)^2+\tfrac{163}4b^2 .\end{aligned}$$
The cells are very high, and discs of radius $1$ cover only a small part of them. {T0: Yet this grid has only one shape of ideals.} So let $q$ be a prime number that divides $x^2+x+41$, which is the norm of $x+\omega$. The ideal $(q,\,x+\omega)$ contains one in $q$ of all numbers. As it consists of the multiples of one number, $q$ is a norm:
$$q=\left(a+\tfrac b2\right)^2+\tfrac{163}4b^2 .$$
Here $b\ne0$, for $q$ is not a square. So $q\ge\frac{163}4$, that is, $q\ge41$. *But for $x\le39$ the number $x^2+x+41$ is smaller than $41^2$.* If it were not prime, it would have a prime factor below $41$. So it is prime. For $x=40$ it is $41^2$.

{T0: The number $163$ is the last of its kind. Among the grids of all whole numbers with the root of a negative number there are nine with only one shape, those for $-1$, $-2$, $-3$, $-7$, $-11$, $-19$, $-43$, $-67$ and $-163$.} Gauss had found them, and that there are no others was proved in the twentieth century by Heegner, Baker and Stark.

::inquiries
