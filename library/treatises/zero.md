---
title: Set it to zero
question: What is left when something counts as nothing?
subject: Rings
treatise: arithmetic-of-rings
needs: >-
  You need to calculate with polynomials, and to divide with remainder, whole numbers and polynomials alike. It helps to have seen [what remainders keep](R:dev.nt.division.linear-congruence.what-remainders-keep). All else is said here.
---

This square can be read. Hold a phone to it, or ask the page: it says STILL HERE.

*Now rub some of it out.* Take away what you like, except the three eyes and what lies close to them.

[[eight|Spoil eight signs]] [[mend|Mend it]]

The small squares belong together in eights. Eight of them are one *sign*, and there are $26$ signs. **Eight of the signs may be wrong, whichever they are, and the words can still be read.** Not guessed: calculated. Nobody has to say which signs are wrong.

What is behind it is one act, the simplest there is. One says of a thing that is not zero: *let it be zero.* Then one asks what else has to be zero, and what is left. From this act come the hours of the clock, the number $i$, the slope of a curve, the theorem on remainders, the sums of two squares, and this square.

## Declared nothing
@ If this is zero, what else is?

[[#wheel]]Take the whole numbers and say: $12=0$. Then $24=0$ too, and $-12$, and every multiple of $12$. Two numbers whose difference is such a multiple have become equal. So $5=17=29$, and the line of numbers is wound up into a wheel.

[[twelve|12 = 0]] [[seven|7 = 0]] [[bare|Begin again with 30]]

*Press a number, and it is zero as well.* The spokes are what is left.

Must something else become zero? No. Let $N$ be the multiples of $12$. If $s$ and $t$ are in $N$, then
$$\begin{aligned}(a+s)+(b+t)&=(a+b)+(s+t),\\(a+s)(b+t)&=ab+(at+sb+st),\end{aligned}$$
and both brackets are in $N$. So sums and products do not notice which of the equal numbers one takes. This needs only three things: *$0$ is in $N$, a sum of things from $N$ is in $N$, and so is every multiple of a thing in $N$.* Such an $N$ is called an *ideal*. In place of the whole numbers we may take any *ring*. That is a place where one can add, subtract and multiply by the usual rules, here always with a $1$ and with $ab=ba$. A multiple of $s$ is then $rs$ with any $r$ from the ring, and $-s$ is one of them.

[[#two]]And if one declares two numbers zero, $12$ and $18$? Then $18-12=6$ is zero. With $12$ and $7$ even $1$ is zero, for $1=3\cdot12-5\cdot7$, and then everything is.

**In the whole numbers a single declaration is always enough.** For let $N$ be all that has become zero, and more than $0$ alone. Take the smallest positive number $d$ in $N$. If $t$ is in $N$, divide: $t=qd+r$ with $0\le r<d$. Then $r=t-qd$ is in $N$ too, and as $d$ was the smallest, $r=0$. So $N$ is the multiples of $d$. For polynomials in one variable the same is true if one may divide by each coefficient that is not zero. There one takes, of all that are in $N$ and not zero, one of the lowest degree.

Now polynomials with real coefficients.

- Say $x^2+1=0$. After division by $x^2+1$ each polynomial leaves a remainder $a+bx$, and $(a+bx)(c+dx)=(ac-bd)+(ad+bc)x$. These are the complex numbers. $x$ is what one calls $i$, and nobody had to imagine it. Augustin-Louis Cauchy explained them so in 1847.
- Say $x^2=0$. Then $f(a+x)=f(a)+f'(a)\,x$ for every polynomial $f$. The slope is there, and nothing has tended to anything.
- Say $x-a=0$. Then $f(x)$ is $f(a)$. *To take a value is to declare something zero.* {ideal}

## When nothing has no parts
@ Where may one divide?

[[#products]]In the picture each row is a number and each column too, and in the cell stands the product. Black means zero.

[[tseven|7 = 0]] [[teight|8 = 0]] [[ttwelve|12 = 0]] [[tthirteen|13 = 0]]

If $12=0$, then $3\cdot4=0$, though neither $3$ nor $4$ is. It must be so: where a number is a product, its parts make nothing. *If $p$ is a prime, there is no black cell.* And there is more. **In each row there is a $1$. So one may divide by everything that is not zero.**

*Proof.* Let $a$ not be a multiple of $p$. Declare both $p$ and $a$ zero. We know that this is a single declaration, $d=0$ with $d>0$, and that $p$ and $a$ are multiples of $d$. So $d$ is $1$ or $p$, and it is not $p$. So $d=1$, and $1$ has become zero. Now the sums $ua+vp$ with whole $u$ and $v$ are an ideal already, and $a$ and $p$ are in it. So nothing else has become zero, and $1$ is one of them: $1=ua+vp$. Go back to where only $p$ is zero. There it says $ua=1$. $\square$

A ring in which $1\ne0$ and one may divide by everything except $0$ is a *field*. If two things in it are not zero, their product is not zero either, for one can divide it by both.

The same holds for polynomials with coefficients in a field $F$. *Let $f$ have a degree of at least $1$, and let it not be a product of two polynomials of lower degree. Declare $f=0$, and one may divide.* {field} The proof is as before, with $f$ in the place of $p$. As $f$ is a multiple of $d$, either $d$ is a number that is not zero, or it is $f$ times such a number. In the second case $a$ would be a multiple of $f$. In the first one divides by the number, and has $1$.

[[#zeros]]One consequence carries all that follows. **In a field, a polynomial of degree $d$ is zero at no more than $d$ places.** (The polynomial $0$ is zero everywhere, and we give it no degree. But when we speak of all polynomials of degree below some number, or of at most some degree, $0$ is one of them.)

*Proof.* Let $f(a)=0$. Then $f$ becomes zero if one says $x-a=0$, so $f=(x-a)h$, and $h$ has the degree $d-1$. If $f$ is zero at another place $b$, then $(b-a)\,h(b)=0$, and so $h(b)=0$. So $f$ has at most one zero more than $h$. Go on in this way until the degree is $0$. $\square$

We only used that two things that are not zero have a product that is not zero. So the same holds for whole numbers. But without this it can fail. If $8=0$, then $x^2-1$ is zero at $1$, $3$, $5$ and $7$. {places}

## Two at once
@ What if the nothing has parts?

[[#sorted]]Say $35=0$. Here is the whole table of products, $35$ rows and $35$ columns. Each cell is coloured by what the product leaves on division by $5$, or by $7$.

[[byfive|Colour by 5]] [[byseven|Colour by 7]] [[sort|Sort the numbers]]

The confusion was only in the order. Sort the rows and columns by the remainder on division by $5$, and those that are equal in this by the remainder on division by $7$. Then the table for $5$ is there once, in large squares. The table for $7$ is there $25$ times, a small one in each large square. *The two do not know of each other.*

**If $u$ and $v$ together make $1$, that is, $1=ru+sv$, then to know a thing where $uv=0$ is to know it where $u=0$ and where $v=0$. And every pair of answers occurs.**

*Proof.* Look for a thing that is $a$ where $u=0$, and $b$ where $v=0$. Take $a\cdot sv+b\cdot ru$. Where $u=0$, we have $sv=1$, so this is $a$. Where $v=0$, it is $b$. And it is the only one: if $t$ is a multiple of $u$ and of $v$, then $t=t\,ru+t\,sv$, and both terms are multiples of $uv$. $\square$

Here $1=3\cdot5-2\cdot7$. So the number that leaves $a$ on division by $5$ and $b$ on division by $7$ is $15b-14a$. {both}

[[#curve]]The same line of algebra draws curves. *Move the four points.* If $a$ and $b$ are different numbers in a field, then $x-a$ and $x-b$ together make $1$, for $\frac{(x-b)-(x-a)}{a-b}=1$. In the picture the numbers are the real ones, where $1,2,3,4$ are different. Multiply the three lines for $1,4$, for $2,4$ and for $3,4$, and one sees that $(x-1)(x-2)(x-3)$ and $x-4$ make $1$ too. So one can take $(x-1)(x-2)(x-3)(x-4)=0$ apart step by step. A polynomial that is known up to this product is known by its values at $1,2,3,4$, and every four values occur. The pale curves are all equal to the dark one there, for they pass through the same points. Exactly one of them has a degree below four.

*So a polynomial of degree below $k$ is known by its values at any $k$ different places, and these may be anything.* {values} [It is one theorem with that on remainders](R:dev.ring.interpolation.crt.three-theorems).

## In either order
@ What if one declares two different things?

[[#order]]Begin with the polynomials with whole coefficients. Declare two things zero: a prime $p$, and $x^2+1$. What is left are the numbers $a+bi$, where $a$ and $b$ are remainders of $p$, and there are $p^2$ of them. *It does not matter which one is declared first*, for in the end the same things are zero.

But one sees different things on the two ways. The picture shows the $p^2$ numbers with $0$ in the middle. Black or blue are those that make nothing with some number that is not zero. The blue ones among them are those for which $a^2+b^2$, as the picture shows $a$ and $b$, is $p$ itself.

Which are they? Multiply $z=a+bi$ by $\bar z=a-bi$, and it gives $a^2+b^2$. If this is not zero, divide $\bar z$ by it, and there is a number that makes $1$ with $z$. Then $z$ makes nothing only with $0$. If it is zero, but $z$ is not, then $z$ makes nothing with $\bar z$, which is not zero either. And $0$ makes nothing with $1$. *So we look for the $a+bi$ with $a^2+b^2=0$.* {pairs}

[[pfive|5]] [[pseven|7]] [[peleven|11]] [[pthirteen|13]] [[ptwentynine|29]]

*First $p$, then $x^2+1$.* In the field where $p=0$, does $x^2+1$ have parts? Only if it has a zero there, a number $k$ with $k^2=-1$. Let $p$ be odd, and put the $p-1$ numbers that are not zero into groups: $a$ with $-a$, $\frac1a$ and $-\frac1a$. In general that is four different numbers. There is one group of only two in any case, $1$ and $-1$. And there is another of two, $k$ and $-k$, if $k^2=-1$ for some $k$. There cannot be more, for a polynomial of degree two has at most two zeros. So:

- If $p$ leaves $1$ on division by $4$, there is such a $k$, and $a^2+b^2=(a-kb)(a+kb)$. So two lines through $0$ are marked: the numbers $a+bi$ with $a=kb$ and those with $a=-kb$. (A line that leaves the picture on one side comes in again on the other.)
- If $p$ leaves $3$, there is none. If $b$ were not zero and $a^2+b^2=0$, then $\frac ab$ would be such a $k$. So only $0$ is marked, and we have a field with $p^2$ numbers.

[[#circle]]*First $x^2+1$, then $p$.* Now we stand in the plane of the numbers $a+bi$ with whole $a$ and $b$, and ask whether $p$ has parts there. **If $p$ leaves $1$ on division by $4$, then $p=a^2+b^2=(a+bi)(a-bi)$.**

*Proof.* Let $m$ be the whole part of $\sqrt p$. There are $(m+1)^2$ pairs $(u,v)$ with $0\le u,v\le m$, and that is more than $p$. So two different pairs give the same $u-kv$ where $p=0$. Let $a$ and $b$ be the differences of their first and of their second numbers. Then $a=kb$ there, and $a^2+b^2=(k^2+1)\,b^2=0$. So $a^2+b^2$ is a multiple of $p$. It is not $0$, and it is less than $2p$, because $a^2$ and $b^2$ are less than $p$. $\square$

In the picture these points are blue, on the circle of radius $\sqrt p$. If $p$ leaves $3$, it is no sum of two squares. For $p=a^2+b^2$ says $(a+bi)(a-bi)=0$ where $p=0$. There one of the two is zero, and so $a$ and $b$ are both multiples of $p$. But then $a^2+b^2$ is a multiple of $p^2$, and $p$ is not. {squares} (Another way to the two squares is to [cut a rectangle](/treatise/squares).)

## Every byte a number
@ Can one divide 256 things?

[[#bytes]]A sign of the square is a row of eight, each $1$ or $0$. (The $26$ signs take $208$ of the $441$ places. The rest are the eyes and other marks by which a phone finds its way. In the $208$ places black is $1$ and light is $0$, but not in all of them. Number the rows and the columns from $0$. Wherever the two numbers of one of these places add up to a multiple of $3$, black and light have been exchanged before printing, to break up long runs. The page first undoes this.) There are $256$ such rows. If one says $256=0$, one cannot divide, for $2\cdot128=0$. But we may choose otherwise.

First say $2=0$. Only $0$ and $1$ are left, and that is a field. Now take the polynomials with these coefficients, and read a row of eight as one of degree below $8$. So $01001101$ is $x^6+x^3+x^2+1$. If some polynomial of degree $8$ is declared zero, these rows are exactly the remainders. So they can be added and multiplied. The picture is the table of products of the $255$ rows that are not zero.

[[ours|The one in the square]] [[another|Another without parts]] [[breaks|One with parts]] [[powers|Sort by the powers of x]]

*Press the little squares above it* and choose what is to be zero. If the polynomial has parts, black cells appear: products that are nothing. In the square it is
$$x^8+x^4+x^3+x^2+1=0 .$$
If this had parts, one of them would have a degree from $1$ to $4$. There are $30$ such polynomials, and none of them divides it. *So one may divide, and every byte is a number of a field with $256$ numbers.* {byte}

[[#powers]]We call $x$ in this field $\alpha$. Its powers $1,\alpha,\alpha^2,\ldots,\alpha^{254}$ are all different, and so they are all numbers that are not zero. That is found by calculating them. {powers} Sort the table by them, and the noise becomes stripes, for $\alpha^i\alpha^j=\alpha^{i+j}$. With other polynomials this need not succeed, even if they have no parts. But [in every finite field there is some number whose powers are all the numbers that are not zero](/atom/grp.abelian.finite-subgroup-of-field-cyclic).

## Nine signs and seventeen more
@ How does one write so that it can be spoilt?

[[#signs]]The words STILL HERE take nine signs, and in the picture these are blue. ($13$ bits say what kind of text it is and how long, two letters take $11$ bits together, the space being a letter too, and four zeros say that it is over. That makes $13+55+4=72=9\cdot8$.) The seventeen black ones say nothing new. They are chosen so that the whole obeys a law.

*Press a sign to see it alone.*

Read the $26$ signs as the coefficients of a polynomial $c(x)$ of degree at most $25$, the first at the top. The law is: **$c$ is zero at the seventeen places $1,\alpha,\alpha^2,\ldots,\alpha^{16}$.** With
$$g=(x-1)(x-\alpha)\cdots(x-\alpha^{16})$$
this says, by "Two at once", that $c$ becomes zero if one says $g=0$. To write a message, put the nine signs at the top, in $x^{25}$ to $x^{17}$, and $0$ below. Divide by $g$, and take the remainder away. It has a degree of at most $16$, so it does not touch the message. The seventeen signs are this remainder. ($-1=1$ here, so to take away is to add.)

[[#far]]**Two different words that obey the law differ in at least $18$ of the $26$ signs.**

*Proof.* Their difference $c$ is zero at the same seventeen places. Suppose that it has only $n\le17$ terms, $c_1x^{i_1}+\cdots+c_nx^{i_n}$, with no $c_j$ zero. Let $\beta_j=\alpha^{i_j}$. These are different numbers. That $c$ is zero at $\alpha^k$ says
$$c_1\beta_1^k+\cdots+c_n\beta_n^k=0\qquad(0\le k\le16).$$
Multiply these lines by any numbers and add them. So for every polynomial $P$ of degree at most $16$
$$c_1P(\beta_1)+\cdots+c_nP(\beta_n)=0 .$$
Now choose $P$ as the product of all $x-\beta_j$ except one. It has a degree of at most $16$, and it is zero at all the $\beta_j$ except that one. So one term is left alone, and it is not zero. That cannot be. $\square$

So if at most eight signs are wrong, only one word fits. For two words, each with at most eight signs different from what one sees, would differ from each other in at most sixteen. If exactly nine are wrong, no word is so near, for another one would differ from the right one in at most $17$. Then the page sees at least that it cannot read. If more are wrong, even that is not certain: what is left can lie near to a different word. And if one knows *which* signs are missing, seventeen may be missing: any nine of the $26$ determine all the others. {far}

Irving Reed and Gustave Solomon found such codes in 1960. They are [as good as can be](/atom/comb.algebraic.reed-solomon): whenever $q^9$ words of $26$ signs are chosen from an alphabet of $q$ signs, with $q\ge2$, some two of them differ in at most $18$. {bound}

## Where it was spoilt
@ How does the page find the wrong signs?

[[#find]]It knows neither where they are nor how many. *Spoil some signs, and look below the square.*

[[eight|Spoil eight signs]] [[nine|Spoil nine]] [[mend|Mend it]]

The page takes the signs as they are now, as a polynomial, and calculates its values at $1,\alpha,\ldots,\alpha^{16}$. If all of them are zero, it takes the word as it stands. If not, let $s_0,\ldots,s_{16}$ be these values. The word itself has the value zero at these places. So the $s_k$ come only from what is wrong:
$$s_k=e_1\beta_1^k+\cdots+e_n\beta_n^k ,$$
where the $\beta_j=\alpha^{i_j}$ belong to the $n$ spoilt places and the $e_j$ are the errors, none of them zero. We have the $s_k$, and we look for all the rest.

[[#locate]]*Look for a polynomial that is zero at the spoilt places.* Take $L=x^m+l_{m-1}x^{m-1}+\cdots+l_0$ with unknown coefficients, and ask that
$$l_0s_k+l_1s_{k+1}+\cdots+s_{k+m}=0$$
for all $k$ with $0\le k\le16-m$.
These are linear equations for the $l_i$. The page tries $m=1$, then $m=2$, and so on up to $m=8$. It stops at the first $m$ for which they have exactly one solution, this $L$ is zero at $m$ of the $26$ places, and the word mended there obeys the law. If there is no such $m$, it says that it cannot read.

**If $n$ signs are wrong, and $n$ is from $1$ to $8$, the equations can first be solved at $m=n$, and the only solution there is $L=(x-\beta_1)\cdots(x-\beta_n)$.**

*Proof.* Put in what the $s_k$ are. The equation says
$$\sum_je_j\,L(\beta_j)\,\beta_j^k=0\qquad(0\le k\le16-m).$$
The $L$ in the claim is zero at all $\beta_j$, so it is a solution for $m=n$. Now let $L$ be any solution with $m\le n\le8$. Then, as before, $\sum_je_jL(\beta_j)P(\beta_j)=0$ for all $P$ of degree at most $16-m$. That is at least $8$, and the product of all $x-\beta_j$ except one has the degree $n-1\le7$. So each $e_jL(\beta_j)$ is zero, and $L$ is zero at all $n$ places. So its degree is at least $n$. And if it is $n$, it is the product. $\square$

Now try the $26$ places. Where $L$ is zero, the sign is wrong. {find} Let $P$ be the product of all $x-\beta_i$ except $x-\beta_j$. The same combination, made of the $s_k$ with the coefficients of $P$, is $e_jP(\beta_j)$. Divide it by $P(\beta_j)$, which is not zero, and there is $e_j$. Take the errors away, and the word is there.

All this rests on the condition that at most eight signs are wrong. When the page finds a word, it cannot know whether that was so, for it sees only the signs as they are. *We know more than it does*, because the picture remembers what was printed. So below the square it says when the page has been misled. It takes long rubbing to come to that.

Nothing was used in all this but the zeros of polynomials, and that one may divide.

## What nothing is
@ Is this only one way to forget?

[[#three]]It is the only one, if one wants to go on calculating. Let a map take a ring to another one, and let it respect sums, products and $1$. Let $N$ be all that goes to $0$. Sums of such things go to $0$, and multiples too, so $N$ is an ideal. And $a$ and $b$ go to the same thing exactly if $a-b$ goes to $0$. *So what the map can still tell apart is the ring in which $N$ has been declared zero, and nothing else.* And [to map out of such a ring](R:dev.ring.quotient.kill.maps-out) is to map out of the old one, so that what was declared zero goes to zero. {map}

A shape can be made in this way too. Take the polynomials in $x$ and $y$ with real coefficients, and say $x^2+y^2-1=0$. Two of them are equal then exactly if they have the same values at all points of the circle. {circle} So the ring that is left is the circle, as far as polynomials can see it. With $x^2+y^2+1=0$ there is a ring too, and in the real plane there is not one point to it. [What a point is](R:dev.ring.points.functions.a-space-from-its-ring) must then be said anew, out of the ring.

And however many things one declares zero, in polynomials in finitely many variables over a field, [finitely many of them are enough](/atom/ring.chains.finitely-many). The others follow. {hilbert} David Hilbert proved it in 1890.

[[eight|Spoil eight signs]] [[mend|Mend it]]

In the square there are three declarations, one upon the other. The first is $2=0$, and there is black and white. The second is $\alpha^8+\alpha^4+\alpha^3+\alpha^2+1=0$, and eight of them are one number of a field, where one may divide by every number except zero. The third is $g=0$. It is the question that the page puts to what it sees: *is this zero?* If it is not, something is wrong. And if no more than eight signs are, the page can say which, and what stood there.

::inquiries
