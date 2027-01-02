---
title: Rings
question: Where does minus one have a square root?
subject: Mathematics
tree: rings
needs: >-
  To calculate with remainders, and to know that [sums and products respect them](R:dev.nt.division.linear-congruence.what-remainders-keep). Complex numbers as points of a plane, and tables of two rows with their product. In "1801" also that [the cosets of a subgroup have one size](R:dev.grp.cosets.lagrange.equal-cosets).
---

Every square is positive or zero. So $x^2+1$ is never $0$, and the equation
$$x^2+1=0$$
has no solution. *Pull the point, and try.*

The proof is right, and it is about the number line. But the equation does not mention a line. It says: take something times itself, add $1$, and nothing is left. To ask for this one only needs a place in which one can add, subtract and multiply.

[[line|The line]] [[plane|The plane]] [[five|5 hours]] [[seven|7 hours]] [[sixtyfive|65 hours]]

In the plane of the complex numbers there are two solutions. On a clock on which $65$ hours are $0$ there are four. Such a place is called a *ring*. It has a $0$ and a $1$, and in it the usual rules hold, with one exception: $ab$ need not be $ba$.

For four and a half centuries people have found one ring after another in which $-1$ has a root, and some have been made for the purpose. *Whatever is gold in the picture is a root of $-1$.*

## 1572: a detour
@ What is the use of something that does not exist?

For equations of the third degree there is a rule, which Gerolamo Cardano printed in 1545. Take $x^3=15x+4$. Look for $u$ and $v$ with $uv=5$ and $u^3+v^3=4$. Then $u+v$ is a solution, for
$$(u+v)^3=3uv\,(u+v)+u^3+v^3 .$$
The two cubes have the sum $4$ and the product $125$. So they must be $2+\sqrt{-121}$ and $2-\sqrt{-121}$, and there the rule seems to end. But $x=4$ is a solution. Everybody can check it.

Rafael Bombelli goes on. "Although to many this will appear an extravagant thing," [he writes](https://mathshistory.st-andrews.ac.uk/Biographies/Bombelli/), "because even I held this opinion some time ago, since it appeared to me more sophistic than true, nevertheless I searched hard and found the demonstration." He calls the root of $-1$ *plus of minus*, says how one multiplies with it, and finds
$$\left(2+\sqrt{-1}\right)^3=2+11\sqrt{-1} .$$
That is $2+\sqrt{-121}$. So $u=2+\sqrt{-1}$ and $v=2-\sqrt{-1}$, and $x=4$. The root has come in, has done its work, and is gone.

[[#shadows]]In the plane one can watch it. There $u$ is a point on the circle with the radius $\sqrt5$, and $v$ is its mirror image on the other side of the line. *Pull $u$ round.* The product $uv$ remains $5$, and $u+v$ lies on the line, twice as far out as the shadow of $u$. The cube $u^3$ turns three times as fast. So three points $u$, a third of a turn apart, have the same cube, and their shadows, each taken twice as far out, are solutions of one equation $x^3=15x+c$.

[[four|c = 4]] [[nil|c = 0]] [[twenty|c = 20]]

**If $c$ is at least $-10\sqrt5$ and at most $10\sqrt5$, all solutions are on the line, and all are found in this way.** {cubic} For if $t$ is the angle of $u$, then $c=u^3+v^3=10\sqrt5\cos3t$, which takes every value from $-10\sqrt5$ to $10\sqrt5$, and $x=2\sqrt5\cos t$. Between the two ends the three shadows are different, and an equation of the third degree has at most three solutions, in the whole plane too. At the ends two shadows fall together. For $c=10\sqrt5$ the equation says $(x-2\sqrt5)(x+\sqrt5)^2=0$, so $2\sqrt5$ and $-\sqrt5$ are all solutions. For $c=-10\sqrt5$ all signs are changed.

So what happens on the line is decided beside it. But what is it, this root? Bombelli says how one calculates with it, and not what it is. There were places close at hand in which $-1$ has a root that nobody needs to imagine.

## 1801: clocks
@ How many roots can minus one have?

Carl Friedrich Gauss begins his [*Disquisitiones arithmeticae*](https://archive.org/details/disquisitionesa00gaus) with a new sign, for two whole numbers whose difference is a multiple of $n$. On a clock with $n$ hours, numbered from $0$, they show the same hour. And since [sums and products respect this](R:dev.nt.division.linear-congruence.what-remainders-keep), one can add and multiply the hours themselves. They are a ring. With five hours, $2\cdot2=4=-1$. So here $2$ is a root of $-1$, and $3$ is the other.

[[#loom]]In the picture each row is a prime number $p$ and each column a whole number $x$. There is a gold stitch where $p$ divides $x^2+1$, and so where $x$ is a root of $-1$ on the clock with $p$ hours. *Press a column.*

Some rows remain empty: $3$, $7$, $11$, $19$, $23$, $31$. In the row of $2$ every other place is filled. In all others there are two stitches in every $p$ places. **If an odd prime $p$ leaves $3$ on division by $4$, then $-1$ has no root on its clock. If it leaves $1$, there are exactly two.** {primes}

*Why?* If $k$ is a root, then $k,-1,-k,1$ are its powers. They are a group of four among the $p-1$ hours that are not $0$, and [these fall into cosets of equal size](R:dev.grp.cosets.lagrange.equal-cosets). So $4$ divides $p-1$. That there always is a root if $4$ divides $p-1$, one sees when one [puts the hours into groups of four](/treatise/zero). And if $a$ and $k$ are two roots, then
$$(a-k)(a+k)=a^2-k^2=0 .$$
So the prime $p$ divides one of the factors, and $a$ is $k$ or $-k$.

[[#clock]]On the clock with $65$ hours this last step fails. *There $8$ and $18$ are roots*, and $(18-8)(18+8)=10\cdot26=4\cdot65$. The product is $0$ and no factor is. For $65$ is $5\cdot13$, and [an hour of $65$ is a pair](R:dev.ring.crt.pair.which-remainders-occur), an hour of $5$ and one of $13$, where every pair occurs. Two roots here and two there make four pairs. **On a clock with $p_1p_2\cdots p_r$ hours, where these are different primes that all leave $1$ on division by $4$, there are $2^r$ roots.** {many}

[[ctwo|5 hours]] [[cfour|65 hours]] [[ceight|1105 hours]]

So an equation of the second degree can have eight solutions, or more than a thousand. It has at most two if a product is $0$ only where a factor is, one would think. We have just used it.

## 1843: a ball
@ Are there at most two, if one can always divide?

[[#ball]]On 16 October 1843 William Rowan Hamilton finds a ring with four directions. Its elements are $a+bi+cj+dk$ with real numbers $a,b,c,d$, and
$$i^2=j^2=k^2=-1,\qquad ij=k=-ji ,$$
and in the same way $jk=i=-kj$ and $ki=j=-ik$. One may divide by everything except $0$, because
$$\begin{gathered}(a+bi+cj+dk)(a-bi-cj-dk)\\=a^2+b^2+c^2+d^2 .\end{gathered}$$
So here a product is $0$ only if a factor is. And yet Hamilton [writes to John Graves on the next day](https://www.maths.tcd.ie/pub/HistMath/People/Hamilton/QLetter/): "The square root of $-1$ is any one of the infinitely many pure imaginaries" of length one.

For the square of $a+bi+cj+dk$ is $a^2-b^2-c^2-d^2+2a(bi+cj+dk)$. If this is $-1$ and $a$ is not $0$, then $b=c=d=0$ and $a^2=-1$, which no real $a$ satisfies. So $a=0$ and $b^2+c^2+d^2=1$. Take $bi+cj+dk$ as the point $(b,c,d)$ of space. **Then the roots of $-1$ are all the points at the distance $1$ from the centre, the surface of a ball.** {ball}

And the proof that there are at most two? It was
$$(a-k)(a+k)=a^2+ak-ka-k^2 ,$$
and in the middle $ak$ and $ka$ must cancel. On a clock they do. Here $j$ and $i$ are both roots, and $(j-i)(j+i)=ji-ij=-2k$. *The proof uses both: that a product is $0$ only if a factor is, and that $ab=ba$.*

[[#halves]]What are so many roots good for? Each root $u$ moves space. It takes the point $p$ to $upu^{-1}$, and this is [a half turn about the line through $u$](/atom/geo.quaternions.rotation). *Pull the two gold points, and look at the block.* It is turned halfway round about $v$, and then halfway round about $u$. Unless $u$ and $v$ lie on one line through the centre, the two together are one turn about the line at right angles to both, by twice the angle from $v$ to $u$.

[[right|A right angle]] [[small|A small angle]] [[swap|In the other order]]

**So every rotation of space about a line through the centre is made of two roots of $-1$, one after the other.** {turns} Choose $u$ and $v$ at right angles to the line, with half the angle between them. In the other order the same two roots turn the block back.

Are there more such places? Georg Frobenius shows in 1878 that there are not. [A ring that contains the real numbers, with finitely many directions, in which one may divide by everything except $0$](/atom/ring.noncomm.frobenius), is the line, the plane, or Hamilton's ring of four directions. (The real numbers are understood to pass all the others: $ra=ar$.)

Until now we have looked for roots in places that somebody had found. One can begin at the other end.

## 1847: a place made for it
@ Can one simply say that there is a root?

The sign $\sqrt{-1}$, [Augustin-Louis Cauchy writes in 1847](https://mathshistory.st-andrews.ac.uk/Biographies/Cauchy/quotations/), is one that "we can repudiate completely and which we can abandon without regret because one does not know what this pretended sign signifies nor what sense one ought to attribute to it." Instead he takes polynomials in $x$, and counts two of them as equal if their difference is a multiple of $x^2+1$. So $x^2=-1$, and nobody has found an $x$. [It has been declared.](/treatise/zero)

Let us do this with whole coefficients. Wherever $x^2$ stands, put $-1$. What is left are the $a+bx$ with whole $a$ and $b$, and no two of them are equal. As points of the plane they are the corners of a net of squares, and as a ring they are the numbers $a+bi$ of Gauss. We call this ring $G$. In it $-1$ has two roots, $x$ and $-x$.

This ring contains nothing beyond what the equation asks for. That makes it the source of all others. Let $u$ be a root of $-1$ in any ring $R$. Send $x$ to $u$, and so $a+bx$ to $a+bu$. Sums go to sums, and products to products, for
$$(a+bu)(c+du)=(ac-bd)+(ad+bc)\,u .$$
And if a map from $G$ to $R$ respects sums, products and the $1$, it takes $x$ to a root of $-1$, and by this root it is known. **The roots of $-1$ in $R$ are the maps from $G$ to $R$.** {maps}

[[#net]]Such a map can be seen. *Each dot $a+bx$ has the colour of the hour to which it goes.* The gold one is $x$ itself, the white ones go to $0$.

[[hfive|5 hours, x to 2]] [[hother|5 hours, x to 3]] [[hten|10 hours, x to 3]] [[hsixtyfive|65 hours, x to 8]] [[hlast|65 hours, x to 18]]

Sums of white dots are white, and so is every multiple of a white dot by anything in $G$. Richard Dedekind gives such a set a name in 1871, an *ideal*, after the "ideal numbers" with which Ernst Kummer had calculated since the 1840s.

[[#white]]Here the white dots are a net of squares themselves. Take one, $s$, that is as near to $0$ as possible without being $0$. Its multiples are a net of squares with the side $|s|$. Any other white dot would lie in or on one of these squares, nearer to a corner than $|s|$. Its difference from this corner would be white, and too short. So the multiples of $s$ are all. How large are the squares? Among $n$ dots that follow each other in a row, each of the $n$ hours occurs once, and so one of them is white. So in a very large field about one dot in $n$ is white, and only at the border one may be wrong. But a net of squares with the area $A$ has about one corner for every $A$ dots of a very large field. So each square of the white net has the area $n$, and with $s=a+bx$
$$n=a^2+b^2 .$$
**If $-1$ has a root on the clock with $n$ hours, then $n$ is a sum of two squares.** {squares} From the two maps to $65$ hours one reads $65=8^2+1^2$ and $65=7^2+4^2$. In other rings an ideal need not be the multiples of a single element, and [then it stands for a number that is missing](/treatise/grids).

So a root of $-1$ is a map, and the clocks have shown us some. On a finer clock there may be a finer map.

## 1897: nearer and nearer
@ Does a root on a small clock last?

On the clock with $5$ hours $2$ is a root. Let every hour be divided into five, so that there are $25$. Those that showed $2$ now show $2$, $7$, $12$, $17$ or $22$. Is one of these a root? $7$ is, since $7^2+1=50$. And on the clock with $125$ hours?

[[deeper|One clock more]] [[top|From the beginning]]

[[pfive|5]] [[pthirteen|13]] [[ptwo|2]] [[pseven|7]]

**If a prime $p$ leaves $1$ on division by $4$ and $n$ is at least $1$, each root on the clock with $p^n$ hours goes on to exactly one root on the clock with $p^{n+1}$.** {lift} *Proof.* Let $a^2+1=p^nm$. The numbers to try are $a+p^nt$ with $t=0,1,\dots,p-1$, and
$$(a+p^nt)^2+1=p^n\,(m+2at)+p^{2n}t^2 .$$
Here $2n$ is at least $n+1$. So this is a multiple of $p^{n+1}$ exactly if $m+2at$ is one of $p$. As $2a$ is not a multiple of $p$, there is one such $t$. $\square$

[[#path]]So the gold path never ends: $2,\,7,\,57,\,182,\,2057,\dots$ Kurt Hensel [takes the whole of it at once](https://eudml.org/doc/144593), and calls that a number. Written in base five the hours read $2$, $12$, $212$, $1212$, $31212$. Each continues the one before it to the left. So the number is
$$\dots2\,4\,3\,1\,2\,1\,2 ,$$
with digits without end on the left side. Multiply it by itself as one learns in school, beginning on the right. All digits become $4$. And $\dots4444$ is $-1$, for if one adds $1$, a $0$ appears and a $1$ is carried, everywhere.

These are the *$5$-adic integers*, and there is such a ring for each prime $p$. Two numbers are close to each other if they agree in many digits from the right. In this sense $2,7,57,182,\dots$ come as near as one likes to a root of $-1$. **There are exactly two such roots for each $p$ that leaves $1$ on division by $4$, and none for the other primes.** {padic} For $7$ the path does not begin. For $2$ it begins at $1$ and ends at once, because the square of an odd number leaves $1$ on division by $4$, and so $x^2+1$ leaves $2$.

Now we can count for every clock, since [its hours are known by those of the prime powers](R:dev.ring.crt.pair.which-remainders-occur). *If $n$ is divisible by $4$ or by a prime that leaves $3$, there is no root. Otherwise there are $2^r$, where $r$ is the number of different odd primes that divide $n$.* {count}

## 1905: the ball on a clock
@ What becomes of Hamilton's ring if there are only finitely many numbers?

[[#cube]]The rules for $i$, $j$, $k$ do not speak of real numbers. Let $p$ be an odd prime, and take $a+bi+cj+dk$ where $a,b,c,d$ are hours of the clock with $p$ hours. There are $p^4$ such things. In the picture stand the $p^3$ with $a=0$, and gold is the ball $b^2+c^2+d^2=1$. *Turn it, and press a point.*

[[tthree|3 hours]] [[tfive|5 hours]] [[tseven|7 hours]] [[televen|11 hours]]

Can one still divide by all but $0$? In 1905 Joseph Wedderburn shows that one never can. (The first of his three proofs [had a gap that nobody noticed](https://mathshistory.st-andrews.ac.uk/Biographies/Wedderburn/), and the first complete one was Leonard Dickson's.) [If a ring is finite, and one may divide in it by everything except $0$, then $ab=ba$ for all its elements.](/atom/ring.witt.wedderburn) But here $ij$ is not $ji$.

So there must be two things that are not $0$ and have the product $0$, and one can find them. The squares fill $\frac{p+1}2$ hours, counting $0$, and so do the numbers $-1-b^2$. Together that is more than $p$, so there are hours $a$ and $b$ with $a^2=-1-b^2$. Then
$$(1+ai+bj)(1-ai-bj)=1+a^2+b^2=0 .$$

[[#tables]]And with the same $a$ and $b$ the whole ring turns into something known. Put
$$i=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad j=\begin{pmatrix}a&b\\b&-a\end{pmatrix}.$$
Then $i^2=-1$, $j^2=a^2+b^2=-1$ and $ij=-ji$, if a number stands for the table that has it twice on the diagonal and $0$ elsewhere. **On a clock with an odd prime number of hours, Hamilton's ring is the ring of all tables with two rows and two columns.** {tables} Only one thing has to be checked: that different combinations of $1,i,j$ and $ij$ are different tables. Then they are $p^4$ tables, and there are no more. So let $r+si+tj+w\,ij$ be the table with four zeros. The sum of the two places on the diagonal is $2r$, and the difference of the two others is $2s$. So $r=s=0$. What remains says $ta=wb$ and $tb=-wa$. Then $t(a^2+b^2)$ and $w(a^2+b^2)$ are $0$, and since $a^2+b^2=-1$, also $t=w=0$.

There one can count the roots. Let $X$ have the rows $a,b$ and $c,d$. In $X^2$ the two places beside the diagonal hold $b(a+d)$ and $c(a+d)$. If $a+d$ is not $0$, then $b=c=0$, and $X^2=-1$ only if $a=d$ is a root of $-1$ on the clock. If $d=-a$, then $X^2=a^2+bc$, and we need $bc=-1-a^2$. For each $a$ with $a^2\ne-1$ there are $p-1$ such pairs $b,c$, and for each root $a$ there are $2p-1$. So
$$p\,(p-1)\quad\text{or}\quad p\,(p+1)+2$$
is the number of roots, *the first if $p$ leaves $3$ on division by $4$, the second if it leaves $1$.* {counted} (The $2$ are the roots on the clock itself, with $b=c=d=0$ in Hamilton's way of writing. They are not on the ball.)

On the clock with three hours $-1$ has no root. But among its tables there are six. That one cannot divide is no misfortune.

## 1921: somewhere
@ Which equations have a solution in some ring?

Numbers, hours, polynomials, tables: each had its own theory. In 1921 Emmy Noether begins [a paper on ideals](https://eudml.org/doc/158855) with [a system of elements that satisfy the usual laws](https://arxiv.org/abs/1401.2577), and she does not say what the elements are. From here on let $ab=ba$ always.

Then one can ask at once for all rings. Ask for two things: $x^2+1=0$, and one more.

[[eight|x = 8]] [[three|x = 3]] [[half|2x = 1]] [[two|x² = 2]] [[quart|x⁴ = 2]]

[[#follows]]If $x=8$, then $65=0$. So there are such rings, the clock with $65$ hours for example. If $2x=1$, then $0=4(x^2+1)=(2x)^2+4=5$. And if $x^4=2$? But $x^4=(-1)^2=1$, so $1=2$ and $1=0$. In a ring with $1=0$ everything is $0$, since $a=a\cdot1$. There is no other place for this pair of equations.

**Let any equations with whole coefficients be given, in any number of unknowns. They have a common solution in some ring with $1\ne0$, unless one can multiply their left sides by polynomials with whole coefficients and add them up to $1$.** {somewhere} (On the right sides there shall be $0$.) If one can, then $1=0$ wherever there is a solution. If one cannot, take all such sums. They are an ideal. Count two polynomials as equal if they differ by an element of it. That is a ring in which $1\ne0$, and there the unknowns themselves are a solution.

[[#stairs]]If there are only finitely many unknowns, one can even have a solution in a field, where one may divide by everything except $0$. *Go up the stairs.* If the ideal is not yet as large as an ideal without $1$ can be, take a larger one, and again a larger one. Does this end? Here is the condition that Noether puts at the beginning, in place of all special properties of numbers: every ideal is made of finitely many elements by multiplying and adding. [Then no staircase of ideals can go up for ever](/atom/ring.chains.reverse), and polynomials in finitely many unknowns with whole coefficients [satisfy it, by a theorem of David Hilbert](/atom/ring.chains.finitely-many). On the highest step one may divide. For if $a$ is not in the ideal, then the ideal together with $a$ gives $1$, and that says that $a$ has a partner with the product $1$. {field}

[[up|One step up]] [[other|Another way up]] [[down|Down again]]

For $x^2+1=0$ and $x=8$ there are two ways up, to the clock with $5$ hours and to the one with $13$. So $65$ is not one place with four roots. It is two places, seen at once.

## 1960: a map of all places
@ What is a point?

A point of the plane gives each polynomial a value, and those with the value $0$ are an ideal. If a product has the value $0$ in a field, so has a factor. Turn this round. *Let a point of a ring be an ideal that is not the whole ring, and that contains a product only if it contains a factor.* These are called the *prime* ideals. **They are exactly the sets of all that goes to $0$ under a map from the ring to a field.** {points} (The maps respect sums, products and the $1$.) One half we have just seen. For the other let $P$ be a prime ideal, and count two elements as equal if they differ by one of $P$. In the new ring a product is $0$ only if a factor is. So one may calculate with its fractions as with those of the whole numbers, and they are a field. What goes to $0$ there is $P$. With such points Alexander Grothendieck begins in 1960 [the *Éléments de géométrie algébrique*](https://www.numdam.org/item/PMIHES_1960__4__5_0/). Now every ring with $ab=ba$ is a ring of functions on a space, if one allows that a function has the value $0$ at every point and still is not $0$.

[[#surface]]Take the ring of the polynomials in $x$ with whole coefficients. Its points can be drawn, and David Mumford [did so in the 1960s](https://pbelmans.ncag.info/blog/atlas/). Over each prime $p$ stands a vertical line, on which $p=0$. On it lie the $p$ hours that $x$ may be. (There are also points at which $x$ lies in a larger field. Of these the picture shows only those that we need.) One of the lines is the clock with $5$ hours, another the clock with $13$. Here they all are side by side.

And $x^2+1=0$ is a curve in this space, the gold one. Its points are those of the ring $G$. **Over $2$ there is one. Over each $p$ that leaves $1$ on division by $4$ there are two. Over each that leaves $3$ there is one again, but one with a larger field:** {curve} there $x$ lies in a field with $p^2$ elements, in which $-1$ does have two roots, and from the clock one cannot tell them apart. The larger dots with a number $p^2$ mark these points. Over $2$ the one point has another reason. If $2=0$, then $x^2+1=(x+1)^2$. So the two points have fallen together, and the one point counts twice: over $2$ the function $x+1$ is not $0$, but its square is. One more point belongs to the curve, which is not over any prime, the ideal that contains only $0$. It stands for the curve as a whole.

[[#meet]]*Pull the blue line.* On it $x=n$ for a whole number $n$. It meets the gold curve over the primes that divide $n^2+1$, and over no others. White circles mark these places. Between the vertical lines there are no points, and there the curves only lead the eye.

[[neight|n = 8]] [[nseven|n = 7]] [[nfive|n = 57]] [[ntwelve|n = 12]]

With $n=8$ that is over $5$ and $13$, as we know. With $n=7$ it is over $2$ and $5$, but $7^2+1=2\cdot5^2$. Over $5$ the line does not only cross the curve, it touches it. With $n=57$ it touches still more closely, for $57^2+1=2\cdot5^3\cdot13$. **If an odd prime $p$ divides $n^2+1$, then it does so as often as the number of last digits, in base $p$, in which $n$ agrees with one of Hensel's two roots.** {meet} (The two roots exist, since $n$ is a root on the clock with $p$ hours. The one that is meant is the one with the same last digit as $n$.) For if $\rho$ is a root, then $n^2+1=(n-\rho)(n+\rho)$, and $p$ cannot divide both factors, since it does not divide their difference $2\rho$.

So the arithmetic of a clock, Hensel's digits and the touching of two curves are seen in one picture. It was drawn for its own sake. The next one was not.

## 2024: a letter that anyone may read
@ Who needs a root of minus one today?

[[#draw]]*Draw something into the first square.* It has $16$ times $16$ places. Read them row by row, with $1$ for white and $0$ for empty, and they are the coefficients of a polynomial with $256$ terms.

[[send|Send it]] [[wrong|Read it with a wrong key]] [[clean|A new sheet]]

Beside your letter $m$ stands $d$, one of the two parts that are sent, which everybody can see on the way. (The other part, $c$, is not shown.) Below $m$ stands $b$, which everybody knows from the beginning. In the last square, below $d$, stands what the receiver reads. Behind it is one ring: polynomials whose coefficients are hours of a clock with $3329$ hours, and
$$x^{256}+1=0 .$$
To multiply by $x$ is to move every coefficient one place on. What falls out at the end comes in again at the beginning, with the opposite sign.

The receiver has a secret $s$, a polynomial with the coefficients $0$, $1$ and $-1$, thrown at random. They choose $a$ with any random coefficients, and $e$ as small as $s$, and tell everybody $a$ and
$$b=as+e .$$
Whoever wants to send the picture $m$ throws small $r,f,g$ in the same way and sends
$$c=ar+f,\qquad d=br+g+1665\,m .$$
The receiver calculates $d-cs$. The large terms $ars$ cancel, and there remains $er+g-fs+1665\,m$.

**Every one of the $256$ places is read correctly, whatever was thrown.** {read} For a coefficient of $er$ or of $fs$ is a sum of $256$ products that are $0$, $1$ or $-1$. So what disturbs is at most $256+1+256=513$. Where $m$ has a $0$, the coefficient lies at most $513$ hours from $0$. Where it has a $1$, it lies at most $513$ from $1665$, on the other side of the clock. These do not meet.

And somebody who sees only $a,b,c,d$? If there were no $e$, they could divide, for nearly every $a$. With it, no fast way to $s$ is known, not even for the quantum computers that would break the older methods. That there is none has not been proved. But there is a theorem about whole families of such rings, whose degree grows without bound. Vadim Lyubashevsky, Chris Peikert and Oded Regev [show there](https://eprint.iacr.org/2012/230), for certain kinds of noise: whoever could do it fast for random $a$ could also, with a quantum computer, find short vectors, up to a certain factor, in *every* net of points that is an ideal of the ring with the same equation and with whole numbers in place of the hours. (The ring on the clock is finite, and so its ideals are no such nets.) For this nobody has found a fast way either. About the one ring here, with its fixed size and its simpler noise, the theorem says nothing directly.

[[#sign]]Why $x^{256}+1$, and not $x^{256}-1$? If $x^{256}=1$, one may put $x=1$. Then $b=as+e$ becomes one equation between single hours, and it betrays something about the sum of the coefficients of $s$. *But $x^{256}+1$ is not a product of two polynomials of lower degree with whole coefficients.* {whole} For put $x+1$ in the place of $x$. Then all coefficients but the first are even, and the last is $2$. In a product of two such polynomials, both would be a power of $x$ as soon as $2=0$, so both would end with an even number, and the last coefficient would be divisible by $4$.

[[#split]]On the clock with $3329$ hours, however, it is a product. The prime $3329$ leaves $1$ on division by $4$, so $-1$ has a root there. It is $1729$, for $1729^2+1=898\cdot3329$. And hence
$$x^{256}+1=\left(x^{128}-1729\right)\left(x^{128}+1729\right).$$

[[halve|Split again]] [[whole|All in one]]

The numbers $1729$ and $-1729$ have roots too, and so it goes on, seven times, because $3328=2^8\cdot13$. For the $3328$ hours that are not $0$ [are the powers of a single one](/atom/grp.foundations.units-mod-prime-cyclic). The first power of $-1$ that is $1$ is the second. For its two roots it is the fourth, for theirs the eighth, and so on up to the $256$th. Each of these numbers has two roots, until the last, for $512$ does not divide $3328$. **In the end there are $128$ different factors of degree two,** {split} and to know a polynomial in this ring is to know its remainder for each of them. So in place of one long product one has $128$ very short ones. That is why it is fast.

In August 2024 this ring became [a standard](https://csrc.nist.gov/pubs/fips/203/final), with $3329$, with $256$, and with the seven splittings. (There $a$ is a square table of such polynomials. $s$, $e$, $b$, $r$, $f$ and $c$ are columns of two, three or four of them, and $g$, $m$ and $d$ are single ones. The noise is thrown a little differently, and instead of the exact coefficients of $c$ and $d$ only rounded values are sent.) At the end of 2025 [a little more than half of the web traffic made by people](https://heise.de/-11116190) in one of the largest networks was protected by a method against quantum computers, and this is the one that browsers use. In it $-1$ has a root, and it is $1729$.

## What comes back
@ Where, then, does minus one have a square root?

[[#wall]]Here are eight of the places side by side, and in the middle the net $G$. *Press one of them.* Each time you see all its roots of $-1$, and each is a map from the middle.

On the line there is none. In the plane there are two, on $65$ hours four, on Hamilton's ball no end of them. The six tables of $1905$ are here, the two paths of Hensel, and the $1729$ of a telephone with its negative. In none of these did we have to ask anew what a root is. One ring was made in which $-1$ has a root and nothing more is demanded, and all the others are found by asking where this ring can go.

And if one had only the lists, for every ring its roots of $-1$, and knew how they pass from ring to ring? [Then one would have $G$ again](/atom/geo.schemes.functor-of-points). A ring given by equations is the question that the equations ask, and its maps are the answers.

One thing the question cannot tell. $G$ has a map to itself that takes $x$ to $-x$ and leaves the whole numbers where they are. {mirror} So whatever one can say in $G$ about the one root with whole numbers, sums and products alone, is true of the other. When people write $i$, they have chosen, and nobody can say which of the two it is.

## Around it
@ Where does the likeness stop?

- **Groups.** The elements of a ring that have a partner with the product $1$, on the left and on the right, form a group. In $G$ it is $1,x,-1,-x$. But a ring also adds, and so not every group occurs. No ring has exactly five such elements. {fiveunits} For then $-1$, whose square is $1$, would have to be $1$. So $1+1=0$. Let $u$ be one of the five, not $1$. Then $u^5=1$, and $u^5-1=(u-1)(u^4+u^3+u^2+u+1)$. Now count with the coefficients $0$ and $1$ only, where $1+1=0$. Then the second factor is not a product of two polynomials of lower degree. It is $1$ at $0$ and at $1$, so it has no factor of degree one. A factor of degree two would have a root in the field with four elements, and this root would need five steps to come back to $1$, but only three elements there are not $0$. So the polynomials in $T$, counted with $T^5=1$, are two fields side by side, one with two elements and one with $16$. If one puts $u$ for $T$, one gets all sums of powers of $u$. At most one of the two fields is lost in this, and it is not the one with $16$ elements, since otherwise $u$ would be $1$. So the sums of powers of $u$ are the field with $16$ elements, or both fields side by side. In both cases there are already $15$ elements with a partner.
- **Linear algebra.** A space on which a ring acts is a *module*. If $G$ acts on a real space of $n$ dimensions by linear maps, and $1$ moves nothing, $x$ becomes a table $J$ with $J^2=-1$. Then the square of its determinant is $(-1)^n$. So $n$ is even, and in each even dimension there is such a $J$. {even} Over a field every module has a basis. Over a ring it need not have one: the clock with five hours is a module over $G$, and since $5$ makes everything in it $0$, it has none.
- **Fields.** In a field an equation of degree $n$ has at most $n$ solutions. Let the left side be a polynomial over a smaller field that is not a product of two of lower degree there, and let the larger field be generated by its roots. Then from the smaller field all roots look alike: [for any two of them, a map of the larger field to itself that keeps every element of the smaller one takes the first to the second](/atom/fld.symmetry.roots). [Such groups](/subject/groups) are the beginning of Galois theory. Two fields side by side are a ring, and never a field.
- **Numbers.** The clocks and the line can all have a solution, and the whole numbers none. [This happens with $(x^2-2)(x^2-17)(x^2-34)=0$](/atom/nt.padic.local-global-fails), even if one looks among the fractions.
- **Geometry.** With $ab=ba$ a ring is a space. Without it there may be nothing to stand on: the ring of all tables with two rows and two columns over a field [has no ideals other than $0$ and itself](/atom/ring.ideals.simple-matrices), and no map to a field at all. {nopoint}
- **Physics.** In 1928 Paul Dirac looks for an equation of the first order for the electron, and needs the root of a sum of squares. Roots of $-1$ that change the sign when they change places give it: with Hamilton's $i,j,k$ the square of $i\frac{\partial}{\partial x}+j\frac{\partial}{\partial y}+k\frac{\partial}{\partial z}$ [is the Laplace operator with a minus sign](/atom/ring.clifford.dirac), for functions that are smooth enough. In space and time one needs four things of this kind, one of them with the square $1$. If they shall be tables of complex numbers, the tables need at least four rows.
- **Logic.** Let finitely many equations with whole coefficients be given. They have a solution in the complex numbers [unless one can multiply their left sides by polynomials with complex coefficients and add them up to $1$](/atom/ring.comm.weak-nullstellensatz). (On the right sides there shall be $0$ again.) If one can do it at all, one can do it with fractions as coefficients, for the coefficients have to satisfy finitely many equations of the first degree with whole numbers. Whether one can, [a machine can find out](/atom/ring.groebner.algorithm). Whether they have one in whole numbers, [no procedure can tell in all cases](/atom/logic.diagonal.mrdp).

## The parts
@ Where does one go in?

Each part of the subject is an argument of its own. Two of them are written.

::treatises

And there are rings that nobody made for the sake of an equation: the functions on a space with values in a ring, the sums of elements of a group with coefficients from a ring, the maps of a module to itself that respect its sums and the action of the ring. In each of them, too, $-1$ has its roots or has none.
