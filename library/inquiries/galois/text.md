title: Look-alikes
question: What can one find out when some things look alike?
design: galois
needs: fields, dimension of a vector space, minimal polynomials, degree of a field extension; automorphisms, groups, subgroups and cosets; remainders modulo 12; for the end continuous functions
colour: #5f5a12
form: chapters

# Five lamps
@ What can be calculated from one picture?

Five lamps stand in a row. On them you read
$$2 \quad 2 \quad 5 \quad 7 \quad 5 .$$

You may calculate with such rows lamp by lamp: add two of them, multiply two of them. And you may use a row that shows the same number on all lamps, whichever number you like. Make the row $0\;0\;0\;1\;0$ in this way.

:::piece lamps
:::

*Switch factors on and off, and look at the product.* A factor such as $p - 2$ is the given row with $2$ subtracted on each lamp. When only one lamp is not $0$, one last step is missing. *Press a lamp to change its number.*

Now try to make $1\;0\;0\;0\;0$ from the first row. You will not succeed, however long you try. The first two lamps showed the same number at the beginning. If one treats equal numbers in the same way, equal numbers come out.

:::answer 0
**What can one find out when some things look alike?** Which rows can be made of $2\;2\;5\;7\;5$, and which cannot? Say what you expect.
:::

Let us fix the words. There are finitely many **places** and a field $K$ from which the numbers come, for instance the rational numbers. A **picture** gives each place a number from $K$. Pictures are added and multiplied place by place. A picture that shows the same number everywhere is called *constant*. A **world** is a set of pictures that contains all constant ones and, with any two pictures, also their sum and their product.

Two places **look alike** in a world if each picture of the world shows the same number at both.

:::try isolate
A picture $p$ shows the numbers $a_1, \dots, a_k$, all different, on a number of places. Show that each picture that has equal numbers wherever $p$ has equal numbers can be calculated from $p$ and constant pictures.
+++ A hint
Make a picture that shows $1$ where $p$ shows $a_1$, and $0$ everywhere else.
+++ Another hint
Multiply all $p - a_j$ with $j \ne 1$.
+++ Ours
Let $e_1 = \prod_{j \ne 1} \frac{p - a_j}{a_1 - a_j}$. Where $p$ shows $a_1$, every factor is $1$. Where $p$ shows another $a_j$, one factor is $0$. So $e_1$ shows $1$ where $p$ shows $a_1$, and $0$ elsewhere. In the same way make $e_2, \dots, e_k$. A picture that shows $b_i$ wherever $p$ shows $a_i$ is $b_1e_1 + \dots + b_ke_k$. (If there are no places at all, there is only one picture. It is constant, and nothing is to be done.)
:::

For $k = 1$ there is nothing to multiply, and $e_1$ is the constant picture $1$. So one picture is enough to reach everything that it does not forbid. What about a world in which no single picture is given to us that shows all differences at once?

:::try separate
Let $x$ and $y$ be two places that do *not* look alike in a world. Show that the world contains a picture with $1$ at $x$ and $0$ at $y$.
+++ Ours
There is a picture $f$ in the world with $f(x) \ne f(y)$. Take $\frac{f - f(y)}{f(x) - f(y)}$. Here $f(x)$ and $f(y)$ stand for constant pictures.
:::

:::try whole
Show that a world contains *every* picture that shows equal numbers at places that look alike.
+++ A hint
Let $x$ be a place. The last task gives a picture for each $y$ that does not look like $x$. Multiply them.
+++ Ours
Let $x$ be a place and $C$ the set of all places that look like $x$. For each place $y$ outside $C$ take a picture of the world with $1$ at $x$ and $0$ at $y$. The product $e_C$ of all these is in the world, too. It is $1$ at $x$, and so on all of $C$. At each $y$ outside $C$ one factor is $0$. So $e_C$ is $1$ on $C$ and $0$ elsewhere. If there is no such $y$, take the constant picture $1$.

A picture that shows the number $b_C$ on each class $C$ is the sum of all $b_Ce_C$.
:::

To look alike is an equivalence relation, so it divides the places into classes. The converse is plain: if one divides the places into classes in any way, then the pictures that show one number on each class form a world. It tells any two classes apart, since it contains the picture with $1$ on one of them and $0$ elsewhere.

:::law Worlds and partitions
Let $X$ be a finite set of places and $K$ a field. The worlds in the pictures on $X$ with numbers from $K$ correspond to the partitions of $X$ into classes. The world that belongs to a partition consists of all pictures that are constant on each class. It is a vector space over $K$ whose dimension is the number of classes.
:::

*A world knows everything except what it cannot tell apart.* There is no third possibility, such as a world that separates any two lamps but still fails to reach some picture. Also dividing brings nothing new: if a picture shows $0$ nowhere, its reciprocal is constant on the same classes, and so it is there already.

:::try bell
How many worlds are there on three places, and how many on four?
+++ A hint
Sort by the sizes of the classes.
+++ Ours
Three places: all in one class, $1$; two and one, $3$; all separate, $1$. Together $5$.

Four places: all in one class, $1$; three and one, $4$; two and two, $3$; two and one and one, $6$; all separate, $1$. Together $15$.
:::

On five places there are $52$, on six $203$. If the numbers come from an infinite field and there is at least one place, each world contains infinitely many pictures, for the constant ones are already infinitely many. And yet there are only finitely many worlds.

:::found
- Whoever may add, multiply and use constants reaches all that is not forbidden by look-alikes
- A world of pictures is the same as a partition of the places
- The number of classes is the dimension of the world
:::

# Twelve notes
@ What does a chord know if one may shift it?

On a piano twelve notes follow one another, and then everything begins again an octave higher. Count them as hours of a clock, from $0$ to $11$. A chord is a picture on this clock: $1$ on the notes that sound, $0$ on the others. The chord $\{0, 4, 7\}$ is a major triad.

Besides adding and multiplying there is a new permission: a picture may be **shifted**. The chord $\{0,4,7\}$ becomes $\{1,5,8\}$, then $\{2,6,9\}$, and so on. Can one make a *single* note out of the triad?

:::piece chord
:::

*Press the notes, and shift the second chord.* What the two have in common is their product. Choose other chords, and find one for which the two never have exactly one note in common.

For the triad one product is enough: $\{0,4,7\}$ and, shifted by $7$, $\{7, 11, 2\}$ have only the $7$ in common. With one note one has all of them, by shifting, and with all notes one has all pictures.

The chord $\{0,4,8\}$ behaves differently. Shifted by $4$ it is itself again. So the notes $0$, $4$ and $8$ look alike in it and in all its shifts, and they will look alike in everything that is made of them.

:::try period
Let $W$ be the smallest world that contains a chord $p$ and all its shifts. Let $d$ be the smallest number with $1 \le d \le 12$ for which $p$, shifted by $d$, is $p$ again. Show that $d$ divides $12$, and that $W$ consists of all pictures that do not change when they are shifted by $d$.
+++ A hint
When do the notes $x$ and $y$ look alike in all shifts of $p$?
+++ Another hint
The shifts that leave $p$ unchanged are closed under adding.
+++ Ours
All shifts that leave $p$ unchanged form a subgroup of the remainders modulo $12$. Let $d$ be the smallest number of at least $1$ in it. If $e$ is in it, divide: the remainder of $e$ by $d$ is in it, too, and it is smaller than $d$. So it is $0$. So the subgroup consists of the multiples of $d$, and $12$, which is $0$, is one of them.

The notes $x$ and $y$ look alike in all shifts of $p$ exactly if $p(x + k) = p(y + k)$ for all $k$, that is, if shifting by $y - x$ does not change $p$, so if $d$ divides $y - x$. Sums and products do not change this: $x$ and $y$ look alike in $W$ exactly if $d$ divides $y - x$. By the law $W$ consists of all pictures that are constant on these classes, and these are the pictures that do not change when they are shifted by $d$.
:::

So all chords in the world, however they sound, know only one thing in this game: after how many steps they come back. For the triad this is $12$, and then *every* other chord can be calculated from it.

:::try early
There are $2^{12} = 4096$ chords, if one counts silence and the chord with all notes. How many of them come back before the twelfth step?
+++ A hint
Then $d$ divides $6$ or $4$. How many chords does a shift by $6$ leave unchanged?
+++ Ours
The $d$ with $d < 12$ are $1, 2, 3, 4, 6$. Each divides $6$ or $4$. A shift by $6$ leaves a chord unchanged exactly if it consists of two equal halves. There are $2^6 = 64$ of these. For a shift by $4$ there are $2^4 = 16$. Both together mean that a shift by $2$ leaves the chord unchanged, and there are $2^2 = 4$ of these. So there are $64 + 16 - 4 = 76$.
:::

The composer Olivier Messiaen collected scales of this rare kind and called them [modes of limited transposition](https://en.wikipedia.org/wiki/Mode_of_limited_transposition). One of them has the eight notes $0, 1, 3, 4, 6, 7, 9, 10$. It comes back after three steps.

Here the law from the beginning has become stronger without any work. Of all partitions of the twelve notes only six belong to a world that one may shift, one for each divisor of $12$. For let $C$ be the class of the note $0$ in such a world. If $x$ is in $C$, then shifting by $x$ carries $C$ to the class of $x$, which is $C$ again. So $C$ is closed under adding, and it consists of the multiples of some divisor $d$. The other classes are its shifts.

:::try onlysums
Multiplying is essential. Let only adding, multiplying by numbers and shifting be allowed. Show that one cannot make a single note out of the chord $\{0, 1\}$.
+++ A hint
Every shift of the chord has one even and one odd note.
+++ Ours
Add up what a picture shows on the even notes, and subtract what it shows on the odd ones. For $\{0,1\}$ and all its shifts the result is $1 - 1 = 0$ or $-1 + 1 = 0$. This remains so for sums and multiples. For a single note the result is $1$ or $-1$.

With one product it works at once: $\{0,1\}$ and $\{1,2\}$ have only the $1$ in common.
:::

For whoever may only add there are more obstacles than look-alikes: hidden balances such as this one. *On finitely many places no balance stops those who may multiply and use constants, only coincidences do.*

:::answer 1
**What can one find out when some things look alike?** You have a complete answer for pictures, and a second one for pictures that may be shifted. Write down both, and the difference.
:::

# Numbers from all sides
@ What does a number look like?

There are two square roots of $2$. We call the positive one $\sqrt2$. But whoever only adds, subtracts, multiplies and divides, and begins with rational numbers, cannot tell the two apart: every equation between them and rational numbers that holds for $\sqrt2$ holds for $-\sqrt2$ as well. For instance $(1 + \sqrt2)^2 = 3 + 2\sqrt2$ and $(1 - \sqrt2)^2 = 3 - 2\sqrt2$.

So let us not decide. A number such as $1 + \sqrt2$ shall be looked at from both sides at once, and it gets a picture with two places: $2.414\dots$ and $-0.414\dots$. With $\sqrt2$ and $\sqrt5$ there are four places, one for each choice of the two signs. The choices are independent, because $\sqrt5$ is not of the form $p + q\sqrt2$ with rational $p$ and $q$.

:::piece signs
:::

*Move the sliders.* Each corner shows the value of $a + b\sqrt2 + c\sqrt5 + d\sqrt{10}$ for its choice of signs. Find a number that looks the same at two corners, one that looks the same at all four, and one that is different everywhere. Can exactly three corners agree?

In general let $L$ be a field and $G$ a finite group of automorphisms of $L$. An automorphism is a way to exchange numbers for one another that no calculation notices. Let $K$ be the set of all numbers in $L$ that every $\sigma$ in $G$ leaves unchanged. It is a field. For $\sqrt2$ and $\sqrt5$ it is $\mathbb{Q}$.

The places are now the elements of $G$. *The picture of a number $a$ in $L$ shows $\sigma(a)$ at the place $\sigma$.* We write $\hat a$ for it. As $\sigma(a + b) = \sigma(a) + \sigma(b)$ and $\sigma(ab) = \sigma(a)\sigma(b)$, the picture of a sum is the sum of the pictures, and it is the same with products. At the place $1$ stands $a$ itself. So different numbers have different pictures, and the picture of $a$ is constant exactly if $a$ is in $K$.

:::try fourvalues
Let $a = \sqrt2 + \sqrt5$. Its four values are different. Express $\sqrt2$ as a polynomial in $a$ with rational coefficients.
+++ A hint
Why must it be possible, if one looks at the pictures? For the calculation try $a^3$.
+++ Ours
$a^3 = 2\sqrt2 + 6\sqrt5 + 15\sqrt2 + 5\sqrt5 = 17\sqrt2 + 11\sqrt5$. So $a^3 - 11a = 6\sqrt2$ and
$$\sqrt2 = \frac{a^3 - 11a}6 .$$

The picture of $a$ shows four different numbers. By the task on one picture every other picture can be calculated from it, that of $\sqrt2$ too. However, the constants used there are numbers in $L$. That rational ones are enough is seen here from the result.
:::

Not every row of four numbers is the picture of a number. If one knows $\sigma(a)$ at one place, one knows $a$ and thus all other places. So the pictures of numbers are few among all pictures. But something surprising happens if one may multiply them by any numbers from $L$ as constants.

With $\sqrt2$ alone the picture of $1$ is $(1, 1)$ and that of $\sqrt2$ is $(\sqrt2, -\sqrt2)$. So
$$\frac12\,(1, 1) + \frac1{2\sqrt2}\,(\sqrt2, -\sqrt2) = (1, 0) .$$

:::try everything
Let $W$ be the set of all sums $c_1\hat a_1 + \dots + c_k\hat a_k$ with numbers $a_i$ and $c_i$ from $L$. Show that $W$ contains *every* picture on $G$ with numbers from $L$.
+++ A hint
Is $W$ a world? Which places look alike in it?
+++ Ours
The numbers of the pictures come from the field $L$, so a constant picture shows some $c$ in $L$ everywhere. It is $c \cdot \hat1$, and it is in $W$. Sums of elements of $W$ are in $W$, and so are products, because $c\hat a \cdot d\hat b = cd\,\widehat{ab}$. So $W$ is a world.

If $\sigma \ne \tau$, there is an $a$ in $L$ with $\sigma(a) \ne \tau(a)$. So no two places look alike. By the law $W$ contains all pictures.
:::

:::try noequation
Conclude: if $\sigma_1, \dots, \sigma_n$ are the elements of $G$, and $c_1\sigma_1(a) + \dots + c_n\sigma_n(a) = 0$ for *all* $a$ in $L$, with fixed $c_i$ in $L$, then all $c_i$ are $0$.
+++ A hint
The condition says something about the pictures $\hat a$. For which other pictures does it hold too?
+++ Ours
For a picture $f$ let $\lambda(f) = c_1f(\sigma_1) + \dots + c_nf(\sigma_n)$. The condition says $\lambda(\hat a) = 0$ for all $a$. Then $\lambda$ is $0$ on all sums of multiples of the $\hat a$ too, so on all pictures. Take the picture that is $1$ at $\sigma_i$ and $0$ elsewhere: $c_i = 0$.
:::

[Dedekind's theorem](A:fld.galois.independence) says this for even more general maps. Here it is a remark about look-alikes: there is no hidden balance between different automorphisms.

There are as many independent pictures as places, namely $|G|$. How many independent *numbers* are there? For this we compare two ways to be independent. The numbers $a_1, \dots, a_m$ are independent over the small field $K$ if no sum $k_1a_1 + \dots + k_ma_m$ with $k_i$ in $K$, not all $0$, is $0$. The pictures may be combined with the many numbers of $L$. One would expect that this makes it easier for a combination to be $0$.

:::try short
Show that it does not become easier: if $a_1, \dots, a_m$ are independent over $K$, then $\hat a_1, \dots, \hat a_m$ are independent over $L$.
+++ A hint
Suppose that $c_1\hat a_1 + \dots + c_m\hat a_m = 0$, with as few $c_i \ne 0$ as possible, and one of them equal to $1$. What does an automorphism $\tau$ make of this equation?
+++ Another hint
You get a second equation with the numbers $\tau(c_i)$. Subtract.
+++ Ours
Suppose that there is such an equation with $c_i$ that are not all $0$. Choose one with as few $c_i \ne 0$ as possible, and divide so that one of them is $1$, say $c_1$. At the place $\sigma$ it says
$$c_1\sigma(a_1) + \dots + c_m\sigma(a_m) = 0 .$$
Apply $\tau$ from $G$: the sum of all $\tau(c_i)\,\tau\sigma(a_i)$ is $0$. When $\sigma$ runs through all of $G$, so does $\tau\sigma$. So $\tau(c_1)\hat a_1 + \dots + \tau(c_m)\hat a_m = 0$ too. Subtract the first equation. At $\hat a_1$ we get $\tau(1) - 1 = 0$, and where $c_i$ was $0$, there is still $0$. So the new equation has fewer terms, and by the choice all its coefficients are $0$. So $\tau(c_i) = c_i$ for all $i$ and all $\tau$, and the $c_i$ are in $K$. But at the place $1$ the equation says $c_1a_1 + \dots + c_ma_m = 0$, and the $a_i$ are independent over $K$.
:::

:::law As many dimensions as places
Let $G$ be a finite group of automorphisms of a field $L$, and let $K$ be the field of all numbers that $G$ leaves unchanged. Then $[L:K] = |G|$.
:::

Independent numbers have independent pictures, so there are at most $|G|$ of them. Take a basis $a_1, \dots, a_m$ of $L$ over $K$. The pictures of all numbers are sums of $\hat a_1, \dots, \hat a_m$ with coefficients in $K$. As the pictures of numbers with constants from $L$ give all pictures, these $m$ span everything, and $m = |G|$.

:::found
- For a finite group $G$ of automorphisms of $L$ the picture of a number $a$ shows all $\sigma(a)$ with $\sigma$ in $G$
- With numbers from $L$ as constants, the pictures of numbers give all pictures on $G$
- The degree of $L$ over the field that $G$ leaves unchanged is $|G|$
:::

# Forced likeness
@ Which places may look alike?

Now let $M$ be a field between $K$ and $L$. If one only looks at numbers from $M$, some places may look alike: $\sigma$ and $\tau$ look alike for $M$ if $\sigma(m) = \tau(m)$ for all $m$ in $M$. For $M = \mathbb{Q}(\sqrt2)$ two choices of signs look alike if they agree at $\sqrt2$. So each field in between gives a partition of $G$.

Four places have $15$ partitions. Do they all come from fields? No, for likeness spreads: if $\sigma(m) = \tau(m)$, one can apply any $\rho$ from $G$, and $\rho\sigma(m) = \rho\tau(m)$. *If $\sigma$ and $\tau$ look alike, then $\rho\sigma$ and $\rho\tau$ look alike too.* This is the same as with the shifted chords.

:::piece spread
:::

The places are the turns of a hexagon, or all symmetries of a triangle, a rectangle or a square. Here $r$ is the smallest turn and $s$ a reflection, and $rs$ means: first $s$, then $r$. *Press two places. They are made alike, and the group enforces what follows.* Go on until everything looks alike. How many partitions can you reach? Which class sizes occur?

:::try cosets
Let a partition of a finite group $G$ be given such that with $\sigma$ and $\tau$ also $\rho\sigma$ and $\rho\tau$ are always in one class. Show that the class of $1$ is a subgroup $H$, and that the classes are the sets $\sigma H$.
+++ A hint
If $h$ is in the class of $1$, what is in the class of $gh$?
+++ Ours
Let $H$ be the class of $1$, and let $g$ and $h$ be in $H$. As $h$ and $1$ are in one class, so are $gh$ and $g$. And $g$ is in the class of $1$. So $gh$ is in $H$. Multiplying $h$ and $1$ by $h^{-1}$ shows that $1$ and $h^{-1}$ are in one class. So $H$ is a subgroup.

$\tau$ is in the class of $\sigma$ exactly if $\sigma^{-1}\tau$ is in the class of $1$, so if $\tau$ is in $\sigma H$.
:::

Conversely the sets $\sigma H$ always form such a partition. So the partitions that a group allows correspond to its subgroups. All classes have the same size. This is why exactly three of the four corners with $\sqrt2$ and $\sqrt5$ cannot agree.

:::try howmany
How many partitions of its own places does a group with four elements allow? Compare the group that one element generates with the group of the sign changes. And what is the answer for a group with a prime number of elements?
+++ Ours
We count subgroups. Let $r$ generate a group with four elements. Besides $\{1\}$ and the whole group there is only $\{1, r^2\}$, since $r$ and $r^3$ each generate everything. This makes $3$. In the group of the sign changes each of the three elements other than $1$ has the order $2$. So there are three subgroups with two elements, and it makes $5$. A subgroup with three elements does not exist, since $3$ does not divide $4$.

If the number of elements is a prime, then each subgroup has $1$ or all elements. It makes $2$.
:::

The turns of the hexagon allow $4$ of the $203$ partitions of six places, and the triangle allows $6$. The square allows $10$ of the $4140$ partitions of eight places.

:::law Forced likeness
Let $G$ be a finite group of automorphisms of $L$ and $M$ a subfield of $L$ that contains $K$. Let $H$ be the group of all elements of $G$ that leave each number in $M$ unchanged. Then $\sigma$ and $\tau$ look alike for $M$ exactly if $\sigma H = \tau H$.
:::

For $\sigma(m) = \tau(m)$ for all $m$ in $M$ says that $\sigma^{-1}\tau$ leaves all of $M$ unchanged.

# Nothing is lost
@ Can two fields have the same look-alikes?

Every field in between has its partition. It could be that two different fields have the same one. It could also be that an allowed partition belongs to no field. With the lamps neither could happen, but there the pictures were free. With more than one place the pictures of numbers are not: the number at the identity determines all the others.

The way to the answer is to let the constants from $L$ in once more. Let $M$ be a field between $K$ and $L$, and let $H$ be the group of the elements of $G$ that leave $M$ unchanged.

:::try samedegree
Show that $[M:K] = \frac{|G|}{|H|}$, the number of classes.
+++ A hint
Let $W_M$ be the set of all sums $c_1\hat a_1 + \dots + c_k\hat a_k$ with $a_i$ in $M$ and $c_i$ in $L$. Which world is this?
+++ Another hint
Take a basis of $M$ over $K$. You know that its pictures are independent.
+++ Ours
$W_M$ is a world, as before, because $M$ is closed under multiplication and contains $1$. Two places look alike in $W_M$ exactly if they look alike for $M$. So the classes are the sets $\sigma H$. By the law on worlds the dimension of $W_M$ over $L$ is the number of classes, $\frac{|G|}{|H|}$.

Let $a_1, \dots, a_m$ be a basis of $M$ over $K$. The picture of each number in $M$ is a combination of $\hat a_1, \dots, \hat a_m$. So these span $W_M$. They are independent over $L$, because the $a_i$ are independent over $K$. So $m$ is the dimension of $W_M$.
:::

:::try backfield
Let $F$ be the field of *all* numbers in $L$ that $H$ leaves unchanged. It contains $M$. Show that $F = M$.
+++ A hint
Which elements of $G$ leave $F$ unchanged?
+++ Ours
Let $H'$ be the group of the elements of $G$ that leave each number in $F$ unchanged. It contains $H$ by the definition of $F$. And whoever leaves $F$ unchanged leaves the smaller $M$ unchanged. So $H'$ is contained in $H$. So $H' = H$. By the last task, for $M$ and for $F$, both have the degree $\frac{|G|}{|H|}$ over $K$. As $M$ is contained in $F$, they are equal.
:::

So two different fields never have the same look-alikes. Now the other direction: does each subgroup occur?

:::try backgroup
Let $H$ be any subgroup of $G$ and $F$ the field of all numbers that $H$ leaves unchanged. Show that no element of $G$ outside $H$ leaves all of $F$ unchanged.
+++ A hint
How can one make a number out of any $a$ in $L$ that $H$ leaves unchanged?
+++ Another hint
Let $\tau$ leave $F$ unchanged. Then you have an equation between automorphisms that holds for all $a$.
+++ Ours
For $a$ in $L$ let $S(a)$ be the sum of all $h(a)$ with $h$ in $H$. An element of $H$ only changes the order of the terms. So $S(a)$ is in $F$.

Suppose that $\tau$ is not in $H$ and leaves $F$ unchanged. Then $\tau(S(a)) - S(a) = 0$ for all $a$. This is a sum of all $\tau h(a)$ minus the sum of all $h(a)$. The automorphisms $\tau h$ are all different from one another, and none of them is in $H$. So it is an equation between different elements of $G$ with coefficients $1$ and $-1$ that holds for all $a$. This is impossible, as we have seen.
:::

:::law The fields in between
Let $G$ be a finite group of automorphisms of a field $L$, and let $K$ be the field of all numbers that $G$ leaves unchanged. The fields $M$ between $K$ and $L$ correspond to the subgroups $H$ of $G$: to $M$ belongs the group of all elements that leave $M$ unchanged, and to $H$ belongs the field of all numbers that $H$ leaves unchanged. A larger field has a smaller group. $[M:K]$ is the number of the classes $\sigma H$.
:::

This is [the main theorem of Galois theory](A:fld.galois.correspondence). In the language of the pictures it is short: *a field in between knows everything except what it cannot tell apart, and what looks to it like the place $1$ is a subgroup.*

Try it on six places. Let $\omega = \frac{-1 + \sqrt{-3}}2$, a cube root of $1$, and let $L$ be generated by $\sqrt[3]2$ and $\omega$. An automorphism may send $\sqrt[3]2$ to $\sqrt[3]2$, $\omega\sqrt[3]2$ or $\omega^2\sqrt[3]2$, and independently $\omega$ to $\omega$ or $\omega^2$. [All six combinations occur](A:x.fld.between.cube-root).

The sums $S(a)$ from the last proof now produce numbers of a field that one knows only by its group. Let $h$ exchange $\sqrt[3]2$ and $\omega\sqrt[3]2$. Can one find a number that $h$ leaves unchanged? The sum $\sqrt[3]2 + \omega\sqrt[3]2 = -\omega^2\sqrt[3]2$ is one, and up to the sign it is the third cube root of $2$.

:::piece values
:::

*Move the sliders.* You see the six values of $a\sqrt[3]2 + b\omega\sqrt[3]2 + c\omega$ in the complex plane. The number at a point says how many of the six values lie there. How many different values can you get?

:::try sixplaces
Which numbers of values can occur for elements of this $L$? For each number that occurs, how many fields of that degree over $\mathbb{Q}$ lie between $\mathbb{Q}$ and $L$?
+++ A hint
The group exchanges the three cube roots of $2$ in all six ways. Which subgroups does it have?
+++ Ours
For an element $a$ let $H$ be the group that leaves $a$ unchanged. $\sigma(a) = \tau(a)$ exactly if $\sigma H = \tau H$. So the number of values is $\frac6{|H|}$: it can only be $1$, $2$, $3$ or $6$.

The group of all permutations of three things has these subgroups: $\{1\}$, three with two elements, one with three elements, and itself. So there is one field of degree $6$, namely $L$; three of degree $3$, generated by $\sqrt[3]2$, $\omega\sqrt[3]2$ and $\omega^2\sqrt[3]2$; one of degree $2$, generated by $\omega$; and one of degree $1$. All four numbers occur, for instance at $\sqrt[3]2 + \omega$ (six values), $\sqrt[3]2$, $\omega$ and $1$.
:::

:::try generator
Let $M$ be a field between $K$ and $L$ and $a$ in $M$. Show that $a$ generates $M$ over $K$ exactly if $a$ shows *different* numbers at places that do not look alike for $M$. Conclude that such an $a$ exists if $K$ is infinite.
+++ A hint
Which group belongs to the field $K(a)$?
+++ Another hint
For each pair of classes the numbers $a$ in $M$ that fail to separate them form a proper subspace of $M$ over $K$.
+++ Ours
Let $H$ belong to $M$ and $H_a$ to $K(a)$. The elements of $H_a$ are those that leave $a$ unchanged. As $a$ is in $M$, $H$ is contained in $H_a$. And $\sigma(a) = \tau(a)$ exactly if $\sigma H_a = \tau H_a$. So $a$ separates all classes $\sigma H$ exactly if $H_a = H$, and by the law this says $K(a) = M$.

For two different classes $\sigma H$ and $\tau H$ the $a$ in $M$ with $\sigma(a) = \tau(a)$ form a vector space over $K$. It is not all of $M$, for the two do not look alike for $M$. There are finitely many pairs of classes. Over an infinite field a vector space is [not the union of finitely many proper subspaces](A:lin.dimension.union). So some $a$ separates all classes.
:::

So one number is enough. If $K$ is infinite, almost any will do: all numbers of $M$ outside finitely many proper subspaces. If $K$ is finite, there is still one number that generates $M$, [for another reason](A:fld.galois.primitive), but it can be far from true that almost any will do. Of the four numbers in the field with four elements only two generate it over $\mathbb{F}_2$. This is the lamp row from the beginning: one picture that shows all differences.

## From the other side

Likeness spreads from the left: with $\sigma$ and $\tau$ also $\rho\sigma$ and $\rho\tau$ look alike. On the clock of the twelve notes left and right were the same, and so they are in every abelian group. In the triangle $rs$ and $sr$ are different. Does likeness spread from the right too, from $\sigma$ and $\tau$ to $\sigma\rho$ and $\tau\rho$?

:::piece sides
:::

*Make two places alike, then switch between one side and both.* Take $1$ and $s$ in the triangle. Then begin again with $1$ and $r$.

What does the right side mean for numbers? That $\sigma\rho(m) = \tau\rho(m)$ for all $m$ in $M$ says that $\sigma$ and $\tau$ agree on all numbers $\rho(m)$. These form a field $\rho(M)$ between $K$ and $L$, a copy of $M$. For $M = \mathbb{Q}(\sqrt[3]2)$ one such copy is $\mathbb{Q}(\omega\sqrt[3]2)$. It is another field, for it does not consist of real numbers.

:::try copies
Let $H$ be the group of $M$. Show that $\rho(M)$ has the group $\rho H\rho^{-1}$. Then show that likeness for $M$ spreads from the right exactly if $\rho(M) = M$ for all $\rho$ in $G$.
+++ A hint
When does $\tau$ leave $\rho(m)$ unchanged for all $m$?
+++ Another hint
If likeness for $M$ spreads from the right, compare the classes for $M$ and for $\rho(M)$. How large are they?
+++ Ours
$\tau\rho(m) = \rho(m)$ for all $m$ in $M$ says that $\rho^{-1}\tau\rho$ is in $H$, so that $\tau$ is in $\rho H\rho^{-1}$.

If $\rho(M) = M$ for all $\rho$, and $\sigma$ and $\tau$ agree on $M$, then they agree on $\rho(M)$, and so $\sigma\rho$ and $\tau\rho$ agree on $M$.

Conversely let likeness for $M$ spread from the right. Whatever looks alike for $M$ then looks alike for $\rho(M)$. In particular every element of $H$, which looks like $1$ for $M$, looks like $1$ for $\rho(M)$. So $H$ is contained in $\rho H\rho^{-1}$. Both have equally many elements, so they are equal. By the law the fields $M$ and $\rho(M)$ are equal too.
:::

:::try quotient
Suppose that likeness for $M$ spreads from both sides. Show that one can multiply classes: if $\sigma$ looks like $\sigma'$ and $\tau$ like $\tau'$, then $\sigma\tau$ looks like $\sigma'\tau'$. Show that the classes are $[M:K]$ different automorphisms of $M$, and that the numbers in $M$ which all of them leave unchanged are those in $K$.
+++ A hint
Change first one factor, then the other.
+++ Ours
From the right $\sigma\tau$ looks like $\sigma'\tau$, and from the left $\sigma'\tau$ looks like $\sigma'\tau'$.

As $\sigma(M) = M$, each $\sigma$ is also an automorphism of $M$. Two of them are the same on $M$ exactly if they look alike for $M$. So there are as many as classes, and this is $[M:K]$. A number that they all leave unchanged is left unchanged by all of $G$, so it is in $K$.
:::

Then $M$ stands on its own feet: it has all its symmetries itself, and nobody needs $L$ any more to see it from all sides. The subgroups $H$ with $\rho H\rho^{-1} = H$ for all $\rho$ are called *normal*, and [this is what they mean for fields](A:fld.galois.normal-subgroups).

## Two observers

Two people look at the same places, each with a world of their own. What do they know if they put everything together? And what does *each* of them know, so that neither has to ask the other?

The second question has a trap. If one says "whatever looks alike to both of them", that answers the first question.

:::try chain
Let $W$ and $W'$ be two worlds on finitely many places. When do two places look alike in the smallest world that contains both, and when in the world $W \cap W'$ of the pictures that belong to both?
+++ A hint
For the second world: let $x$ and $y$ look alike in $W$, and $y$ and $z$ in $W'$. What about $x$ and $z$?
+++ Ours
In the smallest world that contains both, $x$ and $y$ look alike exactly if they look alike in $W$ *and* in $W'$. For whoever can tell them apart in one of the two can do it here, and otherwise sums and products do not change anything.

A picture in $W \cap W'$ shows equal numbers at places that look alike in $W$, and also at those that look alike in $W'$. So it shows one number along every chain of places in which each looks like the next in $W$ *or* in $W'$. Conversely, divide the places into the sets that can be reached by such chains. A picture that is constant on these sets is constant on the classes of $W$ and on those of $W'$. By the law it belongs to both. So $x$ and $y$ look alike in $W \cap W'$ exactly if a chain leads from one to the other.
:::

So the shared knowledge can be very small, though each of the two knows a lot. Three classes of two places each, and three others, can form a ring of six places. Then a chain leads from every place to every other, and only the constant pictures are shared.

:::try twofields
Let $M$ and $M'$ be two fields between $K$ and $L$ with the groups $H$ and $H'$. Which groups belong to $M \cap M'$ and to the smallest field that contains both? What comes out for $\mathbb{Q}(\sqrt[3]2)$ and $\mathbb{Q}(\omega\sqrt[3]2)$?
+++ A hint
Which $\sigma$ can be reached from $1$ by a chain?
+++ Ours
A number of $L$ is in $M$ exactly if $H$ leaves it unchanged, and the same is true for $M'$ and $H'$. So it is in both exactly if all products of elements of $H$ and $H'$ leave it unchanged. So $M \cap M'$ belongs to the group that $H$ and $H'$ generate. These are the chains: from $\sigma$ one gets to $\sigma h$ with $h$ in $H$ or in $H'$, and so on.

An automorphism that leaves $M$ and $M'$ unchanged also leaves unchanged what is calculated from them, and the converse is clear. So the smallest field that contains both belongs to $H \cap H'$.

In the example $H$ and $H'$ each consist of $1$ and one exchange of two cube roots. The two exchanges generate all six permutations. So the intersection is $\mathbb{Q}$, although both fields have the degree $3$ over it. And $H \cap H' = \{1\}$, so together they generate $L$.
:::

:::answer 2
**What can one find out when some things look alike?** Now the things are automorphisms, and those who look are numbers. What has remained of your answer, and what was added?
:::

:::read R:dev.fld.galois.correspondence.two-missing-fields | Do the subgroups find every field in between?
An example with ten fields, for which one searches first without the theorem.
:::

# Two steps instead of one
@ When does an expression in $x$ satisfy a simpler equation than $x$?

The equation
$$x^4 + 2x^3 - 2x^2 - 3x + 1 = 0$$
looks unpleasant. But the left side is $y^2 - 3y + 1$ with $y = x^2 + x$. So one solves $y^2 - 3y + 1 = 0$ and then $x^2 + x = y$. Instead of one equation of degree $4$ one has two of degree $2$.

How does one find such a $y$? And how does one know that there is none?

:::piece stages
:::

*Choose an equation, and look for an $h$ that takes equal values at several roots.* Equal values have the same colour. For $x^2 + x$ the four roots fall into two pairs. Three of the four equations can be divided in some way. Which one cannot?

Let $f$ be an irreducible polynomial over $K$ of degree $n$ with $n$ different roots, and let $L$ be generated by all roots. We take as known that [the symmetries of $L$ over $K$](A:fld.galois.equivalent) leave nothing unchanged except $K$. For any two roots there is a symmetry that carries one to the other: the polynomial whose roots are the different $\sigma(a)$ has unchanged coefficients, so they are in $K$, and as it divides the irreducible $f$, it is $f$ up to a constant. This time the *roots* shall be the places. A number in $K(a)$, for a root $a$, is $h(a)$ with a polynomial $h$ over $K$, and its picture shows $h(r)$ at the root $r$.

The picture does not depend on the choice of $h$: if $h_1(a) = h_2(a)$, then $f$ divides $h_1 - h_2$, and so $h_1(r) = h_2(r)$ for each root $r$.

:::try groups
Let $h$ be a polynomial over $K$. Show that its values at the $n$ roots of $f$ are the roots of an irreducible polynomial over $K$, and that each value occurs equally often.
+++ A hint
A symmetry carries $h(r)$ to $h$ of another root.
+++ Ours
For a symmetry $\sigma$ we have $\sigma(h(r)) = h(\sigma(r))$. As the symmetries carry each root to every other one, they do the same with the values $h(r)$. And $h(r) = h(s)$ implies $h(\sigma(r)) = h(\sigma(s))$. So $\sigma$ carries the set of roots with the value $h(r)$ onto the set of roots with the value $h(\sigma(r))$, and these sets have the same size.

Let $v_1, \dots, v_m$ be the different values. The symmetries permute them, so the coefficients of $g = (y - v_1) \cdots (y - v_m)$ remain unchanged and are in $K$. A factor of $g$ over $K$ that has the root $v_1$ also has the roots $\sigma(v_1)$, so all $v_i$. So $g$ is irreducible.
:::

So if $h$ takes $m$ different values, then $y = h(x)$ satisfies an equation of degree $m$ over $K$. And for each solution $y$ the $\frac nm$ roots with this value are the common roots of $f(x)$ and $h(x) - y$. These two polynomials have coefficients in $K(y)$, and so has their greatest common divisor. Its roots are exactly the common roots, and each is simple, because it divides $f$. So the common roots satisfy an equation of degree $\frac nm$ over $K(y)$. *A helper $y = h(x)$ with fewer values belongs to roots that look alike.*

:::law Fields under one root
Let $f$ be an irreducible polynomial of degree $n$ over $K$ with $n$ different roots, let $L$ be generated over $K$ by all of them, and let $a$ be one of them. The fields between $K$ and $K(a)$ correspond to those partitions of the roots that every symmetry of $L$ over $K$ respects: if $r$ and $s$ are in one class, then so are $\sigma(r)$ and $\sigma(s)$. For a field $M$ the roots $\sigma(a)$ and $\tau(a)$ are in one class exactly if $\sigma$ and $\tau$ agree on $M$. The degree of $M$ over $K$ is the number of classes.
:::

:::try under
Prove this law with the main theorem. Let $G$ be the group of all symmetries and $U$ the subgroup of those that leave $a$ unchanged.
+++ A hint
The root $\sigma(a)$ corresponds to the class $\sigma U$. What are the subgroups that contain $U$?
+++ Ours
The fields between $K$ and $K(a)$ correspond to the groups $H$ between $U$ and $G$, for $U$ belongs to $K(a)$, and smaller fields have larger groups.

$\sigma(a) = \tau(a)$ exactly if $\sigma U = \tau U$, and each root is some $\sigma(a)$. So partitions of the roots correspond to those partitions of $G$ in which each $\sigma U$ lies in one class. The symmetries respect the first exactly if likeness spreads in $G$, that is, if the partition consists of the classes $\sigma H$ of a subgroup $H$. That each $\sigma U$ lies in one class then says that $H$ contains $U$. So the partitions correspond to the same groups as the fields. The number of classes is $\frac{|G|}{|H|}$, and this is the degree of the field.
:::

:::try nomiddle
Let $n \ge 3$, and suppose that every permutation of the roots of $f$ is a symmetry. Show that there is no field strictly between $K$ and $K(a)$.
+++ A hint
Suppose that $r$ and $s$ are in one class and $t$ is not.
+++ Ours
A partition that is respected and has neither only one class nor only classes with one root has different $r$, $s$ in one class and a $t$ outside. The permutation that exchanges $s$ and $t$ and leaves everything else in its place is a symmetry. It carries $r$ and $s$ to $r$ and $t$. So $r$ and $t$ should be in one class, but they are not. So only two partitions are left, and they belong to $K$ and $K(a)$.
:::

For $x^4 + 8x - 12$ [all $24$ permutations of the roots are symmetries](A:fld.equation.eg-three-pairings). So no $h$ makes two of its roots alike without making all alike. The search in the piece had to fail, for every polynomial $h$ with rational coefficients and of any degree. Four is not a prime number, and yet the four roots cannot be divided.

:::try threeways
The polynomial $x^4 - 14x^2 + 9$ has the roots $\pm\sqrt2 \pm \sqrt5$. Find all ways to divide its roots into pairs with some $h$, and give an $h$ for each.
+++ A hint
How many fields lie strictly between $\mathbb{Q}$ and $\mathbb{Q}(\sqrt2 + \sqrt5)$?
+++ Ours
Let $a = \sqrt2 + \sqrt5$. The field $\mathbb{Q}(a)$ contains $\sqrt2$ and $\sqrt5$, so it is the field with the four sign changes. It has exactly three fields in between, generated by $\sqrt2$, $\sqrt5$ and $\sqrt{10}$. So there are three ways.

As $a^2 = 7 + 2\sqrt{10}$, $h = x^2$ belongs to $\sqrt{10}$: it pairs $r$ with $-r$. As $a^3 - 11a = 6\sqrt2$, $h = x^3 - 11x$ pairs the two roots with the same $\sqrt2$. And $a^3 = 17\sqrt2 + 11\sqrt5$ gives $a^3 - 17a = -6\sqrt5$, so $h = x^3 - 17x$ pairs the roots with the same $\sqrt5$.
:::

## A helper from outside

Does this settle whether an equation can be solved in two steps? Not yet. We only asked for helpers of the form $y = h(x)$. A clever helper could come from somewhere else.

For $x^5 - x - 1$ [all $120$ permutations of the five roots $r_1, \dots, r_5$ are symmetries](A:fld.equation.eg-all-permutations). The ten sums $r_i + r_j$ with $i < j$ are the roots of
$$x^{10} + 3x^6 + 11x^5 - 4x^2 + 4x - 1 .$$

:::try tensums
Show this: each sum of two different roots of $x^5 - x - 1$ is a root of the polynomial of degree $10$, and the ten sums are different.
+++ A hint
Let $s$ be the sum and $t$ the product of two different roots. Then $x^2 - sx + t$ divides $x^5 - x - 1$. What is the remainder of the division?
+++ Another hint
Suppose that two of the sums are equal. Which root can one exchange with another so that only one side changes?
+++ Ours
Divide $x^5 - x - 1$ by $x^2 - sx + t$. The remainder is $Ax + B$ with
$$A = s^4 - 3s^2t + t^2 - 1, \qquad B = -s^3t + 2st^2 - 1 .$$
As the two roots are different, $x^2 - sx + t$ divides $x^5 - x - 1$, so $A = B = 0$. In $B - 2sA = 0$ the terms with $t^2$ cancel, and $5s^3t = 2s^5 - 2s + 1$ remains. Put this into $25s^6A = 0$:
$$25s^{10} - 15s^5(2s^5 - 2s + 1) + (2s^5 - 2s + 1)^2 - 25s^6 = 0 .$$
Multiplied out, the left side is $-(s^{10} + 3s^6 + 11s^5 - 4s^2 + 4s - 1)$.

If two pairs have one root in common, their sums are different, because the other two roots are. Suppose that two pairs without a common root had equal sums, say $r_1 + r_2 = r_3 + r_4$. The symmetry that exchanges $r_4$ and $r_5$ gives $r_1 + r_2 = r_3 + r_5$. So $r_4 = r_5$, and this is false. So there are ten different sums, and a polynomial of degree $10$ has no other roots.
:::

:::try outside
Show that this polynomial is irreducible over $\mathbb{Q}$, and that no $h(x)$ with rational coefficients takes more than one but fewer than ten values at its roots. Then find one of its roots in two steps, by an equation of degree $5$ and one of degree $4$.
+++ A hint
The places are the ten pairs $\{i, j\}$. Suppose that $\{1,2\}$ and $\{1,3\}$ are in one class.
+++ Another hint
If two pairs without a common number are in one class, exchange two numbers so that one of them changes and the other does not.
+++ Another hint
For the two steps: what is known when one knows $r_1$?
+++ Ours
The permutations carry each pair to every other one. So any factor over $\mathbb{Q}$ with one of the ten sums as a root has all of them. As they are ten different numbers, the polynomial is irreducible.

Suppose that two different pairs are in one class, and that the symmetries respect the partition. If the two pairs have a number in common, then by a permutation *any* two pairs with a common number are in one class. From $\{1,2\}$ one gets by $\{2,3\}$ to $\{3,4\}$, and in the same way from each pair to each other one. So there is only one class. If the two pairs have no number in common, let them be $\{1,2\}$ and $\{3,4\}$. The permutation that exchanges $4$ and $5$ shows that $\{1,2\}$ and $\{3,5\}$ are in one class too. So $\{3,4\}$ and $\{3,5\}$ are in one class, and they have a number in common. Again there is only one class. So no $h$ takes more than one and fewer than ten values.

Solve $r^5 - r - 1 = 0$ and call a solution $r_1$. The other roots satisfy an equation of degree $4$ with coefficients in $\mathbb{Q}(r_1)$: divide $r^5 - r - 1$ by $r - r_1$. For each solution $r_j$ of it $r_1 + r_j$ is a root of the polynomial of degree $10$.
:::

The number $r_1$ is not in the field that $r_1 + r_2$ generates, for the exchange of $r_1$ and $r_2$ leaves the sum unchanged, but not $r_1$. So the field of one root is too narrow a view, and *a partition of its own roots tells only which helpers an equation has at home.*

:::found
- The roots of one equation are places too
- To split an equation by a helper $y = h(x)$ is to find roots that look alike to a smaller field
- If the symmetries can exchange the roots at will, no such helper splits the equation
- Where no $h(x)$ splits an equation, a helper that is not made of $x$ sometimes does
:::

# Too few places, too many places
@ When does the picture deceive?

Everything so far needed two things: enough places, and not infinitely many of them.

*Too few.* The field $\mathbb{Q}(\sqrt[3]2)$ has only one automorphism, since it contains only one cube root of $2$. All its numbers have a picture with one place, and every such picture is constant. So that a picture is constant no longer says that the number is rational. The remedy was to go to a larger field. There the three roots are three places.

:::try nowhere
Let $K = \mathbb{F}_p(t)$ be the field of all fractions in $t$ modulo $p$, and let $a$ be a root of $x^p - t$. Show that no larger field helps here: in each field that contains $K$ there is at most one root of $x^p - t$. What does the picture of $a$ on the roots look like?
+++ A hint
If $a^p = t$, factor $x^p - a^p$.
+++ Ours
If $a^p = t$, then $x^p - t = x^p - a^p = (x - a)^p$, since modulo $p$ the binomial coefficients $\binom pi$ with $0 < i < p$ are $0$. So $a$ is the only root. The picture has a single place.

And yet $a$ has the degree $p$ over $K$. A factor of $x^p - t$ over $K$ with leading coefficient $1$ is $(x - a)^k$. For $0 < k < p$ its coefficient $-ka$ in front of $x^{k-1}$ would be in $K$, and so would $a$. But $a = \frac uv$ with polynomials $u$ and $v$ in $t$ gives $u^p = tv^p$, and the degree is divisible by $p$ on the left and not on the right.
:::

Here a number can show one and the same value on all sides, as the numbers of $K$ do, and still not be in $K$. How much is lost in this way, and what one can use in place of the missing places, is a story about [derivatives](Q:separable).

*Too many.* Let the places now be all points of an interval, and let the pictures be continuous functions with real values. A world is what it was. Does it still contain everything that its look-alikes allow?

No. The polynomials in $x$ form a world on the interval from $0$ to $1$. No two points look alike in it. But $\sqrt x$ is no polynomial. The old proof multiplied one factor for each of the other places, and there are infinitely many now.

It helps to allow one more step. Call a world *closed* if it also contains each function that can be approximated by functions of the world with an error that is, at all places at once, as small as one likes.

:::piece limit
:::

*The thin curve is calculated from the one function $\cos x$, on the interval from $0$ to $2\pi$.* It is a polynomial in $\cos x$, and the number $n$ says how high the powers may be. The broad curve is the goal. Choose one and let $n$ grow. Which goals can be reached, and which one stays away?

:::try cosine
Which points of the interval from $0$ to $2\pi$ look alike to $\cos x$? Show that the smallest closed world that contains $\cos x$ consists of *all* continuous functions $f$ with $f(2\pi - x) = f(x)$. You may use that each continuous function on an interval from $-1$ to $1$ [can be approximated by polynomials](A:ana.integral.weierstrass).
+++ A hint
Write $f(x) = F(\cos x)$.
+++ Ours
$\cos x = \cos y$ for $x, y$ between $0$ and $2\pi$ exactly if $y = x$ or $y = 2\pi - x$. All functions of the world have $f(2\pi - x) = f(x)$, and limits do too.

Let $f$ be continuous with $f(2\pi - x) = f(x)$. For $u$ between $-1$ and $1$ let $F(u) = f(\arccos u)$. This is continuous. For $x \le \pi$ we have $\arccos(\cos x) = x$, so $F(\cos x) = f(x)$, and for $x > \pi$ it follows with $2\pi - x$. For $\varepsilon > 0$ there is a polynomial $P$ with $|F(u) - P(u)| \le \varepsilon$ for all $u$. So $|f(x) - P(\cos x)| \le \varepsilon$ for all $x$. And $P(\cos x)$ is calculated from $\cos x$ and constants.
:::

This is no accident. For every compact space of places and continuous real pictures it holds that a closed world contains every continuous function that shows equal numbers at look-alike places. If no two places look alike, this is [the theorem of Stone and Weierstrass](A:top.compact.stone-weierstrass). Otherwise one makes a single point out of each class. A set of classes counts as open if the points in these classes form an open set. The new space is compact, since it is the image of a compact space under a continuous map. The functions of the world become continuous functions on it, and they separate its points. So one can use the theorem there. The errors remain the same when one goes back. *Finitely many places, such as the five lamps, are the simplest case.*

With complex numbers something is missing. Let the places be the points of the unit circle and the pictures continuous functions with complex values. The function $z$ separates all points.

:::try circle
Show that $\overline z$ cannot be approximated on the unit circle by polynomials in $z$ with an error smaller than $1$ everywhere.
+++ A hint
Compare the mean over the circle of $z \cdot \overline z$ with that of $z \cdot P(z)$.
+++ Ours
The mean of $z^k$ over the circle is $\frac1{2\pi}\int_0^{2\pi} e^{ikx}\,dx = 0$ for $k \ge 1$. So the mean of $z\,P(z)$ is $0$ for each polynomial $P$. But $z\overline z = 1$ has the mean $1$. So the mean of $z(\overline z - P(z))$ is $1$. If $|\overline z - P(z)| < 1$ held everywhere, then the largest value of $|z(\overline z - P(z))|$ on the circle would be a number smaller than $1$, and the mean would be smaller than $1$ in absolute value.
:::

So here a balance remains hidden that is not a likeness, although one may multiply. If the world contains with each function also the conjugate one, the theorem holds again. For finitely many places nobody needed this.

And infinite groups of symmetries? In an infinite Galois extension every field in between still comes back, and [a subgroup comes back enlarged to its closure](A:fld.infinite-galois.krull). [This can be a larger group](A:fld.infinite-galois.false-index). So one has to say which subgroups are closed, just as here one had to say which worlds are.

## Your own choice

:::try rhythms
**Two rhythms.** On a clock with $n$ hours let $p$ be a picture that comes back after $a$ steps and not before, and $q$ one that comes back after $b$ steps and not before. Let $W$ be the smallest world that contains $p$, $q$ and all their shifts. When does $W$ contain all pictures on the clock?
+++ A hint
When do two hours look alike to both?
+++ Ours
$a$ and $b$ divide $n$. The hours $x$ and $y$ look alike in all shifts of $p$ exactly if $a$ divides $y - x$, and in all shifts of $q$ exactly if $b$ divides it. So they look alike in $W$ exactly if the least common multiple $v$ of $a$ and $b$ divides $y - x$. As $v$ divides $n$, $W$ contains all pictures exactly if $v = n$. On the clock with $12$ hours the chords $\{0,4,8\}$ and $\{0,3,6,9\}$ together are enough: they have only the $0$ in common.
:::

:::try sums
**A sum of roots.** Use that $\sqrt2$, $\sqrt3$, $\sqrt5$ and $\sqrt7$ generate a field with all $16$ sign changes as symmetries over $\mathbb{Q}$. Show that $\sqrt7$ is a polynomial in $a = \sqrt2 + \sqrt3 + \sqrt5 + \sqrt7$ with rational coefficients.
+++ A hint
How many different values does $a$ have?
+++ Another hint
If two of them were equal, what would remain of the difference?
+++ Ours
Suppose that $a$ has the same value for two different choices of signs. The difference is $2\,(\pm\sqrt{q_1} \pm \dots)$, with those $q$ among $2, 3, 5, 7$ at which the choices differ, and it is $0$. So $\pm\sqrt{q_1} \pm \dots \pm \sqrt{q_k} = 0$ with $k \ge 1$. Apply the symmetry that only changes the sign of $\sqrt{q_1}$, and subtract: $2\sqrt{q_1} = 0$. This is false. So $a$ has $16$ different values, no two places look alike for $\mathbb{Q}(a)$, and $\mathbb{Q}(a)$ is the whole field. It contains $\sqrt7$, and the elements of $\mathbb{Q}(a)$ are the polynomials in $a$ with rational coefficients.
:::

:::try odd
**An odd group.** Let $L$ be a field of complex numbers, and let $G$ be a finite group of automorphisms of $L$ that leaves exactly the rational numbers unchanged. Suppose that $|G|$ is odd. Show that $L$ contains only real numbers. Conclude that an irreducible polynomial of degree $3$ over $\mathbb{Q}$ with only one real root has a field of roots of degree $6$.
+++ A hint
Is conjugation an element of $G$?
+++ Another hint
Every number in $L$ has a minimal polynomial over $\mathbb{Q}$ that has all its roots in $L$.
+++ Ours
For $a$ in $L$ let $v_1, \dots, v_m$ be the different values $\sigma(a)$. As before the polynomial with these roots has rational coefficients. Conjugation leaves its coefficients unchanged and so permutes its roots. So $\overline a$ is in $L$. Conjugation is an automorphism of $L$ that leaves $\mathbb{Q}$ unchanged.

It belongs to $G$: if it did not, then $G$ and conjugation together would generate a group $G'$ of automorphisms. It is finite, since $L = \mathbb{Q}(a)$ for some $a$ and an automorphism is determined by the root to which it carries $a$. It would have more than $|G|$ elements and leave the same numbers unchanged. But the degree of $L$ over $\mathbb{Q}$ is $|G|$ and $|G'|$.

Conjugation done twice is the identity. If it were not the identity on $L$, $|G|$ would be even. So it is the identity, and all numbers in $L$ are real.

For the polynomial of degree $3$ let $L$ be generated by its roots. The degree is $3$ or $6$, since the symmetries are permutations of three roots, and for any two roots there is one that carries the first to the second. As $L$ contains a number that is not real, it is not $3$.
:::

:::try counting
**Counting classes without looking.** Let $W$ be a world in the pictures on finitely many places. You cannot see the places, but you can calculate in $W$. How can you find the number of classes from the solutions of $e \cdot e = e$ in $W$? Use this for the following: let $h$ be a polynomial of degree $n$ over a field $K$ with $n$ different roots $r_1, \dots, r_n$ in $K$. How many solutions does $e^2 = e$ have among the remainders of polynomials modulo $h$?
+++ A hint
Which numbers satisfy $e^2 = e$?
+++ Ours
In a field only $0$ and $1$ satisfy it. So $e$ is a picture with zeros and ones that is constant on the classes. If there are $k$ classes, there are $2^k$ of these. So $k$ is known when one has counted the solutions.

A polynomial modulo $h$ corresponds to its picture on the roots of $h$: two polynomials have equal values at all $r_i$ exactly if $h$ divides their difference. Every picture occurs, since for given values there is a polynomial of degree smaller than $n$. So there are $n$ classes and $2^n$ solutions.
:::

## Which groups occur?

The theorem begins with a group of symmetries and finds the fields. Turn the question round: given a finite group, is there a field with this group of symmetries in which only the rational numbers stay unchanged? For groups in which $\sigma\tau = \tau\sigma$ always holds [the answer is yes](A:fld.galois.abelian-inverse), and Igor Shafarevich [showed it for all solvable groups](https://en.wikipedia.org/wiki/Inverse_Galois_problem). Of the $26$ sporadic simple groups one resisted for decades: the group $M_{23}$ of Mathieu, which permutes $23$ things. In August 2026 Xiaoyu Huang, Blake Jackson, Kyu-Hwan Lee, Bjorn Poonen, Rachel Pries and Shaowu Zhang [announced a polynomial of degree 23](https://arxiv.org/abs/2608.08538) with rational coefficients that has this group. How such a group is recognised is told in [The closed box](Q:group-of-equation). Whether every finite group occurs is not known.

:::answer 3
**What can one find out when some things look alike?** Give an answer that fits the lamps, the chords, the numbers and the functions on an interval. Then say what is different each time.
:::

:::ours
**Our answer.** Everything, except what would tell the look-alikes apart. This is always true if one may add and multiply, if constants are free, and if there are only finitely many places. Whoever may only add can meet other obstacles.

What may look alike depends on who moves the places. If nobody does, every partition is possible. If a group moves them and the world contains every shifted picture too, likeness spreads. If the places are the elements of a finite group itself, moved from the left, only the classes $\sigma H$ of its subgroups remain.

Let $G$ be a finite group of automorphisms of a field $L$, and $K$ the field that it leaves unchanged. The picture of a number $a$ in $L$ shows all $\sigma(a)$ with $\sigma$ in $G$. If $G$ has more than one element, it is not a free picture, for the number at the identity determines all the others. But let $M$ be a field between $K$ and $L$. With numbers from $L$ as constants the pictures of the numbers in $M$ become a full world, and its dimension is $[M:K]$. So $M$ is known when one knows its look-alikes, and each subgroup of $G$ belongs to one such field. For an irreducible polynomial $f$ of degree $n$ over $K$ with $n$ different roots and a root $a$ it means: there is a polynomial $h$ over $K$ such that the degree of $h(a)$ over $K$ lies strictly between $1$ and $n$, exactly if the symmetries over $K$ respect a partition of the roots into classes that are neither single roots nor everything.

If the places form a compact space and the pictures are continuous functions with real values, a world that also contains its uniform limits has every continuous function that is constant on its classes. With complex values one also allows conjugates. If there are too few places, as for the $p$th root of $t$ modulo $p$, then the pictures no longer show everything that is there.
:::
