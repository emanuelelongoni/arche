title: The closed box
question: How does one get to know a group that nobody can see?
design: group-of-equation
needs: permutations, groups and subgroups, polynomials and their division with remainder; irreducible polynomials over the rational numbers; remainders modulo a prime number, and that a field can be enlarged until a given polynomial has all its roots; from calculus, that a polynomial with values of different signs has a real zero between them, and that its derivative has a zero between two real zeros
colour: #8a4513
form: chapters

# The button
@ When have you seen everything?

Four cups stand in a row, on the places $1, 2, 3, 4$. Next to them is a closed box with a button. When you press it, a hand comes out and moves the cups about. Then it puts them back as they were, and you may press again.

Inside the box is a list of **shuffles**. A shuffle says for every place to which place its cup goes. The box follows two rules. If two shuffles are on its list, then the one that does the first and then the second is on the list too. And at each press every shuffle on the list has the same chance, whatever came before.

:::piece box
:::

*Press, and keep account. When you believe that you have seen the whole list, say so, and the box is opened.* There are several boxes.

:::answer 0
**How does one get to know a group that nobody can see?** Four cups can be shuffled in $24$ ways. After how many presses would you dare to say that you have seen the list? What would make you sure?
:::

## What one need not see

Say that you have pressed twice. The first time the cups went round: $1 \to 2 \to 3 \to 4 \to 1$. The second time only two of them changed places, those at $1$ and at $3$.

:::try closed
Which other shuffles must be on the list, although you have not seen them? How long is the list at least?
+++ A hint
Do the first shuffle several times. Then do it after the second one.
+++ Another hint
Think of the four places as the corners of a square, in the order $1, 2, 3, 4$. What are the two shuffles in this picture?
+++ Ours
In the square the first shuffle is a quarter turn $r$, and the second one a reflection $s$ in the diagonal through $2$ and $4$. One after the other gives $r$, $r^2$, $r^3$, and $r^4$, which moves nothing. And with $s$ one gets $s$, $rs$, $r^2s$, $r^3s$. These are eight different shuffles, all symmetries of the square. Doing two symmetries of the square gives one again, and the square has only eight. So nothing more *must* be there. The list has at least eight entries.
:::

So one press can tell about more than one shuffle. We write $H$ for the set of all shuffles that one gets from those seen so far by doing them one after the other, in any order and as often as one likes. The shuffle that moves nothing always belongs to it, also before the first press, when there is nothing else in it. If one repeats any shuffle often enough, everything is back in place. So $H$ contains with each shuffle also the one that undoes it. So $H$ is a [group](A:grp.foundations.finite-subgroup-test), and so is the whole list $G$.

## It is never nearly everything

Now comes the reason why pressing works so well. Suppose that you have found $H$, and that the list $G$ is longer. How much longer?

:::try double
Show that $G$ is then at least twice as long as $H$.
+++ A hint
Let $g$ be a shuffle in $G$ that is not in $H$. Do first a shuffle $h$ from $H$ and then $g$. Can the result lie in $H$?
+++ Ours
Let $g$ be in $G$ and not in $H$. For each $h$ in $H$ let $gh$ be the shuffle that does first $h$ and then $g$. It lies in $G$. If it were in $H$, we could do first the shuffle that undoes $h$ and then $gh$. This also lies in $H$, but it is $g$. So no $gh$ lies in $H$. And different $h$ give different $gh$, since one can undo $g$. So outside $H$ there are at least as many shuffles as in $H$.
:::

So it cannot happen that $H$ contains all entries of the list but a few. As long as something is missing in $H$, *at least half* is missing. So each press has at least the chance $\frac12$ to show something new.

:::law As long as something is missing
Let $G$ be the list of the box and $H$ a group of shuffles in $G$ that is not all of $G$. Then the chance that the next $k$ presses all show elements of $H$ is at most $\frac1{2^k}$.
:::

:::try rule
You decide on a rule before you begin: *I stop as soon as ten presses in a row have shown nothing outside the group $H$ that I had before them.* Show that the chance to stop too early is smaller than $\frac1{1000}$, whatever is in the box and however many cups there are.
+++ A hint
While you press, $H$ becomes larger from time to time. Look at the groups through which it goes on its way to $G$, but begin at the end. Which share of $G$ can the last one have that is not yet all of $G$? And the one before it?
+++ Another hint
If $H$ is the share $q$ of $G$, then ten presses all stay in $H$ with the chance $q^{10}$.
+++ Ours
If the box contains only the shuffle that moves nothing, then $H = G$ from the beginning, and one cannot stop too early. Now let $G$ have more than one element. Think of somebody who goes on pressing for ever, and let $H_0, H_1, \dots, H_r$ be the different groups through which they go before they have all of $G$. Each one is at least twice as large as the one before it, and $G$ is at least twice as large as $H_r$. So $H_r$ is at most the share $\frac12$ of $G$, the group before it at most $\frac14$, the one before that at most $\frac18$, and so on.

To stop too early means that right after one of these groups has been reached ten presses stay in it. Take one group $J$ with the share $q$. The ten presses after the moment at which $J$ is reached do not depend on what came before. So the chance that $J$ is reached and that then ten presses stay in it is $q^{10}$ times the chance that $J$ is reached. The chance to stop too early is at most the sum of these products over all groups $J$ in $G$ that are not all of $G$.

This sum is an average: on each way that $H$ can take add up the numbers $q^{10}$ of the groups on this way, and then take the average over all ways, each with its chance. On every single way the sum is at most
$$\Bigl(\frac12\Bigr)^{10} + \Bigl(\frac14\Bigr)^{10} + \Bigl(\frac18\Bigr)^{10} + \dots = \frac1{1023} .$$
So the average is at most $\frac1{1023}$ too, and the rule fails with a chance of at most $\frac1{1023}$.
:::

The number of cups does not occur in this. With a hundred cups there are more shuffles than atoms in the observable universe, and the rule is as good as with four. (It may take longer until ten presses in a row bring nothing new.)

:::answer 1
**How does one get to know a group that nobody can see?** You now have a rule that is almost never wrong. Is it a proof?
:::

# What the box leaves alone
@ How can one prove that nothing more will come?

Somebody has pressed a thousand times and has always seen one of the same eight shuffles. We believe that these eight are the whole list. But no number of presses *proves* it. A box with all $24$ shuffles can also show only these eight for a thousand presses, but the chance of this is $\left(\frac8{24}\right)^{1000} = 3^{-1000}$.

What would be a proof? Draw something on the table under the cups.

## Drawings

Draw arrows from places to other places, as many as you like. A shuffle moves the drawing along with the cups: an arrow from $i$ to $j$ becomes one from the new place of the cup $i$ to the new place of the cup $j$. The shuffle **keeps** the drawing if afterwards the drawing looks as before.

:::piece drawing
:::

*Press one place and then another to draw an arrow, and again to take it away. Which of the $24$ shuffles keep your drawing? Try to make a drawing that is kept by exactly eight of them, by exactly six, by exactly four, by exactly three.*

:::try keep
Show that the shuffles that keep a drawing form a group. Then find a drawing that is kept by a quarter turn of the square but not by its reflections.
+++ Ours
The shuffle that moves nothing keeps every drawing. If two shuffles leave the drawing as it is, so do both one after the other. For finitely many shuffles this is enough to have a group, as we have seen.

The quarter turn $1 \to 2 \to 3 \to 4 \to 1$ has to be a shuffle that keeps the drawing. Take the four arrows $1 \to 2$, $2 \to 3$, $3 \to 4$, $4 \to 1$. A reflection turns them round. And if a shuffle keeps the drawing and one knows where $1$ goes, then the arrows say where $2$, $3$ and $4$ go. So at most four shuffles keep it, and these are the four turns. Without the points of the arrows, that is, with arrows in both directions, all eight symmetries of the square keep it.
:::

Now we can prove something. Suppose that somebody who knows how the box is built tells us: *this box never destroys the drawing of the square.* Then the list has at most eight entries. Those that we have seen generate eight. So the list is known, without any doubt.

:::law Two bounds
What one has seen, together with everything that follows from it, is a group $H$ inside $G$. The shuffles that keep everything the box is known to keep form a group $K$ around $G$. If $H = K$, then $G$ is known.
:::

A press can make $H$ larger, and a new drawing can make $K$ smaller. Only at the two ends is one of them enough: if what one has seen generates all $n!$ shuffles, or if only the shuffle that moves nothing keeps the drawings. In between one needs both.

## Is there a drawing for every box?

:::try twelve
The *even* shuffles of four places are the twelve that one gets by moving three cups round, once or several times. Show that no drawing with arrows is kept by exactly these twelve. What about a drawing with arrows in several colours, where the colours have to be kept as well?
+++ A hint
Take any two places $i \ne j$ and any two others $k \ne l$. Is there an even shuffle that carries $i$ to $k$ and $j$ to $l$?
+++ Ours
For two different places $i, j$ and two different places $k, l$ there are exactly two shuffles with $i \to k$ and $j \to l$. They differ by an exchange of the two places that are left. So one of the two is even and the other one is not. So an even shuffle can carry each arrow to each other one.

If the twelve even shuffles keep a drawing with one arrow, then it contains all twelve arrows. And then all $24$ shuffles keep it. The same holds for each colour by itself. So drawings with arrows, coloured or not, never show the difference between $12$ and $24$.
:::

One has to draw something that shows more than two places at once. For example, one can write down *lists*. For four places take the twelve lists of all four places that arise from $1\,2\,3\,4$ by even shuffles, and move them as one moves drawings.

:::try list
Let $G$ be any group of shuffles of $n$ places. Find a collection of lists of the $n$ places that is kept by the shuffles in $G$ and by no others.
+++ A hint
Begin with the list $1\,2\,\dots\,n$, and let $G$ move it.
+++ Ours
Take all lists $\sigma(1)\,\sigma(2)\dots\sigma(n)$ with $\sigma$ in $G$. A shuffle $\tau$ carries this list to $\tau(\sigma(1)) \dots \tau(\sigma(n))$. If $\tau$ lies in $G$, this is again one of our lists, the one for $\tau\sigma$. If $\tau$ keeps the collection, then in particular it carries $1\,2\dots n$ to one of our lists. So there is a $\sigma$ in $G$ with $\tau(i) = \sigma(i)$ for all $i$, and $\tau$ lies in $G$.
:::

So there is always something that the box leaves alone and that proves that it can do no more. But this collection is no help. In order to write it down, one has to know $G$ already. The art is to find a small drawing.

## How many pictures?

If a shuffle does not keep a drawing, it makes another picture. Let us count how many different pictures one gets from one drawing by all shuffles.

:::try pictures
A drawing on $n$ places is kept by exactly $h$ shuffles. Show that all shuffles together make exactly $\frac{n!}h$ different pictures of it. How many does the square on four places have?
+++ A hint
When do two shuffles $\sigma$ and $\tau$ make the same picture?
+++ Ours
$\sigma$ and $\tau$ make the same picture exactly if "first $\tau$, then undo $\sigma$" keeps the drawing. So those that make the same picture as $\sigma$ are the shuffles that do first one of the $h$ that keep the drawing and then $\sigma$. These are $h$ different ones. So the $n!$ shuffles fall into heaps of $h$, one for each picture.

For the square this gives $\frac{24}8 = 3$. Which are they? A square on four places is given by its two diagonals, that is, by a division of the four places into two pairs. There are three such divisions.
:::

:::found
A press shows what is there, and with it all that follows. A drawing shows what cannot be there. The more shuffles keep a drawing, the fewer pictures it has.
:::

# Numbers without names
@ What can one know about numbers if nobody says which is which?

I think of two numbers. Their sum is $6$ and their product is $7$. I do not tell you which one is $a$ and which one is $b$.

You can tell me at once what $a^2 + b^2$ is: it is $6^2 - 2 \cdot 7 = 22$. You can also find $a^3 + b^3$. But when I ask for $a - b$, you hesitate. You can only say that it is one of two numbers, $\sqrt8$ or $-\sqrt8$, and you will never know which one, for you cannot know which number I call $a$.

It is the same with an equation such as
$$x^4 - 8x^2 + 4x + 7 = 0 .$$
It has four real roots. Nobody has given them names. The equation tells their sum, which is $0$, their product, which is $7$, and two other numbers. In general the coefficients of $(x - \alpha_1)(x - \alpha_2)\cdots(x - \alpha_n)$ are, up to the sign, the sum $s_1$ of all $\alpha_i$, the sum $s_2$ of the products of any two, and so on up to the product $s_n$ of all. These are the numbers that we know. The roots are the cups.

## What everybody knows

An expression in letters $x_1, \dots, x_n$ is *symmetric* if it does not change when the letters are permuted in any way. For $n = 2$ the expression $x_1^2 + x_2^2$ is symmetric, and $x_1 - x_2$ is not. For larger $n$ the sum of *all* squares is symmetric.

:::law What does not depend on the names
[Every symmetric polynomial](A:fld.equation.symmetric) $P(x_1, \dots, x_n)$ with whole coefficients is a polynomial in $s_1, \dots, s_n$ with whole coefficients.
:::

So if the coefficients of an equation $x^n + \dots = 0$ are whole numbers, then every such expression in its roots has a *whole number* as its value, and we can calculate it. If the coefficients are rational, the value is rational.

There is a proof that uses nothing but division with remainder. The idea is to treat one letter as if it alone had a name.

:::try last
We use the claim for $n - 1$ letters. Let $P$ be symmetric in $x_1, \dots, x_n$. Show that $P$ can be written as a polynomial in the single letter $x_n$ whose coefficients are polynomials in $s_1, \dots, s_n$. Then show that one needs only the powers $1, x_n, \dots, x_n^{n-1}$.
+++ A hint
Order $P$ by powers of $x_n$. What can be said of the coefficients, which contain only $x_1, \dots, x_{n-1}$?
+++ Another hint
Let $s_1', \dots, s_{n-1}'$ be the sums of products for the first $n - 1$ letters. Then $s_1' = s_1 - x_n$. And $s_2'$? For the last part: which equation has the root $x_n$?
+++ Ours
Write $P = \sum_j P_j\,x_n^j$, where $P_j$ contains only $x_1, \dots, x_{n-1}$. If one permutes these $n - 1$ letters, $P$ does not change, so no $P_j$ changes. So by the claim for $n - 1$ letters each $P_j$ is a polynomial in $s_1', \dots, s_{n-1}'$.

A product of $k$ of the letters contains $x_n$ or does not. So $s_k = s_k' + x_n s_{k-1}'$, with $s_0' = 1$. This gives $s_1' = s_1 - x_n$, then $s_2' = s_2 - x_ns_1'$, and so on. So all $s_k'$, and with them $P$, are polynomials in $x_n$ and $s_1, \dots, s_n$ with whole coefficients.

The letters are the roots of $f(T) = (T - x_1)\cdots(T - x_n) = T^n - s_1T^{n-1} + s_2T^{n-2} - \dots$. So $f(x_n) = 0$, and one can replace $x_n^n$ by $s_1x_n^{n-1} - s_2x_n^{n-2} + \dots$. This removes all powers from the $n$th on.
:::

So we have $P = c_0 + c_1x_n + \dots + c_{n-1}x_n^{n-1}$, and the $c_j$ are made of $s_1, \dots, s_n$. It remains to see that $x_n$ does not really occur.

:::try gone
Show that $c_1 = c_2 = \dots = c_{n-1} = 0$.
+++ A hint
Exchange $x_n$ with another letter $x_i$. What becomes of the two sides?
+++ Ours
$P$ does not change, and neither do the $c_j$, as they are made of symmetric expressions. So $P = c_0 + c_1x_i + \dots + c_{n-1}x_i^{n-1}$ for *every* $i$. So the polynomial
$$c_{n-1}T^{n-1} + \dots + c_1T + (c_0 - P)$$
in one new letter $T$ has the $n$ different roots $x_1, \dots, x_n$, but its degree is smaller than $n$. In a field, and here we may take fractions of polynomials, this is possible only if all its coefficients are $0$. So $P = c_0$. For $n = 1$ there is nothing to show, and so the claim holds for all $n$.
:::

The last step is worth remembering: *something that looks the same from every root does not depend on the root.*

## A list of answers

What if a polynomial $P$ in the letters, with rational coefficients, is not symmetric? If we permute the letters in $P$ in all ways, we get several polynomials $P_1, \dots, P_k$. These are the pictures of $P$. If their values at the roots are not all equal, we cannot say which of them is *the* value, as we have no names. But the product
$$(y - P_1)(y - P_2)\cdots(y - P_k)$$
is symmetric. So we know its coefficients. *We may not know the answer, but we know the list of the possible answers.*

:::try threelist
The roots of $x^3 - 4x + 1$ are $a, b, c$. What are the possible values of $a^2b + b^2c + c^2a$? First find how many pictures this expression has.
+++ A hint
A round of all three letters does not change the expression. Call it $A$, and let $B$ be what an exchange of two letters makes of it. Look for $A + B$ and $AB$.
+++ Another hint
$A + B = (a + b + c)(ab + bc + ca) - 3abc$. For the product you may use $AB = s_1^3s_3 + s_2^3 - 6s_1s_2s_3 + 9s_3^2$.
+++ Ours
Three of the six permutations keep the expression, so there are two pictures, $A$ and $B = ab^2 + bc^2 + ca^2$. Here $s_1 = 0$, $s_2 = -4$, $s_3 = -1$. So $A + B = 0 - 3 \cdot (-1) = 3$ and $AB = (-4)^3 + 9 = -55$. The two values are the roots of $y^2 - 3y - 55$, that is, $\frac{3 \pm \sqrt{229}}2$. Which one belongs to which way round, nobody can say.
:::

## Two parabolas

For four roots the most useful drawing is the square, or what is the same, a division into two pairs. It has three pictures. Here one can *see* them.

Put $y = x^2$. Then $x^4 - 8x^2 + 4x + 7 = 0$ becomes $y^2 - 8y + 4x + 7 = 0$. So the roots are found where two parabolas meet, an upright one and one that lies on its side. They meet in four points. Every curve
$$y^2 - 8y + 4x + 7 + t\,(x^2 - y) = 0$$
goes through the same four points, whatever the number $t$ is.

:::piece lines
:::

*Move $t$. For some values the curve falls apart into two straight lines. How many such values are there, and what does each pair of lines do with the four points?*

:::try cross
Two lines through the four points divide the points into two pairs. Let $a, b$ be the $x$-coordinates of the two points on one line, and $c, d$ those on the other. Show that the pair of lines belongs to $t = -(a + b)^2$.
+++ A hint
The line through $(a, a^2)$ and $(b, b^2)$ has the slope $a + b$. And $a + b + c + d = 0$.
+++ Ours
The line through $(a, a^2)$ and $(b, b^2)$ is $y = (a + b)x - ab$. The other one is $y = (c + d)x - cd$, and $c + d = -(a + b)$. So both together are the following equation, in which the terms with $xy$ cancel:
$$\bigl(y - (a + b)x + ab\bigr)\bigl(y + (a + b)x + cd\bigr) = 0 .$$
Here $x^2$ has the coefficient $-(a + b)^2$, and $y^2$ has the coefficient $1$. The curve for $t$ has the coefficients $t$ and $1$. If one replaces $y^2$ in the equation of the lines by $x^4$ and $y$ by $x^2$, one gets a polynomial with the leading coefficient $1$ and the roots $a, b, c, d$, so it is ours. So the equation of the lines differs from $y^2 - 8y + 4x + 7$ by a multiple of $x^2 - y$, and this multiple is $t = -(a + b)^2$.
:::

As $c + d = -(a + b)$, we have $t = (a + b)(c + d)$. This expression has three pictures, one for each division into two pairs. So their values are the roots of a cubic with known coefficients. One finds it from the coefficients of $x^4 - 8x^2 + 4x + 7$: they say $ab + cd + t = -8$, $abcd = 7$ and $(a + b)(ab - cd) = 4$. If one squares the last equation, one gets
$$16 = -t\,\bigl((ab + cd)^2 - 4abcd\bigr) = -t\,\bigl((8 + t)^2 - 28\bigr) ,$$
that is, $t^3 + 16t^2 + 36t + 16 = 0$. The three values are different: if $(a + b)^2 = (a + c)^2$, then $b = c$ or $a = d$. So they are all roots of this cubic, and
$$t^3 + 16t^2 + 36t + 16 = (t + 2)(t^2 + 14t + 8) .$$

One of the values is rational: $t = -2$. What do we learn from this? For $t = -2$ the curve is $(y - 3)^2 = 2(x - 1)^2$.

:::try solve
Find the four roots of $x^4 - 8x^2 + 4x + 7$.
+++ Ours
The two lines are $y - 3 = \sqrt2\,(x - 1)$ and $y - 3 = -\sqrt2\,(x - 1)$. With $y = x^2$ these are two quadratic equations,
$$x^2 - \sqrt2\,x - 3 + \sqrt2 = 0 \quad\text{and}\quad x^2 + \sqrt2\,x - 3 - \sqrt2 = 0 .$$
The roots are $\frac{\sqrt2 \pm \sqrt{14 - 4\sqrt2}}2$ and $\frac{-\sqrt2 \pm \sqrt{14 + 4\sqrt2}}2$, that is, about $2.151$, $-0.737$ and $1.510$, $-2.924$.
:::

But the rational value says more than this. The roots have no names, and yet *this* division into pairs can be recognised by everybody: it is the one with $(a + b)^2 = 2$. Whoever exchanges roots without being noticed must not destroy it. So there is a box here. What exactly does it contain?

:::read R:dev.fld.inverse-galois.resolvent.three-colours | What does a cubic know about an equation of degree four?
Here a cubic for the three divisions finds the group of every irreducible equation of degree four, except that sometimes one more question is needed.
:::

# One number that knows them all
@ What is in the box of an equation?

From now on let $f$ be a polynomial of degree $n$ with rational coefficients, leading coefficient $1$ and $n$ different complex roots $\alpha_1, \dots, \alpha_n$. So no root is a multiple one. We have now given names to the roots, but somebody may give them in another order.

An **equation between the roots** is $P(\alpha_1, \dots, \alpha_n) = 0$, where $P$ is a polynomial in $n$ letters with rational coefficients. Number the four roots above by size: $-2.924$, $-0.737$, $1.510$, $2.151$. Then $(\alpha_2 + \alpha_4)^2 - 2 = 0$ is an equation between them, and $(\alpha_1 + \alpha_4)^2 - 2 = 0$ is wrong.

A permutation $\sigma$ of $1, \dots, n$ is **unnoticed** if every equation between the roots stays true when each $\alpha_i$ is replaced by $\alpha_{\sigma(i)}$. *Every* one: this is a condition on infinitely many equations. The unnoticed permutations are the list $G$ in the box of $f$. If two are unnoticed, so are both one after the other. So $G$ is a group, the *Galois group* of $f$ over the rational numbers.

:::try eight
Show that the box of $x^4 - 8x^2 + 4x + 7$ contains at most eight permutations.
+++ Ours
Number the roots by size. Then $(\alpha_2 + \alpha_4)^2 = 2$. An unnoticed permutation $\sigma$ has to give $(\alpha_{\sigma(2)} + \alpha_{\sigma(4)})^2 = 2$. The three divisions into pairs have the three different values $2$ and $7 \pm \sqrt{41}$ for the square of the sum. So $\sigma$ carries the pair $\{2, 4\}$ to itself or to the other pair $\{1, 3\}$. So it keeps the division, and exactly eight permutations of four things do so.
:::

But how can one show that a permutation *is* unnoticed, if there are infinitely many equations to look at? One needs a single equation that contains all the others.

## Three formulas

Take the equation $x^3 - 3x + 1 = 0$, and let $V$ be a root of $y^3 - 9y - 9$. Then the three numbers
$$2 + V - \tfrac13V^2, \qquad 2 - \tfrac13V^2, \qquad -4 - V + \tfrac23V^2$$
are the roots of $x^3 - 3x + 1$. For call them $A$, $B$, $C$. If one multiplies out and replaces $V^3$ by $9V + 9$ each time, one finds $A + B + C = 0$, $AB + BC + CA = -3$ and $ABC = -1$. So $(x - A)(x - B)(x - C) = x^3 - 3x + 1$.

:::piece rows
:::

*Press one of the six numbers. It is put into the three formulas, and below you see what comes out. Three of the numbers are roots of $y^3 - 9y - 9$. What happens with the other three? Then choose another equation, for which the formulas are longer.*

Where does such a $V$ come from? It is a mixture $V = c_1\alpha_1 + \dots + c_n\alpha_n$ of the roots with whole numbers $c_i$. For the three formulas it is $V = \alpha_1 - \alpha_2$. If one permutes the roots, one gets the numbers
$$V_\pi = c_1\alpha_{\pi(1)} + \dots + c_n\alpha_{\pi(n)} .$$
[One can choose the $c_i$](A:fld.equation.galois-table) so that these $n!$ numbers are all different. (If one has found rational numbers $c_i$ of this kind, one multiplies all of them by a common denominator. Then all $V_\pi$ are multiplied by the same number, and they stay different.) Then $V$ knows not only the roots, but also their order.

:::try formula
Let the $n!$ numbers $V_\pi$ be different, and let $F(y)$ be the product of all $y - V_\pi$. Show that there are polynomials $h_1, \dots, h_n$ with rational coefficients such that
$$\alpha_{\pi(i)} = \frac{h_i(V_\pi)}{F'(V_\pi)}$$
for *every* permutation $\pi$. Here $F'$ is the derivative of $F$.
+++ A hint
Look for a polynomial $h_i$ that has the value $\alpha_{\pi(i)} \cdot F'(V_\pi)$ at $V_\pi$. The number $F'(V_\pi)$ is the product of all $V_\pi - V_\rho$ with $\rho \ne \pi$.
+++ Another hint
Add up, over all $\pi$, the root $\alpha_{\pi(i)}$ times the product of all $y - V_\rho$ with $\rho \ne \pi$. What happens to this sum if one permutes the roots?
+++ Ours
Let
$$h_i(y) = \sum_\pi \alpha_{\pi(i)}\prod_{\rho \ne \pi}(y - V_\rho) .$$
If one permutes the roots, the summands change places among themselves. So the coefficients of $h_i$ are symmetric in the roots, and therefore rational. The same is true for $F$.

Now put in $y = V_\pi$. In each summand except the one for $\pi$ a factor $0$ occurs. The one that remains is $\alpha_{\pi(i)}$ times the product of all $V_\pi - V_\rho$ with $\rho \ne \pi$. This product is $F'(V_\pi)$, and it is not $0$, because the $V_\rho$ are different. So $h_i(V_\pi) = \alpha_{\pi(i)}F'(V_\pi)$, and one may divide by $F'(V_\pi)$.
:::

So *one* number carries everything: put $V$ into $n$ fixed formulas, and the roots come out in order. But for $V$ one could just as well take any other of the $n!$ numbers $V_\pi$. Then the roots come out in the order $\pi$. (The three short formulas at the beginning cannot do this. They come from such fractions if one calculates with $y^3 = 9y + 9$. So they are right only for the roots of $y^3 - 9y - 9$.) Which of these orders are unnoticed?

## The factor decides

$F$ has rational coefficients. Let $m$ be the irreducible factor of $F$ with leading coefficient $1$ that has the root $V$.

:::law The table of Galois
The box of $f$ consists of exactly those permutations $\pi$ for which $V_\pi$ is a root of $m$. So it has as many elements as the degree of $m$ says.
:::

:::try table
Prove it. In one direction use that $m(V) = 0$ is itself an equation between the roots. In the other direction use that an irreducible polynomial divides every polynomial with which it has a root in common.
+++ A hint
Let $P(\alpha_1, \dots, \alpha_n) = 0$. Put $\alpha_i = \frac{h_i(V)}{F'(V)}$ and multiply by a power of $F'(V)$. This is a polynomial in $V$.
+++ Ours
*Let $\pi$ be unnoticed.* $m(c_1\alpha_1 + \dots + c_n\alpha_n) = 0$ is an equation between the roots. So it stays true after the replacement, and this says $m(V_\pi) = 0$.

*Let $m(V_\pi) = 0$.* Let $P(\alpha_1, \dots, \alpha_n) = 0$ be an equation between the roots, and let $k \ge 0$ be a whole number such that no term in $P$ has a degree larger than $k$. Then
$$Q(y) = F'(y)^k \cdot P\Bigl(\frac{h_1(y)}{F'(y)}, \dots, \frac{h_n(y)}{F'(y)}\Bigr)$$
is a polynomial with rational coefficients, and $Q(V) = 0$. So [$m$ divides $Q$](A:fld.extensions.minimal-polynomial). So $Q(V_\pi) = 0$ too. As $F'(V_\pi) \ne 0$, this says $P(\alpha_{\pi(1)}, \dots, \alpha_{\pi(n)}) = 0$. This holds for every equation, and so $\pi$ is unnoticed.
:::

This is the group as [Évariste Galois described it](https://fr.wikisource.org/wiki/%C5%92uvres_math%C3%A9matiques/7) in a memoir that was refused in 1831 and printed in 1846. He writes a table. Each row belongs to one root of the irreducible equation for $V$, and in it stand the $n$ formulas for the roots. Our formula for the roots is different, but the table is his.

For $x^3 - 3x + 1$ and $V = \alpha_1 - \alpha_2$ we have $F = (y^3 - 9y - 9)(y^3 - 9y + 9)$. For let $V$ be any of the three roots of $y^3 - 9y - 9$. The three formulas give the three roots of $x^3 - 3x + 1$, and the first one minus the second one is $V$. So each root of $y^3 - 9y - 9$ is a difference of two roots, and the roots of $y^3 - 9y + 9$ are the differences in the other order. These are all six. Modulo $2$ both cubics are $y^3 + y + 1$, which has no root there. So both are irreducible modulo $2$, and then over the rational numbers too. So $m$ has degree $3$, and the box contains only three of the six permutations.

The last step will be used again. Let $g$ have whole coefficients and leading coefficient $1$, and let it be a product of two polynomials of smaller degree with rational coefficients. Then it is also a product of two such polynomials with *whole* coefficients and leading coefficient $1$. For one can write $g = c \cdot g_1g_2$ with a rational number $c$, where the coefficients of $g_1$ are whole and have no common divisor other than $\pm1$, and those of $g_2$ too. By [the lemma of Gauss](A:ring.content.gauss) the coefficients of $g_1g_2$ have none either. So $c = \pm1$, and the leading coefficients of $g_1$ and $g_2$ are $\pm1$. Such a product stays one of the same degrees modulo every prime. So let $g$ have positive degree. If $g$ is irreducible modulo one prime, or if it is not a product of two polynomials of smaller degree with whole coefficients, then it is irreducible over the rational numbers.

:::try same
Take another numbering of the roots as the first one, so that another number $V_\rho$ is called $V$. Then $m$ may be another factor of $F$. Show that all irreducible factors of $F$ have the same degree.
+++ Ours
The box has as many elements as the degree of the factor that belongs to the chosen numbering. If one numbers the roots in another way, the permutations in the box are written in another way, but their number stays the same, since what is noticed does not depend on how we number. Each factor belongs to some numbering. So all of them have the same degree.
:::

## Known, and left alone

Now we can say exactly what a drawing on the roots is. Let $P$ be a polynomial in $n$ letters with rational coefficients. If one puts in the roots, it has a value. It is *known* if this value is rational.

:::law What is known and what is left alone
The value $P(\alpha_1, \dots, \alpha_n)$ is rational exactly if no permutation in the box changes this value.
:::

:::try known
Prove this. One direction is a single line. In the other one let $P(\alpha_1, \dots, \alpha_n) = v$, and suppose that $P(\alpha_{\pi(1)}, \dots, \alpha_{\pi(n)}) = v$ for all $\pi$ in the box. Look at the average of these values.
+++ A hint
Write the value for $\pi$ as a fraction in $V_\pi$. The $V_\pi$ are the roots of $m$.
+++ Ours
If $v$ is rational, then $P - v = 0$ is an equation between the roots. So it stays true under the box, and this says that the value stays the same.

Conversely, let the value be $v$ for all $\pi$ in the box. By the formulas $P(\alpha_{\pi(1)}, \dots) = R(V_\pi)$, where $R$ is a quotient of two polynomials with rational coefficients. The average of the numbers $R(V_\pi)$, over all $\pi$ in the box, is $v$. But the $V_\pi$ with $\pi$ in the box are *all* roots of $m$. So the sum of the $R(V_\pi)$ is a symmetric expression in the roots of $m$, a quotient of two symmetric polynomials if one writes it with the product of all denominators. So it is rational, and so is $v$.
:::

Again: what looks the same from every root does not depend on the root. Everything that follows is made of these two laws.

:::try orbits
Let $f = f_1f_2\cdots f_r$ be the irreducible factors of $f$ over the rational numbers. Show that some permutation in the box carries the root $\alpha_i$ to $\alpha_j$ exactly if both are roots of the same factor.
+++ A hint
Let $B$ be the set of all roots to which the box can carry $\alpha_i$. Look at the product of $x - \beta$ over all $\beta$ in $B$.
+++ Ours
If $f_1(\alpha_i) = 0$, this is an equation between the roots. So the box carries $\alpha_i$ only to roots of $f_1$.

Conversely, the box permutes the roots in $B$ among themselves. So it does not change the coefficients of $\prod_{\beta \in B}(x - \beta)$. So they are rational. This polynomial has the root $\alpha_i$, so it is divisible by the irreducible factor $f_1$ of $\alpha_i$. So all roots of $f_1$ lie in $B$.
:::

:::answer 2
**How does one get to know a group that nobody can see?** You know what is in the box of an equation, and what a drawing is there. What would you do now with $x^5 - 4x + 2 = 0$? The polynomial $F$ has degree $120$.
:::

:::read R:dev.fld.equation.galois-table.six-orders | What is the group of an equation, if one has neither fields nor maps between them?
The same table for the cube roots of $2$, and what changes in it if one allows more numbers as coefficients.
:::

# Clocks
@ Is there a button?

For an equation we now have drawings: expressions whose value is rational. They bound the box from above. Do we also know a shuffle in it?

One of them everybody has in hand.

:::try mirror
Show that the exchange of $i$ and $-i$ in the complex numbers gives an unnoticed permutation of the roots of every $f$. What does it do with the roots of $x^5 - 4x + 2$? Conclude that the box of this equation contains all $120$ shuffles. You may use that the polynomial is irreducible, [by the criterion of Eisenstein](A:ring.reduction.eisenstein) for the prime $2$ and [the lemma of Gauss](A:ring.content.gauss).
+++ A hint
How many real roots does $x^5 - 4x + 2$ have? The derivative is $5x^4 - 4$.
+++ Another hint
Since the box carries each root to each other one, $5$ divides the number of its elements. [So it contains an element of order $5$](A:grp.actions.cauchy).
+++ Ours
If one replaces $i$ by $-i$ in all numbers of a true equation made of sums and products, it stays true, and rational numbers do not change. So with $P(\alpha_1, \dots, \alpha_n) = 0$ also $P(\overline{\alpha_1}, \dots, \overline{\alpha_n}) = 0$. With coefficients that are rational the conjugate of a root is a root. So this is a permutation of the roots, and it is unnoticed.

The polynomial has the values $-22, 2, -1, 26$ at $-2, 0, 1, 2$, so it has a real root between $-2$ and $0$, one between $0$ and $1$ and one between $1$ and $2$. Between two real roots the derivative has a zero. With four real roots it would have three, but it has only two. So there are exactly three. So two roots are not real, and the permutation exchanges these two and leaves three alone.

The shuffles in the box that keep $\alpha_1$ are as many as those that carry $\alpha_1$ to any other given root. So $5$ divides the number of elements, and there is an element of order $5$. This is a round of all five roots. [A round of five and an exchange generate everything](R:dev.grp.permutations.transposition-graph.five-chairs), because $5$ is a prime number: some repetition of the round carries one of the two exchanged roots to the other, and in the order of that round they are neighbours.
:::

But the mirror is a button that always shows the same shuffle. For $x^4 - 8x^2 + 4x + 7$ all roots are real, and it shows nothing at all. We need a better one.

Take a prime number $p$ and calculate with the remainders modulo $p$, as on a clock with $p$ hours. The polynomial $x^5 - 4x + 2$ is irreducible over the rational numbers. On the clock with $7$ hours it falls apart:
$$x^5 - 4x + 2 = (x^2 + 4x + 6)(x^3 + 3x^2 + 3x + 5) \pmod 7 .$$

Two and three. This is what a shuffle of five cups looks like that moves two of them round and the other three round. Is it more than a likeness?

:::piece clock
:::

*Choose an equation, and press the button for the next prime. You see the degrees of the irreducible factors. Guess the size of the box from what you see and what you do not see.* Primes for which two roots fall together are left out.

## Why it is a button

The roots of $x^5 - 4x + 2$ are complex numbers, and a number such as $1.24\dots$ has no remainder modulo $7$. But modulo $7$ the polynomial has roots too, in a larger field in which $1 + 1 + \dots + 1 = 0$ with seven summands. There one can do something that is impossible with complex numbers. In such a field
$$(a + b)^p = a^p + b^p ,$$
since [all the terms in between are multiples of $p$](A:ring.characteristic.additive-power). And $c^p = c$ for each remainder $c$, since $c = 1 + 1 + \dots + 1$. So if $a$ is a root of a polynomial with coefficients modulo $p$, then $a^p$ is again a root of it. *The $p$th power shuffles the roots modulo $p$.*

It remains to carry this shuffle over to the complex roots. Again we want one number that knows them all, $V = c_1\alpha_1 + \dots + c_n\alpha_n$. But on a clock with few hours two of the whole numbers $c_i$ may become equal, and then $V$ no longer knows the order. The way out is not to choose the $c_i$ at all. We take *letters* $u_1, \dots, u_n$ and
$$V_\pi = u_1\alpha_{\pi(1)} + \dots + u_n\alpha_{\pi(n)} .$$
On every clock the letters stay what they are.

Let $f$ have whole coefficients and leading coefficient $1$, and let $G$ be its box. Let $F$ be the product of all $y - V_\pi$, and let $m$ be the product of only those with $\pi$ in $G$. Both are polynomials in $y$ and the letters $u_i$.

:::try letters
Show: (a) the coefficients of $m$ are whole numbers. (b) $F$ is a product $m \cdot k$, where $k$ also has whole coefficients. (c) If one permutes the letters $u_1, \dots, u_n$ by a shuffle in $G$, then $m$ does not change.
+++ A hint
For (a): a coefficient of $m$ is an expression in the roots with whole coefficients. What does the box do with it? And which equation does such a value satisfy?
+++ Another hint
A rational number that satisfies an equation $y^k + \dots = 0$ with whole coefficients is whole. For (c) write down what becomes of $V_\pi$ if each $u_i$ is replaced by $u_{\tau(i)}$.
+++ Ours
(a) A coefficient of $m$ is a value $P(\alpha_1, \dots, \alpha_n)$, where $P$ has whole coefficients. A shuffle $\tau$ in $G$ turns the factor for $\pi$ into the one for $\tau\pi$, so it only exchanges the factors of $m$. So the value stays the same, and it is rational. It is also a root of the product of all $y - P_j$ over the pictures of $P$, evaluated at the roots, and this polynomial has whole coefficients and the leading coefficient $1$. So the value [is whole](A:nt.approx.rational-root).

(b) $k$ is the product of the $y - V_\pi$ with $\pi$ not in $G$. The shuffles in $G$ exchange these factors too, so the same reason applies.

(c) If each $u_i$ is replaced by $u_{\tau(i)}$, then $V_\pi$ becomes $\sum_i u_{\tau(i)}\alpha_{\pi(i)}$. The letter $u_j$ now stands before $\alpha_{\pi(i)}$ with $\tau(i) = j$. So this is $V_{\pi\tau^{-1}}$. If $\pi$ runs through $G$, so does $\pi\tau^{-1}$. So the factors of $m$ only change places.
:::

Now let $p$ be a prime for which $f$ has no multiple root modulo $p$. All others divide the whole number $\Delta^2 \ne 0$, where $\Delta$ is the product of all differences $\alpha_i - \alpha_j$ with $i < j$. So only finitely many are left out. In a large field in which $p = 0$ let $a_1, \dots, a_n$ be the roots of $f$ modulo $p$. They are different. We do not know yet how to match them with the $\alpha_i$. Put
$$v_\pi = u_1a_{\pi(1)} + \dots + u_na_{\pi(n)} .$$
These are $n!$ different expressions in the letters.

The coefficients of $F$ are symmetric in the roots. So one calculates them from the coefficients of $f$ in the same way for the complex roots and on the clock. So modulo $p$ the polynomial $F$ is the product of all $y - v_\pi$. And $F = m \cdot k$ holds there too. Let us look at $m$ and $k$ as polynomials in $y$ alone. Their coefficients lie in a field, that of the fractions of polynomials in the $u_i$. Each of the $n!$ different $v_\pi$ is a root of $F$, so it is a root of $m$ or of $k$. But $m$ has as many roots as its degree says at most, and so has $k$, and the two degrees together are $n!$. So each of them has exactly so many. So modulo $p$ the polynomial $m$, which has the leading coefficient $1$, is the product of *some* of the $y - v_\pi$, as many as $G$ has elements. We give the $a_i$ their numbers in such a way that $y - v_1$ is one of them, where $v_1 = u_1a_1 + \dots + u_na_n$.

:::try match
Show that modulo $p$ the polynomial $m$ is the product of exactly those $y - v_\pi$ for which $\pi$ is in $G$.
+++ A hint
Use (c). It is a statement on polynomials with whole coefficients, so it holds on the clock too.
+++ Ours
On the clock $m$ does not change either if one permutes the letters by $\tau$ in $G$. This turns $v_\pi$ into $v_{\pi\tau^{-1}}$. So with $y - v_\pi$ also $y - v_{\pi\tau^{-1}}$ is a factor of $m$. As $y - v_1$ is a factor, all $y - v_{\tau^{-1}}$ with $\tau$ in $G$ are factors. These are as many as $G$ has elements, and $m$ has no more.
:::

So the numbers of the $a_i$ now fit those of the $\alpha_i$. The $p$th power shuffles the $a_i$: there is a permutation $\sigma$ with $a_i^p = a_{\sigma(i)}$ for all $i$. (Different elements have different $p$th powers here, since $a^p - b^p = (a - b)^p$.)

:::law A prime presses the button
Let $f$ have whole coefficients, leading coefficient $1$ and no multiple root modulo the prime $p$. Then this $\sigma$ lies in the box of $f$. If $f$ modulo $p$ is the product of irreducible polynomials of the degrees $n_1, \dots, n_r$, then $\sigma$ moves the $n$ roots in rounds of the lengths $n_1, \dots, n_r$.
:::

:::try button
Prove that $\sigma$ lies in the box.
+++ A hint
In a polynomial with coefficients in the large field replace every coefficient by its $p$th power, and leave $y$ and the letters $u_i$ as they are. This respects sums and products. What does it do with $m$? And with $y - v_1$?
+++ Ours
We replace every coefficient by its $p$th power. Because of $(a + b)^p = a^p + b^p$ and $(ab)^p = a^pb^p$, sums and products of polynomials go to sums and products. The coefficients of $m$ are remainders modulo $p$, so $m$ stays as it is. So a factor of $m$ goes to a factor of $m$. The factor $y - v_1 = y - \sum u_ia_i$ goes to $y - \sum u_ia_i^p = y - \sum u_ia_{\sigma(i)} = y - v_\sigma$. So $y - v_\sigma$ is a factor of $m$ on the clock. So $\sigma$ lies in $G$.
:::

:::try rounds
Prove the statement on the lengths of the rounds.
+++ A hint
Let $a$ be a root of the irreducible factor $g$ modulo $p$. Take the whole round $a, a^p, a^{p^2}, \dots$, and multiply all $x - b$ for $b$ in this round. What does the $p$th power do with the coefficients of this product? Which elements $c$ satisfy $c^p = c$?
+++ Ours
All elements of the round are roots of $g$, since the $p$th power carries roots of $g$ to roots of $g$. Let $q(x) = \prod(x - b)$ over the round. If one takes the $p$th power of all $b$, the factors only change places. So each coefficient $c$ of $q$ satisfies $c^p = c$. The polynomial $x^p - x$ has at most $p$ roots in a field, and the $p$ remainders are roots. So $c$ is a remainder modulo $p$. So $q$ is a polynomial on the clock with the root $a$, and the irreducible polynomial $g$ divides it. On the other hand all roots of $q$ are roots of $g$, and each is a simple root of $q$. So $q$ and $g$ are equal up to a constant factor. So the roots of $g$ are one round, and its length is the degree of $g$.
:::

So the button exists. But it has a cover over the display. It shows only the lengths of the rounds, and not *which* roots go round.

:::try enough
Now find the box of $x^4 - 8x^2 + 4x + 7$. We know that it contains at most eight shuffles. The clock with $3$ hours shows one round of length $4$, and the clock with $7$ hours shows $1 + 1 + 2$.
+++ Ours
The box contains a round of all four roots. With it come its repetitions, four shuffles in all. In a round of four and its repetitions no shuffle keeps exactly two places. But the clock with $7$ hours shows such a shuffle. So the box has more than four elements, and so at least twice as many. So it has at least eight. And it has at most eight, because $(\alpha_2 + \alpha_4)^2$ is rational and the other two divisions into pairs have other values. So these are the eight symmetries of a square, and the two diagonals join the roots of the two pairs.
:::

Here the two bounds have met, one from the button and one from a drawing, and the box is known without any doubt.

## What is seen in the long run

The box in the beginning gave every shuffle the same chance. Do the primes do this too?

One can press for a while and look. Among the primes below $550$ that are not left out, $x^3 - 3x + 1$ has three different factors for about a third of them, and for the others it does not factor. A theorem that goes back to Georg Frobenius says that in the long run each pattern of rounds appears as often as it is found in the box. We mean plain counting here: one takes the primes up to $X$ that are not left out, and the share of those that show the pattern comes as near as one likes to its share in the box if $X$ is large enough. In 1922 Nikolai Chebotarev [proved more](https://en.wikipedia.org/wiki/Chebotarev_density_theorem): this holds for each class of shuffles that become one another if one renames the roots *by a shuffle of the box itself*. For $x^3 - 3x + 1$ the two rounds of three have the same pattern, but they are two classes, and each has its third of the primes. The proof is long. [The library has it only for some equations](A:nt.frobenius.density), and there the primes are counted in another way, with weights. None of our proofs about a box uses these theorems. But they tell us what to expect.

:::try average
In a box $G$ with $n$ cups, how many cups stay where they are, on average over all shuffles in $G$? Show that the average is the number of *kinds* of places, where two places are of the same kind if some shuffle in $G$ carries one to the other.
+++ A hint
Count the pairs $(\sigma, i)$ with $\sigma(i) = i$ in two ways. How many $\sigma$ in $G$ keep a place $i$, if $i$ can be carried to exactly $b$ places?
+++ Ours
Let $i$ be a place that can be carried to exactly $b$ places. The shuffles that carry $i$ to a given one of these are as many as those that keep $i$: do one of the latter first. So $\frac{|G|}b$ shuffles keep $i$. All $b$ places of this kind together have $b \cdot \frac{|G|}b = |G|$ pairs $(\sigma, i)$. So each kind adds $|G|$ pairs, and the average number of places that a shuffle keeps is the number of kinds.
:::

For an equation this is a curious statement. The kinds of roots are the irreducible factors. So if one counts the roots of $f$ among the remainders modulo $p$, for one prime after the other, then by this theorem the average over the primes up to $X$ comes, for large $X$, as near as one likes to *the number of irreducible factors of $f$* over the rational numbers. An irreducible equation has one root per clock, on average, whatever its degree is.

:::read R:dev.fld.equation.prime-shows-element.two-discs | What does an equation modulo $2$ know about its complex roots?
Another proof for the button. One takes all numbers made of the roots and whole numbers by $+$, $-$ and $\cdot$, maps them to a field in which $p = 0$ and $f$ has all its roots, and asks how much two such maps can differ.
:::

# Six stars
@ Which question should one ask about five roots?

For equations of degree five there is a box between small and large that one wants to recognise. Put five places on a circle and draw the pentagon. Then draw the star, whose lines join every second place. Pentagon and star together contain all ten lines between five points. We call the pair a **double star** and do not ask which of the two figures is the pentagon.

:::piece stars
:::

*There are six double stars on five points. Exchange two places, and see which star becomes which. Find a shuffle that keeps the first one, and see what it does with the other five.*

:::try six
Show that there are exactly six double stars, and that each of them is kept by $20$ shuffles.
+++ A hint
How many closed ways through all five points are there, if neither the beginning nor the direction counts?
+++ Ours
A closed way through five points can begin anywhere and go in two directions. So there are $\frac{120}{10} = 12$ of them. The lines that a closed way does not use form again a closed way: number the points $0, 1, 2, 3, 4$ along the way, and the other lines join $0, 2, 4, 1, 3$ in this order. So the twelve ways form six pairs.

Every closed way is carried to every other one by some shuffle, so there are six pictures of one double star. So it is kept by $\frac{120}6 = 20$ shuffles.
:::

With the numbers $0, \dots, 4$ along the pentagon, taken modulo $5$, one can write the twenty shuffles down: $i \to ui + w$ with $u = 1, 2, 3, 4$ and any $w$. For $u = 1$ and $u = 4$ the pentagon stays a pentagon. For $u = 2$ and $u = 3$ it is exchanged with the star.

Something strange happens to the six stars. If one exchanges only two places, then *all six* of them move, in three exchanges. So here every shuffle of five things is a shuffle of six things as well, and no star stays where it is just because three of the places do.

## The question

Now we need an expression in the roots that behaves like a double star. Take for each point its square, times the product of its two neighbours in the pentagon, and also times the product of its two neighbours in the star. Add everything:
$$\Theta = \sum_{i = 0}^4 \bigl(x_i^2\,x_{i-1}x_{i+1} + x_i^2\,x_{i-2}x_{i+2}\bigr) .$$

The twenty shuffles that keep the double star keep $\Theta$. No others do: the terms with $x_i^2$ show the two pairs of neighbours of the place $i$. So if a shuffle keeps $\Theta$ and one knows where $0$ and $1$ go, then the pair at the new place of $1$ says where $2$ goes, and so on. So there are at most $5 \cdot 4 = 20$ of them. So $\Theta$ has six pictures, one for each double star. The product of the six $y - \Theta_j$ is symmetric. For equations of the form $x^5 + ax + b = 0$ nearly all $s_k$ are $0$, and something short comes out.

:::law The equation of the six stars
For the roots of $x^5 + ax + b$ the six values of $\Theta$ are the solutions of
$$(y + 2a)^4\,(y^2 + 16a^2) = 3125\,b^4\,(y + 3a) .$$
:::

This is a form of a calculation of Arthur Cayley. David Dummit [wrote it down for all equations of degree five](https://www.ams.org/journals/mcom/1991-57-195/S0025-5718-1991-1079014-X).

:::try sextic
Prove the law. The product $R(y)$ of the six $y - \Theta_j$ is a polynomial in $y$, $a$ and $b$ with whole coefficients. Find out which terms can occur in it, and then look at three equations whose roots you know well enough: $x^5 - x$, $x^5 - 1$ and $x^5 - 5x + 4$.
+++ A hint
If one multiplies all five roots by a number $q$, then $\Theta$ is multiplied by $q^4$. What happens to $a$ and $b$?
+++ Another hint
$x^5 - 5x + 4$ has the double root $1$. What does the exchange of two equal roots do with the six values? What follows for the polynomial $R$?
+++ Ours
*The terms.* If all roots are multiplied by $q$, then $\Theta$ and $a$ are multiplied by $q^4$ and $b$ by $q^5$, and $R(y)$, with $q^4y$ in the place of $y$, by $q^{24}$. So a term $y^ia^jb^k$ occurs only if $4i + 4j + 5k = 24$. So $k$ is $0$ or $4$, and
$$R = R_0(y, a) + b^4\,(Uy + Wa) ,$$
where each term of $R_0$ has the degree $6$ in $y$ and $a$.

*$x^5 - x$*, so $a = -1$ and $b = 0$. The roots are $0, 1, -1, i, -i$. One finds that $\Theta$ has the value $2$ for four double stars and the values $4i$ and $-4i$ for the other two. So $R = (y - 2)^4(y^2 + 16)$ here, and in general $R_0 = (y + 2a)^4(y^2 + 16a^2)$.

*$x^5 - 1$*, so $a = 0$ and $b = -1$. The roots are the powers of $\zeta$ with $\zeta^5 = 1$, $\zeta \ne 1$. One value is $0$, and the other five are $5, 5\zeta, \dots, 5\zeta^4$. So $R = y(y^5 - 3125)$, and $U = -3125$.

*$x^5 - 5x + 4$*, so $a = -5$ and $b = 4$. The root $1$ occurs twice. The exchange of these two changes no value. But it carries each double star to another one, in three exchanges. So the six values form three pairs of equal ones, and $R$ is the square of a polynomial $y^3 + ey^2 + gy + h$. We have
$$R = (y - 10)^4(y^2 + 400) + 256\,(-3125y - 5W) = y^6 - 40y^5 + 1000y^4 - 20000y^3 + \dots$$
If one compares the coefficients of $y^5$, $y^4$ and $y^3$ with those of the square, one gets $e = -20$, then $g = 300$ and $h = -4000$. So the constant term is $h^2 = 16000000$. On the other hand it is $4000000 - 1280W$. So $W = -9375 = 3 \cdot (-3125)$.
:::

:::try twenty
Show that $x^5 + 15x + 12$ is irreducible, and that its box has at most $20$ elements. (A solution is called *simple* if it is a root only once. At a simple solution the derivative of the difference of the two sides is not $0$.) Which double star does the box keep, and why?
+++ A hint
For the first part look at the prime $3$. For the second part try small whole numbers for $y$.
+++ Ours
$3$ divides $15$ and $12$, but $9$ does not divide $12$. So [by the criterion of Eisenstein](A:ring.reduction.eisenstein) the polynomial is no product of two polynomials of smaller degree with whole coefficients. So it is irreducible over the rational numbers, [by the lemma of Gauss](A:ring.content.gauss).

Try $y = 0$: on the left $30^4 \cdot 16 \cdot 15^2 = 2916000000$, on the right $3125 \cdot 12^4 \cdot 45 = 2916000000$. So one value of $\Theta$ is $0$.

This value is rational, so the box does not change it. But could the box carry this double star to another one with the same value? Then at least two of the factors $y - \Theta_j$ would be $0$ at $y = 0$, and $0$ would not be a simple solution. The derivative of the left side minus the right side at $y = 0$ is $4 \cdot 30^3 \cdot 16 \cdot 225 - 3125 \cdot 12^4$, and this is $388800000 - 64800000$, not $0$. So exactly one double star has the value $0$, and the box keeps it. So it contains at most $20$ shuffles.
:::

## All boxes with five places

The box of an irreducible equation carries each root to each other one. For five places there are not many boxes of this kind.

:::law Five places
Let $G$ be a group of shuffles of five places that carries each place to each other one. If $G$ keeps a double star, it has $5$, $10$ or $20$ elements. If it keeps none, it contains all $60$ even shuffles.
:::

:::try round
$G$ is as in the law. The shuffles in $G$ that keep a given place are $\frac{|G|}5$, so $5$ divides $|G|$. [So $G$ contains an element of order $5$](A:grp.actions.cauchy), and this is a round $c$ of all five places. Prove the first part of the law. Then show: if $G$ keeps no double star, it contains *every* round of five places.
+++ A hint
A round $c$ belongs to one double star: the pentagon in the order of $c$. What does $c$ do with the other five? Which rounds of five places keep a given double star?
+++ Another hint
$c$ keeps its own star, and only the four rounds $c, c^2, c^3, c^4$ keep this one. So $c$ moves each of the other five stars. In how large rounds?
+++ Ours
The shuffles that keep a double star are $20$. If $G$ is among them, $|G|$ divides $20$ and is divisible by $5$. So it is $5$, $10$ or $20$.

Let $G$ keep no double star. Let $S$ be the double star with the pentagon in the order of $c$. Among the shuffles $i \to ui + w$ that keep $S$, those of order $5$ have $u = 1$: otherwise there is a place $i$ with $ui + w = i$, and a round of all five keeps no place. So only $c, c^2, c^3, c^4$ are rounds that keep $S$, and the same holds for each other double star and its four rounds. So $c$ keeps no star but $S$. As $c$ has order $5$, it moves the other five stars in one round.

Some $g$ in $G$ does not keep $S$. It carries $S$ to one of the other five, and with $c$ one gets from there to all others. So $G$ carries $S$ to each of the six stars. If $g$ carries $S$ to $S'$, then "undo $g$, do $c$, do $g$" is a round in $G$ that keeps $S'$. So $G$ contains the four rounds of each star. These are all $24$ rounds of five places.
:::

:::try sixty
Finish the proof: a group that contains all $24$ rounds of five places contains all $60$ even shuffles.
+++ A hint
Do first the round $0 \to 1 \to 4 \to 3 \to 2 \to 0$ and then the round $0 \to 1 \to 2 \to 3 \to 4 \to 0$.
+++ Ours
The two rounds one after the other give: $0 \to 1 \to 2$, $1 \to 4 \to 0$, $2 \to 0 \to 1$, $3 \to 2 \to 3$, $4 \to 3 \to 4$. So this is the round $0 \to 2 \to 1 \to 0$ of three places. With other names for the places one gets every round of three places in the same way, since all rounds of five are there. [The rounds of three places generate the even shuffles](A:grp.permutations.three-cycles-generate-an).
:::

So for an irreducible equation of degree five two questions are enough to choose between $5$ or $10$, $20$, $60$ and $120$: does it keep a double star, and [are all its shuffles even](A:fld.inverse-galois.discriminant)? The second question belongs to the expression $\Delta$, the product of all differences $\alpha_i - \alpha_j$ with $i < j$. It has only two pictures, $\Delta$ and $-\Delta$. For $x^5 + ax + b$ one has $\Delta^2 = 256a^5 + 3125b^4$.

This is a short calculation. Let $r_1, \dots, r_5$ be the roots. $f'(r_i)$ is the product of all $r_i - r_j$ with $j \ne i$. In the product of all five $f'(r_i)$ each of the ten differences occurs twice, with opposite signs. So this product is $\Delta^2$. Because of $r_i^5 = -ar_i - b$ we have $r_if'(r_i) = 5r_i^5 + ar_i = -4ar_i - 5b$. Let $a, b \ne 0$. The product of all $r_i$ is $-b$, so
$$\Delta^2 = \frac1{-b}\prod_i(-4ar_i - 5b) = \frac{(4a)^5}{-b}\,f\Bigl(-\frac{5b}{4a}\Bigr) = 256a^5 + 3125b^4 .$$
Both sides are polynomials in $a$ and $b$, so they are also equal if $a$ or $b$ is $0$.

(Of the twenty shuffles of a double star ten are even, namely $u = 1$ and $u = 4$. So if a double star is kept and $\Delta$ is rational, $5$ or $10$ are left.)

:::try ten
Find the size of the box for $x^5 - 5x + 12$ and for $x^5 - 55x + 88$. Both are irreducible. For the first one you may use that $y = 40$ is a simple solution of the equation of the six stars, and that modulo $3$ the polynomial has the factors $x$ and two of degree $2$. For the second one the equation of the six stars has no rational solution.
+++ Ours
For the first equation $\Delta^2 = -800000 + 64800000 = 64000000 = 8000^2$. So all shuffles in the box are even, and it keeps a double star. So it has $5$ or $10$ elements. The clock with $3$ hours shows a shuffle with rounds of the lengths $1, 2, 2$. It has order $2$, so $5$ is excluded. The box has $10$ elements, the symmetries of a pentagon.

For the second one $\Delta^2 = -128840800000 + 187404800000 = 58564000000 = 242000^2$. So all shuffles are even. A box that kept a double star would leave its value alone, and the value would be rational. So the box keeps no double star, and it consists of all $60$ even shuffles.

($x^5 - 55x + 88$ is irreducible by the criterion of Eisenstein for $11$ and the lemma of Gauss. The equation of the six stars begins with $y^6$ and has whole coefficients, so a rational solution would be whole. But on the clock with $13$ hours it has no solution.)
:::

The double stars decide something else as well. [An irreducible equation of degree five has a formula with roots](A:fld.inverse-galois.prime-degree), made of $+$, $-$, $\cdot$, $:$ and $\sqrt[k]{\phantom x}$, exactly if one can number its roots in such a way that all shuffles in the box have the form $i \to ui + w$, that is, exactly if the box keeps a double star. So $x^5 - 4x + 2 = 0$ has none, and [for $x^5 - 5x + 12 = 0$ one can write it down](A:fld.radical.eg-solvable-neighbour).

# What stays in the dark
@ When do the questions not help?

We have a button and we have drawings. Where do they fail?

## Two boxes that press alike

Look at two polynomials of degree $6$:
$$A = (x^2 - 2)(x^2 - 3)(x^2 - 6), \qquad B = x\,(x - 1)\,(x^4 - 10x^2 + 1) .$$
$B$ has two rational roots, and $A$ has none. For the clock with $5$ hours both have the degrees $1, 1, 2, 2$. For the clock with $7$ hours as well.

:::try twins
Show that $A$ and $B$ have the same degrees of irreducible factors modulo *every* prime $p > 3$. You may use that the roots of $x^4 - 10x^2 + 1$ are $\pm\sqrt2 \pm \sqrt3$.
+++ A hint
Everything is made of $\sqrt2$ and $\sqrt3$. What can a shuffle do with these two numbers and their signs?
+++ Another hint
On the clock $2$ and $3$ also have square roots in a larger field, and the $p$th power sends each to itself or to its negative. This gives four cases.
+++ Ours
In a large field with $p = 0$ let $r^2 = 2$ and $s^2 = 3$. The roots of $A$ are $\pm r$, $\pm s$, $\pm rs$. The roots of $x^4 - 10x^2 + 1$ are the four sums $\pm r \pm s$: this is the same calculation as for the real numbers. As $p > 3$, these are different, and so are the roots of $A$. The number $0$ is not a root of $x^4 - 10x^2 + 1$, and neither is $1$, for there the value is $-8$.

The $p$th power sends $r$ to $\pm r$ and $s$ to $\pm s$. If both stay, all roots of $A$ and of $B$ stay. If $r$ stays and $s$ changes its sign, then $\pm r$ stay, and in $A$ the roots $s$ and $-s$ are exchanged with each other, and so are $rs$ and $-rs$: $1, 1, 2, 2$. In $B$ the roots $0$ and $1$ stay, and $r + s$ is exchanged with $r - s$, and $-r + s$ with $-r - s$: also $1, 1, 2, 2$. In the same way for the other two cases: if both signs change, $\pm rs$ stay in $A$.
:::

So no clock with more than $3$ hours shows a difference between $A$ and $B$. And yet the two boxes are quite different. Both contain four shuffles of six roots. In the box of $B$ the same two roots always stay. In the box of $A$ each root moves at some time, but never all at once. This also shows that $A$ has a root on every clock with more than $3$ hours, and no rational root. (On the clocks with $2$ and $3$ hours it has the root $0$.)

(Why four? A shuffle in the box of $A$ is known from the signs of the new places of $\sqrt2$ and $\sqrt3$, so there are at most four. Each of them except the one that moves nothing keeps the two roots of one pair. If the box had only one or two shuffles, it would keep a root, and this root would be rational. And with two of the other three it contains the third. For $B$ put $z = \sqrt2 + \sqrt3$. The other roots of $x^4 - 10x^2 + 1$ are $-z$, $\frac1z$ and $-\frac1z$. So a shuffle is known if one knows where $z$ goes. And $z$ goes to all four, because the polynomial is irreducible. It has no rational root, and a factor of degree $2$ with the root $z$ would have one of the numbers $z^2 = 5 + 2\sqrt6$, $z + \frac1z = 2\sqrt3$ and $z - \frac1z = 2\sqrt2$, up to the sign, among its coefficients.)

A drawing sees the difference at once: is there a root that is left alone? So the button alone cannot always tell the box, even if one may press for ever, since its display is covered. One learns how many shuffles of each pattern there are, but not how they fit together.

The clocks can deceive in another way too. The polynomial $x^4 + 1$ is irreducible. Its roots are $\zeta, \zeta^3, \zeta^5, \zeta^7$ with $\zeta^4 = -1$. Whoever knows where $\zeta$ goes knows where all go, and a shuffle that carries $\zeta$ to $\zeta^k$ carries $\zeta^k$ to $\zeta$, since $k^2$ leaves the remainder $1$ when divided by $8$ for $k = 3, 5, 7$. So the box contains the shuffle that moves nothing and three double exchanges, and no round of four. So $x^4 + 1$ [factors on every clock](A:fld.equation.everywhere-reducible), although it is irreducible.

## A rational value by accident

:::try accident
The four roots of $x^4 + x^3 + x^2 + x + 1$ are $\zeta, \zeta^2, \zeta^3, \zeta^4$ with $\zeta^5 = 1$. The expression $x_1x_4$ has the value $\zeta \cdot \zeta^4 = 1$. Show that nevertheless a permutation in the box does not keep the expression $x_1x_4$. Where does this happen among the values of all pictures?
+++ Ours
The polynomial is [irreducible over the whole numbers](A:ring.reduction.prime-sum), and by the lemma of Gauss over the rational numbers too. So some permutation in the box carries $\zeta$ to $\zeta^2$. As $\zeta^i = (\zeta^1)^i$ is an equation between the roots, it carries each $\zeta^i$ to $\zeta^{2i}$. So $x_1x_4$ becomes $x_2x_3$, another expression, which also has the value $\zeta^2\zeta^3 = 1$. The value does not change, and the expression does.

The six pictures $x_ix_j$ with $i < j$ have the values $\zeta^{i+j}$: $1$ occurs twice, for $x_1x_4$ and $x_2x_3$, and $\zeta, \zeta^2, \zeta^3, \zeta^4$ once each. If a rational value is a simple root of the polynomial of all values, this proves that the box keeps the expression. If it is not simple, the value alone does not decide it: the expression may be kept or not. Then one takes another expression.
:::

## Too many pictures

The third obstacle is size. An expression that exactly the box $G$ keeps has $\frac{n!}{|G|}$ pictures. For double stars these were six. For larger degrees the number is usually hopeless.

For example, there is a remarkable group $M_{23}$ of shuffles of $23$ places, one of five that [Émile Mathieu found](https://en.wikipedia.org/wiki/Mathieu_group) between 1861 and 1873. It has $10200960$ elements. An expression that it keeps and no other shuffle does has
$$\frac{23!}{10200960} = 2534272925184000$$
pictures. Nobody writes down the polynomial of their values. In a preprint of August 2026 six mathematicians [give an equation of degree 23 with this box](https://arxiv.org/abs/2608.08538). How do they know?

They use what we have seen, in a cleverer way. Their equation contains a letter $t$. One can check that all its shuffles are even. Some shuffles that are known, and a list of all groups of this kind, leave only two possibilities: $M_{23}$, or *all* even shuffles. Which question tells the two apart? Take any four of the $23$ places. Both groups can carry them to any other four. But with *five* places there is a difference. For the even shuffles all sets of five are of one kind. For $M_{23}$ there are two kinds: there are certain sets of seven places, and some sets of five lie in one of them and some do not.

So the number of kinds has to be found, one or two. And the number of kinds is an average: count for every shuffle the sets of five that it keeps.

:::try count
Let $N$ be the sum, over many presses, of the number of kept sets of five places minus the number of kept sets of four. About how large is $N$ after $411$ million presses if the box is $M_{23}$, and how large if it contains all even shuffles?
+++ Ours
On average over the box the number of kept sets of five is the number of their kinds, which is $2$ or $1$. The number of kept sets of four is $1$ on average in both cases. So the average difference is $1$ for $M_{23}$ and $0$ for all even shuffles. So one expects $411$ million for $N$ in the first case and $0$ in the second one.

How far can $N$ be from this, if the presses are independent? Let $X$ and $Y$ be the numbers of kept sets of five and of four for one shuffle. There are $33649$ sets of five and $8855$ sets of four. So $(X - Y)^2 \le X^2 + Y^2 \le 33649\,X + 8855\,Y$, and this is at most $2 \cdot 33649 + 8855 = 76153$ on average.

Now let $Z_i$ be the difference $X - Y$ for press number $i$, and let $D_i$ be $Z_i$ minus its average. Then $N$ minus what one expects is the sum of all $D_i$. In the square of this sum there are the squares $D_i^2$ and the products $D_iD_j$ with $i \ne j$. Since the presses are independent and each $D_i$ is $0$ on average, these products are $0$ on average. And $D_i^2$ is on average the average of $Z_i^2$ minus the square of the average of $Z_i$, so at most $76153$. So the square of the whole sum is on average at most $76153 \cdot 411000000$. The root of this average is called the standard deviation and serves as the typical distance. It is at most $\sqrt{76153 \cdot 411000000}$, which is less than $5.6$ million. This is small compared with $411$ million.
:::

The authors took the prime $p = 411000011$, read the equation modulo $p$, and put for $t$ one remainder after the other, except three, and at the end "infinitely large" as well. Each of them presses the button. The sum was $N = 411207463$.

Is this a proof, or only a very good reason to believe it? For primes one after the other the known bounds for the error are weak, and one would need very many of them. But for the values of $t$ on *one* clock a theorem of André Weil says how far such a sum can be from what one expects. If all even shuffles were there, $N$ could not be larger than $10108\sqrt p + 14686$, which is less than $205$ million. So on this clock the box is $M_{23}$, and further arguments lead from there back to the rational numbers. *Here counting was a proof*, because one knew for certain how far such a sum can be off. This is what was missing in the case of the thousand presses.

:::found
The button shows only patterns, and different boxes can show the same patterns equally often. A drawing can have a rational value by accident. And the drawing that fits exactly may have too many pictures. Then one asks a smaller question that separates the boxes that are left.
:::

# Your own equation
@ What is in the box if one takes an equation at random?

:::piece map
:::

*Each small square stands for an equation $x^5 + ax + b = 0$. Choose $a$ and $b$. Where nothing is drawn, the box is full: all $120$ shuffles. Grey squares are polynomials that are a product. The dark ones are irreducible and have a smaller box. Which sizes occur, and why is there a dark line at $a = 0$?*

Nearly every equation has the full box. Bartel van der Waerden supposed in 1936 how rare the others are: among the equations $x^n + \dots = 0$ whose coefficients are whole numbers between $-H$ and $H$ there should be, for a given $n \ge 3$ and large $H$, no more than a constant times $H^{n-1}$ whose box is not full. (Those with a multiple root are counted among them. There are about $(2H)^n$ equations, and those with the last coefficient $0$ are already $(2H + 1)^{n-1}$.) Manjul Bhargava [has proved this](https://arxiv.org/abs/2111.06507) for all $n \ge 3$. For $n = 2$ there are more, about as many as $H \log H$ up to a constant factor. The box is then not full exactly if the polynomial is $(x - u)(x - v)$ with whole numbers $u, v$, which may be negative or equal. If $2 \le u < v$ and $uv \le H$, then also $u + v \le H$. For each $u$ from $2$ to $\sqrt H$ there are $\lfloor H/u \rfloor - u$ such products, together $\frac12 H\log H$ up to an error of at most a constant times $H$. And there are not many more: at most $2H + 1$ of the polynomials have the root $0$, and the pairs with $0 < |uv| \le H$ are at most $4(\frac H1 + \frac H2 + \dots + \frac HH) \le 4H(1 + \log H)$. But even this is a vanishing part of all $(2H + 1)^2$ equations.

## Four problems

:::try elven
The equation $x^5 + x^4 - 4x^3 - 3x^2 + 3x + 1 = 0$ is irreducible. On the clocks with $2, 3, 5, 7$ hours it does not factor, and with $23$ hours it has five roots. Other patterns do not appear among the first hundred primes. Prove that its box has exactly five elements. For this show first that with $\alpha$ also $\alpha^2 - 2$ is a root.
+++ A hint
Divide $f(x^2 - 2)$ by $f(x)$, or put $x = z + \frac1z$.
+++ Another hint
If $\alpha_2 = \alpha_1^2 - 2$, and so on, what does a shuffle in the box do that keeps $\alpha_1$?
+++ Ours
With $x = z + \frac1z$ one finds $z^5f(x) = z^{10} + z^9 + \dots + z + 1$. So $\alpha = z + \frac1z$ is a root exactly if $z^{11} = 1$ and $z \ne 1$. Then $\alpha^2 - 2 = z^2 + \frac1{z^2}$, and $z^2$ has the same property. So $\alpha^2 - 2$ is a root too.

Beginning with $z$, one gets in this way the roots for $z, z^2, z^4, z^8, z^{16} = z^5$. Of the ten possible $z$ two that are inverse to each other give the same root, and $1, 2, 4, 8, 5$ are, up to the sign, all remainders $1, \dots, 5$ modulo $11$, because $8 = -3$. So these are all five roots.

The equations $\alpha_2 = \alpha_1^2 - 2$, $\alpha_3 = \alpha_2^2 - 2$ and so on hold between the roots. So a shuffle in the box that keeps $\alpha_1$ keeps all roots. And since the polynomial is irreducible, the box carries $\alpha_1$ to each of the five roots. If two shuffles carry it to the same root, then one of them followed by undoing the other keeps $\alpha_1$, so they are equal. So there are exactly five.
:::

:::try tally
A box with five cups shows only the lengths of the rounds. In a thousand presses you have seen: $5$ about $200$ times, $1 + 4$ about $500$ times, $1 + 2 + 2$ about $250$ times, and about $50$ times nothing moved. Which group do you suspect? Which drawing would prove it, and what exactly has to be checked?
+++ Ours
Nothing moves with the chance $\frac1{|G|}$, so $|G|$ should be about $20$. Of the twenty shuffles $i \to ui + w$ four are rounds of five ($u = 1$, $w \ne 0$). For $u = 2$ and $u = 3$ one place stays and the others go round, these are ten. For $u = 4$ one place stays and there are two exchanges, these are five. And one moves nothing. The shares $\frac4{20}, \frac{10}{20}, \frac5{20}, \frac1{20}$ fit.

What was seen already shows that $5$ and $4$ divide $|G|$, so $|G|$ is at least $20$. If it is known that the box keeps a double star, then $|G|$ is at most $20$, and it is proved. For an equation it is enough to find a simple rational root of the polynomial of the six values of $\Theta$.

Without the drawing one can exclude the $60$ even shuffles, since a shuffle $1 + 4$ is odd, but not all $120$.
:::

:::try twelveagain
Find the box of $x^4 - 7x^2 + 3x + 1$. Its $\Delta^2$ is $33489 = 183^2$. The clock with $2$ hours shows $1 + 3$, and the clock with $11$ hours shows $2 + 2$.
+++ A hint
Is it irreducible? Which even shuffles do you have, and what do they generate?
+++ Ours
$\Delta$ is rational, so all shuffles in the box are even. The number $11$ shows a double exchange, and the number $2$ a round $c$ of three. There are only three double exchanges on four places, one for each division into pairs. Let $e$ be the one that we have. The round $c$ moves the three divisions round: it keeps one place, say $4$, and the division is known when one knows the partner of $4$. So "undo $c$, do $e$, do $c$" and the same with $c^2$ give the other two double exchanges. So the box contains the $4$ shuffles that move nothing or are double exchanges, and $c$. So its size is divisible by $4$ and by $3$. So it has at least $12$ elements, and there are only twelve even shuffles. The box consists of these. In particular it carries each root to each other one, and so the polynomial is irreducible.
:::

:::try every
Let $G$ be *any* group of shuffles of $n$ places. Show that over some field $K$ there is an equation whose box is exactly $G$. Now $K$ takes the place of the rational numbers: equations between the roots have coefficients in $K$. You may use that the two laws hold in the same way over every field of characteristic $0$.
+++ A hint
Take letters $x_1, \dots, x_n$ as roots. Which fractions of polynomials in these letters should count as known?
+++ Ours
Let $K$ be the set of all fractions of polynomials in $x_1, \dots, x_n$ with rational coefficients that do not change under the permutations in $G$. This is a field, since sums, products and quotients of such fractions do not change either. Let $f = (x - x_1)\cdots(x - x_n)$. Its coefficients are symmetric, so they lie in $K$.

A permutation $\sigma$ in $G$ is unnoticed: if $P(x_1, \dots, x_n) = 0$ is an equation with coefficients in $K$, one permutes all letters by $\sigma$, those in the coefficients too. The coefficients do not change, and so the equation says that $P(x_{\sigma(1)}, \dots, x_{\sigma(n)}) = 0$.

Conversely, $K$ contains an expression that is kept by $G$ only. To write it down, take new letters $T_1, \dots, T_n$, and let $P(T_1, \dots, T_n)$ be the sum of all $T_{\sigma(1)}T_{\sigma(2)}^2\cdots T_{\sigma(n)}^n$ with $\sigma$ in $G$. Put the roots in and call the result $w = P(x_1, \dots, x_n)$. It is kept by $G$, so it lies in $K$ and is a known number. So $P(x_1, \dots, x_n) - w = 0$ is an equation between the roots with coefficients in $K$. If $\pi$ is in the box, then $P(x_{\pi(1)}, \dots, x_{\pi(n)}) - w = 0$ too, where the coefficient $w$ stays as it is. So $\pi$ does not change the sum. So it carries the term $x_1x_2^2\cdots x_n^n$ to a term of the sum, perhaps to itself. From the exponents of this term one reads off that the shuffle lies in $G$.
:::

## Still open

If the rational numbers have to be the known ones, nobody knows whether every *finite* group is, up to the names of its elements, the box of some equation. [The question goes back to the nineteenth century](https://en.wikipedia.org/wiki/Inverse_Galois_problem). For all finite groups that belong to equations with formulas Igor Shafarevich found equations, and with the preprint of 2026 the last of the $26$ groups that are called sporadic, $M_{23}$, has one too. For all finite groups together there is no proof and no counterexample.

:::answer 3
**How does one get to know a group that nobody can see?** Say what you would do with a box, and what with an equation. When are you sure?
:::

:::ours
**Our answer.** From two sides. From inside one looks at single elements, and at everything that follows from them. This goes fast. As long as what one has seen does not generate the whole group, the group is at least twice as large as what it does generate. From outside one looks for something that the group leaves alone. When both sides meet, one is sure.

For an equation without multiple roots the group consists of the permutations of the roots that no equation between them notices. The value of an expression in the roots with rational coefficients is rational exactly if no permutation in the group changes it. If the value is rational and only one picture of the expression has it, the group keeps this picture too. One finds the rational values without names for the roots, since the list of the values of all pictures of an expression can be calculated from the coefficients. The single elements are shown by the prime numbers, if the equation is $x^n + \dots = 0$ with whole coefficients. One takes only primes $p$ for which the roots stay different on the clock with $p$ hours. There the $p$th power permutes them, and the degrees of the irreducible factors are the lengths of the rounds of an element of the box. Which element it is, the display does not say. And whatever such a button shows, it shows only what is there. So one needs the other side as soon as the box is not full, unless one knows, as for an equation with a letter on one clock, how far a count can be off.

The skill lies in the question. It must be large enough to separate the groups that are still possible, and small enough that one can calculate its list of answers: pairs for four roots, double stars for five, sets of five for twenty-three.
:::
