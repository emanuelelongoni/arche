title: Nothing to find
question: If there is no solution, is there always a reason?
design: nullstellensatz
needs: calculating with polynomials in several unknowns; systems of linear equations; complex numbers, and that every polynomial that is not constant has a complex zero; remainders; for two places vectors with an inner product
colour: #713f98
form: chapters

# Nine signs
@ How does one know that nobody can do it?

Here are nine boxes for signs, and six wishes.

:::piece signs
:::

*Press a box to change its sign.* Beside each row and under each column stands what the three signs shall give when they are multiplied. Fulfil as many wishes as you can.

:::answer 0
Perhaps you have five of the six, and the last one does not come. Did you search badly, or is there nothing to find? And if there is nothing: must there be a reason that one can tell somebody else? **If there is no solution, is there always a reason?**
:::

:::try nine
Show that nobody can fulfil all six wishes. Can one always fulfil five, whichever wish is left out?
+++ A hint
Multiply all nine signs, first row by row and then column by column.
+++ Ours
Row by row the nine signs give $1 \cdot 1 \cdot 1 = 1$. Column by column they give $1 \cdot 1 \cdot (-1) = -1$. But it is the same product. So the six wishes contradict each other.

Five are always possible. Leave out one row, say the last. Put $+$ in the first two rows. The third row has to repair the columns, one sign for each: $+$, $+$, $-$. In the same way one can leave out another row. If the third column is left out, put $+$ everywhere. If the first or the second one is left out, put $-$ in the first row, in this column and in the third one, and $+$ everywhere else.
:::

There are $2^9 = 512$ ways to fill the boxes. One could try them all. But nobody who has seen the two products will do that. *The reason is shorter than the search*, and it convinces somebody who was not there.

How did it work? Every wish is an equation between products of signs. Multiply all six. Each sign stands in one row and in one column, so it occurs twice on the left side, and a sign times itself is $1$. So nothing is left there, and on the right stands $-1$.

:::try wishes
Now choose other wishes: signs $r_1, r_2, r_3$ for the rows and $c_1, c_2, c_3$ for the columns. When can all six be fulfilled?
+++ A hint
The two products give a condition. Is it enough? Fill the four boxes at the top left as you like.
+++ Ours
Exactly if $r_1r_2r_3 = c_1c_2c_3$. The condition is necessary, as before.

Now let it hold. Put $+$ into the four boxes at the top left. The first two rows determine the last sign in each of them, and the first two columns determine the last sign in each of these. One box is left, at the bottom right. Choose it so that the last row is right. Then five wishes are fulfilled. The product of all nine signs is $r_1r_2r_3$. To divide by a sign is the same as to multiply by it. So the product of the last column is $r_1r_2r_3c_1c_2$, and this is $c_3$.
:::

So for this table the products are the only obstacle. Is this luck? Take any finite number of signs and any finite list of wishes. Each wish names some of the signs, each once, and says whether their product shall be $1$ or $-1$.

:::law Signs
Either all wishes can be fulfilled, or one can choose at least one of the wishes such that every sign occurs in an even number of them, and an odd number of them demand $-1$.
:::

One can multiply two wishes and get a new one. From $xy = 1$ and $xz = -1$ follows $yz = -1$, and $x$ is gone.

:::try onesign
Prove it. Choose one sign $x$, and look for a list of wishes without $x$ that is just as hard.
+++ A hint
If $x$ occurs in no wish, there is nothing to do. Otherwise take one wish $W$ that contains $x$. What can one do with the other wishes that contain it?
+++ Another hint
If the wishes without $x$ are fulfilled, how can $x$ be chosen? And if they have a reason, what was it made of?
+++ Ours
We go by induction on the number of signs. If there are no signs, each wish speaks of the empty product, and this is $1$. If one of them demands $-1$, this wish alone is the reason. If not, all are fulfilled.

Now let $x$ be a sign. If it occurs in no wish, forget it. Otherwise let $W$ be a wish that contains $x$. Multiply every other wish that contains $x$ by $W$, and cancel what stands twice. Then $x$ is gone. The new list, without $W$, speaks of fewer signs. There are two cases.

If the new list can be fulfilled, do it. Then choose $x$ so that $W$ is right. A wish that we have multiplied by $W$ is then right too, for we can multiply by $W$ again.

If not, the new list has a reason. It is a product of new wishes. Each of them is an old one or an old one times $W$. So it is a product of old wishes. If $W$ occurs in it an even number of times, leave it out. Otherwise keep it once. This is a reason for the old list.
:::

The two cases exclude each other: if there were a solution, the product of the chosen wishes would say $1 = -1$.

The proof does not only say that there is a reason or a solution. It finds one of them, by removing one sign after the other. And it does not need signs. Take equations between numbers in which the unknowns are only multiplied by known numbers and added, like $2x + 3y = 5$. Such an equation is called **linear**. If $x$ occurs in $W$, subtract multiples of $W$ from the others so that $x$ is gone. Everything else remains as it was.

:::law Adding up
Let finitely many linear equations have coefficients in a field $K$. Either they have a solution in $K$, or a sum of multiples of them, with factors from $K$, says $0 = 1$.
:::

A field is a set of numbers in which one can add, subtract, multiply and divide as with fractions. The fractions are one, the real and the complex numbers too, and also the remainders modulo a prime number. The signs are such equations in disguise. Write $0$ for $+$ and $1$ for $-$. Then multiplying signs is adding modulo $2$.

:::try soup
Four friends share a bill. Ada and Ben pay $20$ together, Ben and Clara $30$, Clara and Dan $25$, and Dan and Ada $10$. Is this possible? What is the sum that says so?
+++ A hint
Which two of the four equations contain all four people?
+++ Ours
Let the letters stand for the amounts. The first and the third equation give $a + b + c + d = 45$. The second and the fourth give $a + b + c + d = 40$. So the first minus the second plus the third minus the fourth says $0 = 5$. Divide by $5$, and it says $0 = 1$.
:::

:::found
Linear equations over a field either have a solution in this field or have a reason, and one finds it by removing the unknowns one by one. The reason is a sum of the given equations, each multiplied by a number from the field, and it says $0 = 1$.
:::

# The search that fails
@ What if a wish says "or"?

Most wishes are not sums. Three people are invited, and there are six conditions.

- Ada or Ben comes.
- If Ada comes, Clara comes.
- If Ben comes, Clara comes.
- If Clara comes, Ada comes.
- If Clara comes, Ben comes.
- Ada and Ben do not both come.

None of these conditions alone is an equation between sums. Here one could still be lucky: the first and the last one together say $a + b = 1$ modulo $2$, if $a$ is $1$ when Ada comes and $0$ when not, and so on. The four others say $a + c = 0$ and $b + c = 0$, and the sum of the three equations is $0 = 1$. But usually conditions with "or" do not fit together like this. So let us look for a way that always works. One can ask. *Does Clara come?* Suppose not. Then Ada does not come either, by the second condition, and Ben does not, by the third. This violates the first one. And so on.

:::piece search
:::

*Press a question mark and choose whom to ask about.* Each question has two answers, no on the left and yes on the right. A branch ends as soon as some condition is violated. Close all branches, and count the ends. Then begin again with somebody else. The last line under the tree will become clear in a moment.

:::try ask
How many ends does the tree have? Does this depend on the order in which one asks?
+++ A hint
Suppose that Clara's answer is known, and ask about Ada. What happens to one of the two answers?
+++ Ours
Always six. Suppose that one person's answer is known, and ask about a second one. One of the two answers violates a condition, whoever the two are: if Ada comes, it is "Clara does not come" or "Ben comes", and if she does not, it is "Clara comes" or "Ben does not come". For the others it is the same. So one branch ends here. On the other one the question about the third person remains, and there both answers are bad. This makes three ends on each side of the first question.
:::

A tree in which all branches end badly is certainly a proof that nothing works. Is it also a *reason* of the kind we had, a calculation with the equations?

Let us make equations. For each person take an unknown that is $1$ if the person comes and $0$ if not: $a$, $b$, $c$. "Ada or Ben comes" means that $1-a$ and $1-b$ are not both $1$. So it says $(1-a)(1-b) = 0$. In the same way we get all six:
$$\begin{aligned} (1-a)(1-b) &= 0, & a(1-c) &= 0, \\ b(1-c) &= 0, & c(1-a) &= 0, \\ c(1-b) &= 0, & ab &= 0 . \end{aligned}$$

Now we may not only add equations. If $f = 0$, then $gf = 0$ for every polynomial $g$. So from equations $f_1 = 0, \dots, f_m = 0$ follows everything of the form $g_1f_1 + \dots + g_mf_m = 0$. The worst that can follow is $1 = 0$.

**A reason** for the equations $f_1 = \dots = f_m = 0$ is a choice of polynomials $g_1, \dots, g_m$ with
$$g_1f_1 + \dots + g_mf_m = 1 .$$
At a solution every $f_j$ is $0$, and the equation says $0 = 1$, as before. So if there is a reason, there is no solution. And one checks it by multiplying out, without any idea of how it was found.

:::try leaves
Take a tree in which each branch ends with a violated condition. Each branch asks about each person at most once. Read off from the tree a reason for the six equations.
+++ A hint
Begin with $1 = (1 - c) + c$. What belongs to a branch?
+++ Another hint
To a branch belongs a product: $c$ for "Clara comes", $1 - c$ for "Clara does not come", and so on. What is the sum of these products over all ends?
+++ Ours
The first question splits $1$ into $(1-c) + c$. The next question splits one of these products again, for example
$$c = c(1-a) + ca .$$
So at every moment the products that belong to the ends of the tree have the sum $1$. At the end each branch violates a condition. This means that the product of the branch contains all the factors of one of our six polynomials. So it is a multiple of this polynomial. The sum of the products is a sum of multiples of the six polynomials, and it is $1$. For example
$$\begin{aligned} 1 ={}& (1-c)\,a + (1-c)(1-a)\,b \\ &+ (1-c)(1-a)(1-b) \\ &+ c\,(1-a) + ca\,(1-b) + cab . \end{aligned}$$
:::

So *a search that fails is a reason*. One has only to write it down in the right language. The piece above does it while you ask.

:::try half
Somebody proposes that Clara should come by half: $c = \frac12$. More generally, $a$, $b$, $c$ may be any real numbers. Does this help?
+++ A hint
Did the reason use anywhere that the unknowns are $0$ or $1$?
+++ Ours
No. The equation at the end is true for all numbers $a, b, c$. So the six equations have no solution among any numbers. One sees it also directly: $c = \frac12$ would force $a = 0$ and $b = 0$, and then the first equation is wrong.
:::

What about puzzles with more than two values? The numbers from $1$ to $9$ go into boxes, or three colours onto a map. Let each unknown have a finite set $S$ of allowed values, not empty. They shall be numbers in some field. That $x$ has one of these values is an equation too:
$$\prod_{s \in S}(x - s) = 0 .$$

:::try values
Let $S$ have $k$ elements, $k \ge 1$. Find for each $s \in S$ a polynomial $\ell_s(x)$ of degree less than $k$ that is $1$ at $s$ and $0$ at the other values. Show that $\sum_{s} \ell_s(x)$ is the constant polynomial $1$, and so is $1$ for all $x$ and not only for the values in $S$.
+++ A hint
A product of factors $x - t$ vanishes at many places.
+++ Another hint
How many zeros can the polynomial $\sum_s \ell_s(x) - 1$ have, and how many does it have?
+++ Ours
Let $\ell_s(x)$ be the product of the $\frac{x-t}{s-t}$ over all $t \in S$ with $t \ne s$. Its degree is $k - 1$. The difference $\sum_s \ell_s - 1$ has at most the degree $k - 1$. But it is $0$ at all $k$ elements of $S$. So it is the polynomial $0$.
:::

For two values $0$ and $1$ these are our $1 - x$ and $x$.

:::law Finite puzzles
Let $K$ be a field and $S$ a finite set of elements of $K$. Let $f_1, \dots, f_m$ be polynomials in $x_1, \dots, x_n$ with coefficients in $K$. Add to them the $n$ polynomials $\prod_{s\in S}(x_i - s)$. Then either there is a common zero, or there is a reason.
:::

:::try finite
Prove it.
+++ A hint
Now let $s = (s_1, \dots, s_n)$ be a whole list of values, one for each unknown. Take the product $\ell_s = \ell_{s_1}(x_1)\cdots\ell_{s_n}(x_n)$. What is the sum of all of them?
+++ Another hint
Show that $(x_i - s_i)\,\ell_s$ is a multiple of one of the added polynomials. So in front of $\ell_s$ one may replace each $x_i$ by the number $s_i$.
+++ Ours
A common zero has all its coordinates in $S$. Suppose that there is none. If there are no unknowns, the $f_j$ are numbers and one of them is not $0$. Divide by it, and there is the reason. So let there be an unknown. If $S$ is empty, an added polynomial is the empty product $1$, and this is a reason. So let $S$ not be empty either. Then for each list $s$ of values some $f_j$ has $f_j(s) \ne 0$.

The sum of all $\ell_s$ is $1$, for it is the product of the $n$ sums $\sum_{t\in S} \ell_t(x_i)$. So it is enough to write each $\ell_s$ as a sum of multiples of our polynomials.

The product $(x_i - s_i)\,\ell_{s_i}(x_i)$ is a number times $\prod_{t\in S}(x_i - t)$. So $x_i\ell_s$ and $s_i\ell_s$ differ by a multiple of an added polynomial. One can do this step by step: $x_1^2\ell_s$ becomes $s_1x_1\ell_s$, and this becomes $s_1^2\ell_s$. In this way every unknown in $f_j$ can be replaced by its number. So $f_j\ell_s$ and $f_j(s)\,\ell_s$ differ by a sum of multiples of the added polynomials. Now divide by the number $f_j(s) \ne 0$. So $\ell_s$ is a sum of multiples of $f_j$ and of the added polynomials.
:::

:::answer 1
Every puzzle with finitely many possibilities has a solution or a reason, if the possible values are written down as equations too. Perhaps the reason is only the list of all failures. But there are infinitely many numbers. **If there is no solution, is there always a reason?**
:::

:::found
A reason is a sum of multiples of the equations that is equal to $1$. If each unknown has only finitely many possible values, add for each one the equation that allows only these. Then the search that fails is a reason, written as a sum of products.
:::

# Too many to try
@ How can one search among infinitely many numbers?

Look for two numbers $x$ and $y$ with
$$x + y = 1, \qquad xy = 1, \qquad x^3 + y^3 = 1 .$$

:::try cubes
Is there a solution among the fractions, the real numbers or the complex numbers? Is there one anywhere?
+++ A hint
Calculate $(x + y)^3$.
+++ Another hint
What would have to be true so that the contradiction disappears? Calculate with remainders.
+++ Ours
From $(x+y)^3 = x^3 + y^3 + 3xy(x+y)$ and the three equations follows $1 = 1 + 3$, so $3 = 0$. This is wrong for fractions, for real and for complex numbers. As a reason:
$$\begin{aligned} 3 ={}& \big((x+y)^3 - 1\big) - (x^3 + y^3 - 1) \\ &- 3\,\big(xy(x+y) - 1\big) , \end{aligned}$$
and the first and the last bracket are sums of multiples of $x + y - 1$ and $xy - 1$. For $u^3 - 1$ is a multiple of $u - 1$, and $xy(x+y) - 1 = xy\,(x+y-1) + (xy-1)$. Divide by $3$.

But there are fields in which $3 = 0$. Calculate with remainders modulo $3$, and take $x = y = 2$. Then $x + y = 4 = 1$, $xy = 4 = 1$, and $x^3 + y^3 = 16 = 1$.
:::

A reason stays a reason in every larger field. And this one can do more. Its coefficients are whole numbers divided by $3$, so one can calculate with them in every field in which $3 \ne 0$, and the equation stays true there. So it says two things. Among all numbers with $3 \ne 0$ there is nothing to find. And if there is a solution somewhere, one must look where $3 = 0$.

This has another side. If one likes only *some* numbers, a reason may be missing although there is no solution.

:::try imaginary
The equation $x^2 + 1 = 0$ has no real solution. Is there a reason, a polynomial $g$ with real coefficients and $g(x)\,(x^2+1) = 1$?
+++ A hint
The equation would be true for all numbers that one may insert.
+++ Ours
No. Insert the complex number $i$ on both sides. Then the left side is $0$ and the right side is $1$.
:::

So real numbers must wait. A reason in our sense excludes *all* solutions, also those in larger fields. We should ask in a field where at least every equation with one unknown can be solved, if it is not a constant. The complex numbers are such a field.

Now take equations $f_1 = \dots = f_m = 0$ in the unknowns $x_1, \dots, x_n$, with complex coefficients. Call the list **closed** if there is a reason, and **open** if there is none. If the list is closed, there is no solution. We want to show: *if it is open, there is one.*

We can decide something small first. Take a complex number $a$, and add the equation $x_1 - a = 0$ to the list. If the longer list is closed, then no solution has $x_1 = a$. If it is open, there is still hope for $a$.

For this a small rule helps. The polynomial $x^k - a^k$ is a multiple of $x - a$, for example $x^2 - a^2 = (x+a)(x-a)$. *So one may replace $x$ by the number $a$ in any polynomial, and one only changes it by a multiple of $x - a$.*

:::piece plane
:::

*Pull the point $a$.* The equations are $x + y = 1$ and $xy = 1$. The piece adds $x = a$ and looks for a reason. Can you come near to a number for which there is none?

:::try where
For which $a$ is the list $x + y - 1$, $xy - 1$, $x - a$ open? Give the reason for all others.
+++ A hint
Remove $y$. Which polynomial in $x$ alone is a sum of multiples of the first two?
+++ Ours
We have $x\,(x + y - 1) - (xy - 1) = x^2 - x + 1$. And $x^2 - x + 1$ differs from the number $a^2 - a + 1$ by a multiple of $x - a$. So the number $a^2 - a + 1$ is a sum of multiples of the three polynomials. If it is not $0$, divide by it, and there is the reason. For $a = 2$ it is
$$\begin{aligned} 1 = \tfrac13\big[ &x\,(x+y-1) - (xy-1) \\ &- (x+1)(x-2)\big] . \end{aligned}$$

If $a^2 - a + 1 = 0$, then $x = a$, $y = 1 - a$ is a solution, so there is no reason. There are two such numbers, $a = \frac{1 \pm i\sqrt3}{2}$.
:::

Near these two points the reasons of the piece contain larger and larger numbers. Exactly there no reason exists.

This is also how one can look for a reason by hand: try to solve the equations, remove one unknown after the other, and write down where each new equation comes from.

Suppose for a moment that an open list always stays open for at least *one* number $a$. Then we could go on.

:::try onebyone
Suppose: for each open list and each unknown $x_i$ there is a complex number $a_i$ such that the list stays open when $x_i - a_i$ is added. Find a solution of an open list.
+++ A hint
Fix all unknowns, one after the other. What do you know about $f_1(a_1, \dots, a_n)$?
+++ Ours
Add $x_1 - a_1$, then $x_2 - a_2$ and so on, so that the list stays open each time. At the end it contains $f_1, \dots, f_m$ and all $x_i - a_i$.

By the small rule each polynomial $f$ differs from the number $f(a_1, \dots, a_n)$ by a sum of multiples of the $x_i - a_i$. For $f = f_j$ this shows that the number $f_j(a_1, \dots, a_n)$ is a sum of multiples of polynomials in the list. If it were not $0$, we could divide by it, and the list would be closed. So it is $0$ for each $j$. This says that $(a_1, \dots, a_n)$ is a solution.
:::

So everything depends on one step. Suppose that a list is closed for *every* number $a$. We want to show that it was closed from the beginning.

Write $x$ for the unknown in question. For each $a$ there is a reason. We only need to look at the factor of $x - a$ in it. Call this factor $h_a$. So
$$1 = (\text{a sum of multiples of the } f_j) + (x - a)\,h_a .$$
We write $u \sim v$ if $u - v$ is a sum of multiples of the $f_j$. With such $\sim$ one may add and multiply on both sides as with $=$. So $(x - a)\,h_a \sim 1$ for every complex number $a$. In a sense we can divide by $x - a$, for every $a$. This is too good. It would be enough to find one polynomial in $x$ alone that is $\sim 0$ and is not the polynomial $0$. We shall see why. To find it, we combine finitely many of the $h_a$.

:::try many
There are more complex numbers than one can write into a list $a_1, a_2, a_3, \dots$, even if the list has no end. Use this. Show that there are finitely many different numbers $a_1, \dots, a_r$ and numbers $\lambda_1, \dots, \lambda_r$, not all $0$, with $\lambda_1h_{a_1} + \dots + \lambda_rh_{a_r} = 0$.
+++ A hint
Each $h_a$ has some degree. Can it be that for each $d$ only finitely many of the $h_a$ have the degree $d$?
+++ Another hint
Polynomials of degree at most $d$ in $n$ unknowns are determined by finitely many coefficients. What happens if there are more polynomials than coefficients?
+++ Ours
Sort the numbers $a$ by the degree of $h_a$. If some $h_a$ is the polynomial $0$, let it count to the degree $0$. If in each of the groups for $d = 0, 1, 2, \dots$ there were only finitely many, one could write all complex numbers in one list, group after group. This is not possible, as Georg Cantor saw: to any list of numbers there is a number between $0$ and $1$ that differs from the first one in the first digit, from the second one in the second digit, and so on, if one uses only the digits $4$ and $5$. So for some $d$ infinitely many of the $h_a$ belong to the degree $d$.

A polynomial of degree at most $d$ in $n$ unknowns has a certain finite number $N$ of coefficients. Take $r = N + 1$ of our polynomials. The $r$ numbers $\lambda_i$ have to satisfy $N$ linear equations with right side $0$, one for each coefficient. There are more unknowns than equations, so there is a solution in which not all are $0$.
:::

:::try polynomial
Show now that some polynomial $q(x)$ in $x$ alone, not the polynomial $0$, satisfies $q(x) \sim 0$.
+++ A hint
Multiply the relation by $P = (x - a_1)\cdots(x - a_r)$ and use $(x - a_i)\,h_{a_i} \sim 1$.
+++ Another hint
Is the result perhaps the polynomial $0$? Insert $a_1$.
+++ Ours
Let $P_i$ be the product of all $x - a_j$ with $j \ne i$. Then $P\,h_{a_i} = P_i\,(x - a_i)\,h_{a_i} \sim P_i$. So
$$0 = P \sum_i \lambda_i h_{a_i} \sim \sum_i \lambda_i P_i = q(x) .$$
At $x = a_1$ all $P_i$ except $P_1$ are $0$. So $q(a_1) = \lambda_1P_1(a_1)$, and $P_1(a_1) \ne 0$ because the $a_j$ are different. In the same way for the others. Some $\lambda_i$ is not $0$, so $q(a_i) \ne 0$ for this $i$, and $q$ is not the polynomial $0$.
:::

:::try finish
Finish the proof: show that $1 \sim 0$.
+++ A hint
Here one uses that the numbers are complex. What can one do with $q$?
+++ Ours
If $q$ is a constant, divide by it. Otherwise it has complex zeros, and it splits completely: $q(x) = c\,(x - b_1)\cdots(x - b_k)$ with $c \ne 0$. Multiply by $\frac1c\,h_{b_1}\cdots h_{b_k}$. On the one side we get $(x-b_1)h_{b_1}\cdots(x-b_k)h_{b_k} \sim 1$. On the other side we get $\sim 0$. So $1 \sim 0$. This says that $1$ is a sum of multiples of the $f_j$, and the list was closed.
:::

:::law Hilbert's theorem on zeros
Let $f_1, \dots, f_m$ be polynomials in $n$ unknowns with complex coefficients. Either they have a common zero in the complex numbers, or there are polynomials $g_1, \dots, g_m$ with $g_1f_1 + \dots + g_mf_m = 1$.
:::

David Hilbert published it in 1893. It is known by its German name, *Nullstellensatz*. Our proof used two things about the complex numbers: every polynomial splits, and there are too many numbers for a list. The second is not needed. [The theorem holds in every field in which every polynomial that is not constant has a zero](A:ring.comm.weak-nullstellensatz), but then one needs another proof.

:::read R:dev.ring.zeros.denominators.one-denominator | One denominator for all
There the same theorem is proved for all these fields, without counting how many numbers there are.
:::

The proof is of a strange kind. In the finite case the reason was put together from the reasons of all branches. Here there are infinitely many branches, one for each number $a$, and we cannot add up infinitely many. But there were so many of them that finitely many had to be related, and this relation gave the reason. *That there were too many failures was a help.*

:::found
Among complex numbers there is always a solution or a reason. A reason counts for every larger field too. So over the real numbers it can be missing although there is no solution.
:::

# Seven people
@ How long must a reason be?

It is good to know that there is a reason. But one would like to read it. The **degree** of a reason $\sum g_jf_j = 1$ is the largest degree of the products $g_jf_j$ in it. The degree of a product of unknowns is the number of its factors, and an unknown that occurs several times counts several times.

A long row of dominoes stands on a table, the numbers $0$ to $n$. If one falls, the next one falls. The first one falls. The last one stands. This is impossible, and everybody sees why. Let $x_i$ be $1$ if domino $i$ falls and $0$ if it stands. The equations are
$$x_0 = 1, \qquad x_i\,(1 - x_{i+1}) = 0, \qquad x_n = 0 .$$

One reason comes from asking about domino $1$, then $2$, then $3$, as in the tree for the party. But the product of its longest branch contains nearly all unknowns, and its degree is about $n$. Must it be so?

:::try halve
Show for $i < j < k$: if one has written $x_i(1 - x_j)$ and $x_j(1 - x_k)$ as sums of multiples of the equations, one can do it for $x_i(1 - x_k)$, and the degree grows only by $1$. Which degree is enough for $n = 1024$?
+++ A hint
Domino $j$ falls or stands: $1 = (1 - x_j) + x_j$.
+++ Ours
We have
$$\begin{aligned} x_i(1-x_k) ={}& (1-x_k)\cdot x_i(1-x_j) \\ &+ x_i\cdot x_j(1-x_k) . \end{aligned}$$
Each part was multiplied by a polynomial of degree $1$. So if both parts have a degree of at most $e$, the result has at most the degree $e + 1$.

One step has the degree $2$. In this way two steps get the degree $3$, four steps $4$, and $1024 = 2^{10}$ steps $12$. Then
$$1 = (1 - x_0) + x_0(1 - x_n) + x_0x_n$$
is a reason of degree $12$.
:::

:::piece dominoes
:::

*Press a domino to cut the row there*, until all parts have only one step. The order of the cuts counts. The piece shows the degree that comes out. The degree is $2$ plus the largest number of cuts that lie one inside the other, for each of them multiplies by one more factor. Three cuts one inside the other give at most $8$ parts. So sixteen steps need four, and the best degree among all orders of the cuts is $6$. (Other reasons, which are not made by such cuts, can have a slightly smaller degree. For two steps there is one of degree $2$: $1 = (1-x_0)(1-x_1) + x_0(1-x_1) + x_1(1-x_2) + x_1x_2$.)

So one should not walk along the row but ask in the middle. Samuel Buss and Toniann Pitassi showed in the 1990s that [this is nearly the best possible](https://doi.org/10.1006/jcss.1998.1585).

Can one always be so clever? Take seven people who want to form pairs. Everybody shall be in exactly one pair. This is impossible, since seven is odd. For each two people $i$ and $j$ let $x_{ij}$ be $1$ if they are a pair and $0$ if not. It is the same unknown as $x_{ji}$. The equations are

- for each person $i$: the sum of the six unknowns $x_{ij}$ is $1$;
- for each person $i$ and two others $j \ne k$: $x_{ij}x_{ik} = 0$.

:::try parity
Calculate modulo $2$, where $1 + 1 = 0$. Find a very short reason.
+++ A hint
Add up all seven equations of the first kind.
+++ Ours
In the sum each $x_{ij}$ occurs twice, once for $i$ and once for $j$. So the sum of the seven polynomials $\sum_j x_{ij} - 1$ is $2\,(\dots) - 7$. Modulo $2$ this is $-7 = 1$. So $1$ is the sum of the seven polynomials. The degree is $1$.
:::

With complex numbers the same sum only says that all the $x_{ij}$ together are $\frac72$. Three and a half pairs. That is strange, but it is not yet a contradiction. Is there a reason over the complex numbers at all?

:::try follow
Show that $x_{ij}(x_{ij} - 1) = 0$ follows from the equations for the pairs. So the law on finite puzzles can be used. What does it say?
+++ A hint
Multiply the equation for person $i$ by $x_{ij}$.
+++ Ours
We have
$$\begin{aligned} x_{ij}\Big(\sum_k x_{ik} - 1\Big) ={}& x_{ij}^2 - x_{ij} \\ &+ \sum_{k \ne j} x_{ij}x_{ik} . \end{aligned}$$
The last sum consists of polynomials in the list. So $x_{ij}^2 - x_{ij}$ is a sum of multiples of polynomials in the list. With them all unknowns have only the values $0$ and $1$, and by the law there is a reason, for there is no solution.
:::

So there is a reason. How long is it?

To show that there is *no short reason*, we have to be cunning. What would somebody believe who can only look at a few unknowns at a time?

:::piece ghost
:::

*Seven people, and a rumour.* Somebody claims to have seen them in pairs, and that all people were treated alike. How often were Ada and Ben a pair? How often were Ada and Ben a pair *and at the same time* Clara and Dan? And how often were three pairs there together that one names, if nobody is in two of them? Choose three numbers. The rumour must agree with itself. When Ada and Ben were a pair, Clara was paired with one of the others. So the chances of "Ada with Ben and Clara with this one", for all possible partners of Clara, must add up to the chance of "Ada with Ben".

:::try rumour
Find the three numbers. What happens with four pairs?
+++ A hint
Nobody is paired yet. How many partners are there for the first person, all with the same chance? One pair is given. How many partners are left for the next person?
+++ Ours
The first person has six possible partners. So $6v_1 = 1$, and $v_1 = \frac16$. If one pair is given, a third person has four partners left. So $4v_2 = v_1$, and $v_2 = \frac1{24}$. If two pairs are given, there are two partners left. So $2v_3 = v_2$, and $v_3 = \frac1{48}$.

If three pairs are given, one person is alone. There is nobody left, and the empty sum $0$ would have to be $\frac1{48}$. There the rumour ends.
:::

Nothing in the world has these chances, for there is no way to pair seven people. But whoever only multiplies the equations by polynomials and adds, with at most three unknowns in each product, will never notice. The rumour gives numbers to products of unknowns: to $x_{12}$ the number $\frac16$, to $x_{12}x_{34}$ the number $\frac1{24}$. Let us make this exact.

**A ghost of degree $d$** for equations $f_1 = \dots = f_m = 0$ gives a number $L(p)$ to each polynomial $p$ of degree at most $d$. It respects sums and multiples by numbers, $L(1) = 1$, and $L(gf_j) = 0$ for each $j$ and each $g$ for which $gf_j$ has at most the degree $d$.

A true solution gives a ghost of every degree: let $L(p)$ be the value of $p$ at the solution. A solution also respects products, for the value of $pq$ is the value of $p$ times the value of $q$. A ghost need not do this. But no sum of multiples of the equations up to the degree $d$ can tell it from a solution.

:::try either
Show that there cannot be a ghost of degree $d$ and a reason of degree at most $d$ for the same equations. Then show that there is always one of the two.
+++ A hint
Apply $L$ to the reason.
+++ Another hint
For the second part, take the numbers $L(m)$ for the products $m$ of unknowns, up to degree $d$, as unknowns themselves. Which equations must they satisfy, and what do you know about such equations?
+++ Ours
If $1 = \sum g_jf_j$ with products of degree at most $d$, then $1 = L(1) = \sum L(g_jf_j) = 0$. This is wrong.

Because $L$ respects sums and multiples, it is known if one knows the numbers $L(m)$ for all products $m$ of unknowns with a degree of at most $d$, also for the empty product $1$. These are finitely many unknown numbers. An $f_j$ that is the polynomial $0$ gives no condition, so leave it out. The conditions are $L(1) = 1$ and $L(mf_j) = 0$ for all $m$ and $j$ for which the degree of $mf_j$ is at most $d$. These are finitely many linear equations. They are enough, for the degree of $gf_j$ is the sum of the two degrees. So if $gf_j$ has at most the degree $d$, then $gf_j$ is a sum of multiples of such $mf_j$.

If they have a solution, it is a ghost. If not, the law about adding up says that a sum of multiples of them says $0 = 1$. In this sum the unknown numbers cancel. All equations except $L(1) = 1$ have $0$ on the right side. So $L(1) = 1$ occurs in the sum, with the factor $1$. Let the factor of $L(mf_j) = 0$ be $\mu_{mj}$. That everything cancels says $1 + \sum \mu_{mj}\,mf_j = 0$ as polynomials. So $1 = \sum(-\mu_{mj}m)\,f_j$, and this is a reason of degree at most $d$.
:::

:::law Reason or ghost
Let $f_1, \dots, f_m$ be polynomials with coefficients in a field, and let $d \ge 0$. There is either a reason of degree at most $d$ or a ghost of degree $d$, and never both.
:::

This is a second answer to our question, and it is exact for each length. If you are told that there is no short reason, you can demand to see the ghost.

:::try seven
Turn the rumour into a ghost of degree $3$ for the seven people, over the complex numbers. So every reason has at least the degree $4$. What happens for $2k + 1$ people with $k \ge 1$?
+++ A hint
What should $L$ be for a product in which somebody has two partners? And for a product in which one unknown occurs several times?
+++ Another hint
One has to test $L(m\,(\sum_j x_{ij} - 1)) = 0$ for products $m$ of degree at most $2$. Distinguish whether $i$ is already in a pair of $m$.
+++ Ours
Let $m$ be a product of at most three unknowns. If two different pairs in it have a person in common, let $L(m) = 0$. Otherwise $m$ names $s$ separate pairs, and one that occurs several times counts once. Then let $L(m) = v_s$, with $v_0 = 1$, $v_1 = \frac16$, $v_2 = \frac1{24}$, $v_3 = \frac1{48}$. Extend $L$ to sums.

The products with $x_{ij}x_{ik}$ have a person with two partners, so $L$ is $0$ for them. Now let $m$ have at most the degree $2$. If two pairs in $m$ have a person in common, everything is $0$. Otherwise $m$ names $s \le 2$ separate pairs. Suppose that $i$ is in one of them, with the partner $j$. Then $L(x_{ij}m) = L(m)$, and the other products $x_{ik}m$ give $0$. So the sum is $L(m)$. If $i$ is in none of them, there are $6 - 2s$ people left for $i$, and the sum is $(6 - 2s)\,v_{s+1} = v_s$. This is right again.

For $2k + 1$ people with $k \ge 1$ take $v_{s+1} = \frac{v_s}{2k - 2s}$. The denominators are $2k, 2k - 2, \dots, 2$. This gives a ghost of degree $k$. So every reason has at least the degree $k + 1$.
:::

Look at the denominators: all of them are even. Modulo $2$ the ghost does not exist. It cannot, for there we found a reason of degree $1$.

So the world in which one calculates decides how long a reason is. That seven is odd can be said in one line modulo $2$. Over the complex numbers each reason for $2k + 1$ people with $k \ge 1$ needs a product of more than $k$ unknowns, where each counts as often as it occurs.

:::answer 2
If there is no solution among the complex numbers, there is always a reason, and if there is no short one, a ghost shows it. But we have only looked for numbers. What if one may also use things that are no numbers? **If there is no solution, is there always a reason?**
:::

:::read R:dev.ring.zeros.reason.eight-and-nine | How long can it get?
Two equations of degree $3$ can need a reason of degree $9$. And there is a bound that holds for all equations. So if the coefficients are fractions, a computer can decide, in principle, whether there is a complex solution.
:::

:::found
A reason has a length. For each length there is either a reason or a ghost: numbers that pass every test by sums of multiples up to this degree.
:::

# Four cards
@ What did the reason take for granted?

Lay four playing cards on the table, in two rows of two, with their faces up. Here are nine things that one can do with them.

:::piece cards
:::

*Press an action.* The first one exchanges the two rows of cards. The one below it turns over the two cards on the right. The nine actions stand in a table like the nine signs at the beginning. Do the three actions of a row one after another. Then try the columns.

:::try six
What do the three actions of a row do together? What do those of a column do? Does the order matter within a row or a column?
+++ A hint
Mark one corner and follow the card that lies there.
+++ Ours
In each row the three actions together do nothing: all cards are where they were, with the same side up. The same is true for the first and the second column. In the last column every card is at its old place, but *all four are turned over*.

Within a row and within a column the order does not matter. Take the first column. One can exchange the rows and turn over the right side in either order, for a card on the right stays on the right. The third action does both.

In the last row, take a card at any corner. The first action moves it to the other row and turns it over if it is on the right. The second one moves it to the other column and turns it over if it is at the bottom. In both orders it ends at the opposite corner. If it began at the top left or at the bottom right, it is turned over exactly once, in both orders. If it began at one of the two other corners, it is turned over twice or not at all, depending on the order, and this is the same. The third action does both, and doing it twice does nothing.

Now the last column. The first action moves every card to the opposite corner. The second one turns over the cards at the top right and at the bottom left, and these two corners are opposite, so the order does not matter. The third one moves every card to the opposite corner and turns over the two others. So at the end each card is back and was turned over once.
:::

Compare this with the six wishes. Read "do nothing" as $1$ and "turn over all cards" as $-1$. To turn over all cards twice does nothing, and it does not matter whether one does it before or after another action. This is what one expects of $-1$. Each of the nine actions, done twice, does nothing. This is what one expects of a sign. And each row gives $1$, the first two columns give $1$, and the last column gives $-1$.

*All six wishes are fulfilled.* We have proved that this is impossible.

:::try broken
Go through the proof with the two products again. Which step is wrong for the nine actions?
+++ A hint
In which order do the nine actions stand if one goes row by row, and in which if one goes column by column?
+++ Another hint
Look at two actions that stand neither in the same row nor in the same column.
+++ Ours
We said that the product of all nine signs is the same, row by row and column by column. This uses that one may change the order of any two factors.

Exchange the two rows of cards, and then turn over the bottom row. Or turn over the bottom row first, and then exchange the rows. In the first case the cards that lie at the bottom at the end are turned over, in the second case the ones at the top. The two actions stand in different rows and in different columns of the table. No wish speaks of both of them, and so no wish says that their order does not matter.
:::

So the reason was right, and it said more than it seemed to say. It did not say that the wishes cannot be fulfilled. It said that they cannot be fulfilled *by things for which $xy = yx$*. A reason talks about a world, and in every sum of multiples $g_1f_1 + \dots$ we have used the rules of this world without a word.

Let us be exact. **Actions** are here ways to move the elements of some set, finite or infinite, such that each action done twice does nothing. One special action $J$ takes the place of $-1$: it moves at least one element, and its order with the others does not matter. Actions *fulfil* a list of wishes if those that occur in one wish can be done in any order, and if they give together nothing or $J$, as the wish demands.

:::try thin
Take a table with two rows and any number of columns, at least one. Show that actions do not help: if the wishes can be fulfilled by actions, then also by signs.
+++ A hint
Let $A$ and $B$ stand under each other. What does the wish of this column say about $B$?
+++ Ours
Let $A_1, \dots, A_m$ be the first row and $B_1, \dots, B_m$ the second one. The wish of a column says $A_jB_j = c_j$, where $c_j$ is $1$ or $J$. As $A_j$ twice does nothing, $B_j = c_jA_j$. So the second row gives
$$B_1\cdots B_m = c_1\cdots c_m\,A_1\cdots A_m .$$
With $r_1$ and $r_2$ for the wishes of the rows this says $r_2 = c_1\cdots c_mr_1$. Each side is nothing or $J$, depending on whether $J$ occurs in it an even or an odd number of times. As $J$ is not nothing, the equation is also true if one writes $-1$ for $J$. Then signs are enough: put $+$ everywhere in the first row except for the last box, which gets $r_1$. Then choose the second row so that the columns are right. The second row is right by the equation.
:::

What does the table with three rows have that this one does not have? Draw a point for each wish. In the table each sign occurs in exactly two wishes, one row and one column. So draw a line for each sign, between its two wishes. This makes six points and nine lines: every row is joined with every column.

It is an old puzzle. Three houses shall each be joined to the wells for water, gas and light, and no two pipes may cross. [In the plane this is impossible](A:comb.graphs.k5). With two houses it is easy, for any number of wells.

Alex Arkhipov found in 2012 that [this makes the whole difference](https://arxiv.org/abs/1209.3819). Let each sign occur in exactly two wishes, let the drawing hang together, and let an odd number of wishes demand $-1$, so that signs are impossible. Then actions can fulfil the wishes [exactly if the drawing cannot be made in the plane without crossings](https://arxiv.org/abs/2205.04645). A rough idea: letters of one wish may change places. So one can write them in the order in which the lines leave the point. If the drawing has no crossings, one can then put one wish into another along the lines, and at the end equal letters always stand side by side and cancel. Where lines have to cross, something like $xyxy$ can remain, and no wish says that this is nothing.

The nine actions are not only a trick with cards. Two players sit in two rooms and cannot talk to each other. A judge names a row to Ada and a column to Ben. Ada writes three signs into her row with the product $1$. Ben writes three signs into his column with the product that is demanded there. They win if they have the same sign in the box where row and column meet.

:::try rooms
Ada and Ben may agree on a plan before. A plan is a list for each of them that says which three signs to write for each of the three questions. Show that there is no plan for all nine pairs of questions. Find one for eight of them.
+++ A hint
Suppose that a plan always works. What do the two lists say about one box?
+++ Ours
A plan that always works gives each box one sign, the same for both. This is a solution of the six wishes, and there is none.

For eight, fill the table so that five wishes are fulfilled and only the last column is wrong. Ada follows this table. Ben does so too in the first two columns. In the last column he changes the bottom sign. Then only the question "last row, last column" goes wrong.
:::

David Mermin used such a table in 1990 to show how different the world of atoms is. Ada and Ben may take particles along that were prepared together. Instead of reading signs from a list each of them measures. Every measurement has one of two results, $+$ or $-$, and the measurements follow the rules of our nine actions. This gives each of them the right product. That the two signs in the common box agree does not follow from these rules. It depends on how the particles were prepared together. How this works is a matter of physics, and we leave it there. But [there is a preparation with which they win every time](https://arxiv.org/abs/1209.3819), although neither knows what the other was asked.

:::found
A reason uses rules, for example that the order does not matter. Where these rules do not hold, there can be a solution after all. The nine boxes can be filled, not with signs but with nine actions on four cards.
:::

# Only real numbers
@ What is a reason if there is a solution elsewhere?

Now back to $x^2 + 1 = 0$. There is no real solution, and there is no reason of the old kind, for $i$ is a solution elsewhere. But everybody knows why there is no real solution: *a square is never negative.* The new world has a new rule. So there should be new reasons.

**A real reason**, one with squares, for the equations $f_1 = \dots = f_m = 0$, with real coefficients, consists of polynomials $g_j$ and squares of polynomials with
$$-1 = p_1^2 + \dots + p_k^2 + g_1f_1 + \dots + g_mf_m .$$
Its **degree** is the largest degree of the $p_i^2$ and the $g_jf_j$. At a real solution the right side would be a sum of squares, so at least $0$. For $x^2 + 1 = 0$ we have $-1 = x^2 - (x^2 + 1)$.

:::piece rest
:::

Has the equation $x^4 - 4x + 3.2 = 0$ a real solution? *Pull $t$.* The square $(x^2 - t)^2$ takes away the term $x^4$, and the rest is what one must add to get $x^4 - 4x + 3.2$. Its curve is a parabola. The thin curve is the whole polynomial. If the rest is nowhere negative, it can be written with a square too, as $c\,(x - u)^2 + e$ with $c, e \ge 0$.

:::try quartic
Find a real reason for $x^4 - 4x + 3.2 = 0$, without a derivative.
+++ A hint
For $t = 1$ the rest is $2x^2 - 4x + 2.2$.
+++ Ours
We have
$$\begin{aligned} x^4 - 4x + 3.2 ={}& (x^2 - 1)^2 \\ &+ 2\,(x - 1)^2 + 0.2 . \end{aligned}$$
So $0.2$ plus two squares is $f$. Multiply by $5$:
$$-1 = 5\,(x^2-1)^2 + 10\,(x-1)^2 - 5f .$$
The factors $5$ and $10$ do not disturb. They are squares of real numbers.
:::

Is there always such a reason? For one unknown one can see it completely.

:::try twosquares
Let the real polynomial $p(x)$ be nowhere negative. Show that it is a sum of two squares of real polynomials.
+++ A hint
Which real zeros can $p$ have, and which complex ones? They come in pairs.
+++ Another hint
$(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2$.
+++ Ours
If $p = 0$, this is clear. Otherwise a real zero of $p$ must have an even multiplicity, for else $p$ would change its sign there. The other zeros come in pairs $u + vi$ and $u - vi$, and such a pair gives the factor $(x - u)^2 + v^2$. So $p$ is a positive number times a product of factors $(x - u)^2 + v^2$, where $v = 0$ is allowed. Each factor is a sum of two squares, and the number is one too. By the hint a product of sums of two squares is again a sum of two squares.
:::

:::try nozero
Let the polynomial $f(x)$ have no real zero. Find a real reason.
+++ A hint
Can $f$ have both signs? What do its factors look like, and how small can they be?
+++ Ours
A polynomial without a real zero is always positive or always negative. If it is negative, take $-f$. So let $f$ be positive. By the last task it is a number $c > 0$ times a product of factors $(x - u)^2 + v^2$, and here no $v$ is $0$, since $f$ has no real zero. Each factor is at least $v^2$. Let $e > 0$ be the product of $c$ and all these $v^2$, or just $c$ if there are no factors. Then $f$ is nowhere smaller than $e$. So $f - e$ is nowhere negative, and $f - e = p^2 + q^2$. Divide by $e$. Then
$$-1 = \Big(\frac{p}{\sqrt e}\Big)^2 + \Big(\frac{q}{\sqrt e}\Big)^2 - \frac1e f .$$
:::

With several unknowns this way is blocked. [There are polynomials that are nowhere negative and are not a sum of squares](A:x.logic.real.motzkin). But the theorem survives.

:::law Real numbers
Let $f_1, \dots, f_m$ be polynomials in $n$ unknowns with real coefficients. Either they have a common real zero, or there is a real reason: $-1$ is a sum of squares and of multiples of the $f_j$.
:::

[It was found by Krivine and by Stengle](A:logic.real.positivstellensatz), also for inequalities. The proof supposes that there is no real reason, and makes a larger field in which there is a solution. Its numbers have an order. Then one must come back to a solution in the real numbers.

## Squares and actions

Squares can also say something about actions. The table with nine signs asked for signs that do not exist. Here is a smaller question of this kind. Take four signs $a, a', b, b'$ and look at
$$S = ab + ab' + a'b - a'b' .$$
Has the equation $S = 3$ a solution? Has it one among other things than signs?

:::try classical
What is the largest value of $S$ for four signs?
+++ A hint
Write $S = a(b + b') + a'(b - b')$.
+++ Ours
If $b = b'$, then $b - b' = 0$ and $b + b' = \pm2$. If $b = -b'$, it is the other way round. So one of the two terms is $0$ and the other one is $2$ or $-2$. The largest value is $2$, and $S = 3$ is impossible.
:::

To do the same with actions we must be able to add them. So let the actions move vectors, for example lists of four numbers, and let them be linear. Then $a + b$ sends the vector $v$ to $av + bv$. "Turn over" becomes: change the sign. We suppose only that $a^2 = a'^2 = b^2 = b'^2 = 1$ and that $a$ and $a'$ may change places with $b$ and $b'$. Nothing is said about $bb'$ and $b'b$, or about $aa'$ and $a'a$. So one has to calculate carefully. But this is true:
$$\begin{aligned} 2\sqrt2 - S = \tfrac1{\sqrt2}\Big[ &\big(a - \tfrac{b+b'}{\sqrt2}\big)^2 \\ &+ \big(a' - \tfrac{b-b'}{\sqrt2}\big)^2\Big] . \end{aligned}$$

:::try roots
Check this equation. Where does one need $ab = ba$, and where does one *not* need $bb' = b'b$?
+++ A hint
First add $(b + b')^2$ and $(b - b')^2$, and leave every product in its order.
+++ Ours
$(b+b')^2 + (b-b')^2 = 2b^2 + 2b'^2 = 4$, for the products $bb'$ and $b'b$ cancel, in whatever order they stand. So the squares of the two fractions have the sum $2$. With $a^2 + a'^2 = 2$ the square brackets contain $4$ minus the mixed terms. Because $a$ and $a'$ may change places with $b$ and $b'$, these are
$$\tfrac2{\sqrt2}\big(a(b+b') + a'(b-b')\big) = \sqrt2\,S .$$
So the right side is $\frac1{\sqrt2}(4 - \sqrt2\,S) = 2\sqrt2 - S$. Nobody asked whether $bb' = b'b$ or $aa' = a'a$.
:::

What can a square say here? Let the four actions also be symmetric, that is $v \cdot Aw = Av \cdot w$ for all vectors. Let $M$ be a sum of these four actions, each multiplied by a real number. Then $M$ is symmetric too, and $v \cdot M^2v = Mv \cdot Mv \ge 0$. So $v \cdot Sv \le 2\sqrt2\,(v \cdot v)$ for every vector $v$, and $Sv = 3v$ is impossible for $v \ne 0$. For signs the bound was $2$. Between $2$ and $2\sqrt2 = 2.828\dots$ there is room. Is it used?

:::try reach
Write a number on each of the four places of the cards. Let $a$ exchange the rows, $a'$ change the signs in the bottom row, $p$ exchange the columns, and $q$ change the signs on the right. Take $b = \frac{p + q}{\sqrt2}$ and $b' = \frac{p - q}{\sqrt2}$. Show that $b^2 = b'^2 = 1$, and find a vector $v \ne 0$ with $Sv = 2\sqrt2\,v$.
+++ A hint
What is $pq + qp$? And what is $S$ in terms of $a, a', p, q$?
+++ Another hint
Which numbers stay the same if one exchanges rows *and* columns, and also if one changes the signs at the top right and at the bottom left?
+++ Ours
To exchange the columns and then change the signs on the right is the opposite of doing it in the other order. So $pq = -qp$, and $b^2 = \frac12(p^2 + pq + qp + q^2) = 1$, and the same for $b'$. Both $p$ and $q$ may change places with $a$ and $a'$, so $b$ and $b'$ may too.

We have $b + b' = \sqrt2\,p$ and $b - b' = \sqrt2\,q$. So $S = \sqrt2\,(ap + a'q)$. The action $ap$ moves each number to the opposite corner. The action $a'q$ changes the signs at the top right and at the bottom left, and twice at the bottom right. Let $v$ have $1$ at the top left and at the bottom right and $0$ at the two other places. Neither of the two actions changes it. So $Sv = \sqrt2\,(v + v) = 2\sqrt2\,v$.
:::

So the bound from the squares cannot be made smaller. In physics [the bound $2$ is due to John Bell](A:ana.quantum.bell), in this form to Clauser, Horne, Shimony and Holt, and [the bound $2\sqrt2$ to Boris Tsirelson](A:ana.quantum.tsirelson). There $S$ is put together from four expected values, one for each pair of measurements. For suitable measurements quantum mechanics predicts $2\sqrt2$. So if it is right, it cannot be that the particles carry signs that were fixed in advance, that what is measured far away does not matter, *and* that the signs have nothing to do with the choice of what is measured. For then the expected value is at most $2$. An experiment estimates each of the four expected values by an average of finitely many measurements. The sum of the first three averages minus the fourth can exceed $2$ by chance too, and one has to take this into account.

:::found
Each world has its own reasons. Among real numbers they may use squares, and then there is again always a solution or a reason. Some reasons with squares also hold for symmetric linear actions. In them one may change the order only where this is allowed.
:::

# Whole numbers
@ Is there a world in which nobody can give reasons?

We had fractions and signs, complex and real numbers, and actions. The oldest numbers are missing. Has an equation a solution in *whole numbers*?

There are good reasons here too. The best known are remainders. The equation $x^2 + y^2 = 4z + 3$ has no solution, because squares have the remainder $0$ or $1$ when they are divided by $4$. Are remainders enough?

:::try blind
Take $(2x + 1)(3x + 1) = 0$. Show that it has no solution in whole numbers, but that for every $m \ge 1$ there is a whole number $x$ for which $(2x+1)(3x+1)$ is divisible by $m$.
+++ A hint
If $m$ is odd, one of the two factors is enough. And if $m$ is a power of $2$?
+++ Another hint
Write $m = 2^k n$ with an odd number $n$. One may prescribe the remainder of $x$ modulo $2^k$ and modulo $n$ independently.
+++ Ours
The solutions are $-\frac12$ and $-\frac13$, and they are not whole.

Let $m = 2^kn$ with $n$ odd. As $2$ and $n$ have no common divisor except $1$ and $-1$, there is $x$ for which $2x + 1$ is divisible by $n$. In the same way there is $x$ for which $3x + 1$ is divisible by $2^k$. By [the Chinese remainder theorem](A:ring.crt.family) one $x$ does both. Then the product is divisible by $m$.
:::

Here it is easy to find another reason. But we look for *one kind* of reason that is enough for all equations. How could one know that there is none?

What do we expect of a reason, whatever it is? It is a finite text. Somebody can check it without having any ideas, so a program can do it. And if there is a solution, there is no reason. We ask no more than this.

:::try two
Take polynomial equations whose coefficients are whole numbers, written as a finite list of terms. We look for whole numbers as values of all unknowns. Suppose that there is a kind of reason such that every one of these equations without a solution has one. Describe a program that decides for each of these equations whether it has a solution.
+++ A hint
A program can go through all lists of whole numbers, one after another. What else can it go through?
+++ Another hint
Neither of the two searches alone tells when to stop.
+++ Ours
All lists of $n$ whole numbers can be put in one sequence, and so can all finite texts. The program tests in turn the first list, the first text, the second list, the second text, and so on. For each list it looks whether it is a solution. For each text it looks whether it is a reason. One of the two exists. So after finitely many steps it finds a solution or a reason. Then it stops and knows the answer.
:::

David Hilbert asked for such a program in 1900. It was the tenth of his famous problems. In 1970 Yuri Matiyasevich completed a proof on which Martin Davis, Hilary Putnam and Julia Robinson had worked for many years: [there is no such program](A:logic.diagonal.mrdp).

:::law No reasons for whole numbers
Whatever one calls a reason: if a program can check it, and if no equation with a solution has one, then some polynomial equation with whole numbers as coefficients has no solution in whole numbers and has no reason either.
:::

This is not a remark about our patience. There is an equation with nothing to find, and with nothing to say about it in the language that was chosen. If one takes a larger language, this equation may get a reason. But then there is another one.

The two searches also tell what was good about the complex numbers. Let the coefficients be fractions. Then one can look for solutions among the zeros of polynomials in one unknown with fractions as coefficients, where the polynomial $0$ is not allowed. These numbers can be put in a list, and [if there is any complex solution, there is one among them](R:dev.ring.zeros.denominators.one-denominator). A reason can have fractions as coefficients too: for a fixed degree its coefficients only have to satisfy linear equations with fractions, and such equations have a solution among the fractions if they have one among the complex numbers. And how does a program see that it has found a solution? It goes through all lists $h_1(x_1), \dots, h_n(x_n)$ of such polynomials that are not constant, and adds them to the equations. If the longer list is open, there is a solution. This can be calculated. Divide by $h_1, \dots, h_n$ one after the other, each time in its own unknown, and keep the remainder. This is a linear operation. It gives $0$ for every multiple of an $h_i$, and it changes a polynomial only by a sum of such multiples. Let $f_1, \dots, f_r$ be the given polynomials. Take the finitely many products $m$ of unknowns in which the exponent of each $x_i$ is less than the degree of $h_i$, and calculate the remainders of all $m f_j$. Then $1$ is a sum of multiples of the $f_j$ and the $h_i$ exactly if it is a sum of these remainders, each multiplied by a fraction. For in a sum of multiples one may first replace the factor of each $f_j$ by its remainder, and then take remainders on both sides. In the other direction one adds the multiples of the $h_i$ again. So linear equations with fractions decide. So here both searches together always come to an end. *That there is always a solution or a reason, and that one can decide, belong together*, at least if a program can check the solutions as well. Can it always?

:::try unequal
Go back to the actions. Write a letter for each sign of the list. From the wishes $ab = 1$ and $ab = J$, for example, follows $J = 1$. Suppose now that some list of wishes cannot be fulfilled by actions on any set. Show that there is always a finite calculation that says $J = 1$. It changes words made of letters, step by step. It may use only the wishes, that a letter twice, or $J$ twice, can be put in or taken out, that letters of one wish may change places, and that $J$ may change places with every letter.
+++ A hint
Suppose that no calculation says $J = 1$. One needs a set with actions, and there is nothing to make it of except the letters themselves. The letters can be written in a row.
+++ Another hint
Take all words in the letters and $J$. Two words are the same if such a calculation leads from one to the other. What does a letter do to a word?
+++ Ours
Suppose that no such calculation leads from $J$ to the empty word. We make a set and actions on it that fulfil the wishes. The elements are the words, where two count as the same if a calculation leads from one to the other. A letter acts on a word by being written in front of it. If two words are the same, they are so after this too.

Each letter twice does nothing. Letters of one wish may change places, and together they do what the wish demands, for a calculation says so. $J$ may change places with all others. And $J$ moves the empty word, because $J$ and the empty word are not the same. So the wishes are fulfilled, against the assumption.
:::

So for actions on arbitrary sets there is always a reason if there is no solution. The trouble is on the other side. The set that we made may be infinite, and nobody can check it by looking at all of it. William Slofstra proved in 2016 that [no program decides whether wishes can be fulfilled by actions](https://arxiv.org/abs/1606.03140), and a year later the same for actions that are linear on [a space of finite dimension](https://arxiv.org/abs/1703.08618). From now on let the actions again move the elements of any set. Then a "no" always has a reason, as we have just seen. What about a "yes"?

:::try mirror
Choose a kind of text that shall show that a list of wishes *can* be fulfilled by actions. A program must be able to check it, and no list that cannot be fulfilled may have one. Suppose that no program decides which lists can be fulfilled. Show that some list can be fulfilled and has no such text.
+++ A hint
Use the two searches again.
+++ Ours
Suppose that each list that can be fulfilled had such a text. Every list that cannot be fulfilled has a reason, by the last task, and a program can check a calculation. So the program with the two searches would always stop, and it would decide which lists can be fulfilled. We supposed that there is no such program.
:::

Whole numbers and actions on arbitrary sets are mirror images. For whole numbers a solution can always be shown, but no kind of reason that a program can check explains every "nothing to find". For actions "nothing to find" can always be explained, but no kind of proof that a program can check shows every solution.

:::answer 3
Signs, finite puzzles, complex numbers, real numbers, actions, whole numbers. **If there is no solution, is there always a reason?**
:::

:::ours
It depends on where one looks for solutions, and a reason must use the rules of this place.

- Linear equations over a field have a solution in the field, or else a sum of the equations, each multiplied by a number from the field, says $0 = 1$.
- For finite puzzles and for complex numbers the multiples are formed with polynomials. Always a solution or a reason, if for a finite puzzle the equations that allow only the possible values are in the list.
- Among real numbers one needs squares, and with them there is again always a solution or a reason.
- For actions on arbitrary sets there is always a reason if there is no solution. But no kind of proof that a program can check shows every solution.
- Among whole numbers, for polynomial equations with whole numbers as coefficients, no kind of reason that a program can check is enough.

A reason that was found in one world need not hold in another one. The table with nine signs is impossible and can be laid with four cards. And where there is no reason up to a given degree, there is a ghost, which passes every test by sums of multiples up to this degree.
:::

:::found
If there is always a solution or a reason, and a program can check both, then a program can decide. For whole numbers no program can. So for each kind of reason that a program can check, some equation has neither.
:::

# Your turn
@ In which world does the reason lie?

:::try odd
Four points in the plane. Can all six distances between them be odd whole numbers?
+++ A hint
Let $u, v, w$ be the vectors from one point to the three others. They lie in a plane. What does this say about the numbers $u \cdot u$, $u \cdot v$ and so on?
+++ Another hint
The table of the nine numbers $2\,u \cdot v$ has the determinant $0$. Express them by distances. Which remainder does the square of an odd number leave when one divides by $8$?
+++ Ours
No. The three vectors lie in a plane, so $\alpha u + \beta v + \gamma w = 0$ with numbers that are not all $0$. Therefore the columns of the table
$$\begin{pmatrix} 2u\cdot u & 2u\cdot v & 2u\cdot w \\ 2v\cdot u & 2v\cdot v & 2v\cdot w \\ 2w\cdot u & 2w\cdot v & 2w\cdot w \end{pmatrix}$$
are dependent, and its determinant is $0$.

We have $2u\cdot v = |u|^2 + |v|^2 - |u - v|^2$, and these are squares of distances. The square of an odd number leaves the remainder $1$ modulo $8$. So all entries are whole numbers. On the diagonal they leave the remainder $2$ and elsewhere $1 + 1 - 1 = 1$. The determinant of the table with $2$ on the diagonal and $1$ elsewhere is $4$. So our determinant leaves the remainder $4$ and is not $0$.

In the remainders modulo $8$ the reason is one line long. With real numbers alone one would find nothing, for with distances that are not whole there are many solutions.
:::

A star with five points, drawn without lifting the pen: five straight lines, each of which crosses the four others. This makes ten points, five tips and five inside, with four of them on each line. The product along a line shall be the sign in the circle at its end.

:::piece star
:::

:::try star
Can signs do it? Can actions? For the second question lay eight cards at the corners of a cube.
+++ A hint
On how many lines does each of the ten points lie?
+++ Another hint
For the actions: a cube has three directions. Three simple actions exchange opposite sides of the cube. Three others turn over the four cards on one side. Their order matters only if they belong to the same direction.
+++ Ours
Signs cannot do it. Each point lies on exactly two lines. If one multiplies all five wishes, each sign occurs twice, and on the right side stands $-1$.

Actions can. Let $X_1, X_2, X_3$ exchange the cards along the three directions of the cube. Let $Z_1, Z_2, Z_3$ turn over the four cards on the far side in this direction. As for the four cards, $X_iZ_i = J\,Z_iX_i$, where $J$ turns over all cards. For different directions the order does not matter. Take the four lines
$$\begin{aligned} &X_1,\; X_2,\; X_3,\; X_1X_2X_3 \\ &X_1,\; Z_2,\; Z_3,\; X_1Z_2Z_3 \\ &Z_1,\; X_2,\; Z_3,\; Z_1X_2Z_3 \\ &Z_1,\; Z_2,\; X_3,\; Z_1Z_2X_3 . \end{aligned}$$
Any two of them share one action. In each line the order does not matter, and the four together do nothing. The fifth line consists of the four products at the end, one from each of the other lines. Any two of these products contain $X$ and $Z$ against each other in two directions. So $J$ comes in twice, and they may change places. Now do all four. In the first direction stand $X_1X_1Z_1Z_1$, which is nothing, and in the third $X_3Z_3Z_3X_3$, nothing again. In the second one stand $X_2Z_2X_2Z_2 = J$. So the fifth line gives $J$.

This fits Arkhipov's theorem. Make a drawing with a point for each line of the star. Any two lines cross, so each two of the five points are joined. [This cannot be drawn in the plane without crossings](A:comb.graphs.k5).
:::

:::try triangle
Three people take sides, each for $1$ or $-1$, and each two of them want to be on different sides. The equations are $a^2 = b^2 = c^2 = 1$ and $ab = bc = ca = -1$. Find a ghost of degree $2$. Then find a real reason of degree $2$. Why is this no contradiction?
+++ A hint
A ghost of degree $2$ is given by its values at $1$, $a$, $b$, $c$, the three squares and the three products. Which of them are prescribed?
+++ Another hint
Which square would have a negative value?
+++ Ours
Let $L(1) = L(a^2) = L(b^2) = L(c^2) = 1$ and $L(ab) = L(bc) = L(ca) = -1$, and $L(a) = L(b) = L(c) = 0$. The polynomials of the list have the degree $2$, so up to degree $2$ one may multiply them only by numbers. All conditions hold. So there is no reason of degree $2$ in the old sense.

But $(a + b + c)^2 = a^2 + b^2 + c^2 + 2(ab + bc + ca)$, and this is $\sim 3 - 6 = -3$. So $-1 \sim \frac13(a+b+c)^2$. This is a real reason of degree $2$.

The two do not contradict each other, because $L\big((a+b+c)^2\big) = -3$. Our ghost does not know that squares are not negative. A ghost for real reasons would have to know it, and there is none.
:::

:::try pigeons
There are $n + 1$ pigeons and $n$ holes, with $n \ge 1$. Each pigeon sits in exactly one hole, and no two in the same. Let $x_{ph}$ be $1$ if pigeon $p$ sits in hole $h$. The equations are $\sum_h x_{ph} = 1$ for each pigeon, $x_{ph}x_{qh} = 0$ for two pigeons and a hole, and $x_{ph}^2 = x_{ph}$. Everybody knows that this is impossible. Find a reason of degree $2$. In which world does it lie?
+++ A hint
In each hole there is at most one pigeon. Try squares, one for each hole.
+++ Another hint
Expand $\big(1 - \sum_p x_{ph}\big)^2$, the square of the number of free places in the hole, with the help of the equations, and then add over all holes.
+++ Ours
We write $\sim$ again for "equal up to a sum of multiples of the equations". For a hole $h$ let $s_h = \sum_p x_{ph}$. The mixed products in $s_h^2$ are $\sim 0$, and $x_{ph}^2 \sim x_{ph}$. So $s_h^2 \sim s_h$, and
$$(1 - s_h)^2 \sim 1 - 2s_h + s_h = 1 - s_h .$$
The sum of all $s_h$ is the sum over all pigeons of $\sum_h x_{ph} \sim 1$, so it is $\sim n + 1$. Together
$$\sum_h (1 - s_h)^2 \sim n - (n + 1) = -1 .$$
This is a real reason, and its degree is $2$ for every $n \ge 1$. The left side counts the empty holes, and it says that there are $-1$ of them.
:::

## Still open

A finite puzzle without a solution always has a reason, but it may be as long as the search. Is there a kind of reason that is always *short*? Let us say exactly what we ask. The puzzles are lists of conditions like those for the party: each one is a list of statements of the form "this person comes" or "this person does not come", and asks that at least one of them is true. All conditions have to hold together. The size of a puzzle is the length of its list, letter by letter. One program checks reasons, and its time grows no faster than some power of the size of the puzzle and the length of the reason. Every puzzle without a solution has a reason, and no other puzzle has one. The length of the shortest reason grows no faster than some power of the size of the puzzle. Take sums of multiples over the complex numbers, and $2k + 1$ people who want to form pairs. A search that writes down all products of unknowns up to the degree that is needed has too much to write, for their number grows faster than any power of $k$. How many terms one reason needs, this does not say. Whether some kind of reason is always short, nobody knows. [The questions for which a "yes" has a short text that can be checked quickly](A:logic.complexity.np) are called NP. Here one asks for such texts for the "no". [Every question in NP can be translated quickly into a puzzle of our kind](A:logic.complexity.cook-levin). So short reasons for all these puzzles without a solution would give short texts for the "no" to every question in NP, and the other way round. This is the question whether NP and coNP are the same.

For whole numbers there is no program. For fractions the same question was open for half a century. In 2026 a preprint claimed that there is none for them either. [A paper by Zhi-Wei Sun](https://arxiv.org/abs/2610.20691), in its version of December 2026, builds on it and says that this is so already for $27$ unknowns. This is new and has not been examined for long.
