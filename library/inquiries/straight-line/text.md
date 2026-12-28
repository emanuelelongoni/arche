title: Two stones
question: What can be learnt from measurements that are all wrong?
design: straight-line
needs: vectors with n coordinates and right angles between them, the shadow of a point on a subspace, the mean of a random number and that means add, integration by parts, partial derivatives
colour: #8a3b12
form: chapters

# Two weighings
@ What is the best use of a bad balance?

You have a balance with two pans and two stones. The balance shows by how much the left pan is heavier than the right one, and it is always a little wrong. Its errors have the mean $0$, and the mean of their squares is always the same, whatever lies in the pans. Call it $\sigma^2$. So $\sigma$ is the typical error of a weighing.

There is time for two weighings. You could weigh one stone and then the other. Then you know each of them with the typical error $\sigma$.

*Can you do better?* The balance does not get better, and there is no third weighing.

:::try pair
Find a better way to use the two weighings.
+++ A hint
In your first plan one of the pans was empty all the time.
+++ Another hint
Weigh both stones together. What could one do with the second weighing?
+++ Ours
First put both stones into the left pan, then one into the left and the other into the right. If the weights are $a$ and $b$, you read
$$S = a + b + \varepsilon_1, \qquad D = a - b + \varepsilon_2 ,$$
with two errors $\varepsilon_1$ and $\varepsilon_2$. So $\frac{S + D}2 = a + \frac{\varepsilon_1 + \varepsilon_2}2$ and $\frac{S-D}2 = b + \frac{\varepsilon_1 - \varepsilon_2}2$.

How large is the error now? The mean of $(\varepsilon_1 + \varepsilon_2)^2$ is $\sigma^2 + \sigma^2$ plus twice the mean of $\varepsilon_1\varepsilon_2$. If the two errors have nothing to do with each other, this last mean is $0$. So the mean square error of $\frac{S+D}2$ is $\frac{2\sigma^2}4 = \frac{\sigma^2}2$. For $b$ it is the same.
:::

Both stones are known more precisely than before, and yet *no weighing has become more precise*. In the first plan the second weighing said nothing about the first stone. Now both weighings speak about both stones.

We have used one thing about the errors. We say that two errors *do not hang together* if the mean of their product is $0$. Independent errors with the mean $0$ are of this kind. Until further notice all errors have the mean $0$ and the mean square $\sigma^2$, and no two of them hang together.

:::piece scales
:::

*Four stones and four weighings.* Press a field to put a stone into the left pan, into the right one, or nowhere. At the beginning each stone is weighed alone. How sure can you become of all four?

:::try four
Find the best plan for four stones that you can. How many weighings would one need to be as sure as that if each stone were always weighed alone?
+++ A hint
For two stones the rows were $+\,+$ and $+\,-$. Put this small table into a larger one, several times.
+++ Ours
Put all four into the pans every time, with the signs
$$\begin{array}{cccc}+&+&+&+\\+&+&-&-\\+&-&+&-\\+&-&-&+\end{array}$$
($+$ is the left pan). For the first stone add up all four results and divide by $4$. The others cancel, since each of them lies on the left as often as on the right. What remains of the errors is $\frac14(\varepsilon_1 + \varepsilon_2 + \varepsilon_3 + \varepsilon_4)$, with the mean square $\frac{4\sigma^2}{16} = \frac{\sigma^2}4$. For the third stone take the results with the signs of its column, $+, -, +, -$, and divide by $4$. The same happens.

The typical error is half of $\sigma$, for all four stones. If one weighs a stone alone, one needs four weighings for that, so sixteen for all.
:::

:::answer 0
A first answer, however rough. **What can be learnt from measurements that are all wrong?** Every number that the balance shows is wrong, and nobody knows by how much. What makes some plans better than others?
:::

# The shortest list
@ How does one see how sure an answer is?

Each of our answers was a *list of weights*. For the first stone we took the results with the weights $\left(\frac12, \frac12\right)$ and added them up. If one weighs it alone, the weights are $(1, 0)$.

In general let $Y_1, \dots, Y_n$ be the results, and take $a_1Y_1 + \dots + a_nY_n$ as the answer. Its error is $a_1\varepsilon_1 + \dots + a_n\varepsilon_n$. In the square of this sum the mixed products have the mean $0$, and what remains is
$$\left(a_1^2 + a_2^2 + \dots + a_n^2\right)\sigma^2 .$$
That is $\sigma^2$ times the square of a length, the length of the list $a$ as an arrow in the space with $n$ dimensions.

:::law How sure an answer is
Let the errors have the mean $0$ and the mean square $\sigma^2$, and let no two hang together. If the answer $a_1Y_1 + \dots + a_nY_n$ is right on average, then its typical error is $\sigma$ times the length of the list $(a_1, \dots, a_n)$.
:::

The list $\left(\frac12, \frac12\right)$ is shorter than $(1, 0)$. That is the whole secret of the two stones. *Whoever wants to be sure must look for a short list.*

:::try average
Somebody measures the same length $n$ times. An answer that is right on average, whatever the length is, needs weights with the sum $1$. Which list is the shortest, and how long is it?
+++ A hint
Write $a_i = \frac1n + d_i$. What is the sum of the $d_i$?
+++ Ours
The $d_i$ have the sum $0$. So the sum of the squares is $\sum\left(\frac1n + d_i\right)^2 = \frac1n + \frac2n\sum d_i + \sum d_i^2 = \frac1n + \sum d_i^2$. It is smallest if all $d_i$ are $0$. The best answer is the plain average, and its typical error is $\frac\sigma{\sqrt n}$.
:::

Now give the two stones a third weighing. First weigh the stone $a$, then the stone $b$, then both together. Now there are many ways to compute $a$. One can take the first result alone. One can take the third minus the second. One can mix.

:::try third
Find all lists $(w_1, w_2, w_3)$ that are right on average for the first stone, whatever the two weights are. Which one is the shortest?
+++ A hint
The mean of $w_1Y_1 + w_2Y_2 + w_3Y_3$ is $w_1a + w_2b + w_3(a + b)$. When is this $a$ for all $a$ and $b$?
+++ Ours
One needs $w_1 + w_3 = 1$ and $w_2 + w_3 = 0$. So the lists are $(1 - t,\ -t,\ t)$, with any number $t$. In space they form a straight line.

The square of the length is $(1-t)^2 + 2t^2$, and this is smallest for $t = \frac13$. So
$$\tfrac23Y_1 - \tfrac13Y_2 + \tfrac13Y_3$$
is the best answer, with the mean square error $\frac23\sigma^2$. Even the second stone, weighed alone, helps us to know the first one.
:::

:::piece weights
:::

*Move along the line of all lists that are right on average.* The distance from the point $0$ is the typical error.

The shortest way from a point to a line meets it at a right angle, and that is all one has to know. Let the unknown numbers be $\theta_1, \dots, \theta_r$. Suppose that the true value of each measurement is a known combination of them. Then the list of the $n$ true values is $\theta_1x_1 + \dots + \theta_rx_r$, with known arrows $x_1, \dots, x_r$ in the space with $n$ dimensions. For the three weighings they are $x_1 = (1, 0, 1)$ and $x_2 = (0, 1, 1)$. All possible lists of true values form a subspace $W$. Two lists $a$ and $a'$ are right on average for the same quantity exactly if they give the same number for each point of $W$, so if $a - a'$ is perpendicular to $W$.

:::law The shortest list
Among all lists that are right on average for a given quantity there is, if there is any at all, exactly one that lies in $W$. It is the shortest. It is the shadow on $W$ of each of the others.
:::

:::try gauss
Prove it.
+++ A hint
Let $a$ be one of the lists and $a_0$ its shadow on $W$. In which direction does $a - a_0$ point?
+++ Ours
Let $a_0$ be the foot of the perpendicular from $a$ to $W$. Then $a - a_0$ is perpendicular to $W$, so $a_0$ is right on average too. If $a'$ is another list that is right on average, then $a' - a_0$ is also perpendicular to $W$. As $a_0$ lies in $W$, there is a right angle at $a_0$, and by Pythagoras
$$|a'|^2 = |a_0|^2 + |a' - a_0|^2 .$$
So $a_0$ is shorter than every other one. If $a'$ lies in $W$ as well, then $a' - a_0$ lies in $W$ and is perpendicular to it, so it is $0$.
:::

This is the theorem of Gauss and Markov. It also says how one may calculate. As $a_0$ lies in $W$, it gives the same number for the results $Y$ as for the shadow $PY$ of $Y$ on $W$. So replace the results by the nearest point of $W$, and read off from it what you want to know. This is the famous method of *least squares*. The squares are not there because somebody liked them. They come from the length of the lists.

:::try unequal
Two instruments measure the same length. The errors have the mean squares $1$ and $9$, and they do not hang together. Is it worth while to use the bad one? What happens if one simply takes the average of the two?
+++ A hint
With the weights $w$ and $1 - w$ the mean square error is $w^2 + 9(1-w)^2$.
+++ Ours
It is smallest for $w = \frac9{10}$, and then it is $0.81 + 0.09 = 0.9$. So the bad instrument helps a little. The plain average has $\frac{1 + 9}4 = 2.5$, and that is much worse than the good instrument alone.

In general the weights should be proportional to $\frac1{\sigma_1^2}, \frac1{\sigma_2^2}, \dots$, and the numbers $\frac1{\sigma_i^2}$ add up: here $1 + \frac19 = \frac1{0.9}$. *No measurement is so bad that it must be thrown away*, if one knows how bad it is.
:::

# Before the first result
@ What can one decide before one has measured anything?

The length of a list does not depend on the results. So one can know how sure one will be before one begins. Only the plan counts.

Take one of the stones and its column in the plan, the arrow $x_1$ whose entries are $+1$, $-1$ and $0$. When is this stone known well? It must be possible to tell it apart from the others.

:::law How far a column sticks out
Let $p$ be the part of $x_1$ that is perpendicular to all the other columns $x_2, \dots, x_r$. If $p \neq 0$, the shortest list for $\theta_1$ that is right on average has the length $\frac1{|p|}$. If $p = 0$, there is no such list.
:::

:::try column
Prove it.
+++ A hint
A list $a$ is right on average for $\theta_1$ exactly if $a\cdot x_1 = 1$ and $a$ is perpendicular to the other columns.
+++ Ours
Let $a$ be such a list. It is perpendicular to the part of $x_1$ that lies in the span of the other columns, so $1 = a\cdot x_1 = a\cdot p \le |a|\,|p|$. So $p \ne 0$ and $|a| \ge \frac1{|p|}$. Conversely, if $p \ne 0$, then $a = \frac p{|p|^2}$ is such a list, since $p\cdot x_1 = |p|^2$, and it has the length $\frac1{|p|}$.
:::

With $n$ weighings the entries of $x_1$ are at most $1$ in size, so $|p| \le |x_1| \le \sqrt n$. *Nobody can know a stone better than with the typical error $\frac\sigma{\sqrt n}$ after $n$ weighings*, however cleverly it is done. This is as sure as if one had weighed it alone $n$ times. The wonder is that one can reach it for $n$ stones at the same time. For this all entries must be $\pm1$, and all columns must be perpendicular to each other.

:::try six
A square table of signs has perpendicular columns. For which sizes $n$ is this possible? There is one for $2$ and one for $4$. Show that for $n \geq 3$ the size must be a multiple of $4$. And make a table for $8$.
+++ A hint
Take three columns. By changing all signs in a row, make the first column all $+$. In how many rows do the other two columns show $+\,+$, $+\,-$, $-\,+$, $-\,-$?
+++ Another hint
For the table of size $8$: how did you get from $2$ to $4$?
+++ Ours
To change all signs in a row does not change the products of the columns. So let the first column consist of $+$ only. The four kinds of rows occur $p$, $q$, $r$ and $s$ times. The second column is perpendicular to the first, so $p + q = r + s$. The third is too, so $p + r = q + s$. The second and the third are perpendicular, so $p + s = q + r$. From the first two one gets $p = s$ and $q = r$, and with the last one $p = q$. All four are equal, and $n = 4p$.

If $H$ is a table for $n$, then
$$\begin{array}{rr}H & H\\ H & -H\end{array}$$
is one for $2n$: two columns from the same half give twice the product that they had, and two from different halves give the product once with $+$ and once with $-$. So there are tables for $2, 4, 8, 16, \dots$
:::

There is a sobering side to this. *To halve the typical error of the best plan one needs four times as many weighings.* The first few weighings are worth much, and the hundredth hardly anything. That is why a better plan is often worth more than more work: the plan with all stones in the pans gives for eight weighings what the plan with single stones gives for sixty-four.

Six stones cannot all be known as well as possible with six weighings. For eight one can.

## Where should one stand?

The same law tells where to measure. Something grows evenly, $y = \alpha + \beta x$, and at the places $x_1, \dots, x_n$ of your choice you measure $y$ with an error. How sure is the slope $\beta$? The columns are $(x_1, \dots, x_n)$ and $(1, \dots, 1)$.

:::try slope
What is the part of the first column that is perpendicular to the second? Where should one measure, if all places lie between $-1$ and $1$?
+++ A hint
To be perpendicular to $(1, \dots, 1)$ means to have the sum $0$.
+++ Ours
Subtract the average $\bar x$: the part is $(x_1 - \bar x, \dots, x_n - \bar x)$. So the mean square error of the slope, if not all places are the same, is
$$\frac{\sigma^2}{(x_1 - \bar x)^2 + \dots + (x_n - \bar x)^2} .$$
One should make the sum of these squares as large as possible. It is at most $x_1^2 + \dots + x_n^2 \le n$, and for an even $n$ one reaches $n$ if half of the places are at $-1$ and half at $1$. *All in the middle is useless, and evenly spread is not the best.*
:::

:::piece places
:::

*Move the six places.* The band shows how sure one will be of the height at each place, before anything has been measured. Look also at what happens beyond the last place.

:::try beyond
Let $\bar x = 0$, and let $X > 0$ be the sum of the squares of the places. Show that the height of the line at the place $x$ has the mean square error $\sigma^2\left(\frac1n + \frac{x^2}X\right)$. What does this say about looking into the future?
+++ A hint
The best answer for the height is $\hat\alpha + \hat\beta x$. Which lists belong to $\hat\alpha$ and to $\hat\beta$?
+++ Ours
The lists are $\frac1n(1, \dots, 1)$ and $\frac1X(x_1, \dots, x_n)$. They are perpendicular, since the sum of the places is $0$. The list for the height at $x$ is the first plus $x$ times the second. By Pythagoras the square of its length is $\frac1n + \frac{x^2}X$.

In the middle one is as sure as with $n$ measurements at the place itself. Outside, the error grows with the distance, and far away in proportion to it. And this is still the friendly case, in which the growth really is even.
:::

There is something uncanny in the best plan. Whoever measures only at the two ends knows the slope best, *if* there is a slope. If the line is in truth a curve, this plan will never show it. We shall come back to that.

:::answer 1
**What can be learnt from measurements that are all wrong?** You can say now how sure an answer is, before you have measured. What decides it? What do you still have to know about the errors?
:::

# Three angles
@ How large are the errors, if nobody knows the truth?

All our answers have the form "$\sigma$ times a length". But who tells us $\sigma$? To see the error of a measurement one must know the truth, and if one knew it, one would not measure.

Somebody measures the three angles of a triangle on a sheet of paper, each once. The results are
$$61^\circ, \qquad 52^\circ, \qquad 70^\circ .$$
Nothing was measured twice, and nobody knows the true angles.

:::try angles
What do these three numbers say about the instrument? Give a number for $\sigma^2$. And give better values for the angles.
+++ A hint
There is something that one knows about the true angles.
+++ Another hint
The three errors have a known sum. What is the mean of its square?
+++ Ours
The true angles have the sum $180$, and the results have the sum $183$. So $\varepsilon_1 + \varepsilon_2 + \varepsilon_3 = 3$. The mean of $(\varepsilon_1 + \varepsilon_2 + \varepsilon_3)^2$ is $3\sigma^2$. We have seen the value $9$ of this square. So $\sigma^2$ is about $3$, and the typical error is about $1.7$ degrees. This is a rough answer, from a single number, but it is right on average.

For better angles share the excess: $60^\circ, 51^\circ, 69^\circ$. This is the nearest point with the sum $180$. The mean square error of each falls from $\sigma^2$ to $\frac23\sigma^2$. For take $a$ to be the list $\left(\frac23, -\frac13, -\frac13\right)$, which gives the first angle up to a known constant; its length squared is $\frac{4 + 1 + 1}9$.
:::

The truth lies in a plane, because we know the sum. The results do not lie in it. What sticks out of the plane *cannot come from the truth*. It is pure error, and one can look at it.

:::law What sticks out
Let the true values form a point of a subspace $W$ with $r$ dimensions, in the space with $n > r$ dimensions. Let the errors have the mean $0$ and the mean square $\sigma^2$, and let no two hang together. Let $PY$ be the shadow of the results $Y$ on $W$. Then the mean of $|Y - PY|^2$ is $(n - r)\,\sigma^2$.
:::

:::try residual
Prove it. (For the angles subtract $60$ from each result, so that the plane goes through $0$.)
+++ A hint
$Y$ is the true point $\mu$ plus the error $\varepsilon$. What is $Y - PY$?
+++ Another hint
Choose $n - r$ arrows of length $1$ that are perpendicular to $W$ and to each other. What are the coordinates of $Y - PY$ in these directions?
+++ Ours
As $P\mu = \mu$, we have $Y - PY = \varepsilon - P\varepsilon$. Let $u_1, \dots, u_{n-r}$ be the arrows of the hint. Then
$$|Y - PY|^2 = (u_1\cdot\varepsilon)^2 + \dots + (u_{n-r}\cdot\varepsilon)^2 .$$
Each $u_i$ is a list of length $1$. So each of these squares has the mean $\sigma^2$, and there are $n - r$ of them.
:::

So divide the squared length of what sticks out by the number of its dimensions, and not by the number of measurements. For $n$ measurements of one single length, $W$ is the line of all $(m, m, \dots, m)$, and one divides by $n - 1$. This explains a riddle that troubles everybody who meets it at school or on a calculator.

:::try minusone
Two measurements of one length have errors that are $+1$ or $-1$, independently, with equal chances. So $\sigma^2 = 1$. Go through the four cases. What is the mean of $(Y_1 - \bar Y)^2 + (Y_2 - \bar Y)^2$, where $\bar Y$ is the average? Where has the rest gone?
+++ Ours
If the errors agree, both results are the same and the sum is $0$. If they differ, the sum is $1 + 1 = 2$. So the mean is $1 = (2 - 1)\sigma^2$.

The average $\bar Y$ lies closer to the two results than the truth does, for it was made from them. The squared distance of the results from the truth is always $2$. On average half of it is swallowed by the average, and only the other half can be seen.
:::

*A measurement that is not needed for the answer tells how good the answer is.* Whoever measures only as much as is needed, two angles of a triangle, has an answer and no idea how wrong it is.

# Round
@ When do two parts of the data know nothing of each other?

Now we use the same data twice. From $PY$ comes the answer, and from $Y - PY$ comes the size of the error. Is this honest? Perhaps a lucky day gives a wrong answer together with a small error, and we are proud of it.

Look at the two measurements with the errors $\pm1$ once more.

:::try spoiled
Somebody tells you that the average is wrong by $1$. What do you know about $Y_1 - Y_2$?
+++ Ours
Then both errors are $+1$ or both are $-1$. So $Y_1 - Y_2 = 0$. *If the average is wrong, the two results agree perfectly.* That is the worst that can happen. The two sums $\varepsilon_1 + \varepsilon_2$ and $\varepsilon_1 - \varepsilon_2$ do not hang together in our sense, since the mean of their product is $1 - 1 = 0$. And still one of them tells everything about the size of the other.
:::

So a right angle between two lists is not enough. For which errors is it enough? Think of $(\varepsilon_1, \varepsilon_2)$ as a dart on a board, with the two errors as its coordinates. The sum and the difference of the errors are, up to the factor $\sqrt2$, the coordinates of the same dart for somebody whose head is tilted by $45^\circ$. We want the coordinates to be independent for both. It would certainly be enough if the cloud of darts looked the same from all sides.

:::piece cloud
:::

*Choose a law for the errors, and turn the axes.* The two numbers compare the darts near the middle of the first axis with those far out. If the coordinates are independent, they should agree.

:::try maxwell
Two errors are independent, each with the same density $f$, which is continuous and never $0$. Suppose that their common density $f(x)\,f(y)$ depends only on the distance from the middle, $\sqrt{x^2 + y^2}$. Which $f$ are possible?
+++ A hint
Compare the point $(x, y)$ with the point $\left(\sqrt{x^2 + y^2},\, 0\right)$.
+++ Another hint
Let $h(u) = \ln\frac{f(\sqrt u)}{f(0)}$ for $u \ge 0$. What is $h(u) + h(v)$?
+++ Ours
The two points of the hint have the same distance from the middle. So $f(x)f(y) = f\left(\sqrt{x^2+y^2}\right)f(0)$. Divide by $f(0)^2$ and take logarithms: with $u = x^2$ and $v = y^2$ this says $h(u) + h(v) = h(u + v)$. (And $f(-x) = f(x)$, since $(x, 0)$ and $(-x, 0)$ are equally far out.)

A continuous function with this property is $h(u) = h(1)\,u$: first for whole numbers, then for fractions, then for all by continuity. So $f(x) = f(0)\,e^{-cx^2}$. As $f$ is a density, its integral is finite, so $c > 0$.
:::

So among the errors with such a density there is exactly one kind for which the cloud is round and the coordinates are independent. It is the *normal* one, with the density
$$\frac1{\sigma\sqrt{2\pi}}\;e^{-\frac{x^2}{2\sigma^2}} .$$
John Herschel proved this in 1850, and ten years later James Clerk Maxwell used it for the speeds in a gas. Independent errors of any other kind have favourite axes.

From now on, until we say otherwise, the errors are independent and normal with the same $\sigma$. The density of all $n$ together depends only on the distance from $0$. So one may turn the axes as one likes, and the coordinates are again independent and normal. Lay some of the axes into $W$ and the others perpendicular to it. *The shadow $PY$ and what sticks out are independent.* It is honest to use the data twice.

## Two measurements

How much can one get out of that? Take the smallest case. A length is measured twice, with an instrument about which nobody knows anything. The results are $Y_1$ and $Y_2$.

:::try between
How likely is it that the true length lies between the two results?
+++ Ours
It lies between them exactly if one error is positive and the other negative. Each sign has the chance $\frac12$, so the answer is $\frac12$. For this the errors need not even be normal. It is enough that they are independent and that each is positive or negative with equal chances.
:::

:::try twelve
How far must one go on both sides to have the true length with a chance of $95\%$? Let $m$ be the middle between the two results and $h$ half of their distance. Find the number $c$ for which the true length lies between $m - ch$ and $m + ch$ with a chance of $95\%$, *whatever $\sigma$ is*.
+++ A hint
The condition says $|\varepsilon_1 + \varepsilon_2| \le c\,|\varepsilon_1 - \varepsilon_2|$. Go to the board with the darts and tilt your head.
+++ Another hint
The cloud is round. So all directions from the middle to the dart have the same chance.
+++ Ours
Turned by $45^\circ$, the dart has the coordinates $\frac{\varepsilon_1 + \varepsilon_2}{\sqrt2}$ and $\frac{\varepsilon_1 - \varepsilon_2}{\sqrt2}$. The condition says that the direction to the dart makes an angle of at most $\varphi$ with the second axis, where $\tan\varphi = c$. (Measured to the nearer end of the axis.) This angle is spread evenly between $0^\circ$ and $90^\circ$. So the chance is $\frac\varphi{90^\circ}$.

For $c = 1$ this is $\frac{45}{90} = \frac12$, as we know. For $95\%$ take $\varphi = 85.5^\circ$, and
$$c = \tan 85.5^\circ = 12.7 .$$
:::

Twelve times and more! Two measurements that lie one millimetre apart allow the truth to lie more than six millimetres away from their middle on either side. But it is a definite answer, and $\sigma$ does not occur in it. If all errors were ten times as large, $h$ would be ten times as large as well, and the angle would be the same. *The unknown size cancels, because a direction has no size.*

This works in general. Divide the error of an answer by its estimated typical error. The quotient depends only on the direction of $\varepsilon$, and so its law can be written down once and for all. For three measurements of one length the factor for $95\%$ is not $12.7$ but $4.3$, for eleven $2.23$, and if $\sigma$ is known $1.96$. (It is the factor before the estimated typical error of the average. For two measurements this is just $h$.) William Gosset published this law in 1908. He worked in a brewery, where one often had only a few samples, and he signed as "Student".

# Too good a fit
@ Why not draw a curve through all the points?

Through nine points with different places there is always a curve $y = c_0 + c_1x + \dots + c_8x^8$ that meets all of them. Nothing sticks out any more. Is this not the best that one can wish for?

:::piece fit
:::

*Let the curve have more and more terms.* The dark points are the measurements. When you have decided, bring new measurements from the same places.

:::try choose
With how many terms does the curve do best on the new points? What happens to the distance from the old ones?
+++ Ours
The distance from the old points becomes smaller with each term, down to $0$. The distance from the new ones first falls and then rises. With all nine terms the curve has learnt the errors by heart, and next time there will be other errors.
:::

How large is the price of a term? Let $\mu$ be the list of the true values. This time $\mu$ need *not* lie in the subspace $W$ of the model, with its $r$ dimensions. Let $m$ be the square of its distance from $W$, that is, what the model cannot express.

:::law Old points and new points
Let the errors have the mean $0$ and the mean square $\sigma^2$, and let no two hang together. Fit the model to the results $Y$, and let $Y'$ be new results from the same places, with errors of the same kind that do not hang together with the old ones. Then
- the mean of the squared distance of $PY$ from the old results is $m + (n - r)\,\sigma^2$,
- the mean of the squared distance of $PY$ from the new results is $m + (n + r)\,\sigma^2$.
:::

:::try price
Prove it.
+++ A hint
Write $Y = \mu + \varepsilon$ and $Y' = \mu + \varepsilon'$. Split $\mu$ and $\varepsilon$ into their parts in $W$ and perpendicular to it.
+++ Ours
$Y - PY = (\mu - P\mu) + (\varepsilon - P\varepsilon)$. The first part is fixed and has the squared length $m$, and the mixed term has the mean $0$. The second has the mean squared length $(n-r)\sigma^2$, as we saw.

$Y' - PY = (\mu - P\mu) + \varepsilon' - P\varepsilon$. Here $\varepsilon'$ has the mean squared length $n\sigma^2$. And $P\varepsilon$ has $r$ coordinates, so its mean squared length is $r\sigma^2$. The mixed terms have the mean $0$, because the new errors do not hang together with the old ones. The sum is $m + n\sigma^2 + r\sigma^2$.
:::

The old points flatter us by $r\sigma^2$, and the new ones punish us by the same amount. Between the two there are $2r\sigma^2$.

:::try leaveout
Suppose that a term is really there: with it, $m$ becomes smaller by the amount $g > 0$. Should one put it into the model? How can one tell from the data?
+++ Ours
With the term, the distance from new points changes by $-g + \sigma^2$ on average. So the term pays only if $g > \sigma^2$. *A term that is truly there should be left out if it is smaller than the noise.* The model is then wrong, and it predicts better than the right one.

One does not know $g$. But the distance from the old points falls by $g + \sigma^2$ on average, and this fall can be seen. So a rule of thumb is: keep the term if the fall is more than $2\sigma^2$. It is only a rule of thumb, since what one sees is the fall this time and not its mean.
:::

So there are two questions that sound alike. *Is this term there?* And: *Will I do better if I use it?* They can have different answers. The one asks for the truth and the other for the next measurement.

:::try sevens
Now back to the uncanny plan with all places at the two ends, half at $-1$ and half at $1$. How many terms can a curve have there? What can never stick out?
+++ Ours
The model $\alpha + \beta x$ has already two dimensions, and at only two different places every curve gives a list of true values of the form $(u, \dots, u, v, \dots, v)$. All these lists lie in $W$. So a bend of the curve cannot stick out. It is in the data nowhere, and the data will never complain.

What sticks out here comes only from repeated measurements at the same place. It tells $\sigma$, and tells it well. Whoever wants to be able to discover that the model is wrong must pay with a third place, and with a slope that is a little less sure.
:::

:::answer 2
**What can be learnt from measurements that are all wrong?** By now the data have told you the answer, how sure it is, and how large the errors are. What have they needed from you for that? And what about a model that is not true?
:::

# Three strangers
@ Must each thing be estimated by its own measurement?

Three numbers have nothing to do with each other: the weight of a cat, the length of a bridge, and the price of a book in another country. Each is measured once. Choose the units so that each error has the mean square $1$. The errors are independent and normal.

One is not going to improve the cat by looking at the bridge. Surely the best thing to report is the three results as they are.

:::try toolong
Let $\mu$ be the arrow of the $d$ true numbers and $Y = \mu + \varepsilon$ the arrow of the results. Which one is longer on average?
+++ A hint
Compare the squares of the lengths.
+++ Ours
$|Y|^2 = |\mu|^2 + 2\mu\cdot\varepsilon + |\varepsilon|^2$, and the mean is $|\mu|^2 + d$. The results are too long on average. For large $d$ this is hardly chance any more. The error is an arrow in one of very many directions, and nearly all of them are nearly perpendicular to $\mu$. So $Y$ is close to the long side of a right-angled triangle whose shorter sides are $\mu$ and the error.
:::

So perhaps one should shorten $Y$ a little. By how much? The length of $Y$ itself has to tell.

:::law Shrink them together
Let $d \ge 3$ results have independent normal errors with the mean $0$ and the mean square $1$. Multiply all of them by the same factor
$$1 - \frac{d - 2}{|Y|^2} .$$
Then the mean of the total squared error, the sum over all $d$ numbers, is smaller than for the results themselves, *whatever the $d$ true numbers are*.
:::

Charles Stein showed in 1956 that something of this kind must be possible, and he and Willard James gave this formula in 1961. Try it before you believe it.

:::piece strangers
:::

*Choose the number of strangers and how far their true values are from $0$, and let two thousand people measure.*

For the proof one needs a way to compute a mean in which the unknown $\mu$ occurs, without knowing it.

:::try stein
Let $Y = \mu + \varepsilon$ with a normal error of mean square $1$, and let $h$ be a function with a continuous derivative, both bounded. Show that
$$\text{mean of } \varepsilon\,h(Y) = \text{mean of } h'(Y) .$$
+++ A hint
The density $\varphi(x) = \frac1{\sqrt{2\pi}}e^{-x^2/2}$ has the derivative $-x\varphi(x)$.
+++ Ours
The left side is $\int x\,h(\mu + x)\,\varphi(x)\,dx = -\int h(\mu + x)\,\varphi'(x)\,dx$. Integrate by parts. At infinity $\varphi$ vanishes, and what remains is $\int h'(\mu + x)\,\varphi(x)\,dx$.
:::

*A product with an unknown error has become something that one can observe.* Now the rest is a calculation.

:::try jamesstein
Report $Y - c\,\frac Y{|Y|^2}$ with some number $c$. Compute the mean of the total squared error, and find the best $c$.
+++ A hint
The error is $\varepsilon - c\frac Y{|Y|^2}$. Square it. For the mixed term use the formula for each coordinate.
+++ Another hint
The derivative of $\frac{y_i}{|y|^2}$ with respect to $y_i$ is $\frac1{|y|^2} - \frac{2y_i^2}{|y|^4}$. Add up over all $i$.
+++ Ours
$$\left|\varepsilon - c\tfrac Y{|Y|^2}\right|^2 = |\varepsilon|^2 - 2c\,\frac{\varepsilon\cdot Y}{|Y|^2} + \frac{c^2}{|Y|^2} .$$
The mean of the first part is $d$. For the second use the formula with $h(y_i) = \frac{y_i}{|y|^2}$, while the other coordinates are kept fixed. (They are not all $0$, except with the chance $0$. Then $h$ and its derivative are continuous and bounded.) The derivatives add up to $\frac d{|y|^2} - \frac2{|y|^2}$. So the mean of $\frac{\varepsilon\cdot Y}{|Y|^2}$ is $(d-2)$ times the mean $A$ of $\frac1{|Y|^2}$, and the total is
$$d - \left(2c(d - 2) - c^2\right)A .$$
It is smallest for $c = d - 2$, and there it is $d - (d-2)^2A$. This is less than $d$.

We need $d \geq 3$ twice. For $d = 2$ the gain is $0$. And the mean $A$ of $\frac1{|Y|^2}$ is finite only for $d \ge 3$: near $0$ the points at the distance between $s$ and $s + ds$ have a volume of about $s^{d-1}ds$, and $\int_0 s^{d-3}\,ds$ is finite only then.
:::

:::try wrongread
Is the cat now measured better, because a bridge was measured? Say exactly what was proved. What happens if all true numbers are $0$, and what if they are enormous?
+++ A hint
If $\mu = 0$, then $Y = \varepsilon$, and $\frac{\varepsilon\cdot Y}{|Y|^2}$ is always $1$. What does this say about $A$?
+++ Ours
What became smaller is the mean of the *sum* of the three squared errors. For the cat alone it may be larger. If the cat's number is large and the other two are near $0$, then the common factor is made for these two, and the cat pays for them. And the sum has a meaning only if one is ready to add up errors in these units. Whoever cares for the cat only should leave it alone.

If all true numbers are $0$, then $1 = (d-2)A$, and the total is $d - (d - 2) = 2$, however many numbers there are. For a hundred strangers it is $2$ in the place of $100$. If the true numbers are enormous, then $\frac1{|Y|^2}$ is tiny. The factor is nearly $1$, and the gain is nearly nothing. It is never a loss on average.

And $0$ is not a special point. One could shrink towards any other point that was chosen beforehand. If the guess is good, one gains much. If it is bad, one loses nothing on average.
:::

The point $0$ is a poor guess for the weight of a cat. If the numbers are of the same kind, for instance the yields of the same wheat on $d$ fields, there is a natural guess, and the data bring it with them: the common average of all results.

:::try centre
Let $d \ge 4$, and let $\bar Y$ be the average of the $d$ results. Leave $\bar Y$ as it is, and shorten the $d$ distances $Y_i - \bar Y$ by a common factor. Which factor makes the total squared error smaller on average, whatever the true numbers are?
+++ A hint
Nothing has to be calculated again. Turn the axes.
+++ Another hint
One of the new axes points in the direction $(1, 1, \dots, 1)$. How many numbers remain, and what is the arrow that they form?
+++ Ours
The cloud of errors is round, so in the new axes we have again $d$ independent normal results with the mean square error $1$. The one along $(1, \dots, 1)$ is $\sqrt d\,\bar Y$, and we leave it alone. The other $d - 1$ are the coordinates of the arrow with the entries $Y_i - \bar Y$. For $d - 1 \ge 3$ the law applies to them, and the factor is
$$1 - \frac{d - 3}{(Y_1 - \bar Y)^2 + \dots + (Y_d - \bar Y)^2} .$$
Total squared errors are squares of lengths, and to turn the axes does not change them. So each field is pulled towards the average of all fields, strongly if they differ by hardly more than the errors, and weakly if they really differ. The best field was probably also a lucky one.
:::

So "right on average" is a virtue for which one may pay too much. The three results as they are, are right on average, each of them. The shortened ones are not. The better model was the wrong one, and here the better answer is the crooked one. Both times one gives up a little truth on average and gets less trembling for it.

# Errors of another kind
@ What if the errors do not do as we asked?

All of this rested on what we asked of the errors. Each demand can fail.

**They can hang together.** Suppose that each measurement of a length has the error $U + V_i$. The part $U$, with the mean square $u^2$, is the same for all, for instance because the ruler is too short. The parts $V_i$ have the mean square $v^2$, and nothing else hangs together. Then the average of $n$ results has the mean square error $u^2 + \frac{v^2}n$. A million measurements do not get below $u$. And nothing in the data gives a warning: what sticks out contains only the $V_i$, and it shows a wonderful precision.

:::try clocks
Two thermometers in one room have the errors $U + V_1$ and $2U + V_2$. The three parts do not hang together, and they have the mean squares $u^2$ for $U$ and $v^2$ for $V_1$ and $V_2$. Find a list with the sum $1$ in which $U$ does not occur. When is it better than the first thermometer alone?
+++ Ours
$2Y_1 - Y_2$ has the error $2V_1 - V_2$, with the mean square $5v^2$. The first thermometer alone has $u^2 + v^2$. So the list is better if $u^2 > 4v^2$.

The worse thermometer has a *negative* weight here. One does not listen to it in order to learn the temperature. One listens to it in order to learn the mistake of the other one.
:::

**They can have sharp ends.** Let each error be spread evenly between $-1$ and $1$.

:::try sharp
A length was measured $n$ times with independent errors of this kind. Compare the average with the middle between the smallest and the largest result. The mean square error of the average is $\frac1{3n}$. That of the middle is $\frac2{(n+1)(n+2)}$. When is the middle better? Does this contradict the theorem on the shortest list?
+++ A hint
Is "the middle between the smallest and the largest" a list of weights?
+++ Ours
$\frac2{(n+1)(n+2)} < \frac1{3n}$ means $6n < n^2 + 3n + 2$, that is, $n^2 - 3n + 2 > 0$, or $(n-1)(n-2) > 0$. So from $n = 3$ on the middle is better, and for a hundred measurements its mean square error is about seventeen times smaller.

There is no contradiction. Which result is the smallest depends on the results, so this rule is no list of fixed weights. The theorem spoke only of lists.
:::

With normal errors nobody can win in this way.

:::try nobetter
Let the $n$ errors be independent and normal, and choose the units so that each has the mean square $1$. A rule calculates a number $S$ from the results, in whatever way it likes, and it is right on average, whatever the true length is. Show that its mean square error is never below $\frac1n$, the one of the average.
+++ A hint
Compare two cases: the true length is $0$, or it is $\delta$. By which factor $L$ do the densities of the results differ? What is the mean of $S \cdot L$ if the true length is $0$?
+++ Another hint
If the true length is $0$, the mean of $S\,(L - 1)$ is $\delta$. And the square of the mean of a product is at most the product of the means of the squares.
+++ Ours
We may assume that the mean square error is finite. Let the true length be $0$ first. The density of the results $y_1, \dots, y_n$ for the length $\delta$ is the one for the length $0$, multiplied by
$$L = e^{\delta(y_1 + \dots + y_n) - n\delta^2/2} .$$
So the mean of $S \cdot L$ is the mean that $S$ has if the true length is $\delta$, and that is $\delta$. The mean of $S$ itself is $0$. So the mean of $S\,(L - 1)$ is $\delta$, and
$$\delta^2 \le \left(\text{mean of } S^2\right) \cdot \left(\text{mean of } (L-1)^2\right) .$$
The mean of $L$ is $1$. And $L^2$ is $e^{n\delta^2}$ times the factor that belongs to the length $2\delta$, whose mean is $1$ too. So the mean of $(L - 1)^2$ is $e^{n\delta^2} - 1$, and the mean of $S^2$ is at least $\frac{\delta^2}{e^{n\delta^2} - 1}$ for each $\delta \ne 0$. For $\delta \to 0$ this tends to $\frac1n$.

If the true length is $\mu$, measure all lengths from $\mu$ on. The rule that adds $\mu$ to all results, applies $S$, and subtracts $\mu$ again is right on average too, and at the length $0$ it has the mean square error that $S$ has at $\mu$.
:::

**Some of them can be blunders.** Somebody reads the balance correctly nine times, and once writes $512$ in the place of $5.12$. No list of weights can defend itself against this. If the weight of that result is not $0$, its error goes into the answer in full proportion, however large it is.

:::try blunder
Of $2k + 1$ results at most $k$ are blunders, and these may be anything at all. Nobody knows which ones they are. Show that the result in the middle, when they are put in order, cannot be spoiled: it lies between the smallest and the largest of the good results. What if $k + 1$ of them may be blunders?
+++ A hint
How many results are at least as large as the one in the middle?
+++ Ours
At least $k + 1$ results are at least as large as the one in the middle, itself included. At most $k$ of them are blunders, so there is a good one among them. In the same way there is a good one that is at most as large. So the middle one lies between two good ones.

If $k + 1$ of them may be blunders, no rule can help. The $k + 1$ could agree beautifully with each other on some false value far away, and from the numbers alone it would look as if the other $k$ were the blunders.
:::

There is a price for this safety. If all errors are normal and $n$ is large, the result in the middle is about as sure as the average of $0.64\,n$ results. Whoever trusts the errors takes the average. Whoever does not pays about a third of the work as an insurance.

**And they can change with time.** A balance becomes warmer during the day, and its error creeps upwards. This can be cured by the order in which one weighs.

:::piece drift
:::

*Two stones shall be compared in eight weighings: in each one either the first stone or the second one lies on the balance.* Press the fields to exchange them. An even creeping, and one that becomes faster and faster, should both cancel.

:::try creeping
First with four weighings, at the times $1, 2, 3, 4$. To each result a creeping error $a + bt$ is added, with unknown $a$ and $b$. In which order should one weigh the stones $A$ and $B$? Then find an order of eight in which also a creeping $a + bt + ct^2$ cancels.
+++ A hint
Write $+$ for $A$ and $-$ for $B$. The list of signs has to be perpendicular to $(1, 1, 1, 1)$ and to $(1, 2, 3, 4)$.
+++ Another hint
For eight take the good row of four, and after it the same with all signs exchanged.
+++ Ours
$A\,B\,B\,A$: the signs $+\,-\,-\,+$ have the sum $0$, and $1 - 2 - 3 + 4 = 0$.

For eight take $A\,B\,B\,A\,B\,A\,A\,B$. In general let a row of signs $s_t$ cancel all creepings of a degree less than $k$. Follow it by the same row with the signs exchanged. For a creeping $q(t)$ of degree at most $k$ one gets the sum of $s_t\left(q(t) - q(t + n)\right)$. In the difference the highest power cancels, so it has a degree less than $k$, and the sum is $0$. So each doubling cancels one more power: $+$, then $+\,-$, then $+\,-\,-\,+$, then this row of eight.
:::

## Four problems

:::try tournament
**The missing match.** In a tournament with $n$ teams every pair plays once. Suppose that the difference of the goals is the difference of the two strengths plus an error, with the usual demands. How sure can one be about the difference between two given teams? How much did the matches of the others help?
+++ A hint
There is the direct way. There is also a way through each third team.
+++ Another hint
Different ways use different matches, so their errors do not hang together. Combine them like instruments of different quality.
+++ Ours
The direct match has the mean square error $\sigma^2$. The way through a third team adds two results and has $2\sigma^2$, and there are $n - 2$ such ways. No match occurs in two ways. The numbers $\frac1{\sigma_i^2}$ add up: $1 + \frac{n-2}2 = \frac n2$. So one reaches $\frac{2\sigma^2}n$.

One cannot do better. What we have found is a list of weights that lies in $W$: the match between two teams $i$ and $j$ gets the weight "number of $i$ minus number of $j$", where the first of the two given teams has the number $\frac1n$, the second $-\frac1n$, and all others $0$. The matches between two other teams have the weight $0$. They did not help at all.
:::

:::try walkround
**Round the hills.** Surveyors measure by how much $B$ is higher than $A$, $C$ higher than $B$, $D$ higher than $C$, and $A$ higher than $D$. The results are $12$, $7$, $-9$ and $-6$ metres. How large is the typical error of such a measurement? What is the best value for the first difference?
+++ A hint
If one goes round and comes home, by how much has one climbed?
+++ Ours
The true values have the sum $0$, and the results have the sum $4$. The truth lies in a space with $3$ of $4$ dimensions. What sticks out is $(1, 1, 1, 1)$, with the squared length $4$ in one dimension. So $\sigma^2$ is about $4$, and the typical error about $2$ metres. The best values are the nearest ones with the sum $0$: subtract $1$ from each, so $11$, $6$, $-10$, $-7$.
:::

:::try once
**One single measurement.** A quantity $\mu$ is measured *once*, with a normal error, and nobody knows $\sigma$. The result is $x$. Show that $\mu$ lies between $x - 11|x|$ and $x + 11|x|$ with a chance of at least $95\%$, whatever $\mu$ and $\sigma > 0$ are.
+++ A hint
This sounds impossible, so look at when it fails. Let $\mu > 0$. For which $x$ is $|x - \mu| > 11|x|$?
+++ Another hint
They are the $x$ in a short interval around $0$. If $\sigma$ is small, it is far from $\mu$, compared with $\sigma$. If $\sigma$ is large, it is short. What is the worst $\sigma$?
+++ Ours
If $\mu = 0$, it never fails. By symmetry let $\mu > 0$. It fails for $x > 0$ if $\mu - x > 11x$, so $x < \frac\mu{12}$, and for $x \leq 0$ if $\mu - x > -11x$, so $x > -\frac\mu{10}$. These $x$ form an interval of the length $\frac\mu{12} + \frac\mu{10} = \frac{11\mu}{60}$, and all of them are at least $D = \frac{11}{12}\mu$ away from $\mu$. The density there is at most $\frac1{\sigma\sqrt{2\pi}}e^{-D^2/2\sigma^2}$. With $t = \frac D\sigma$ the length is $\frac{11\mu}{60} = \frac D5$, and so the chance to fail is at most
$$\frac{t}{5\sqrt{2\pi}}\;e^{-t^2/2} .$$
The function $t\,e^{-t^2/2}$ is largest at $t = 1$. So the chance is at most $\frac1{5\sqrt{2\pi e}} = 0.0484$.

It helps to say where the trick is. The point $0$ was chosen before the measurement. The rule fails only if the result falls much closer to $0$ than $\mu$ lies, and that is always improbable.
:::

:::try sevenstones
**A balance with one pan.** Now the balance has a single pan and shows the weight of what lies in it, with the usual errors. There are three stones and three weighings. Compare the plan "each alone" with the plan "each pair once". Which one is better, and by how much?
+++ A hint
From the three pairs $a + b$, $a + c$, $b + c$ one gets $a$ with a certain list.
+++ Ours
$a = \frac12\left((a+b) + (a+c) - (b+c)\right)$. The list $\left(\frac12, \frac12, -\frac12\right)$ has the squared length $\frac34$. So the mean square error is $\frac34\sigma^2$ in the place of $\sigma^2$, for each stone. There are as many weighings as stones, so no other list is right on average.

It pays to weigh together. With two pans one gets further. Weigh $-a + b + c$, then $a - b + c$, then $a + b - c$. The sum of the last two is $2a$, so the list is $\left(0, \frac12, \frac12\right)$, and the mean square error is $\frac12\sigma^2$. With one pan the columns consist of $0$ and $1$ only. No two of them can make more than a right angle, and here they are closer together than that, so none of them sticks out far.
:::

## Still open

**A table for every multiple of four.** Square tables of signs with perpendicular columns are named after Jacques Hadamard. They can exist only for the sizes $1$, $2$ and the multiples of $4$. *Is there one for every multiple of $4$?* Nobody knows. For about twenty years $668$ was the smallest size for which none was known. In August 2026 Levent Alpöge, Philippe Voinov and Saul Reynolds-Haertle announced tables for this size and for the eleven other missing sizes below $2000$, and others have checked them. For all sizes together there is no proof. Each table is a plan to weigh so many stones, each time with all of them in the pans, as if every weighing were made for each stone alone.

**And for the other sizes?** With $23$ stones and $23$ weighings a perfect plan is impossible. Which one is the best? If one takes the determinant of the table as the measure of a plan, one asks for the largest determinant that $23$ rows of $23$ signs can have. This is the smallest size for which the answer is not yet established. A proposed solution has been under examination since December 2026.

:::answer 3
**What can be learnt from measurements that are all wrong?** Answer for the last time. Say what decides how sure one is, what the data can tell about their own errors, what one has to know beforehand, and when it is wise to be wrong on average.
:::

:::ours
**Our answer.** A single wrong measurement says little, but the errors of different measurements partly cancel, if they do not hang together. If an answer is a list of weights and right on average, its typical error is the typical error of one measurement times the length of the list. So one looks for the shortest list, and it lies where a perpendicular meets the space of what is possible. How short it can be depends on the plan alone, and one can choose the plan before one measures.

If there are more measurements than unknowns, then something sticks out of the space of the possible. It cannot come from the truth, provided the model is right, and so it shows how large the errors are. For independent normal errors the answer and what sticks out know nothing of each other. Then the unknown size of the errors cancels, and even two measurements give an interval with an honest $95\%$.

Whoever wants to know the next result, or many things at once, should not insist on the truth at any price. A true term that is smaller than the noise is better left out, and three or more independent normal results with the same known typical error become better in total, on average, if one shortens them together.

All this was paid for beforehand. That the errors do not hang together, that they have the mean $0$, and that the truth lies in the space that we have chosen, cannot be learnt completely from the results. A common error is invisible in them.
:::

:::found
- How two weighings of two stones are as good as four
- That the uncertainty of an answer is a length, and why one uses least squares
- Where to measure, and why perfect plans need a multiple of four
- How three angles that were measured once betray the instrument
- Which independent errors look the same from all sides
- An honest interval from two measurements with normal errors, and even from one
- What each term of a model costs on the next data
- Why three strangers are better estimated together, if one adds up their errors
- What happens if errors hang together, have sharp ends, creep, or are blunders
:::
