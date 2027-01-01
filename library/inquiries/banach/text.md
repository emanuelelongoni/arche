title: One witness against all
question: How can one be sure that something cannot be done?
design: banach
needs: coordinates, sums of powers, vectors and their product, chance and averages; limits and partial derivatives in the middle, the idea of a group near the end
colour: #7b2d26
form: chapters

# Out of the corner
@ How does one know that nobody will ever manage it?

A board begins in a corner and goes on for ever, to the right and upwards. On some of its fields there are clones, at most one on each field. A clone moves by splitting: it disappears, and two new ones appear, one on the field above and one on the field to the right. Both fields must be free.

Call a field $(i, j)$ if it lies $i$ steps to the right of the corner and $j$ steps up. The corner is $(0, 0)$. Three fields are marked, the corner and its two neighbours $(1, 0)$ and $(0, 1)$. All clones are to leave them.

:::piece clones
:::

*Press a clone to split it. If it cannot split, the picture says why. First let a single clone begin in the corner. Then let three begin, one on each marked field.*

:::try corner
One clone in the corner: can the three marked fields be emptied? And if three clones begin, one on each marked field? If you find a way, write it down. If you find none, write down how sure you are.
+++ A hint
With one clone: after two moves one marked field is still taken. What stands in the way of the clone on it?
+++ Ours
One clone gets out in four moves. Split $(0,0)$, then $(1,0)$, then $(1,1)$. Now $(1,1)$ is free again, and $(0,1)$ can split.

With three clones nobody has ever got out. One moves something out of the way, and it stands in the way somewhere else. But that is only a report of failures.
:::

How sure can one be? Perhaps it takes a thousand moves, and a very clever order. The ways of playing do not come to an end, and nobody can go through them all. If it is impossible, there must be another way to know it.

Look for something that all ways of playing have in common.

:::try weigh
Give every clone a weight that depends only on its field, so that no move changes the total weight. Find such weights, with the weight $1$ in the corner.
+++ A hint
Look at a single move. What must be true of the three weights in it?
+++ Another hint
One clone is replaced by two. Try to give the two new clones the same weight at every split. How much must each of them weigh?
+++ Ours
The two new clones must weigh together as much as the one that split. If the two weigh the same at every split, each of them weighs half as much as the one that split. So a clone on the field $(i, j)$ weighs
$$\frac1{2^{i + j}} .$$
There are others, for instance $\frac1{3^i}\bigl(\frac23\bigr)^j$, if the two new clones need not weigh the same.
:::

From now on a clone on the field $(i, j)$ weighs $\frac1{2^{i + j}}$. Now weigh the board, not only the clones.

:::try full
How much would the whole endless board weigh if a clone stood on every field? How much weighs the part outside the three marked fields? What follows for the three clones?
+++ A hint
Add up row by row. In the lowest row there is $1 + \frac12 + \frac14 + \dots$
+++ Ours
The lowest row weighs $2$, each further row half as much as the one below. The full board weighs $2 + 1 + \frac12 + \dots = 4$. The three marked fields weigh $1 + \frac12 + \frac12 = 2$. So $2$ is left for all the others *together*.

The three clones weigh $2$ at the beginning, and hence at each time. If they had left the marked fields, a weight of $2$ would have to stand outside. This is possible only if *every* field outside is taken. But after finitely many moves there are finitely many clones. So it cannot be done, in no order and with no patience.
:::

One number has answered for endlessly many attempts. It does not look at what the players do. It looks at something that they cannot change. Such a thing we will call a **witness**.

And if the witness forbids nothing, is the thing then possible?

:::try silent
A single clone begins in the corner. Now six fields are to be emptied, all with $i + j \le 2$. What does the weight say? Is it possible?
+++ A hint
The weight of all other fields is larger than $1$, so the weight alone does not forbid it. But look at the lowest row. How many clones can there be in it?
+++ Another hint
When a clone in the lowest row splits, one of the two stays in the row and one leaves it.
+++ Ours
The six fields weigh $1 + 1 + \frac34$, and $\frac54$ is left for the others. The clone weighs only $1$. And finitely many clones outside can weigh exactly $1$. If they filled just the fields with $i + j = 3$, $4$ and $5$, they would weigh $\frac48 + \frac5{16} + \frac6{32} = 1$. So the weight is silent.

But in the lowest row there is always exactly one clone, and in the first column too. Outside the six fields the clone in the lowest row weighs at most $\frac18$, and so does the one in the first column. The other fields have $i, j \ge 1$ and $i + j \ge 3$. There are $s - 1$ of them with $i + j = s$, and together they weigh
$$\frac28 + \frac3{16} + \frac4{32} + \dots = \frac34 .$$
So at most $\frac18 + \frac18 + \frac34 = 1$ can stand outside, and only if all the inner fields are taken. This needs infinitely many clones. It is impossible again.
:::

The first witness was silent, and yet the thing was impossible. Its silence was not a promise. A better witness was needed, one that looks at the rows as well. The game with one clone goes back to Maxim Kontsevich. [He asked in 1981](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1r7) for a proof that the ten fields with $i + j \le 3$ can never all be free. They weigh $3\frac14$, and all others together only $\frac34$, so there the weight alone is enough. For six fields one has to look twice.

:::answer 0
A first answer, however rough. **How can one be sure that something cannot be done?**
:::

:::found
If the ways of trying do not come to an end, trying shows only that something can be done, never that it cannot. Then a witness helps: something to measure that no attempt can change, or that every attempt can change in one direction only. If the goal needs a value that cannot be reached in this way, all attempts have failed at once. If the witness is silent, nothing is decided.
:::

# What the bottles allow
@ Is there always a witness?

With the clones we were lucky to find a weight. Is there a kind of problem where one *always* finds a witness, if the thing cannot be done?

Take four bottles. A litre of each contains a certain number of grams of sugar and of acid:

$$\begin{array}{l|cc} & \text{sugar} & \text{acid}\\ \hline \text{water} & 0 & 0\\ \text{pear} & 10 & 2\\ \text{lemon} & 2 & 8\\ \text{currant} & 9 & 9 \end{array}$$

One may mix them in any proportion. Somebody orders a litre with a given amount of sugar and of acid.

:::try order
Can you mix a litre with $6$ grams of sugar and $6$ grams of acid? And one with $4$ grams of sugar and $9$ of acid?
+++ A hint
For the first, two bottles are enough. For the second, no bottle has more than $9$ grams of acid.
+++ Ours
Two thirds of currant and one third of water give $6$ and $6$.

A litre with $9$ grams of acid can only be pure currant, since all others have less. Then it has $9$ grams of sugar and not $4$. So the second order cannot be filled.
:::

The second answer was a little lucky too. What if somebody orders $4$ grams of sugar and $8.5$ of acid?

:::piece mix
:::

*Pull the order across the sheet. To the right goes the sugar, up goes the acid.*

What does the piece write when it cannot fill the order? It names a new quantity, for instance *seven times the acid minus the sugar*. In a litre of lemon this is $7 \cdot 8 - 2 = 54$, and in a litre of currant $7 \cdot 9 - 9 = 54$. Pear has $4$ and water $0$. A mixture cannot show more than the one of its parts that shows most. So no mixture shows more than $54$. The order with $4$ and $8.5$ would have $55.5$.

Everybody can check this in their head, without knowing how it was found. It is a witness against *all* mixtures. In the drawing it is a straight line, with all bottles on one side and the order on the other.

Is there always such a line if the order cannot be filled? Let $M$ be the set of all mixtures of finitely many bottles, at least one, and $t$ the order. We work with any number of ingredients, so $M$ and $t$ lie in a space with as many dimensions as there are ingredients.

:::try nearest
Show that among all mixtures there is one, $q$, that lies nearest to $t$. Then show: for every mixture $p$
$$(t - q)\cdot(p - q) \le 0 .$$
+++ A hint
A mixture is given by its shares, finitely many numbers $\ge 0$ with the sum $1$. For the second part: if $p$ is a mixture, so is every point on the way from $q$ to $p$.
+++ Another hint
Go from $q$ a small step $s$ towards $p$. The square of the distance from $t$ is then $|t - q|^2 - 2s\,(t - q)\cdot(p - q) + s^2|p - q|^2$.
+++ Ours
The possible lists of shares form a closed and bounded set. The distance of the mixture from $t$ depends continuously on the shares. So it has a smallest value, at some mixture $q$.

Now let $p$ be a mixture. For $0 < s \le 1$ the point $q + s(p - q)$ is a mixture too, and it is not nearer to $t$ than $q$. So
$$-2s\,(t - q)\cdot(p - q) + s^2|p - q|^2 \ge 0 .$$
Divide by $s$ and let $s$ go to $0$. This gives $(t - q)\cdot(p - q) \le 0$.
:::

:::try line
Suppose that $t$ is not a mixture. Find the witness.
+++ A hint
Measure every point $x$ by the number $(t - q)\cdot x$.
+++ Ours
Let $w = t - q$. This is not $0$, since $t$ is not a mixture. By the last task $w\cdot p \le w\cdot q$ for all mixtures $p$. And $w\cdot t = w\cdot q + |w|^2$ is larger. So the quantity $w\cdot x$ shows more for the order than for every mixture.
:::

:::law A mixture or a wall
Let finitely many points, at least one, and a point $t$ be given in a space with finitely many dimensions. Then exactly one of two things is true. Either $t$ is a mixture of the points, or there is a vector $w$ with $w\cdot t > w\cdot p$ for each of the points $p$.
:::

This is different from the clones. There a witness came from a good idea. Here nobody needs an idea. Whoever says "it works" can show the shares, and whoever says "it does not" can show a wall. To check the shares one works out the mixture. To check the wall one compares its value for the order with its value for each bottle. And one of the two always exists.

The proof used that the set of all mixtures has no gaps and that with two points it contains the line between them. In this form it is a theorem about [every closed convex set that is not empty](A:geo.convex.separation).

What about problems that do not look like bottles? A baker has $4$ kilograms of flour, and the oven for $4$ hours. A loaf needs $2$ kilograms and $1$ hour. A cake needs $1$ kilogram and $2$ hours. Things may be baked in part.

:::try baker
Can the baker make three things altogether, loaves and cakes in any proportion? Give a reason that convinces somebody who has never baked.
+++ A hint
Let somebody pay the same price for a kilogram of flour and for an hour in the oven. What does a loaf cost, and what a cake?
+++ Ours
Let a kilogram of flour and an hour each cost one third of a coin. Then a loaf uses $2 + 1$ thirds, exactly one coin, and a cake as well. The whole stock is worth $\frac83$ coins. So one can make at most $2\frac23$ things.

In letters: from $2x + y \le 4$ and $x + 2y \le 4$ one gets $3(x + y) \le 8$ by adding.
:::

The prices are the witness. They have been found by *adding inequalities*. Is this always possible? If finitely many inequalities of this kind have no common solution, can one always multiply them by suitable numbers $\ge 0$ and add them, so that something plainly false comes out?

:::try betray
Finitely many inequalities are given, each of the form $a_1x_1 + \dots + a_nx_n \le b$. Show: if they have no common solution, one can multiply them by numbers $\ge 0$ and add them so that $0 \le c$ comes out, with a negative number $c$.
+++ A hint
Get rid of one unknown. An inequality with $x_1$ says either that $x_1$ is at most something or that it is at least something.
+++ Another hint
There is a suitable $x_1$ exactly if each of the lower bounds is at most each of the upper bounds. These are new inequalities, without $x_1$. How do they come from the old ones?
+++ Ours
Divide each inequality with $x_1$ by the size of the factor of $x_1$. Then it reads $x_1 \le U$ or $L \le x_1$, where $U$ and $L$ contain only the other unknowns. For given values of the others there is a suitable $x_1$ if and only if $L \le U$ for each pair of a lower and an upper bound. And $L \le U$ is the *sum* of $L \le x_1$ and $x_1 \le U$.

So the system of all these $L \le U$, together with the old inequalities without $x_1$, has a solution exactly if the old system has one. It has one unknown less, and each of its inequalities is a sum of old ones with factors $\ge 0$.

Do the same with $x_2$, and so on. In the end no unknown is left, and there are only statements $0 \le c$. If all of them are true, one can go back and find a solution. If there is none, one of them is false, and it is a sum of the inequalities of the beginning, with factors $\ge 0$.
:::

If finitely many such inequalities contradict each other, [they betray themselves by adding](A:geo.convex.infeasible), after each has been multiplied by a suitable number $\ge 0$. One does not have to be clever, only patient.

This is the wall once more. The shares must be $\ge 0$, add up to $1$ and give the right sugar and acid. If the order cannot be mixed, these conditions contradict each other, and one can add them to something false. For the order with $4$ and $8.5$ the acid has in that sum the factor $7$ and the sugar the factor $-1$. An equation may have a negative factor, for it is two inequalities.

:::found
If one may mix finitely many things, there are only two cases: a mixture, or a wall. If finitely many inequalities like those of the baker have no common solution, one can multiply them by numbers $\ge 0$ and add them to something false. In both cases "no" has a witness that is as easy to check as "yes".
:::

# Nothing shorter
@ How does one know that nobody will find something better?

Bottles can be mixed or they cannot. More often one can do a thing in many ways and wants the best one. Then there is something else that cannot be done: to do better.

Three villages want a common well. A pipe runs from the well to each village, and the three pipes together should be as short as possible.

:::piece towns
:::

*Pull the well. The villages can be moved too.*

One pulls the well about and sees the length go down, and at some place it seems not to go further down. Is it the best place, or only the best that one has found? Again there are endlessly many places, and one cannot go through them all.

:::try arrows
At a certain place $F$ the three pipes meet at equal angles of $120$ degrees. Prove that at no other place the pipes are shorter. Find a quantity that is the same for *all* places and never larger than the length of the pipes.
+++ A hint
Let $e_1$, $e_2$, $e_3$ be arrows of the length $1$ from $F$ towards the villages $A_1$, $A_2$, $A_3$. What is their sum?
+++ Another hint
For any place $P$ the way from $P$ to $A_1$ is at least as long as $e_1\cdot(A_1 - P)$. Add the three.
+++ Ours
Three arrows of the length $1$ with equal angles between them have the sum $0$. For every place $P$ we have $|A_i - P| \ge e_i\cdot(A_i - P)$, since a vector is never shorter than its shadow. So
$$\sum|A_i - P| \ge \sum e_i\cdot A_i - \Bigl(\sum e_i\Bigr)\cdot P = \sum e_i\cdot A_i .$$
The right side does not contain $P$! And for $P = F$ each way points exactly in the direction of its arrow, so there both sides are equal. Hence no place is better than $F$. Any other place $P$ is worse, for the three ways cannot all have the directions of the arrows once more, unless $P = F$.
:::

Three arrows are the witness. They do not see where the well is. Whoever moves the well gives with one arrow what they take with the others.

:::piece arrows
:::

*This picture begins with the villages where they stood at first. What you have moved in the other picture does not count here. The yellow line under the picture measures the three ways along the arrows. All three arrows are drawn in the same scale. An arrow that is too short to be seen is not drawn, but it is counted.*

Do such arrows always exist? If one angle of the triangle is very wide, there is no place with three equal angles.

:::try wide
At the village $A_3$ the two others are seen under an angle of $120$ degrees or more. Where should the well be?
+++ A hint
The arrows need not have the length $1$. What does the proof need of them?
+++ Another hint
Put the well into the village $A_3$. Then one pipe has the length $0$, and its arrow may be any arrow of the length at most $1$.
+++ Ours
At $A_3$ itself. Let $e_1$ and $e_2$ be the arrows of the length $1$ from $A_3$ to the other two. Their sum has the length $2\cos\frac\alpha2$, where $\alpha$ is the angle between them. For $\alpha \ge 120$ degrees this is at most $1$. So $e_3 = -(e_1 + e_2)$ has the length at most $1$, and still $|A_3 - P| \ge e_3\cdot(A_3 - P)$. The proof goes through as before. At $P = A_3$ the first two ways have the directions of their arrows, and the third has the length $0$, so both sides are equal.
:::

:::law The well
Let points $A_1, \dots, A_n$ be given in the plane. A place $P$ has the smallest sum of distances from them if and only if there are arrows $e_1, \dots, e_n$ of the length at most $1$ with the sum $0$ and $e_i\cdot(A_i - P) = |A_i - P|$ for each $i$.
:::

:::try only
One half is proved already. Show the other: if $P$ is the best place, there are such arrows.
+++ A hint
Let first $P$ be none of the points. In which direction should one move the well if the arrows of the length $1$ towards the $A_i$ have a sum $s \ne 0$?
+++ Another hint
If $P$ is one of the points, say $A_n$, moving by a small step $h$ in the direction $u$ costs $h$ for this village. What does one gain with the others?
+++ Ours
If $P$ is none of the points, let $e_i$ be the arrow of the length $1$ from $P$ to $A_i$, and $s$ their sum. If one moves $P$ by a small step $h$ in the direction $u$, where $|u| = 1$, the distance from $A_i$ changes by $-h\,e_i\cdot u$, up to an error that is small compared with $h$. So the sum changes by $-h\,s\cdot u$, again up to an error that is small compared with $h$. If $s$ were not $0$, one could take $u$ in the direction of $s$, and the sum would become smaller. So $s = 0$.

If $P$ is one of the points, let $m$ be the number of the $A_i$ that lie at $P$, usually $1$. Let $s$ be the sum of the arrows to the others. The step changes the sum of the distances by $mh - h\,s\cdot u$, up to an error that is small compared with $h$. As $P$ is best, $s\cdot u \le m$ for every $u$, hence $|s| \le m$. Give each of the $m$ points at $P$ the arrow $-\frac sm$.
:::

If there is at least one village, a best place always exists: far away the sum is large, and on a closed disc it has a smallest value. So for wells there is always a witness as well, for any number of villages. What the arrows are for the well, a river can be for a surface.

A flat round frame has a net stretched over it. Does a flat net need the least material? Of course, one would say. But why? There are endlessly many nets, hanging down, standing up, with bumps.

A net is here a surface made of finitely many smooth pieces with the frame as its rim. It has no other hole. To say this exactly: the net is the flat disc itself, or the net and the flat disc together enclose one or more bounded parts of space, and at every point of the disc that is not on the net, one side of the disc belongs to these parts and the other side does not.

:::piece rain
:::

*A net from the side, between the two ends of the frame. Pull the knots.*

:::try rain
Rain falls straight down, the same amount on each square metre of ground. Use it to prove that every net in this frame has at least the area of the flat disc.
+++ A hint
How much rain falls on the net? How much can fall on one square metre of it?
+++ Ours
Nothing of the rain is lost and nothing is added on the way. Take a thread of rain through a point of the disc. If the point lies on the net, the thread meets the net there. If not, one side of the disc is enclosed at this point. On that side the thread runs in a bounded part of space. It must leave this part somewhere, and not through the disc, which it meets only once. So it leaves through the net. Hence each thread that would hit the disc meets the net at least once, and at least as much rain falls on the net as on the disc. If in each second one litre falls on each square metre of level ground, it is one litre for each square metre of the disc. But a square metre of the net gets at most one litre, and less if it stands at a slant. So the net has at least as many square metres as the disc.
:::

The rain is a witness against all nets. If a net folds back over itself, a thread can pass it several times, and some of these times from the wrong side. If one counts these as negative, the amount is the same for every net into which the flat one can be pulled. For a flat frame straight rain is enough. If the frame is bent, one looks for a stream that is bent as well. It must cross the best net everywhere at a right angle with the speed $1$, it must nowhere be faster, and on the way nothing may be lost or added.

:::try stream
Let a net be given by the height $z = u(x, y)$ over a region $D$ of the plane, and let $W = \sqrt{1 + u_x^2 + u_y^2}$. In the whole column over $D$ let water flow with the velocity
$$\frac1W\,(-u_x, -u_y, 1) ,$$
at each height the same. Show that the speed is $1$ and that the water crosses the net everywhere at a right angle. Nothing is lost or added on the way if
$$\Bigl(\frac{u_x}W\Bigr)_x + \Bigl(\frac{u_y}W\Bigr)_y = 0 .$$
What follows then for the area of the net?
+++ A hint
The vectors $(1, 0, u_x)$ and $(0, 1, u_y)$ lie along the net.
+++ Another hint
For a stream with the velocity $(a, b, c)$ the amount that arises per second in a unit of volume is $a_x + b_y + c_z$.
+++ Ours
The length of $(-u_x, -u_y, 1)$ is $W$, so the speed is $1$. The products with $(1, 0, u_x)$ and $(0, 1, u_y)$ are $0$, so the stream is perpendicular to the net.

The velocity does not depend on $z$, so what arises in a unit of volume is $-\bigl(\frac{u_x}W\bigr)_x - \bigl(\frac{u_y}W\bigr)_y$, and this is $0$ by assumption. Now take another net in the column with the same rim, and look at the bounded parts of space that the two enclose. Because no water arises there, as much flows in as out. (This is [the divergence theorem](A:ana.forms.divergence). It is proved there for a ball, and we use it for a region with finitely many smooth pieces as its surface.)

The water crosses the first net upwards. So into an enclosed part *above* the first net it flows through the first net, and it can get out only through the other one. In an enclosed part *below* the first net it is the other way round: it comes in through the other net and leaves through the first. If the other net folds back over itself, the water can cross it several times, in and out. Then count what flows the right way as positive and what flows back as negative: for a part above the first net the right way is out of the part, for a part below it is into the part. Counted so, in both cases as much water passes through the other net as through that piece of the first. Through the first net it is exactly the area of the piece, for the water crosses it at a right angle with the speed $1$. Through the other it is at most the area, for the speed is $1$ and what flows back only makes the amount smaller. Where the two nets lie on each other, the areas are equal. So the first net has the smallest area.
:::

:::law The stream as a witness
Let $u$ be a function with two continuous derivatives on a closed and bounded region $D$ of the plane with a smooth rim, and let it satisfy the equation of the last task. Then no net in the column over $D$ with the same rim has a smaller area than the net $z = u(x, y)$. Here a net means a surface made of finitely many smooth pieces. If it is not the first one itself, the two together enclose bounded parts of space, whose surfaces are made of finitely many smooth pieces too. At every point of the first net inside the rim that is not on the other net, one side belongs to these parts and the other side does not.
:::

One net that is not flat at all: over the square $|x| < \frac\pi2$, $|y| < \frac\pi2$ take
$$u(x, y) = \ln\cos x - \ln\cos y .$$

:::try saddle
Show that this net satisfies the equation. So over each region with a smooth rim in the square, at some distance from the edge of the square, no net in the column over the region with the same rim is smaller.
+++ A hint
$u_x = -\tan x$ and $u_y = \tan y$. The derivative of $\tan x$ is $1 + \tan^2x$.
+++ Ours
Let $s = \tan x$ and $t = \tan y$. Then $W^2 = 1 + s^2 + t^2$. The derivative of $\frac sW$ with respect to $x$ is
$$\frac{(1 + s^2)\,W^2 - s\cdot s\,(1 + s^2)}{W^3} = \frac{(1 + s^2)(1 + t^2)}{W^3} .$$
This does not change if one exchanges $s$ and $t$. So $\bigl(\frac{u_x}W\bigr)_x$ is the negative of this expression, and $\bigl(\frac{u_y}W\bigr)_y$ is the expression itself. The sum is $0$.
:::

The nets over a frame are not described by two or three numbers. There are infinitely many directions in which one can bend a net. And yet one single stream is enough against them all. The same happens with [a cart that is to move one metre in one second](R:dev.ana.duality.distance.cart-in-one-second): there the attempts are all possible ways of driving, and the witness is a measurement that knows only two things about each of them.

:::found
To show that something is the best, look for a measurement that is blind to all changes one may make and that never shows more than there is. If at one place it shows everything, nothing better exists.
:::

# Somebody who knows you
@ How well can one do against an opponent who knows everything?

The villages do not fight back. What if somebody else has a plan too, and it is made against yours?

Two people show one or two fingers at the same time. If the sum is odd, you win as many coins as there are fingers. If it is even, you lose as many.

$$\begin{array}{l|cc} & \text{the other: }1 & \text{the other: }2\\ \hline \text{you: }1 & -2 & +3\\ \text{you: }2 & +3 & -4 \end{array}$$

You win $3$ in two of the four cases, and lose $2$ or $4$ in the others. That looks fair.

:::piece fingers
:::

*Play some rounds yourself. The other one watches your habits. Then let chance decide, as with a wheel that is spun. We call this a **lot**, and it is given by the chances of its results. You choose how often it says "one". The other one knows this number too.*

:::try habits
What happens if you always show one finger? If you take turns? If you throw a coin each time, and the other one knows that you do?
+++ A hint
With a fair coin, work out your average against each of the two answers.
+++ Ours
The other one looks back at your last $60$ moves, or at all of them if there are fewer, and at what came there after a move like your last one. If you always show the same, or if you take turns, they soon know your next move, and from then on you lose each time.

With a fair coin you get $\frac{-2 + 3}2 = \frac12$ on average if the other shows one finger, and $\frac{3 - 4}2 = -\frac12$ if they show two. They know this and always show two. You lose half a coin per round on average.
:::

So each fixed move is bad, and a coin is bad too. Yet the other one does not know what a lot will say. Is there a better lot?

:::try lot
Let the lot say "one" with the chance $p$. What do you win on average against each of the two answers? Which $p$ is best for you if the other one knows it?
+++ A hint
Draw both averages as lines over $p$. The other one always chooses the lower.
+++ Ours
Against one finger you get $-2p + 3(1 - p) = 3 - 5p$, against two $3p - 4(1 - p) = 7p - 4$. The first falls with $p$, the second rises. The smaller of the two is largest where they are equal, at $p = \frac7{12}$. There both are $\frac1{12}$.

Throw this lot anew in each round, so that its result does not depend on the rounds before or on what the other one shows. Then you *win*, one twelfth of a coin per round on average, whatever the other one does, and even if they know the chances of your lot. The game is not fair.
:::

This is a promise that you can keep against everybody. Could you promise yourself more? Perhaps with a lot that depends on the rounds before, or on the weather?

:::try other
With $p = \frac7{12}$ you win $\frac1{12}$ on average, whatever happens. Show that no plan can be sure of more.
+++ A hint
Who could be the witness against all your plans?
+++ Ours
The other one can throw a lot too, anew in each round, so that it depends neither on the rounds before nor on what you show. If it says one finger with the chance $\frac7{12}$, your average is $-2 \cdot \frac7{12} + 3 \cdot \frac5{12} = \frac1{12}$ if you show one, and $3 \cdot \frac7{12} - 4 \cdot \frac5{12} = \frac1{12}$ if you show two. So in each round you get $\frac1{12}$ on average, whatever you do and for whatever reason you do it.
:::

Look at who is who. Your plan is an attempt, and there are endlessly many plans. The lot of the other one is *one* measurement that shows $\frac1{12}$ for all of them. And from the other side your lot is the witness against all plans of theirs.

Is this an accident of the numbers? Take any table with finitely many rows and columns, at least one of each. You choose the row, the other one the column, and in each place stands what you win. A **mixed plan** is a lot over the rows, or over the columns.

:::try either
A mixed plan of yours gives one average for each column. Read this list as a point in space, and think of the bottles.

Let $v$ be any number. Show that one of two things is true. Either you have a mixed plan that gives you at least $v$ on average against each column. Or the other one has a mixed plan that keeps your average below $v$ for each row.
+++ A hint
A mixed plan of yours has a list of results, one number for each column. Look at the set $C$ of all lists that are, place by place, at most as large as the results of some mixed plan. Is the list $(v, v, \dots, v)$ in it?
+++ Another hint
If not, there is a wall. Why can none of the numbers in its vector $w$ be negative? Then divide by their sum.
+++ Ours
For a mixed plan $p$ let $r(p)$ be the list of its averages against the columns. Let $C$ be the set of all lists $y$ with $y \le r(p)$ in each place, for some $p$. With two lists $y$ and $z$ it contains the whole segment between them. For if $y \le r(p)$ and $z \le r(q)$ in each place, and $0 \le t \le 1$, then $ty + (1 - t)z \le r(tp + (1 - t)q)$. It is closed: if lists $y_k \le r(p_k)$ go to $y$, one can choose a part of the sequence for which the $p_k$ go to a plan $p$, since the plans form a closed and bounded set. Then $y \le r(p)$.

If $(v, \dots, v)$ is in $C$, you have the plan that was promised. If not, let $q$ be the point of $C$ nearest to it. There is one: take any point of $C$; only the points of $C$ that are not farther away matter, and they form a closed and bounded set. Let $w = (v, \dots, v) - q$. As with the bottles, $w \cdot y \le w \cdot q < w\cdot(v, \dots, v)$ for all $y$ in $C$.

No $w_j$ is negative. For suppose that one is. Take any $y$ in $C$. One may lower $y_j$ by as much as one likes and stay in $C$. Then $w\cdot y$ would grow beyond all bounds, but it is at most $w\cdot q$. And $w$ is not $0$. So we may divide $w$ by the sum of its numbers. Then it is a mixed plan for the columns, and $w\cdot r(p) < v$ for every plan $p$ of yours, in particular for each single row.
:::

:::try value
Now find the number at which it tips over. Show that there is a number $v$, a mixed plan with which you get at least $v$ on average against each column, and a mixed plan with which the other one keeps you to at most $v$ in each row.
+++ A hint
Let $v$ be the largest number that you can promise yourself. Why is there a largest one? Then use the last task for $v + \frac1k$.
+++ Ours
For each plan $p$ take the smallest number in $r(p)$. It depends continuously on $p$, and the plans form a closed and bounded set, so there is a largest value $v$, and a plan that reaches it.

For $v + \frac1k$ you have no plan. So the other one has a plan $w_k$ that keeps you below $v + \frac1k$ in each row. Again a part of these plans goes to a plan $w$, and it keeps you to at most $v$.
:::

:::law The theorem of von Neumann
In every game with a finite table, with at least one row and one column, there is a number $v$ so that one side can promise itself at least $v$ on average, and the other side can hold it to at most $v$. Each side needs only one mixed plan. The number $v$ is called the **value** of the game.
:::

John von Neumann published it in [1928](https://en.wikipedia.org/wiki/Minimax_theorem). It does not matter who announces their lot first.

:::answer 1
Once more, with bottles, wells and fingers in mind. **How can one be sure that something cannot be done?**
:::

:::found
In a finite game each side is the witness against the plans of the other. The largest promise and the best limit are the same number. The reason is the one from the bottles: a mixture, or a wall.
:::

# The larger number
@ Must there be a witness if the choice never ends?

Two people each write down a whole number $1, 2, 3, \dots$, and the larger one wins a coin from the other. If the numbers are equal, nobody pays. One can also throw a lot, over all whole numbers.

:::try larger
Which lot do you choose if the other one knows it? How much can you promise yourself? How much can the other one hold you to?
+++ A hint
A lot over the whole numbers gives each number a chance, and all chances together are $1$. How large is the chance that your number lies above a very large $N$?
+++ Ours
Whatever lot you take, the chances add up to $1$. So for each $\varepsilon > 0$ there is an $N$ such that your number lies above $N$ with a chance less than $\varepsilon$. The other one writes $N + 1$ and wins with a chance larger than $1 - \varepsilon$. So you can promise yourself nothing more than the worst, $-1$, and in this respect all lots are equally bad.

Still there is a difference. If your lot uses only finitely many numbers, the other one writes a larger one and wins for certain. If it uses numbers as large as you like, for instance $n$ with the chance $\frac1{2^n}$, you win with a positive chance against every answer, also against a lot. So if you also want that nobody can beat you for certain, choose such a lot. The other one can come as near to $+1$ on average as they like, but never reach it.

But the other one is no better off. Whatever lot *they* take, you can answer in the same way, and so they cannot hold you to anything less than $+1$.
:::

Here the largest promise and the best limit are as far apart as possible, $-1$ and $+1$. Neither side has a plan that proves anything. Where did the proof break?

:::try breaks
In the game of the larger number let only the numbers up to $n$ be allowed. What are the best plans? What happens to them if $n$ grows? Which step of the proof is no longer possible?
+++ Ours
With the numbers $1, \dots, n$ both write $n$, and the value is $0$. For $n = 10$, $100$, $1000$ all this is in order. But the plan sits on the last number, and the last number runs away. For each fixed number the chance goes to $0$. In the limit there is no lot left.

In the proof it was said twice that *a part of the plans goes to a plan*. For lots over finitely many places this is right. Here it is wrong. The weight can escape.
:::

Infinitely many choices alone are not the trouble. On a road one kilometre long a treasure is hidden at a place $y$, and somebody begins to dig at a place $x$. The one who hides wins the distance $|x - y|$. Both have infinitely many choices.

:::try treasure
Find the value of this game, and a plan for each side.
+++ A hint
Where would you begin to dig if you were afraid of the worst?
+++ Ours
Whoever digs in the middle is never farther away than $\frac12$. Whoever hides at one of the two ends, by the throw of a coin, is on average $\frac{x + (1 - x)}2 = \frac12$ away from every place $x$. So the value is $\frac12$, and each plan proves that the other side cannot do better.
:::

:::piece road
:::

*Three games. In each of them only a few places are allowed at first, then more and more. The piece shows the best plans of both sides. The longer a needle, the more often its place is chosen.*

There is a beautiful form of this in the plane. A treasure lies in one of finitely many places $a_1, \dots, a_n$. Somebody begins to dig at any point $x$. The one who hides wins the distance.

:::try disc
Draw [the smallest disc](A:geo.helly.smallest-ball) that contains all the places. Let $c$ be its middle and $r$ its radius.

(a) Show that whoever digs can hold the loss to $r$.

(b) Show that $c$ is a mixture of the places on the rim of the disc.

(c) Show that whoever hides can be sure of $r$ on average. So the value is $r$.
+++ A hint
For (b): what could one do with the disc if there were a wall between $c$ and the places on the rim?
+++ Another hint
For (c): if $c = \sum\lambda_ia_i$ with places on the rim, let the chance of $a_i$ be $\lambda_i$. Then use arrows, as for the wells.
+++ Ours
If all places are the same point $a$, then $c = a$ lies on the rim, digging there costs nothing, and no distance is below $0$. So the value is $0 = r$. From now on there are at least two different places, so $r > 0$.

(a) Whoever digs at $c$ is never farther away than $r$.

(b) If $c$ were not a mixture of the places on the rim, there would be a wall: a vector $w$ of the length $1$ with $w\cdot(a_i - c) > 0$ for all places on the rim. (If there were none on the rim, any $w$ would do.) Moving $c$ a little in the direction $w$ would bring it nearer to all of them, and the places inside the disc would stay inside. Then a smaller disc would do, which is impossible.

(c) So $c = \sum\lambda_ia_i$ with places on the rim and shares $\lambda_i$. Let the treasure be at $a_i$ with the chance $\lambda_i$. The arrows $e_i = \frac{a_i - c}r$ have the length $1$ and $\sum\lambda_ie_i = 0$. For each $x$
$$\sum\lambda_i|a_i - x| \ge \sum\lambda_i\,e_i\cdot(a_i - x) = \sum\lambda_i\,e_i\cdot(a_i - c) = r .$$
The first step holds because a vector is never shorter than its shadow. In the second we could replace $x$ by $c$, because $\sum\lambda_ie_i = 0$.
:::

A wall, arrows and a lot, all three in one proof. Which games with infinitely many choices have a value, then? Let the places be the numbers from $0$ to $1$ for both sides, and let the win $f(x, y)$ depend continuously on $x$ and $y$.

:::try fine
Show that there is a number $v$ so that for each $\varepsilon > 0$ one side can promise itself at least $v - \varepsilon$, and the other can hold it to at most $v + \varepsilon$. Use only lots over finitely many places.
+++ A hint
Allow only the places $0, \frac1n, \frac2n, \dots, 1$ at first. How much does $f$ change if one moves $y$ to the next such place?
+++ Ours
Because $f$ is continuous on a closed square, there are numbers $\varepsilon_n$ that go to $0$ so that $f$ changes by at most $\varepsilon_n$ when $x$ or $y$ moves by at most $\frac1n$. Allow only the $n + 1$ places $\frac kn$. This finite game has a value $v_n$, and plans $p_n$ and $q_n$. If the other one may now choose any $y$, the plan $p_n$ still gives at least $v_n - \varepsilon_n$, since there is an allowed place near $y$. In the same way $q_n$ holds the first side to at most $v_n + \varepsilon_n$ against any $x$.

A promise is never larger than a limit. So $v_n - \varepsilon_n \le v_m + \varepsilon_m$ for all $n$ and $m$. Hence the $v_n$ come together and go to a number $v$. For large $n$ the plans $p_n$ and $q_n$ do what is asked.
:::

So the gap is closed. If only the places $0, \frac1n, \frac2n, \dots, 1$ are allowed, the game has a value $v_n$ and a best plan $p_n$. Against *every* $y$ from $0$ to $1$ this plan still gives at least $v_n - \varepsilon_n$, where $\varepsilon_n$ goes to $0$, and the $v_n$ go to $v$. But a plan that reaches $v$ exactly would be better than one that comes near to it. For this it is enough that a part of the sequence of the plans $p_n$ has a limit.

:::try limit
A lot over the places from $0$ to $1$ gives to each continuous function $g$ its average $P(g)$. For the plans $p_n$ write $P_n(g)$. Use the following fact: from every sequence of such averages one can choose a part so that $P_n(g)$ has a limit $P(g)$ for *every* continuous $g$. Show that $P$ is then a plan that gives at least $v$ against every $y$.
+++ A hint
For a fixed $y$ the function $g(x) = f(x, y)$ is continuous.
+++ Ours
For the chosen part, $P_n(1) = 1$ and $P_n(g) \ge 0$ if $g \ge 0$. Both remain true in the limit, and $P$ is linear as all $P_n$ are. So $P$ is again an average, though perhaps no longer one over finitely many places. We call every such average a lot. That it always comes from [a distribution of chances over the road](https://en.wikipedia.org/wiki/Riesz%E2%80%93Markov%E2%80%93Kakutani_representation_theorem) is a theorem of Riesz. For a fixed $y$ let $g(x) = f(x, y)$. Then $P_n(g) \ge v_n - \varepsilon_n$, and in the limit $P(g) \ge v$. In the same way the plans $q_n$ lead to a lot of the other side.
:::

:::law Games on a road
If both sides choose a number from $0$ to $1$ and the win $f(x, y)$ is continuous, there is a value $v$, and both sides have a lot that reaches it.
:::

The fact that was used is [the theorem of Banach and Alaoglu](A:ana.duality.alaoglu). For continuous functions on the road it gives this: let $L_1, L_2, \dots$ be measurements that are *linear*, and let none of them ever show more than the largest size of the function, $|L_n(g)| \le \max|g|$. Then one can choose a part of the sequence that settles down at every single question $g$. One makes it settle down first on a list of functions that come near to all others, here the polynomials with rational coefficients. Look at the game with the *root* of the distance in the piece. There all places are used, and with more places the needles become lower. But nothing escapes, for the road has two ends. The pictures suggest a lot that is spread over the whole road, thicker at the ends than in the middle. We have not proved this.

:::read R:dev.ana.duality.alaoglu.one-question-at-a-time | One question at a time
How a sequence can settle down for every single question, and yet not for all questions together.
:::

Could one not simply *allow* the escape? Let us invent a lot over the whole numbers that lies beyond each number: for each $N$ the chance of a number above $N$ is $1$. With an ordinary lot this is impossible. Here every single number has the chance $0$, and we give up the rule that the chances of all single numbers add up to $1$.

:::try beyond
Suppose that both sides in the game of the larger number use such a lot. Work out your average win in two ways: first with the number of the other one fixed, then with your own number fixed.
+++ A hint
Let first the number of the other one be fixed.
+++ Ours
If I fix the number $y$ of the other one, my number lies above it with the chance $1$. So for each $y$ I win on average $1$, and the average of this over all $y$ is $1$. But if I fix my own number first, the number of the other one lies above it with the chance $1$. So for each number of mine I win on average $-1$, and the average of this over all my numbers is $-1$. The result depends on which lot one asks first, so the question who wins has no answer. With ordinary lots this [does not happen](A:ana.measure.fubini).
:::

Such lots exist, if the chances have to add up only for finitely many cases at a time. They can do strange things. But they can also be of use.

:::found
A witness or a best plan is often found as a limit of approximate ones. It exists if nothing can escape and the win is continuous. Where the weight can run away, or where the win jumps, there may be neither a value nor a witness.
:::

# Two out of one
@ Can one thing be as much as two?

Take the whole numbers, all of them, also the negative ones. Split them into the even and the odd ones. There are as many even numbers as numbers altogether: halve them. For the odd ones, take away $1$ and then halve. So one has made two copies of the whole out of one.

That was cheap, because halving moves every number by another amount. Now let us be strict. The whole is cut into *finitely many* pieces, and each piece may only be moved as a whole.

To be exact: let a group $G$ of moves act on a set $S$. We say that $S$ **can be doubled** if there are finitely many pieces of $S$, no two with a common point, and a move for each piece, such that some of the moved pieces cover $S$, and the moved pieces *that remain* cover $S$ once more. The pieces need not use up all of $S$, and moved pieces may overlap.

:::try shifts
Show that the whole numbers cannot be doubled if the moves are the shifts $x \mapsto x + g$.
+++ A hint
Count only from $1$ to $N$. How many numbers of a piece can enter or leave this stretch when it is shifted by $g$?
+++ Ours
Let $A$ be a piece that is shifted by $g$. A number of $A + g$ in the stretch from $1$ to $N$ comes from a number of $A$ between $1 - g$ and $N - g$. At most $|g|$ of these places lie outside the stretch. So $A$ has in the stretch at least as many numbers as $A + g$, less $|g|$.

Let $c$ be the sum of the $|g|$ for all pieces. The pieces have at most $N$ numbers in the stretch altogether, since no two have a common one. But the moved pieces cover the stretch twice. So $N \ge 2N - c$. For $N > c$ this is wrong.
:::

The witness here is *the share of the numbers in a long stretch*. A shift changes it by hardly anything, and twice one is not one.

Now a place where there is no long stretch. Think of a net of roads without any round trip, and from each crossing go four roads: right, left, up, down. Each crossing has a name, the shortest way to it from the starting point. It is a word in $a$ (right), $a^{-1}$ (left), $b$ (up) and $b^{-1}$ (down), in which a letter never stands next to its opposite. These words form a group. One multiplies by writing them one after another and striking out opposites that meet. It is the **free group** with the two generators $a$ and $b$.

Multiplying *from the left* with $a$ puts one step to the right *before* the whole way: first go right, then follow the old way. From $b$ one gets $ab$, and from $a^{-1}b$ one gets $b$. This moves the whole net, and neighbours remain neighbours. The starting point moves along one road, other crossings may move farther: from $a^{-1}b$ to $b$ there are three roads.

:::piece tree
:::

*Four branches begin at the starting point. Choose one of them, and move it.*

:::try branches
Let $A$ be the set of all words that begin with $a$, and $A'$ the set of those that begin with $a^{-1}$, and $B$, $B'$ in the same way for $b$. What becomes of $A'$ if one multiplies all its words from the left with $a$? How can one double the free group?
+++ A hint
A word that begins with $a^{-1}$ loses this letter. What can stand at the beginning then?
+++ Ours
From $a^{-1}w$ one gets $w$, and $w$ is any word that does not begin with $a$. So $aA'$ consists of *all* words that do not begin with $a$. Together $A$ and $aA'$ are the whole group.

In the same way $B$ and $bB'$ are the whole group. But the four sets $A$, $A'$, $B$, $B'$ have no common elements. So the group has been doubled with four pieces, two of which are not moved at all, and the starting point is even left over.
:::

One branch, multiplied from the left by a single letter, has become three branches and the starting point. Why does the share in a long stretch not forbid this? Take all crossings that are at most $n$ steps from the starting point. About two thirds of them lie at the rim, at the distance $n$ exactly. So multiplying by a single letter can change the share of a piece very much.

What would be the perfect witness against doubling? A **fair average**: it gives every part $T$ of the group a number $\mu(T)$ from $0$ to $1$, the whole gets $1$, the number of two parts together is the sum of their numbers if they have no common element, and moving changes nothing: $\mu(gT) = \mu(T)$ for every $g$ in the group, where $gT$ consists of all $gt$ with $t$ in $T$.

:::try fair
Show that a group with a fair average cannot be doubled by its own moves $x \mapsto gx$. So the free group with two generators has none.
+++ Ours
Suppose that pieces $A_1, \dots, A_n, B_1, \dots, B_m$ without common elements double it. The moved $A_i$ cover the group. Count each element only in the first moved piece that contains it. Then the group is cut into parts of the moved pieces, whose numbers have the sum $1$, and no part has a larger number than its piece. Moving does not change the numbers, so $\mu(A_1) + \dots + \mu(A_n) \ge 1$. For the $B_j$ it is the same. All pieces together would have at least $2$, but parts without common elements have at most $\mu(G) = 1$.

The free group can be doubled, by the last task.
:::

And the whole numbers? The share in the stretch from $1$ to $N$ is nearly fair. One would like to let $N$ grow. But for some sets the share does not settle down. For the numbers whose decimal form begins with $1$ it goes up and down for ever, between about $\frac19$ and $\frac59$.

:::try zed
Show that the whole numbers have a fair average for the shifts. Use the following fact.

A *measurement* gives each bounded function $f$ on the whole numbers a number. It respects sums and factors, and if $|f| \le C$ everywhere, the number has at most the size $C$. For each infinite sequence of measurements there is a measurement $\mu$ to which they come back again and again: for each finite list of functions, each $\varepsilon > 0$ and each $k$ there is an $N > k$ whose measurement differs from $\mu$ by less than $\varepsilon$ at all functions of the list.
+++ A hint
Let $M_N(f)$ be the average of $f(1), \dots, f(N)$. How much does it change if $f$ is shifted by one place?
+++ Ours
Let $\mu$ be such a measurement for the sequence $M_1, M_2, \dots$, and for a set $T$ let $\mu(T)$ be the value at the function that is $1$ on $T$ and $0$ elsewhere.

An equation between sums of finitely many averages, or an inequality with $\le$, that holds for all $M_N$ holds for $\mu$ too, up to every $\varepsilon$, and hence exactly. So the whole has the number $1$, the numbers lie between $0$ and $1$, and for two sets without common elements they add up.

Let $T$ be a set and $T + 1$ the shifted one. The counts of both in the stretch from $1$ to $N$ differ by at most $1$. So $|M_N(T + 1) - M_N(T)| \le \frac1N$. Now $\mu$ is near to $M_N$ at both sets for infinitely many $N$, so $\mu(T + 1) = \mu(T)$. Repeating this, and going backwards, one gets it for every shift.
:::

The help came from the theorem of Banach and Alaoglu again, now for all bounded functions on the whole numbers. Here one cannot choose a part of the sequence $M_1, M_2, \dots$ that settles down at every set. For from any part one can choose places $N_1 < N_2 < \dots$ of which each is much larger than the one before, and take the set of all numbers from $N_1 + 1$ to $N_2$, from $N_3 + 1$ to $N_4$, and so on. At the chosen places its share is by turns near to $1$ and near to $0$.

The fair average gives a number to *every* set, also to those whose share never settles down. But this proof gives no way to work out the number of any set we like.

:::read R:dev.ana.duality.banach-limit.never-settles | A limit for what never settles
There the averages belong to sequences $x_1, x_2, \dots$ that begin somewhere. What does such an average say about a sequence that goes up and down for ever, and for which sequences do all these averages agree?
:::

So the whole numbers have a fair average and cannot be doubled. The free group can be doubled and has none. Is there a group that has no fair average and still cannot be doubled?

:::law The theorem of Tarski
A group has a fair average if and only if it cannot be doubled by its own moves.
:::

One half is proved above. The other half is [the hard one](A:grp.amenable.means), and it is again a theorem about a witness: if doubling is impossible, there is a *reason* for it, one measurement of all parts that is the same after each move. As with the bottles there are two cases and no third. But the witness is no longer a list of numbers that one can write on a slip of paper.

All this becomes visible in space. Take a ball whose radius is larger than $0$. Two turns about suitable axes through its middle [have no relation](A:grp.amenable.rotations) with each other: if one makes some of these turns one after another, and never undoes a turn at once, then not all points of the ball are back in their old places. So among the turns there is a free group. This is the first step of a proof that one can cut such a ball into finitely many pieces and put them together, by turns and shifts, as [two balls of the same size](A:grp.amenable.banach-tarski). This is the theorem of Banach and Tarski. Raphael Robinson showed in 1947 that [five pieces are enough, and that four are not](https://en.wikipedia.org/wiki/Banach%E2%80%93Tarski_paradox). The volume, one would think, must be a witness against it. But not all of the pieces can have a volume. Some are too rough for it, and so the witness cannot be heard.

The whole plane cannot be doubled by turns and shifts. These moves have a fair average. For each of them has the form $x \mapsto Rx + t$ with a turn $R$ about $0$ and a shift by $t$. If one makes two moves one after the other, their turns $R$ are made one after the other too. The moves with the same $R$ differ only by a shift. So the group is built in two steps, from the shifts and from the turns about $0$. In each of these two groups the order does not matter, and [then there is a fair average](A:grp.amenable.solvable). Fix one point of the plane, and give to a set of the plane the number $\mu$ of all those moves that bring this point into the set. So [the average of the group becomes one of the plane](A:grp.amenable.means), and nobody can double the whole plane. About a disc this says nothing. Any number of shifted copies of a disc find room side by side in the plane, so this average gives every disc the number $0$.

And the groups in between? One case became famous. Take all ways of stretching the line from $0$ to $1$ onto itself with finitely many kinks, where all kinks lie at fractions like $\frac38$ with a power of two below, and all slopes are powers of two. These form a group, called $F$ after Richard Thompson. It [contains no free group with two generators](https://en.wikipedia.org/wiki/Thompson_groups), so it cannot be doubled as above. Perhaps it can in another way. Does it have a fair average? Thompson himself considered this question [in 1973](https://arxiv.org/abs/2610.18360), and it stayed open for half a century. In September 2026 OpenAI announced a proof that there is none, and in October Sang-hyun Kim and Yash Lodha gave a simpler form of it [in a preprint](https://arxiv.org/abs/2610.18360). If it is right, Tarski's theorem says that $F$ can be doubled.

:::answer 2
Where do witnesses come from? **How can one be sure that something cannot be done?**
:::

:::found
Against doubling the witness is a fair average. If a group has none, it can be doubled. The proof that there is such an average may give no way to calculate it.
:::

# Without a witness
@ When does the wall fail?

Every wall up to now depended on mixing. With the points of a set, all points between them had to be allowed as well. What if they are not?

Eggs are sold in boxes of $4$ and of $7$. Somebody wants exactly $17$.

:::try boxes
Which numbers of eggs can one buy in full boxes? Is there a wall against $17$?
+++ A hint
Is $17$ possible if parts of boxes are allowed?
+++ Ours
Possible are $0, 4, 7, 8, 11, 12, 14, 15, 16$, and then all from $18$ on: $18 = 4 + 14$, $19 = 12 + 7$, $20 = 5 \cdot 4$, $21 = 3 \cdot 7$, and from there always a box of $4$ more. $17$ is not possible, for $17$, $17 - 7 = 10$ and $17 - 14 = 3$ are not divisible by $4$. It is the last gap.

With parts of boxes $17$ is easy, $\frac{17}4$ boxes of $4$. So there can be no wall. Whatever one measures by adding and by multiplying with numbers $\ge 0$, the $17$ behaves like something that is possible.
:::

The wall answers a softer question, namely whether it is possible with parts of boxes. If the answer to this is no, we are done. If it is yes, nothing is decided. Sometimes another kind of witness helps.

:::try halves
Another shop also takes full boxes *back*, so negative numbers are allowed. It has boxes of $6$, $10$ and $14$ eggs. Can one leave it with $7$ eggs more than before? In general let there be $k \ge 1$ kinds of boxes. They hold $s_1, \dots, s_k$ eggs, whole numbers larger than $0$, and let $t$ be the whole number that is wanted. When can it not be done, and what is the witness?
+++ A hint
Halve everything.
+++ Ours
All boxes are even, and so is each sum of them. $7$ is odd. In other words: if one multiplies everything by $\frac12$, the boxes become whole numbers and the wish does not.

In general let $g$ be the greatest common divisor of the $s_i$. If $g$ divides $t$, it can be done, since $g$ itself is a sum of the $s_i$ with whole factors. This is [Bézout's identity](A:ring.gcd.pid-bezout), used for the numbers $\frac{s_i}g$, which have no common divisor except $1$ and $-1$. If not, multiply by $\frac1g$: all boxes become whole, and $\frac tg$ is not. So here too there are two cases and no third. The witness is a fraction.
:::

So there is always a simple witness if the boxes are whole but may be given back, and also if nothing is given back but boxes may be cut. If both restrictions come together, whole boxes *and* nothing given back, the greatest common divisor is no longer enough: with boxes of $4$ and $7$ it is $1$, and $17$ is impossible. There is still a test. Let $m$ be the smallest box. For each remainder on division by $m$ find the smallest number of eggs with this remainder that one can buy, if there is one. Then $t$ eggs are possible exactly if the number found for the remainder of $t$ exists and is at most $t$, for what is missing can be added in boxes of $m$. To find these smallest numbers it is enough to look at purchases of at most $m - 1$ boxes. For put the boxes of a purchase down one after another, and note the remainder of the eggs so far, beginning with $0$. With $m$ boxes or more some remainder comes twice. Leave out the boxes between these two moments, and fewer eggs have the same remainder. But this table has $m$ lines, and that is very many if $m$ is a number with many digits.

There is a second place where one can miss the wall. It is about inequalities themselves. How does one show that a polynomial never becomes negative? The simplest witness is a sum of squares. $x^2 - 2x + 2$ is $(x - 1)^2 + 1^2$, and nobody has to try any $x$.

:::try onevar
Let $p$ be a polynomial in one unknown with real numbers, never negative and not $0$. Show that it is a sum of two squares of real polynomials.
+++ A hint
Write $p$ as a product over its complex roots. How often does a real root occur?
+++ Another hint
If $z$ is a root that is not real, so is $\bar z$, and $(x - z)(x - \bar z) = |x - z|^2$ for real $x$.
+++ Ours
By [the fundamental theorem of algebra](A:ana.complex.fundamental-algebra) $p$ is its leading number times the product of all $x - z$, where $z$ runs through the complex roots, each as often as it occurs. At a real root that occurred an odd number of times $p$ would change its sign. So each real root occurs an even number of times. The other roots come in pairs $z$ and $\bar z$, equally often. So one can divide the roots into two halves, so that the second consists of the conjugates of the first. Let $q$ be the product of the $x - z$ over the first half, times the square root of the leading number of $p$, which is positive. For real $x$ we have $p(x) = q(x)\,\overline{q(x)} = |q(x)|^2$.

Now write $q = r + is$ with real polynomials $r$ and $s$. Then $p = r^2 + s^2$ for all real $x$, and so as polynomials.
:::

In one unknown the witness always exists. In two unknowns one expects the same. It is wrong. Theodore Motzkin found in 1967 [the first example that was written down](https://en.wikipedia.org/wiki/Hilbert%27s_seventeenth_problem):
$$M = x^4y^2 + x^2y^4 - 3x^2y^2 + 1 .$$

:::try motzkin
Show that $M$ is never negative.
+++ A hint
The mean of three numbers $\ge 0$ is at least the cube root of their product.
+++ Ours
Take the three numbers $x^4y^2$, $x^2y^4$ and $1$. Their product is $x^6y^6$, and its cube root is $x^2y^2$. So $x^4y^2 + x^2y^4 + 1 \ge 3x^2y^2$.
:::

:::try nosquares
Show that $M$ is not a sum of squares of real polynomials.
+++ A hint
Suppose that $M = q_1^2 + \dots + q_k^2$. Which powers can occur in the $q_i$? Put $y = 0$ and $x = 0$ first.
+++ Another hint
What is the factor of $x^2y^2$ on the right?
+++ Ours
Suppose that $M = q_1^2 + \dots + q_k^2$ with real polynomials. Then each $q_i$ has at most the degree $3$, for the highest parts of squares of real polynomials cannot cancel. For $y = 0$ we get $M = 1$. So the polynomials $q_i(x, 0)$ have squares with the sum $1$, and by the same reason they are constant. Hence in the $q_i$ there is no $x$, $x^2$ or $x^3$ alone, and in the same way no $y$, $y^2$, $y^3$ alone. So
$$q_i = a_i + b_i\,xy + c_i\,x^2y + d_i\,xy^2 .$$
In $q_i^2$ the power $x^2y^2$ arises only from $b_ixy$ times itself. On the right its factor is $b_1^2 + \dots + b_k^2 \ge 0$. On the left it is $-3$.
:::

So $M$ is never negative, and the simple witness does not exist. But that is not the end of witnesses. One has to allow more of them.

:::try after
Check that
$$\begin{aligned}(x^2 &+ y^2 + 1)\,M\\ ={}& (x^2y - y)^2 + (xy^2 - x)^2\\ &+ (x^2y^2 - 1)^2 + \tfrac14(xy^3 - x^3y)^2\\ &+ \tfrac34(xy^3 + x^3y - 2xy)^2 .\end{aligned}$$
Why is this a witness as well?
+++ Ours
Multiply out. On the left one gets
$$x^6y^2 + 2x^4y^4 + x^2y^6 - 2x^4y^2 - 2x^2y^4 - 3x^2y^2 + x^2 + y^2 + 1 .$$
On the right the first three squares give
$$x^4y^2 + x^2y^4 + x^4y^4 - 6x^2y^2 + x^2 + y^2 + 1 .$$
In the last two, the power $x^6y^2$ has the factor $\frac14 + \frac34 = 1$, and so has $x^2y^6$. $x^4y^4$ has $-\frac12 + \frac32 = 1$, both $x^4y^2$ and $x^2y^4$ have $-3$, and $x^2y^2$ has $3$. Together this is the left side.

$x^2 + y^2 + 1$ is always positive. If the product with it is never negative, then $M$ is never negative.
:::

One had to multiply first, and then the squares were there. That something of this kind always works was one of the problems that David Hilbert posed in 1900, his seventeenth. Emil Artin solved it [in 1927](https://en.wikipedia.org/wiki/Hilbert%27s_seventeenth_problem): every real polynomial that is never negative is [a sum of squares of fractions](A:logic.real.seventeen) of polynomials. Why is this a witness? Multiply by the square of a common denominator $q$, which is not the zero polynomial. Then $q^2p$ is a sum of squares of polynomials, so $p \ge 0$ wherever $q$ is not $0$. The places where $q$ is $0$ fill no open ball. For a polynomial in one unknown that is $0$ on a whole interval has infinitely many roots, so it is the zero polynomial. With more unknowns, sort by the powers of the last one. A ball contains a product of intervals. If the polynomial is $0$ there, each factor of these powers is $0$ on the product of the other intervals, and one goes on with one unknown less. So near each place where $q$ is $0$ there are others, and by continuity $p \ge 0$ there too. So such a witness always exists. But it can be much larger than the question.

The third place is infinity itself. In spaces with infinitely many dimensions two convex sets without a common point need not have any wall between them, not even one that both may touch, and not even if one of them is a single point.

:::read R:dev.ana.duality.separation.last-entry | Between two sets without a wall
There the space consists of all endless lists of real numbers that have only zeros from some place on. Take those that are not the zero list and whose last entry different from $0$ is positive. They form a convex set without the zero list. And yet every linear measurement on this space that is not always $0$ is negative at some of them. In a real space with a length, also in infinitely many dimensions, a closed convex set that is not empty has a wall against each point outside.
:::

:::found
The wall belongs to mixing. In infinitely many dimensions even that is not enough. In a real space with a length there is a wall between a point and a closed convex set that does not contain it, and also between two convex sets without a common point if one is compact and the other closed. (None of the sets is empty.) If only whole things are allowed, it answers a softer question. Then one may look for witnesses of another kind, such as fractions, or squares after a multiplication. Whether one always exists must be proved for each kind anew, and for some kinds it is false.
:::

# Your turn
@ Who is the witness here?

Four things that cannot be done, or cannot be done better. Look each time for the witness: a weight, a wall, a lot, an average.

:::try soldiers
On an endless squared sheet pegs stand on finitely many points $(x, y)$ with $y \le 0$, in any arrangement. A peg may jump over a neighbour, to the right, to the left, up or down, onto the free point behind it, and the neighbour is taken away. Show that no peg ever reaches a point with $y = 5$.
+++ A hint
Fix the goal, and give a peg at the distance $d$ from it, counted in steps along the lines, the weight $\sigma^d$. Choose $\sigma$ so that a jump straight towards the goal does not change the total weight.
+++ Another hint
$\sigma^2 + \sigma = 1$. Add up the weights of *all* points with $y \le 0$.
+++ Ours
Let $\sigma = \frac{\sqrt5 - 1}2$, so $\sigma^2 + \sigma = 1$ and $0 < \sigma < 1$. In a jump the pegs at two neighbouring points disappear and one appears behind them. If the jump goes towards the goal, the distances are $d + 2$ and $d + 1$ before and $d$ after it, and $\sigma^{d + 2} + \sigma^{d + 1} = \sigma^d$. In each other jump the new distance is not smaller than the smaller one of the two before, so the weight falls. Hence the total weight never grows.

Let the goal be $(0, 5)$. In the row $y = 5 - k$ the points weigh
$$\sigma^k(1 + 2\sigma + 2\sigma^2 + \dots) = \sigma^k\,\frac{1 + \sigma}{1 - \sigma} = \sigma^{k - 2}(1 + \sigma) ,$$
since $1 - \sigma = \sigma^2$. The rows with $k = 5, 6, 7, \dots$ weigh together
$$(1 + \sigma)\,\frac{\sigma^3}{1 - \sigma} = \sigma(1 + \sigma) = 1 .$$
Finitely many pegs weigh less than $1$. A peg on the goal would weigh $1$. So it never gets there.
:::

John Conway found this [in 1961](https://en.wikipedia.org/wiki/Conway%27s_Soldiers). As with the three clones the sum of all places is exactly what one would need, and finitely many are not enough.

:::try teams
In a league of finitely many teams, at least one, each team has played each other once, and there were no draws. Perhaps every team has lost to somebody. Show that there is a lot over the teams with this property: against *each* team of the league, the team drawn by the lot has won at least as often as it has lost, on average.
+++ A hint
Two trainers each choose a team, and whoever has chosen the winner of the match between them gets a coin.
+++ Another hint
What can the value of a game be in which both sides are in the same position?
+++ Ours
Let the table have $+1$ if the row has beaten the column, $-1$ if it has lost, and $0$ if both are the same team. By von Neumann's theorem this game has a value $v$, and the first trainer has a lot that gives at least $v$ against each column. The second trainer can use the same lot, and then the first gets at most $-v$ in each row. So $v \le -v$, and $v \le 0$. The second has a lot that holds the first to at most $v$. If the first uses it, they get at least $-v$, so $-v \le v$, and $v \ge 0$. Hence $v = 0$.

The first trainer's lot gives at least $0$ against each team. That means: the chance that the drawn team has beaten it is at least the chance that it has lost to it.
:::

:::try flat
Let $p(x) = x^2 + bx + c$. Show that $|p(x)|$ cannot stay below $\frac12$ for all $x$ from $-1$ to $1$, whatever $b$ and $c$ are. Then do the same with $x^3 + bx^2 + cx + d$ and the number $\frac14$.
+++ A hint
Look for a measurement that is blind to $b$ and $c$. It needs the values of $p$ at three places only.
+++ Another hint
$p(-1) - 2p(0) + p(1)$. For the third power take four places, $-1$, $-\frac12$, $\frac12$ and $1$.
+++ Ours
$p(-1) - 2p(0) + p(1) = 2$ for all $b$ and $c$. If $|p| \le h$ everywhere, the left side is at most $h + 2h + h = 4h$. So $h \ge \frac12$. The polynomial $x^2 - \frac12$ reaches it.

For the third power take $p(1) - 2p(\tfrac12) + 2p(-\tfrac12) - p(-1)$. For $1$, $x$ and $x^2$ this is $0$, and for $x^3$ it is $1 - \frac14 - \frac14 + 1 = \frac32$. It is at most $6h$, so $h \ge \frac14$. The polynomial $x^3 - \frac34x$ reaches it, as $\frac14\cos3\varphi$ with $x = \cos\varphi$.

For each degree there is [such a best polynomial](A:ana.approx.chebyshev), and the witness looks at the places where it touches its bounds.
:::

:::try paper
Show that an endless squared sheet cannot be doubled if one cuts it into finitely many sets of squares and shifts each of them.
+++ A hint
How many squares of a large square of $N$ by $N$ can leave it in a shift?
+++ Ours
In a shift by $(g, h)$ at most $|g|N + |h|N$ squares enter a square of $N$ by $N$, and at most as many leave it. As with the whole numbers, the pieces have at most $N^2$ squares in it, and the moved pieces cover it twice. So $N^2 \ge 2N^2 - cN$ with a fixed number $c$. For $N > c$ this is wrong.

The rim of a large square is small compared with its inside. In the net without round trips it is not so, however far one goes.
:::

One question stands behind all of this, and nobody can answer it. Take finitely many conditions like those of the baker, where the factors and the bounds are whole numbers, positive, negative or $0$. But for each thing one may only say yes or no, $1$ or $0$. If there is a solution, one can show it, and everybody can check it quickly. If there is none, one can go through all cases, but with a few hundred things that takes longer than anybody can wait. Must there always be a *short* proof that there is none? This means: a proof that is checked by one fixed method, and both its length and the time for checking it grow at most like a fixed power of the length of the question. Most who work on it believe that there is not always one. [Nobody has proved it](https://en.wikipedia.org/wiki/Co-NP). It is the question whether "no" can be as short as "yes".

:::answer 3
A last time. **How can one be sure that something cannot be done?**
:::

:::ours
By a witness. One does not look at the attempts, but for something to measure that treats them all alike: a weight that no move changes, a quantity in which no mixture exceeds its parts, arrows or a stream that do not notice where one stands, an average that is the same after each move. If the goal needs a value that none of them can reach, all attempts have failed at once.

If one may mix finitely many things, there always is such a witness. For bottles, for finitely many inequalities like those of the baker, or for a game with a finite table it is a list of numbers, and "no" can be checked as quickly as "yes". It is often the best plan of somebody else: the lot of the other player, the prices of the flour.

With infinitely many choices one often finds it as a limit of approximate ones. For this two things are enough, as in the games on a road: nothing can escape, and what one measures does not jump in the limit. The proof that it exists may give no way to calculate it. Without the two conditions there may be no witness at all, though in some cases there is one.

And if one may not mix, a wall shows only that it does not even work with parts. Its silence is no promise. Then one has to look for witnesses of a richer kind, and whether there always is one that is short and quickly checked, nobody knows.
:::
