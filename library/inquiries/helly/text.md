title: Few points decide
question: When must many sets share a point?
design: helly
needs: coordinates and distances in the plane; equations of straight lines; the scalar product; that a continuous function has a smallest value on a closed disc
colour: #943aa0
form: chapters

# A day at the museum
@ Was there a moment for all?

Some people find out over dinner that they were all at the same museum last Saturday. Each of them came once, looked round, and left. They compare their times, and it turns out that any two of them were there together for at least a moment. Ada was still at the coats when Ben came in, Ben saw Cleo leave, and so on, for every pair.

*Was there a moment when all of them were in the building?*

:::piece times
:::

*Push the visits along the day.* Try to bring it about that every two people meet, but that at no time all five are there.

:::try moment
You will not succeed. Why?
+++ A hint
Who came last? Who left first?
+++ Ours
Let Zoe be the one who arrived last, and Yan the one who left first. (If it is the same person, or if there are several, it does not matter.) These two met, so Zoe arrived before Yan left. Take a moment between. Everybody had arrived by then, for Zoe was the last to arrive. Nobody had left, for Yan was the first to leave. So all were there.
:::

There is something odd about this. For twenty people there are $190$ pairs, and each pair has its own moment. Nobody has arranged that these moments fit together. Still, one moment must do for all, and in the end a single pair decides everything.

:::try twice
On Sunday some of the visitors went out for lunch and came back later. Show that now all pairs can have met without a moment for all. What did our reason use that is no longer true?
+++ A hint
Three people are enough, and three moments: morning, noon, evening.
+++ Ours
Ada was there in the morning and at noon, and went for a walk between. Ben was there at noon and in the evening, Cleo in the morning and in the evening. Ada and Ben met at noon, Ben and Cleo in the evening, Cleo and Ada in the morning. At no time were all three there.

"Everybody had arrived and nobody had left" no longer means that all were there. A visit was one piece without a gap, and now it is not.
:::

## Crumbs and a coin

After dinner there are crumbs on the table. You have a coin with a radius of one centimetre, and you would like to lay it down so that it covers all of them.

If the crumbs lie on a straight line, nothing new happens. But they lie as they like. Suppose that any two of the crumbs could be covered by the coin. Can all of them be covered at once?

:::piece cover
:::

*Pull the crumbs and the coin.* The question is hidden in the picture until one asks each crumb what it wants. A crumb wants the centre of the coin to be at most one centimetre away. So the places that suit the crumb fill a disc of radius one around it. *Switch on the wishes.* The coin covers all crumbs exactly when its centre lies in all of these discs.

So we have the question from the museum again. There each visitor had a set of moments, here each crumb has a set of places, and we look for one that lies in all sets.

:::try corners
Place three crumbs so that the coin can cover any two of them, but not all three.
+++ A hint
How far apart may two crumbs be?
+++ Another hint
Put all three as far apart as that allows.
+++ Ours
Two crumbs can be covered if their distance is at most $2$. Put three of them on the corners of a triangle with three sides of length $2$. Suppose a coin covers two of the corners. As these are $2$ apart, its centre is exactly in the middle between them. The third corner is $\sqrt3$ away from there, and that is more than $1$.
:::

In the plane, then, pairs do not decide. Now try something else. Suppose that any *three* of the crumbs can be covered. There may be a thousand of them, and for each three there may be another place for the coin. Pull the crumbs about, and look at what the piece says. It counts the groups of three that can be covered.

It seems that three are enough. That is a bold claim: a thousand crumbs have more than $166$ million groups of three, and it is not clear how one gets from their many places to a single one.

:::try omit
Perhaps this is a rule of pure thought, and three are enough for sets of any kind? No. For each number $n$ find $n$ sets such that any $n - 1$ of them have something in common, but not all of them.
+++ A hint
Try it for three sets first. Ada, Ben and Cleo show how.
+++ Ours
Take the numbers from $1$ to $n$. The first set contains all of them but $1$, the second all but $2$, and so on. If one leaves out the set number $k$, the others share the number $k$. All $n$ together share nothing.
:::

So the shape matters. A visit has no gap. A disc has no gap, no hole and no dent.

:::law Convex
A set is *convex* if with any two of its points it contains the whole line segment between them.
:::

Discs are convex, and so are triangles, strips, half-planes, single points and the whole plane. A ring is not, nor is a sickle. What several convex sets have in common is convex again: if two points lie in each of the sets, then so does the segment between them.

:::answer 0
**When must many sets share a point?** You know something about a line, and you have a suspicion about the plane. Write down what you believe, and what you would need to be sure of it.
:::

# Two camps
@ Why are three enough?

Let us begin with the smallest case that is not empty. Four convex sets $C_1, C_2, C_3, C_4$ lie in the plane, and any three of them share a point. Do all four?

Give names to what we have. Let $p_1$ be a point that $C_2$, $C_3$ and $C_4$ share. So $p_1$ is the point that perhaps is not in $C_1$. In the same way $p_2$ is in all sets except perhaps $C_2$, and so on.

:::try mean
A first idea: take the middle of the four points, that is
$$\tfrac14 (p_1 + p_2 + p_3 + p_4) .$$
Each set contains three of the four, so perhaps it contains the middle. Test this with $p_1 = (0,0)$, $p_2 = (4,0)$, $p_3 = (0,4)$, $p_4 = (1,1)$.
+++ A hint
Make the sets as small as they can be. Of $C_2$ we only know that it contains $p_1$, $p_3$ and $p_4$.
+++ Ours
The middle is $m = (\frac54, \frac54)$. Let $C_2$ be the triangle with the corners $p_1 = (0,0)$, $p_3 = (0,4)$ and $p_4 = (1,1)$. One of its sides lies on the line $3x + y = 4$, and all points of the triangle satisfy $3x + y \le 4$. But at $m$ this is $5$. So $m$ is not in $C_2$.

The one point that is missing in a set can pull the middle out of it.
:::

So we need something cleverer. What do we know for certain? The set $C_1$ contains $p_2$, $p_3$ and $p_4$. As it is convex, it contains the whole triangle between them. And the sets $C_1$ and $C_2$ both contain $p_3$ and $p_4$, so both contain the segment from $p_3$ to $p_4$.

:::piece four
:::

*Pull the four points about.* The piece marks one point in gold.

:::try gold
Show that the four sets always share a point, and say which.
+++ A hint
Four points in the plane can lie in two ways. Either one of them is in the triangle of the others, or it is not.
+++ Another hint
If two segments cross, which sets contain the first one? Which contain the second?
+++ Ours
*One point lies in the triangle of the other three,* say $p_4$ in the triangle $p_1p_2p_3$. The corners of the triangle are all in $C_4$, so $p_4$ is in $C_4$. That $p_4$ is in $C_1$, $C_2$ and $C_3$ we knew.

*Two segments cross,* say the segment $p_1p_2$ and the segment $p_3p_4$. The first lies in $C_3$ and in $C_4$, for both contain $p_1$ and $p_2$. The second lies in $C_1$ and $C_2$. So the point where they cross is in all four.
:::

It is as if the four points divided into two camps, and the camps could not avoid each other. The point where they meet lies in every set, for no set is foreign to both camps.

That one of the two cases always occurs, one sees. But seeing is not enough if one wants to go on into space, where there are more cases, and then to a place where nobody sees anything. So let us find the camps by calculation.

## The camps by calculation

By a *mix* of some points we mean $t_1 p_1 + \dots + t_k p_k$, where the numbers $t_i$ are at least $0$ and have the sum $1$. For two points these are the points of the segment between them, for three points those of the triangle. A convex set contains all mixes of its points: one mixes the first two, then the result with the third, and so on.

:::try camps
Let four points $p_1, \dots, p_4$ in the plane be given. Show that there are numbers $a_1, \dots, a_4$, not all $0$, with
$$a_1 + a_2 + a_3 + a_4 = 0, \qquad a_1p_1 + a_2p_2 + a_3p_3 + a_4p_4 = 0 .$$
And show that then a mix of some of the points is equal to a mix of the others.
+++ A hint
How many equations are these, if one writes down both coordinates? How many unknowns?
+++ Another hint
Bring everything with a negative number to the other side.
+++ Ours
There are three equations, one for the sum and one for each coordinate. The right sides are all $0$, and there are four unknowns. Such a system always has a solution in which not all unknowns are $0$.

As the sum is $0$, some of the $a_i$ are positive and some negative. Let $P$ be the sum of the positive ones. Then the negative ones have the sum $-P$. Bring the negative ones to the other side, and divide by $P$. On the left there is a mix of the points with positive numbers. On the right there is a mix of the points with negative numbers. Both are the same point.
:::

For instance, for $(0,0)$, $(2,0)$, $(3,3)$ and $(0,2)$ one finds the numbers $4, -3, 2, -3$. The first camp are $(0,0)$ and $(3,3)$, the second $(2,0)$ and $(0,2)$, and
$$\tfrac46(0,0) + \tfrac26(3,3) = (1,1) = \tfrac36(2,0) + \tfrac36(0,2) .$$

In space there are four equations, one for the sum and three for the coordinates, so five points are enough. On a line one needs three points, and there the theorem says that one of three points lies between the two others.

:::law Two camps
Any four points of the plane can be divided into two camps so that a mix of the one is also a mix of the other. In a space of $d$ dimensions the same is true of any $d + 2$ points.
:::

:::read R:dev.geo.affine.ceva.masses-and-water | Which masses balance?
Mixes as weights on a triangle, and what one can prove by moving weights about.
:::

## From four to a thousand

:::try many
Now there are finitely many convex sets, four or more, and any three share a point. Show that all share a point.
+++ A hint
We know it for four sets. Try to get from four to five.
+++ Another hint
Make one set out of two. What must be tested for the new set?
+++ Ours
Suppose that the claim is true for $n$ sets, where $n \ge 4$, and let $n + 1$ sets be given. Replace the last two, $C$ and $C'$, by the one set $D$ of all points that they share. It is convex. Now we have $n$ sets. Do any three of them share a point? If $D$ is not among the three, yes. If it is, say $A$, $B$ and $D$, then we need a point in $A$, $B$, $C$ and $C'$. These are four of the old sets, and any three of them share a point. So by the case of four sets they all do.

So any three of the $n$ sets share a point. Then all $n$ do, and this point is in all the $n + 1$ old ones.
:::

:::law Three at a time
Let finitely many convex sets be given in the plane, at least three. If any three of them share a point, then all of them do. In a space of $d$ dimensions the same is true with $d + 1$ in place of three.
:::

On a line this is $2$ at a time, and that was the day at the museum.

And the crumbs? Each has a disc as its set of wishes, and discs are convex. That the coin can cover three crumbs means that three discs share a point. So *if a coin can cover any three of the crumbs, it can cover all of them*, a thousand or a million.

Eduard Helly found the theorem in 1913. In the war he was shot, and he was a prisoner in Siberia, where he organized a seminar on mathematics in one of the camps. He came back to Vienna in 1920 and published his theorem in 1923. By then there were two proofs in print by others, one by Johann Radon of 1921, the one with the two camps, and one by Dénes Kőnig of 1922.

:::try polygon
A thousand sets lie in the plane. All are convex, and any three share a point. Somebody says: "Then surely any three share a *whole little disc*, and so do all." Is the first half true? And if any three of the sets do share a disc of radius $1$, do all of them?
+++ A hint
For the second part, ask for the centres of the discs of radius $1$ that fit into a set.
+++ Ours
The first half is false. The sets may all be segments through one point.

But the second part is true. For a convex set $C$ let $C'$ be the set of all points around which a disc of radius $1$ fits into $C$. This is convex too. For let $x$ and $y$ be two such centres, and $z = sx + (1-s)y$ a point between them. A point of the disc around $z$ is $z + v$ with $|v| \le 1$, and it is $s(x + v) + (1-s)(y + v)$, a mix of two points of $C$. Three sets share a disc exactly if their sets of centres share a point. So all do.
:::

:::answer 1
**When must many sets share a point?** Compare with what you wrote before. The proof has two halves, one about four points and one about counting. Which of them needs that the sets are convex, and which needs that we are in the plane?
:::

# What holds the coin
@ Which crumbs decide how large it must be?

You have coins of all sizes. Which is the smallest that covers all the crumbs?

There is one. For each point $x$ of the table let $R(x)$ be the distance to the crumb that is farthest from it. A coin with its centre at $x$ must have at least the radius $R(x)$. This function has no jumps, and far away from the crumbs it is large, so somewhere it takes its smallest value.

:::piece holds
:::

*Pull the crumbs.* Most of them can be moved a little without any effect. Only a few hold the coin.

:::try decide
Show that among finitely many crumbs, three or more, there are three that already need a coin as large as all together.
+++ A hint
For each three crumbs there is a smallest coin. Take the largest of these.
+++ Ours
Let $r$ be the largest radius that three of the crumbs need. A coin of radius $r$ can cover any three of them. So it can cover all, by the theorem. A smaller one cannot, since it already fails for three.
:::

So a coin for a thousand crumbs is held by three. That is good to know, but it does not say *how* they hold it. In the piece one sees two cases. Either two crumbs lie at opposite ends of the coin, or three crumbs on its rim form a triangle that contains the centre. In words that cover both cases: *the centre is a mix of the crumbs on the rim.*

To prove this we need a fact that will serve us again.

:::law The nearest point
Let $K$ be a closed convex set, not empty, and $c$ a point that is not in it. Let $q$ be the point of $K$ that is nearest to $c$. Then $K$ lies entirely on the far side of the line through $q$ that is perpendicular to the segment $cq$. In a formula,
$$\langle s - q,\; q - c \rangle \ge 0 \quad \text{for all } s \text{ in } K .$$
:::

:::try nearest
Prove it.
+++ A hint
If $s$ were on the near side of the line, walk from $q$ a little towards $s$.
+++ Ours
Let $s$ be in $K$. For small $h > 0$ the point $q + h(s - q)$ is in $K$, so it is not nearer to $c$ than $q$. So
$$|q - c|^2 \le |q - c + h(s - q)|^2 .$$
The right side is $|q - c|^2 + 2h\langle s - q, q - c\rangle + h^2|s - q|^2$. So $2\langle s - q, q - c \rangle + h|s - q|^2 \ge 0$ for all small $h > 0$. Let $h$ tend to $0$.
:::

:::try rim
Let $c$ be the centre of a smallest coin for the crumbs, and $r > 0$ its radius. Show that $c$ is a mix of the crumbs that are exactly $r$ away from it.
+++ A hint
Suppose not. In which direction should the centre move, so that all these crumbs come nearer?
+++ Another hint
Let $K$ be the set of all mixes of the crumbs on the rim, and $q$ its point nearest to $c$.
+++ Ours
Suppose that $c$ is not in $K$. (There are crumbs on the rim, or one could take a smaller coin at once.) Let $q$ be the nearest point of $K$, and $u = q - c$. By the law $\langle s - q, u\rangle \ge 0$ for each crumb $s$ on the rim, so
$$\langle s - c, u \rangle = \langle s - q, u\rangle + |u|^2 \ge |u|^2 .$$
Now move the centre to $c + hu$ with a small $h > 0$. The square of the distance to $s$ becomes
$$|s - c|^2 - 2h\langle s - c, u\rangle + h^2|u|^2 \le r^2 - (2h - h^2)|u|^2 ,$$
and this is less than $r^2$. So all crumbs on the rim are now strictly inside. The others were strictly inside before, and stay so if $h$ is small enough. So a smaller coin would do, against the choice of the coin.
:::

## The balance

Now the other direction, and more than that. Take numbers $t_i \ge 0$ with the sum $1$, and let $c = \sum t_i s_i$ be the mix of the points $s_i$.

:::law The balance
For every point $x$ of the plane
$$\sum t_i\,|x - s_i|^2 = |x - c|^2 + \sum t_i\,|c - s_i|^2 .$$
:::

:::try balance
Prove it. Then show: if $c$ is a mix of crumbs that all have the distance $r$ from $c$, then no coin with a radius smaller than $r$ covers these crumbs, and none of radius $r$ with another centre.
+++ A hint
Write $x - s_i = (x - c) + (c - s_i)$.
+++ Ours
The square of $|(x - c) + (c - s_i)|$ is $|x - c|^2 + 2\langle x - c, c - s_i\rangle + |c - s_i|^2$. Multiply by $t_i$ and add. In the middle there remains $2\langle x - c, \sum t_i(c - s_i)\rangle$, and $\sum t_i(c - s_i) = c - c = 0$.

If all $|c - s_i| = r$, then the mean of the numbers $|x - s_i|^2$, with the weights $t_i$, is $|x - c|^2 + r^2$. So at least one of the crumbs is at least $\sqrt{r^2 + |x - c|^2}$ away from $x$. That is at least $r$, and more than $r$ if $x \ne c$.
:::

So the smallest coin is unique. And nobody needs to believe us that it is the smallest. We write down the few crumbs that hold it, and their weights. Whoever doubts can add them up.

How few? Let the centre be a mix of many crumbs. If there are four or more, there are numbers $a_i$, not all $0$, with $\sum a_i = 0$ and $\sum a_is_i = 0$, the same as when we looked for the camps.

:::try slide
Show that a point that is a mix of four or more points of the plane is already a mix of three of them, or fewer.
+++ A hint
Replace each $t_i$ by $t_i - ha_i$. What remains the same?
+++ Another hint
Begin with $h = 0$ and let $h$ grow. When must you stop?
+++ Ours
The sum of the new weights is still $1$, and the mix is still the same point, whatever $h$ is. For $h = 0$ all weights are at least $0$. Some $a_i$ is positive, so when $h$ grows, some weight falls. Stop at the first moment when a weight that falls has reached $0$. At this moment no weight is negative, and one of the points is no longer needed.

As long as more than three points remain, this can be repeated.
:::

So two or three crumbs hold the coin, with weights that anybody can check. In space it is held by at most four, and so on.

:::try flat
Three crumbs lie at $(-5, 0)$, $(5, 0)$ and $(0, 1)$. Find the smallest coin. Is its rim the circle through the three?
+++ Ours
The coin around $(0,0)$ with the radius $5$ covers all. Its centre is the middle of $(-5,0)$ and $(5,0)$, which are on the rim. So it is the smallest. The third crumb holds nothing. The circle through all three has the radius $13$, and its centre is $(0,-12)$.
:::

:::try heap
A thousand more crumbs are spilled on the place $(0,1)$. How does the centre of the smallest coin move? How does the mean of all crumbs move?
+++ Ours
The centre does not move at all, since it still is a mix of the two that hold it. The mean moves nearly to $(0,1)$. The two answer different questions. The mean makes the sum of the squares of all distances as small as possible, and that is the law of the balance with equal weights. The centre of the coin makes the largest distance as small as possible, and it does not count how many crumbs lie at a place.
:::

## A coin for all cases

The crumbs are too small to be measured one by one. We only know that no two of them are more than $10$ cm apart. How large must a coin be that is certain to cover them?

A coin of radius $5$ is not enough, as three crumbs with equal distances show. One of radius $10$ is, with its centre at any crumb. The truth is between.

:::try jung
Let no two crumbs be more than $D$ apart, and let $r$ be the radius of the smallest coin. Show that $r \le \frac D{\sqrt3}$.
+++ A hint
Let $c = t_1s_1 + t_2s_2 + t_3s_3$ with crumbs on the rim. Put $x = s_1$ in the law of the balance.
+++ Another hint
On the left side one of the three distances is $0$. Choose the crumb with the largest weight.
+++ Ours
If all crumbs lie at one place, $r = 0$. If not, let $c$ be a mix of at most three crumbs on the rim, and let $s_1$ be the one with the largest weight, so $t_1 \ge \frac13$. With $x = s_1$ the balance says
$$\sum t_i|s_1 - s_i|^2 = |s_1 - c|^2 + \sum t_i|c - s_i|^2 = 2r^2 .$$
On the left, the term for $s_1$ itself is $0$, and the others are at most $t_iD^2$. So $2r^2 \le (1 - t_1)D^2 \le \frac23D^2$, and $r^2 \le \frac13D^2$.
:::

:::law One coin for all cases
If no two of finitely many points in the plane are more than $D$ apart, then a disc of radius $\frac D{\sqrt3}$ covers them. For three points with equal distances $D$ no smaller one does.
:::

For $10$ cm this is a radius of a little less than $5.78$. In space one has at most four holders, so a largest weight of at least $\frac14$, and $r^2 \le \frac38D^2$. In $d$ dimensions one gets $r^2 \le \frac d{2(d+1)}D^2$, and that is always less than $\frac12D^2$. So a cloud of points of width $10$ fits into a ball of radius $7.08$, even in a space of a million dimensions. Heinrich Jung proved this in 1901, before there was a theorem about three at a time.

# Something to show
@ What if there is no common point?

If some sets share a point, that is easily proved to anybody: one shows the point. But suppose that they do not. What can one show then? One can hardly go through all points of the plane.

Look at three coins of radius $1$, with their centres at $(-0.9,\, 0)$, $(0.9,\, 0)$ and $(0,\, 1.5)$. Any two of them overlap. If one draws them, it is hard to say whether all three share a point.

:::try three
Multiply out, and check that for every point $x$ of the plane the number
$$0.34\,|x - a_1|^2 + 0.34\,|x - a_2|^2 + 0.32\,|x - a_3|^2$$
is at least $1.0404$, where $a_1, a_2, a_3$ are the three centres. What does this say about the three coins?
+++ A hint
The law of the balance saves the multiplying. Which point is the mix?
+++ Ours
The mix is $c = (0,\; 0.32 \cdot 1.5) = (0,\, 0.48)$. Its distance to the first two centres has the square $0.81 + 0.2304 = 1.0404$, and the distance to the third one is $1.02$, with the square $1.0404$. So the number is $|x - c|^2 + 1.0404$.

If $x$ lay in all three coins, each of the squares would be at most $1$, and so would the number. So no point lies in all three.
:::

That is a proof that one can hand over: three numbers, $0.34$, $0.34$ and $0.32$. Whoever gets them need not look anywhere in the plane. They calculate for one minute, and know that the search is hopeless.

Do such numbers always exist? For coins, yes, by what we know of the smallest coin. But the sets may have any convex shape. Let us use the same idea once more, with one change. We do not look for the smallest coin that covers all crumbs. We look for the smallest coin that *touches all the sets*. A crumb is a set with one point.

:::piece walls
:::

*Pull the shapes apart until they no longer share a point.* Then a coin appears that just touches some of them, and with it straight walls.

Let $C_1, \dots, C_n$ be closed convex sets, none of them empty, without a common point, and at least one of them bounded. For a point $x$ let $R(x)$ be the largest of its distances to the sets. This function has no jumps, and far away it is large, because of the bounded set. So it has a smallest value $r$, at some point $c$. And $r > 0$, for otherwise $c$ would be in all sets.

The coin around $c$ with the radius $r$ touches all sets. Some of them it touches only with its rim. In each of these let $p_i$ be the point nearest to $c$, so $|p_i - c| = r$.

:::try pushed
Show that $c$ is a mix of these points $p_i$.
+++ A hint
You have proved it already, for crumbs.
+++ Ours
Suppose not, and let $q$ be the nearest point to $c$ among all mixes of the $p_i$. Move the centre a little from $c$ towards $q$. As before, it comes nearer to each $p_i$. So its distance to each of these sets becomes less than $r$. For the other sets it was less than $r$ and remains so, if the step is small. So $R$ would be smaller at the new place.
:::

Now each of these sets lies behind a wall. By the law of the nearest point $C_i$ is contained in the half-plane $H_i$ of all points $x$ with
$$\langle x - p_i,\; p_i - c\rangle \ge 0 .$$
Its border goes through $p_i$, and it is perpendicular to the direction from $c$ to $p_i$. The centre $c$ is on the other side.

:::try sum
Let $c = \sum t_ip_i$ with weights $t_i \ge 0$ of sum $1$. Calculate $\sum t_i\langle x - p_i, p_i - c\rangle$ for any point $x$, and conclude that the half-planes $H_i$ share no point.
+++ A hint
Write $x - p_i = (x - c) - (p_i - c)$.
+++ Ours
The sum is $\langle x - c,\; \sum t_i(p_i - c)\rangle - \sum t_i|p_i - c|^2 = 0 - r^2$, since $\sum t_i(p_i - c) = c - c = 0$.

If $x$ were in all the half-planes, no term would be negative. But the sum is $-r^2$ for every $x$. So there is no such $x$.
:::

:::law Three walls
Let finitely many closed convex sets in the plane, none of them empty, share no point, and let at least one of them be bounded. Then there are at most three of them, and for each of these a half-plane that contains it, so that already these half-planes share no point.
:::

At most three, because a mix of many points is a mix of three of them. So whoever claims that a thousand sets have no common point can always prove it with a small slip of paper: the names of three sets, three straight lines, and three weights.

And there is a surprise in it. We have not used that any three sets share a point, nor the two camps. We have a second proof of the theorem of Helly.

:::try again
Derive the theorem "Three at a time" from the three walls. The sets there need not be closed, nor bounded.
+++ A hint
For closed and bounded sets it is one sentence. For the others make the sets smaller, but not too small.
+++ Ours
Let the sets first be closed and bounded. If they had no common point, there would be three or fewer among them without one, and that is against the condition.

Now let them be any convex sets $C_1, \dots, C_n$ of which any three share a point. For each three choose one such point. That gives a finite list of points. Let $C_i'$ be the set of all mixes of the points on the list that are in $C_i$. It is convex, closed and bounded, and contained in $C_i$. And any three of the new sets still share a point, the one that was chosen for them. So all $C_i'$ share a point, and it is in all $C_i$.
:::

The two proofs know different things. The one with the two camps constructs a common point out of others. This one says what is in the way if there is none.

## Demands

Somebody has five demands on two numbers $x$ and $y$:
$$\begin{aligned} y &\ge x + 1\\ x + 2y &\le 4\\ y &\le 3\\ x &\ge 1\\ x + y &\ge 2 \end{aligned}$$

:::try demands
Show that they cannot all be met, with a proof that fits on a small slip. How many of the five do you need?
+++ A hint
Each demand is a half-plane. Look for three of them.
+++ Another hint
Write each as "something is at least $0$", multiply by positive numbers, and add, so that $x$ and $y$ fall out.
+++ Ours
The first, the second and the fourth are enough. They say $y - x - 1 \ge 0$, $4 - x - 2y \ge 0$ and $x - 1 \ge 0$. Take the first twice, the second once and the fourth three times:
$$2(y - x - 1) + (4 - x - 2y) + 3(x - 1) = -1 .$$
Were all three demands met, the left side would be at least $0$.

If one leaves out any one of the three, the rest can be met: $(1,1)$ without the first, $(1,3)$ without the second, and $(0,2)$ without the fourth.
:::

If some demands on two numbers keep both within limits, and cannot be met together, then it is always like this. At most three of them are to blame, and with the right multipliers they add up to nonsense. For a plan with a hundred unknowns it is at most a hundred and one demands. This is how one can end a quarrel in which each side says that the other has not looked long enough for a solution.

# Every line is a point
@ What else can be asked three at a time?

On a slope stand gates, one behind the other. Seen on the map each gate is a segment, and all segments are parallel. *Can one go through all the gates in a straight line?*

:::piece gates
:::

*On the left there are the gates and a straight track. On the right the same track is a single point,* and you can pull it.

:::try gates
Suppose that for any three of the gates there is a straight track through them. Show that there is one through all.
+++ A hint
A track that is not parallel to the gates is $y = mx + k$. What does a gate want of $m$ and $k$?
+++ Ours
Let the gate number $i$ be at the place $x_i$ and go from the height $a_i$ to the height $b_i$. The track $y = mx + k$ goes through it exactly if
$$a_i \le mx_i + k \le b_i .$$
This is a condition on the pair $(m, k)$. In the plane of all these pairs it describes a strip between two parallel lines, or, if $x_i = 0$, a horizontal strip. In any case the strip is convex. If any three of the strips share a point, then all do. And a common point is a track.
:::

Nothing has been proved here but what we had. We have only changed what is called a point. A coin of given size was a point, namely its centre, and now a straight line is a point. *Whenever two numbers describe what we look for, and each condition on them is convex, it is enough to ask three at a time.* If three numbers are needed, one asks four at a time.

:::try parabola
And a track in the form of a parabola $y = ax^2 + bx + c$? How many gates at a time must be tested? And is it a problem that $x^2$ occurs?
+++ Ours
Four at a time. The gate at $x_i$ wants $a_i \le ax_i^2 + bx_i + c \le b_i$. For the gate $x_i$ and $x_i^2$ are fixed numbers. The unknowns are $a, b, c$, and they occur without powers. So the wish is a layer between two parallel planes in the space of all $(a, b, c)$, and it is convex. (Straight lines are among these tracks, with $a = 0$.)
:::

## The best line

Somebody has measured a quantity at different times. The measured points $(x_i, y_i)$ should lie on a straight line, but they do not. For a line, the *error* at a point is how far above or below the point the line passes. Which line has the smallest greatest error?

:::try measured
Let the $x_i$ all be different, and let there be at least three points. Show that among them there are three for which no line does better than the best line for all.
+++ A hint
Replace each point by a gate.
+++ Ours
Let $e$ be the largest among the smallest greatest errors for three of the points. Put a gate at each point, which reaches from $y_i - e$ to $y_i + e$. For any three of the gates there is a line through them. So there is one through all, and its errors are at most $e$. No line can do better, for the worst three points already need $e$.
:::

So a thousand measurements are judged by three. And for three points one can calculate it.

:::try alternate
Let $x_1 < x_2 < x_3$, and let $D$ be the difference between $y_2$ and the height at $x_2$ of the line through the first and the third point. Show that the smallest greatest error for the three points is $\frac12|D|$. How does the best line run?
+++ A hint
Write $x_2 = tx_1 + (1-t)x_3$. For a line $\ell$ look at $y_2 - \ell(x_2)$ and the same mix of the errors at $x_1$ and $x_3$.
+++ Ours
Let $r_i = y_i - \ell(x_i)$. As $\ell(x_2) = t\ell(x_1) + (1-t)\ell(x_3)$, we have
$$r_2 - tr_1 - (1-t)r_3 = y_2 - ty_1 - (1-t)y_3 = D ,$$
whatever the line is. If all errors are at most $e$, the left side is at most $e + te + (1-t)e = 2e$. So $e \ge \frac12|D|$.

It is reached by $r_1 = r_3 = -\frac12D$ and $r_2 = \frac12D$, that is, by the line through the first and the third point, shifted by half of $D$ towards the second. So the points lie alternately on both sides, and all three equally far away.
:::

:::try four
Find the best line for $(0,0)$, $(1,3)$, $(2,1)$ and $(3,4)$, and prove that it is the best.
+++ A hint
Take the first three points.
+++ Ours
For the first three, the line through $(0,0)$ and $(2,1)$ has the height $\frac12$ at $1$. So $D = \frac52$, the error is $\frac54$, and the line is $y = \frac12x + \frac54$. At $3$ it has the height $\frac{11}4$, and the point there is at $4$, so the error is $\frac54$ again. The line has the errors $\frac54, \frac54, \frac54, \frac54$, and three points need as much. So it is the best.
:::

It is not the line that is usually drawn through measured points, for which the sum of the squares of the errors is small. That one listens to all points, like the mean of the crumbs. This one listens to three.

## The gallery

A gallery has one room. Its walls are straight, but there may be many of them, with corners and recesses. In the middle of each wall hangs a picture. One sees a picture from a place in the room if no wall stands between.

:::piece gallery
:::

*Walk round the room.* In the first room it is not easy, but there is a place from which one sees every picture. And from this place one sees more, namely every point of the whole room.

:::try gallery
Suppose that for any three pictures there is a place from which one sees all three. Show that there is a place from which one sees the entire room. Begin with this: whoever sees the picture in the middle of a wall stands on the inner side of this wall, or exactly in line with it.
+++ A hint
Each wall lies on a straight line, and this line has an inner side, the one on which the room lies next to the wall. Use these half-planes, not the room.
+++ Another hint
Let $z$ be on the inner side of all walls. Take a point $y$ in the room and walk from $y$ straight to $z$. What happens if you go through a wall?
+++ Ours
Next to the middle of a wall, the room is only on its inner side. The line of sight arrives at the picture through the room, so it comes from the inner side, or along the wall. So the place is in the inner half-plane of this wall, border included.

So any three of the inner half-planes share a point. Half-planes are convex, so there is a point $z$ in all of them.

Now let $y$ be a point inside the room, and suppose first that the straight way from $y$ to $z$ meets no corner and does not run along a wall. If the way leaves the room, then through a wall, from its inner side to its outer side. From there on it gets farther and farther away from the line of this wall. So $z$ would be on the outer side of the wall, and it is not. So the whole way lies in the room, and so does $z$.

The points $y$ that we have left out lie on finitely many lines through $z$. Next to each such point there are others for which the way is free. Their ways come as close to the way from $y$ to $z$ as we like, and the room with its walls is closed. So this way lies in the room too, and nothing stands between $y$ and $z$.
:::

There may be a hundred walls, and the room may look like a star or a leaf. Look into the second room as well. There any two pictures can be seen from one place, but the room has no such middle, and so some three must fail.

:::try discs
Does it work for everything? Coins lie on the table, and we look for a straight line that meets all of them. For a single coin of radius $1$ around $(0,0)$, look at the set of the pairs $(m, k)$ for which the line $y = mx + k$ meets it. Is it convex?
+++ A hint
The distance of the line from $(0,0)$ is $\frac{|k|}{\sqrt{1 + m^2}}$.
+++ Ours
No. The set consists of the pairs with $|k| \le \sqrt{1 + m^2}$. It contains $(-1, \sqrt2)$ and $(1, \sqrt2)$, but not the point $(0, \sqrt2)$ in the middle: the horizontal line at the height $\sqrt2$ passes above the coin.

So our theorem says nothing here. The gates were different, since they were all parallel.
:::

:::answer 2
**When must many sets share a point?** By now a point has been a moment, a place for a coin, a straight line and a place in a gallery. What had to be true each time?
:::

# The middle of a crowd
@ Where is the middle of many points?

For numbers there is a well-known middle, the *median*: at most half of the numbers are smaller, and at most half are larger. It has a good name, for a few very large numbers cannot pull it away. What is the median of points in the plane?

:::try median
A natural idea: take the median of all first coordinates and the median of all second coordinates. Let $50$ points be at $(-1, 2)$, $50$ at $(2, -1)$ and one at $(0,0)$. Where is this middle? Is it one?
+++ A hint
Look at the line $x + y = \frac12$.
+++ Ours
The first coordinates are $50$ times $-1$, once $0$ and $50$ times $2$. So their median is $0$. For the second coordinates it is the same. So the middle is $(0,0)$.

But at $100$ of the $101$ points $x + y$ is $1$, and at $(0,0)$ it is $0$. So a straight line separates our "middle" from all the other points. In both coordinates it is in the middle, and still it stands outside, alone.
:::

A middle should not depend on the directions in which we happen to measure. So let us ask for what no line can do. *A point is deep in the crowd if every line through it has many points of the crowd on each side.* Points on the line count for both sides.

:::piece middle
:::

*Pull the point.* The piece turns a line round it and shows the worst position, in which one side has the fewest. For three separate groups, how good can you get?

:::try groups
Let the crowd consist of three equal groups at the corners of a triangle. Show that no point has more than a third of the crowd on each side of every line through it.
+++ A hint
For each point $z$ look for a line through $z$ with at most one group on one side.
+++ Ours
If $z$ is not in the triangle, there is a line through $z$ that has the whole triangle strictly on one side, and nobody on the other.

If $z$ is in the triangle, then it is not on all three sides at once. Say that it is not on the side $BC$. The line through $z$ parallel to $BC$ has $B$ and $C$ strictly on one side. On the other side, the line included, there is at most the group $A$.
:::

So one cannot ask for a half, only for a third. But a third can always be had.

:::try third
For any crowd of $n$ points show that there is a point $z$ such that every line through $z$ has at least $\frac n3$ of the points on each side.
+++ A hint
Look at all groups of more than $\frac23n$ of the points, and for each group at the set of all its mixes.
+++ Another hint
Do three such groups have somebody in common?
+++ Ours
Take three groups with more than $\frac23n$ points each. In each of them fewer than $\frac13n$ of the points are missing. So in all three together fewer than $n$ are missing, and somebody belongs to all three. So the three sets of mixes share a point.

There are finitely many groups, and the sets of mixes are convex. So there is a point $z$ in all of them.

Now suppose that a line through $z$ has fewer than $\frac n3$ points on one side, the line itself included. Then more than $\frac23n$ points are strictly on the other side. All their mixes are strictly on the other side as well. But $z$ is one of these mixes, and it lies on the line.
:::

:::law A middle of a crowd
For each crowd of $n$ points in the plane there is a point such that every line through it has at least $\frac n3$ of them on each side, points on the line included. Here $\frac n3$ cannot be replaced by a larger fraction of $n$.
:::

On a line of numbers the same proof gives a half, and in space a quarter. For numbers it rests on this: two groups that are each larger than half have somebody in common.

:::try pizza
The point $z$ need not belong to the crowd. Can one always find *one of the people* who stands so well? Look at many people on a circle.
+++ Ours
No. If the crowd stands on a circle, then the line that touches the circle at one of the people has only this one on the outer side. From inside the circle one sees the middle, but nobody is there.
:::

## A vote

The crowd are now voters. Each of them has an opinion on two questions, say on how much to spend for schools and how much for roads. That is a point in the plane. Proposals are points too. If two proposals are put to the vote, each votes for the one that is nearer to their own opinion.

:::try vote
Let $z$ be a middle of the crowd, as in the law. Show that no proposal gets more than two thirds of the votes against $z$.
+++ A hint
Let $w$ be another proposal. Where are the voters who prefer $z$ for certain?
+++ Ours
Draw the line through $z$ perpendicular to the segment $zw$. Whoever is on the side away from $w$, or on the line, is nearer to $z$ than to $w$. By the law these are at least a third of the voters. So $w$ gets at most two thirds.
:::

:::try cycle
Is there always a proposal that wins against every other, or at least never loses? Look at three equal groups at the corners of a triangle.
+++ A hint
A proposal $z$ is not on all three sides of the triangle at once.
+++ Ours
No. Let $z$ be any proposal. The three sides of the triangle do not share a point, so for one of them, say $BC$, the point $z$ is not on the line through $B$ and $C$. Let $w$ be the foot of the perpendicular from $z$ to this line. Then $w$ is nearer to $B$ than $z$, and nearer to $C$, by the theorem of Pythagoras. So two groups of three vote for $w$.

So whatever has been decided, two thirds want to replace it with something else, and what they have chosen can be replaced in its turn, without end.
:::

So the two thirds in the first task cannot be improved, and the same picture of three groups shows both. A rule under which a decision can only be overturned by *more* than two thirds has something firm in this plane of opinions: the middle of the crowd. A rule by which a simple majority is enough may have nothing firm at all.

# When three are too few
@ Where does it end?

We had finitely many sets, all convex, all in the plane, and all its points were allowed. Take these conditions away one at a time.

*Infinitely many sets.* Even on a line it goes wrong.

:::try endless
Find infinitely many convex sets of numbers such that any finitely many share a point, but not all. Find some that are not closed but bounded, and some that are closed but not bounded.
+++ A hint
The point that they share may run away, or it may sit just where nobody has it.
+++ Ours
*Closed, not bounded:* all numbers from $k$ on, for $k = 1, 2, 3, \dots$ Any finitely many of these sets share the largest of their beginnings. A number in all of them would be larger than every $k$.

*Bounded, not closed:* all numbers $x$ with $0 < x < \frac1k$, for $k = 1, 2, 3, \dots$ The point that would do is $0$, and it is in none.
:::

:::try sequence
Now let $C_1, C_2, C_3, \dots$ be closed, bounded and convex sets in the plane, any three of which share a point. Show that all of them do.
+++ A hint
For each $n$ the first $n$ sets share a point $x_n$.
+++ Ours
The first $n$ sets share a point $x_n$, by the theorem for finitely many. All $x_n$ lie in the bounded set $C_1$. So some of them, with numbers that go up without end, come closer and closer to a point $x$. Take any set $C_k$. From the number $k$ on all $x_n$ are in $C_k$. As $C_k$ is closed, $x$ is in it.
:::

## Round the clock

*Another shape than the line.* Three shops are open every day, at fixed hours, and each without a break. Any two of them have a time when both are open. As with the museum, we expect a time when all three are.

:::try shops
Shops may be open at night. Give opening hours for three shops for which the expectation is wrong. And do the same with a hundred shops, any ninety-nine of which have a common time.
+++ A hint
A day is not a line but a circle. When are the shops closed?
+++ Ours
Let the first shop be closed from $0$ to $8$ o'clock, the second from $8$ to $16$, and the third from $16$ to $24$, and let the times $0$, $8$ and $16$ belong to closing time. At each moment one of them is closed. But when the third is closed, the first two are open.

For a hundred shops divide the day into a hundred equal parts, and let each shop be closed for one of them. If one leaves out any one shop, the others are all open during the time when that one is closed. But there is no time for all.
:::

So on a circle no number is enough, neither two nor ninety-nine. "Who came last? Who left first?" has no answer there. On a circle nobody is first.

## Only whole points

*Not all points are allowed.* We plan with $x$ buses and $y$ trains, and half a bus is no use. So only points with whole coordinates count, we call them *whole points*. The sets are convex as before, but now they must share a whole point.

:::try square
Find four convex sets, any three of which share a whole point, although no whole point is in all four.
+++ A hint
Four whole points as near together as possible. Which sets can you make of them?
+++ Ours
Take the corners of a square of side $1$, and as sets the four triangles with three of these corners. Any three of the triangles share a corner, the one that belongs to all three. All four share the centre of the square, but this is not a whole point. The triangles contain no other whole points than their corners.
:::

So three are too few. How many are enough? One might fear that it is as with the clock and no number is.

:::piece grid
:::

*Mark whole points, so that the middle between any two of them is not a whole point.* How many can you find?

:::try five
Show that among any five whole points there are two whose middle is a whole point.
+++ A hint
When is $\frac{a + b}2$ a whole number?
+++ Ours
When $a$ and $b$ are both even or both odd. So look at each whole point only with the question whether its coordinates are even or odd. There are four possible answers: even and even, even and odd, odd and even, odd and odd. Among five points two have the same answer, and their middle is whole.
:::

Here is a first consequence. *A convex polygon whose corners are whole points, and which contains no other whole points, has at most four corners.* For if it had five, the middle of two of them would be whole. It would lie in the polygon, and the middle between two corners is not a corner.

That is the number we need. If there are too many sets, we shall find five whole points that disturb each other. First we make the sets simple.

:::try simple
Let finitely many convex sets be given, any four of which share a whole point, although no whole point is in all of them. Show that there are then finitely many *half-planes* with borders and with the same two properties.
+++ A hint
We have already made sets smaller, without losing the points that matter.
+++ Another hint
A polygon is what finitely many half-planes share.
+++ Ours
For any four of the sets choose a whole point that they share. This gives a finite list. Replace each set by the mixes of those points on the list that lie in it. The new sets are contained in the old ones, any four still share a point of the list, and no whole point is in all.

Each new set is a polygon, or a segment or a point, and so it is exactly what finitely many half-planes with borders have in common. Take all these half-planes, for all sets. A point in all of them would be in all sets, so it is not whole. And any four of them contain at most four of the sets, and these share a point of the list.
:::

So let us have such half-planes. Enclose the finite list in a large square, and let $Z$ be all whole points in the square. There are finitely many, and the middle of two points of $Z$ is in $Z$ if it is whole. No point of $Z$ is in all half-planes.

Leave out half-planes as long as this remains true, until none can be spared any more. Now $k$ half-planes remain. If one leaves out any one of them, the others share a point of $Z$. And $k \ge 5$, since any four share a point of the list.

:::try push
Write the half-planes as $f_i(x) \ge b_i$. Now push their borders outward, one after the other. Push the first border until it meets a point of $Z$ that is in all the other half-planes, and do not count this border any more. Then do the same with the second, and so on. Show that this produces $k$ whole points, and use the last task to get a contradiction.
+++ A hint
For the half-plane number $i$ the result is a number $d_i < b_i$, a point $z_i$ with $f_i(z_i) = d_i$, and the new condition $f_i(x) > d_i$. What do we know of $f_i(z_j)$?
+++ Another hint
Look at the middle of two of the points $z_i$.
+++ Ours
At the step $i$ there are points of $Z$ in all the other sets, for these have only become larger. None of them satisfies $f_i(x) \ge b_i$, because no point of $Z$ is in all sets. Among them let $z_i$ be one with the largest value $d_i = f_i(z_i)$. So $d_i < b_i$. Replace the condition by $f_i(x) > d_i$. The new set is larger than the old one, and still no point of $Z$ is in all sets.

At the end we have the conditions $f_i(x) > d_i$ for $i = 1, \dots, k$, and no point of $Z$ satisfies all. And $f_i(z_j) > d_i$ for all $j \ne i$: the point $z_j$ was in the set number $i$ at the step $j$, and this set was at most as large as it is now.

There are at least five points $z_i$, so there are two, $z_i$ and $z_j$, whose middle $m$ is whole. It is in $Z$. The value $f_i(m)$ is the mean of $f_i(z_i) = d_i$ and $f_i(z_j) > d_i$, so it is larger than $d_i$. In the same way $f_j(m) > d_j$. For each other number $l$, both values of $f_l$ are larger than $d_l$, and so is their mean. So $m$ satisfies all conditions. But no point of $Z$ does.
:::

:::law Four at a time for whole points
Let finitely many convex sets be given in the plane, at least four. If any four of them share a whole point, then all of them do.
:::

In a space of $d$ dimensions the same proof gives $2^d$ in place of four, because there are $2^d$ ways to be even or odd. Jean-Paul Doignon published this in 1973. So a plan with ten whole numbers may need up to $1024$ demands to show that it is impossible. For ten numbers of any kind it is eleven.

:::try many2
Show that $2^d$ cannot be replaced by a smaller number.
+++ A hint
The square of side $1$ had four corners.
+++ Ours
Take the $2^d$ points whose coordinates are all $0$ or $1$, and for each of them the set of all mixes of the *others*. If one leaves out one of the sets, the rest share the point that was missing there. A point in all sets would be a whole point in the cube, so one of the corners. But a corner is not a mix of the other corners. For a mix to have the coordinate $0$ at some place, all points that are used must have $0$ there, and for the coordinate $1$ all must have $1$. So the only corner that could be used is the corner itself. So it is not in its own set.
:::

# Four problems
@ What are the points here, and how many at a time?

:::try boxes
**Boxes.** On a table lie sheets of paper of different sizes, all with their sides parallel to the sides of the table. Any two of them overlap or touch. Can one always drive a nail through all of them? How many at a time must one test in space, for boxes?
+++ A hint
Which $x$ belong to a sheet? Which $y$?
+++ Ours
Yes, and two at a time are enough, in the plane and in space. A sheet consists of all points $(x, y)$ with $x$ in one interval and $y$ in another, and the two conditions have nothing to do with each other. If two sheets share a point, their $x$-intervals share a number, and so do their $y$-intervals. So by the day at the museum there is a number $x$ in all $x$-intervals and a number $y$ in all $y$-intervals. The nail goes through $(x, y)$. For boxes in space there is a third interval, and nothing changes.

Three at a time is what general convex sets need. Special ones may need less.
:::

:::try cookies
**A cookie cutter.** A convex shape has been cut out of tin. It may be pushed over the table, but not turned. If one can cover any three of the crumbs with it, can one cover all? And what if one would like to place the shape so that it lies *inside* of each of many given convex frames?
+++ A hint
A place for the shape is a point: where one marked point of it lies. Which places suit a crumb?
+++ Another hint
Let $x$ be the place, so the shape is the set of all $x + v$ with $v$ in $K$. When is $s$ in it?
+++ Ours
Yes. Let $K$ be the shape when its marked point is at $0$. At the place $x$ it covers the crumb $s$ exactly if $s - x$ is in $K$. So the places that suit $s$ are the points $s - v$ with $v$ in $K$. That is the shape itself, turned by half a turn and moved to $s$, and it is convex. So three crumbs at a time are enough. For the coin half a turn makes no difference, and so we did not notice it.

For a frame $C$ the places $x$ that suit it are those with $x + v$ in $C$ for all $v$ in $K$. If $x$ and $y$ are two of these, then so is each point between, since $C$ is convex. So here too three frames at a time are enough. It is what we did with the little discs. Here $K$ need not even be convex.
:::

:::try ropes
**Ropes.** Many ropes are tied to a ring, and somebody pulls at each. The ring does not move. Show that one can let go of all ropes but three or fewer, and the ring can still be held at rest if the remaining ones pull in the same directions, with suitable strengths that are not all zero. And in space?
+++ A hint
The forces $v_1, \dots, v_n$ have the sum $0$. Divide by $n$.
+++ Ours
$0 = \frac1n v_1 + \dots + \frac1n v_n$ is a mix of the forces. A mix of many points in the plane is a mix of at most three of them. So $0 = t_iv_i + t_jv_j + t_kv_k$ with weights that have the sum $1$. If these ropes pull with the forces $t_iv_i$, $t_jv_j$ and $t_kv_k$, the ring stays at rest. In space at most four are needed.

So the ring is held by a few ropes for the same reason as the coin by a few crumbs. Think of the coin again: from its centre, the crumbs that hold it pull in all directions so evenly that it cannot get away.
:::

:::try sheep
**Sheep and goats.** Red and blue points are given in the plane, finitely many, and at least four in all. For any four of them there is a straight line that has the red ones among them strictly on one side and the blue ones strictly on the other. Show that one line separates all the red points from all the blue ones. Why are three at a time not enough?
+++ A hint
Describe the line and its two sides by an inequality. How many numbers does it need?
+++ Another hint
Say that a triple $(u, v, w)$ is good for a red point $(x, y)$ if $ux + vy + w > 0$, and good for a blue one if $ux + vy + w < 0$.
+++ Ours
For a given point the triples $(u, v, w)$ that are good for it form a half-space without its border. This is convex. If a line separates four points, then with the right sign it gives a triple that is good for all four. So any four of the half-spaces share a point. In a space of three dimensions this is enough, so all share a point, and there is a triple that is good for all.

If there are red and blue points, $u$ and $v$ are not both $0$, for otherwise $w$ would have to be positive and negative. So $ux + vy + w = 0$ is a line, and it separates. If all points have one colour, any line will do that has all of them on one side.

Three are not enough: colour the corners of a square, and opposite corners alike. Any three of them can be separated, but not all four.
:::

The last one is older than Helly's theorem. Paul Kirchberger proved it in his dissertation of 1902, for the purpose of finding best approximations, as we did with the gates. The sheep and the goats came later.

## Still open

**Three out of four.** Let finitely many convex sets lie in the plane, and suppose only that *among any four of them there are three that share a point*. Then in general there is no common point. But a few nails are enough to go through all sets, at least one through each. How many? Hugo Hadwiger and Hans Debrunner asked questions of this kind in 1957. In 2001 it was shown that $13$ nails always do, and in 2020 Daniel McGinnis lowered this to $9$. There are examples that need $3$. Nobody knows the right number.

**More camps.** Four points of the plane can be divided into two camps that meet. Seven points can always be divided into three camps that all share a point, and ten points into four. Helge Tverberg proved this in 1966, for any number of camps and in every dimension. In how many ways? For ten points there are arrangements with exactly $36$ ways to divide them into four camps, and it is conjectured that there are never fewer. This has not been proved.

:::answer 3
**When must many sets share a point?** Answer for the last time. A good answer says what the sets have to be like, how many must be tested at a time and where this number comes from, and what one can show if there is no common point.
:::

:::ours
**Our answer.** Sets of any kind owe us nothing. But if they are convex, and finitely many, then it is enough that small groups of them share a point: two on a line, three in the plane, and one more for each new dimension.

The number comes from counting unknowns. As soon as there is one point more than that, the points are bound together by a relation, and it divides them into two camps that meet. The place where they meet belongs to every set. From there one gets to a thousand sets by making one out of two.

If there is no common point, the same few sets are to blame, and they can be shown. The smallest coin that touches all sets is held by at most three of them. Each stands behind a wall, and with the right weights the three walls add up to a contradiction. So on both sides there is something small to show, a point or three walls.

The word "point" was the widest door. A moment, a place for a coin, a straight line, the best place in a gallery, a proposal, a line between sheep and goats: whenever a few numbers describe what we look for, and every condition on them is convex, a few conditions at a time decide.

Where the shape closes into a circle, no number is enough. If there are infinitely many sets, this is no longer enough. If they are closed and bounded, it is. And where only whole points count, parity takes the place of dimension, and three becomes four.
:::

:::found
- A moment for all at the museum, found from one pair
- Four points that always fall into two camps, and out of this a theorem about a thousand sets
- The smallest coin, held by two or three crumbs, with weights that prove it
- One coin for all cases, and a ball for all dimensions
- Three walls: a proof that there is nothing to find
- Straight tracks through gates, and the best line for measured points
- A gallery that can be seen from one place
- A middle of a crowd, and why a vote may never come to rest
- Whole points, where four are needed instead of three
:::
