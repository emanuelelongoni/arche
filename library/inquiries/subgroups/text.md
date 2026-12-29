title: In between
question: What lies between doing nothing and doing everything?
design: subgroups
needs: shuffles of a few things, remainders, points with whole coordinates; limits only in the seventh chapter
colour: #355e0f
form: chapters

# A painted square
@ Which movements does a picture forgive?

A square tile can be picked up and laid down again in eight ways. It can be left alone, turned by a quarter, by a half or by three quarters, and it can be turned over about four axes: the upright one, the level one and the two diagonals. As long as the tile is blank, nobody notices any of it.

Now cut the square along these four axes into eight triangles, and paint some of them.

:::piece paint
:::

*Press the triangles.* The piece says which of the eight movements still go unnoticed. Collect as many different answers as you can. Some answers never come. You will find no picture that forgives exactly three movements, and none that forgives exactly six.

:::answer 0
A first answer, however rough. **What lies between doing nothing and doing everything?** What do the sets of movements that you found have in common?
:::

## What is forgiven

If a picture forgives two movements, it forgives the first followed by the second. If it forgives a movement, it forgives the way back. And it always forgives leaving the tile alone. A set of movements with these three properties is called a *subgroup* of the group of all eight.

:::law What is kept is a subgroup
Let a group move things, and let some picture be drawn on them. The movements that leave the picture as it is form a subgroup.
:::

The other way round is less clear. Take any subgroup of the eight movements. Is there a picture that forgives exactly these?

:::try exactly
Yes. Give a recipe that finds the picture for any subgroup $H$ of the eight movements, with a single colour.
+++ A hint
Paint one triangle. Which others must then be painted?
+++ Another hint
Given two of the eight triangles, how many of the movements carry the first to the second?
+++ Ours
Choose a triangle $T$. Paint $T$ and all triangles to which movements in $H$ carry it. The movements in $H$ keep this picture. For if $T$ is carried by $h$ to a painted place, then $g$ in $H$ carries that place to the one to which $gh$ carries $T$, and $gh$ is in $H$. Different painted places stay different, so none is lost.

Now let $g$ be any movement that keeps the picture. It carries $T$ to a painted triangle, so to a place to which some $h$ in $H$ carries $T$ as well. But for any two of the triangles there is exactly *one* movement of the tile that carries the first to the second. So $g = h$, and $g$ is in $H$.
:::

So by painting triangles one finds all subgroups. There are ten. One of them has one movement, five have two, three have four, and one has all eight.

Why never three, or six? Paint a tile and lay it down in all eight ways. If the picture forgives $h$ movements, then each look of the tile comes $h$ times, by the same step that carries one look to the other. So $h$ times the number of looks is $8$.

:::law Size times looks
Let a finite group with $n$ elements move a picture, let $h$ of them leave it unchanged, and let the group make $\ell$ different pictures of it. Then $h \cdot \ell = n$.
:::

*Proof.* Let $g$ carry the picture $P$ to $P'$. The movements that carry $P$ to $P'$ are exactly the $gk$, where $k$ keeps $P$. For $k = g^{-1}g'$ keeps $P$ if and only if $g'$ carries $P$ to $P'$ as well. So for each of the $\ell$ looks there are $h$ movements. $\square$

Now the list of ten can be checked. Each subgroup of the eight movements is what some painting forgives, so its size divides $8$. A subgroup with two elements consists of $1$ and a movement that is its own way back: the half turn or one of the four mirrors. That makes five. Let a subgroup have four elements. If it contains a quarter turn, it consists of the four turns. If not, at least two of its elements are mirrors. Two different mirrors, one after the other, give a turn, and here it can only be the half turn. So their axes are perpendicular, and there are only these two. The subgroup consists of $1$, the half turn and two mirrors with perpendicular axes. That makes three with four elements.

The same can be said without a picture. Let $H$ be a subgroup of any group. For each $g$ in the group take the *shifted copy* $gH$ of all $gh$ with $h$ in $H$. Two such copies are equal or have no element in common: if $z$ lies in $xH$ and in $yH$, then $xH = zH = yH$. Each copy has as many elements as $H$. So *in a finite group the size of a subgroup divides the size of the group*. The number of different copies is called the *index* of $H$. If a picture forgives exactly the movements in $H$, the copies belong to the looks of the picture, one to each. The larger the subgroup, the smaller its index.

## Coarser pictures

:::try corners
Now paint only the four corners of the tile, with as many colours as you like, and nothing else. Which of the ten subgroups can still be obtained exactly?
+++ A hint
If a picture forgives the quarter turn, what do you know about the four colours?
+++ Another hint
If it forgives the half turn, then opposite corners have the same colour. Which other movements are forgiven then?
+++ Ours
Seven. If the quarter turn is forgiven, all four corners have the same colour, and everything is forgiven. So the four turns alone cannot be obtained. If the half turn is forgiven, opposite corners have the same colour, and then turning over about a diagonal is forgiven too. So the half turn alone cannot be obtained. If turning over about the upright *and* about the level axis is forgiven, again all corners have the same colour.

The other seven are possible. Four different colours forgive only to do nothing. For an axis parallel to the sides, give the two corners on one side of the axis different colours, and each of the other two corners the colour of its mirror image. For a diagonal, give its two ends different colours, and the two other corners a third one. Two colours, with opposite corners alike, forgive the half turn and both diagonals. One colour forgives everything.
:::

So it depends on what one paints. A picture on the corners cannot tell the four turns from all eight movements. Whoever forgives a quarter turn there must forgive a mirror too.

# What pictures can keep
@ Is there a picture for every group of shuffles?

The four corners fail to single out the four turns. But draw an arrow along each side of the tile, round and round. The turns keep these arrows, and turning over reverses them. *Arrows see more than colours.*

A colour is a statement about one corner. An arrow is a statement about two corners, in their order. One can go on to statements about three things in order, or four. Let us call a set of rows of $k$ things a *rule of length $k$*. A shuffle keeps the rule if it carries every row in the set to a row in the set.

:::try longrule
Let $H$ be a group of shuffles of $n$ things. Find a rule of length $n$ that is kept by exactly the shuffles in $H$.
+++ A hint
Use the idea of the triangles once more. What plays the part of the triangle that is carried to every place by one movement only?
+++ Ours
Take the row $(1, 2, \dots, n)$ of all things, and all rows into which $H$ carries it. The shuffles in $H$ keep this rule. A shuffle $g$ that keeps it carries $(1, 2, \dots, n)$ to a row into which some $h$ in $H$ carries it too. Then $g$ and $h$ do the same with each of the $n$ things, so $g = h$.
:::

With rules that long one can say everything. How short may they be? Sometimes one has to look at almost all things at once.

An *even* shuffle is one that can be made from an even number of exchanges of two things. The others are called *odd*. No shuffle can be made from an even and also from an odd number of exchanges. For count the pairs of things that stand in the wrong order. If two neighbours are exchanged, this number changes by one. An exchange of two things at the distance $d$ can be made from $2d - 1$ exchanges of neighbours, so it changes the number by an odd amount. So an even number of exchanges leads to an even number of wrong pairs, and an odd number to an odd one.

The even shuffles form a subgroup. For $n \ge 2$ they are half of all, because one more exchange, always the same, pairs the even shuffles with the odd ones.

:::try evenrules
Show that nobody can recognise the even shuffles by looking at few things at a time: a rule of length at most $n - 2$ that is kept by all even shuffles of $n$ things is kept by *all* shuffles.
+++ A hint
Let $s$ be an odd shuffle, and take one row of the rule. At least two things do not occur in this row.
+++ Ours
Let $s$ be any odd shuffle and take a row of the rule. It has at most $n - 2$ entries, so there are two things $u$ and $v$ that do not occur in it. First exchange $u$ and $v$, then do $s$. This is an even shuffle, so it carries the row to a row of the rule. But the exchange does nothing to the row. So $s$ alone carries it to the same place. This holds for every row of the rule. So $s$ keeps the rule.
:::

:::law Even shuffles are hard to see
For $n \ge 3$ the group of even shuffles of $n$ things is given by a rule of length $n - 1$, and by no rules of smaller length, however many one uses together.
:::

*Proof.* The second half is the task. (Several rules, all of them of length at most $n - 2$ and kept by all even shuffles, are each kept by everything.) For the first half take the row $(1, 2, \dots, n - 1)$ and all rows into which even shuffles carry it. If $g$ carries it to a row into which an even $h$ carries it, then $g$ and $h$ agree on $n - 1$ things, and so on the last one too. $\square$

The famous puzzle with fifteen sliding pieces shows this. Colour its sixteen places like a chessboard. Each move exchanges the hole with a piece, and the hole goes to a place of the other colour. If the hole is at its old place again, the number of moves was even, and so the pieces have made an even shuffle. So nobody can exchange two pieces and leave all the others where they were. But every even shuffle of the fifteen pieces can be reached. Johnson and Story [showed this in 1879](https://en.wikipedia.org/wiki/15_puzzle). So any thirteen pieces can be brought to any thirteen of the fifteen places, in any order. Only the last two show whether the whole is possible.

## A net for every group

Now let us not take a group of shuffles that is given, but any finite group at all. Is there a figure of points and lines that has just this symmetry? Dénes Kőnig asked it in 1936, and Robert Frucht [answered it in 1939](https://en.wikipedia.org/wiki/Frucht%27s_theorem): there is.

One begins with arrows in several colours. The points are the elements of the group $G$. Choose elements $s_1, \dots, s_k$ from which all others can be formed by products and inverses. From each $x$ draw an arrow of the first colour to $xs_1$, one of the second colour to $xs_2$, and so on.

:::piece net
:::

*Decide where the point $1$ shall go.* The arrows then leave no choice for any other point. The net here belongs to the six shuffles of three cards. One of the two colours runs round, the other goes to and fro.

:::try arrows
Show that the shuffles of the points that keep all arrows and their colours are exactly the maps $x \mapsto gx$, one for each $g$ in $G$.
+++ A hint
Such a map $f$ satisfies $f(xs_i) = f(x)s_i$. Put $g = f(1)$.
+++ Ours
The map $x \mapsto gx$ carries the arrow from $x$ to $xs_i$ to the arrow from $gx$ to $gxs_i$, of the same colour.

Let $f$ keep the arrows, and let $g = f(1)$. If $f(x) = gx$ for some $x$, then $f(xs_i) = f(x)s_i = gxs_i$. Also $f(xs_i^{-1}) = gxs_i^{-1}$, because $f(xs_i^{-1})s_i = f(x) = gx$. So from the point $1$ the statement $f(x) = gx$ spreads along all arrows, forwards and backwards. Every element can be reached in this way.
:::

:::try colourless
Now do without colours and without arrows. Replace each coloured arrow by a small figure of plain points and lines, so that nothing is lost.
+++ A hint
Put two new points on each line. What can one attach to them so that the direction and the colour can be read off?
+++ Another hint
Tails of different lengths. And make sure that nobody can mistake a new point for an old one. How many lines meet in an old point?
+++ Ours
If $G$ has only one element, a single point is enough. So let $G$ have more. We may assume that no $s_i$ is $1$, and that there are at least two colours. (If need be, use the same $s$ for two colours.) Replace the arrow of the colour $i$ from $x$ to $y$ by the path $x, u, v, y$ with two new points. Attach to $u$ a tail of $2i - 1$ further points in a row, and to $v$ a tail of $2i$ points.

At an old point meet two lines for each colour, so at least four. At $u$ and $v$ meet three, on the tails two or one. So a symmetry of the new net carries old points to old points and little figures to little figures. The lengths of the two tails tell the colour, and which of them is the shorter tells the direction. So on the old points the symmetry keeps the coloured arrows, and is $x \mapsto gx$ for some $g$.

Conversely, each map $x \mapsto gx$ carries every arrow to an arrow of the same colour. So it can be continued to the little figures: the figure of the one arrow goes to the figure of the other, each point to the point with the same place in it. There is no other way to continue it, because no two figures between the same two old points have the same colour and the same direction. So there are exactly as many symmetries as elements in $G$, and they multiply in the same way.
:::

So a subgroup is what a picture keeps, and each finite group is what some net keeps.

# The staircase
@ How does one know what a few moves can reach?

Six cards lie in a row. Two moves are allowed.

*Move $a$:* the first five cards go round. The first goes to the second place, and so on, and the fifth to the first.

*Move $b$:* three pairs change places at the same time: the first and the sixth card, the second and the third, the fourth and the fifth.

:::piece sift
:::

*Try to bring the cards into the order that is asked for.* First by hand. Then let the staircase do it: it puts the right card into the first place, then the right one into the second, and so on. On the way it may move the cards that already stand right, but at the end of each step they stand right again.

The six cards have $720$ orders. How many of them can be reached with $a$ and $b$? One could write them all down. With $52$ cards one could not. But there is a way to know the number, and to decide for each order whether it can be reached, without a list.

## Step by step

All that can be reached forms a subgroup $G$ of the group of all shuffles. Inside it lie those elements that keep the first card where it is. Inside these, those that keep the first two, and so on:
$$G = G_0 \supseteq G_1 \supseteq G_2 \supseteq \dots \supseteq G_n = \{1\} .$$

To know $G$ it is enough to know for each step $i$ which places the card $i$ can reach by elements of $G_{i-1}$, and *one* chosen element of $G_{i-1}$ for each of these places. It carries the card $i$ from its own place to that place. Its inverse brings the card back. Let $m_i$ be the number of these places, with its own counted. For its own place we choose $1$.

:::law The staircase
An order can be reached if and only if one can put the cards right one after the other: the first by the inverse of one of the $m_1$ chosen elements, then the second by the inverse of one of the $m_2$, and so on. The number of orders that can be reached is $m_1m_2 \cdots m_n$.
:::

:::try staircase
Prove it.
+++ A hint
Let $g$ be in $G$ and let it carry the first card to the place $p$. Let $t$ be the chosen element that does the same. What does $t^{-1}g$ do with the first card?
+++ Ours
Let $g$ be in $G$. It carries card $1$ to some place, and a chosen $t_1$ in $G$ carries it to the same place. So $t_1^{-1}g$ keeps card $1$, and it lies in $G_1$. It carries card $2$ to some place, a chosen $t_2$ in $G_1$ does the same, and $t_2^{-1}t_1^{-1}g$ lies in $G_2$. At the end nothing is left but $1$. So the inverses, first $t_1^{-1}$, then $t_2^{-1}$ and so on, have put all cards right, and $g = t_1t_2 \cdots t_n$.

In each step the choice was forced, for there is only one chosen element for each place that the card $i$ can reach. So each $g$ in $G$ is such a product in exactly one way. Conversely every such product is in $G$. So $G$ has $m_1m_2 \cdots m_n$ elements. If $g$ is not in $G$, the procedure must stop somewhere. If it ran to the end, $g$ would be a product of elements of $G$.
:::

For $52$ cards the staircase has at most $52 + 51 + \dots + 1 = 1378$ entries. The group can have more than $10^{67}$ elements. And still each question "can this be reached?" is answered in at most $52$ steps.

One thing is missing: how does one find elements that keep the first card, when only $a$ and $b$ are given?

:::try schreier
Let $G$ be generated by a finite set $S$ of shuffles. For every place $p$ that card $1$ can reach choose an element $t_p$ in $G$ that carries it there, with $t_1 = 1$. Show: the elements
$$t_{s(p)}^{-1}\,s\,t_p \qquad (s \text{ in } S)$$
keep card $1$ in its place, and every element of $G$ that does so is a product of these and their inverses.
+++ A hint
Write an element as $g = s_k \cdots s_2s_1$ and follow card $1$ through the places $1 = p_0, p_1, \dots, p_k = 1$.
+++ Another hint
Put $t_{p_i}t_{p_i}^{-1} = 1$ between $s_{i+1}$ and $s_i$.
+++ Ours
Card $1$ goes by $t_p$ to $p$, by $s$ to $s(p)$, and by the inverse of $t_{s(p)}$ back to $1$.

Now let $g = s_k \cdots s_2s_1$ keep card $1$, where each $s_i$ is in $S$ or the inverse of an element of $S$. Let $p_i$ be the place of card $1$ after $i$ moves. So $p_0 = p_k = 1$. Then
$$g = \bigl(t_{p_k}^{-1}s_kt_{p_{k-1}}\bigr) \cdots \bigl(t_{p_2}^{-1}s_2t_{p_1}\bigr)\bigl(t_{p_1}^{-1}s_1t_{p_0}\bigr),$$
because the $t$ in the middle cancel and the two at the ends are $1$. If $s_i$ is in $S$, the bracket has the form of the task. If $s_i = s^{-1}$ and it carries $p$ to $q$, then the bracket $t_q^{-1}s^{-1}t_p$ is the inverse of $t_p^{-1}st_q$, and $s$ carries $q$ to $p$.
:::

So from generators of $G$ one gets generators of $G_1$, from these generators of $G_2$, and so on. Otto Schreier had the idea in the twenties, and Charles Sims made [an algorithm](A:grp.permutation-groups.schreier-sims) of it in 1970. One has to take care that the lists do not grow: what the lower steps can already do is thrown away. With this the computer handles groups whose elements nobody could ever list.

## Six, five, four

For the six cards a computer has followed the moves and found steps of the heights $6, 5, 4, 1, 1, 1$. So $120$ orders can be reached, one in six. The next task proves it. And one sees something strange. Any three cards can be brought to the first three places, in any order. After that *everything is decided*.

:::try fractions
Give the six places the names $0, 1, 2, 3, 4$ and $\infty$, and calculate with remainders on division by $5$. Then $a$ is the map $x \mapsto x + 1$, with $\infty \mapsto \infty$. Show that $b$ is the map $x \mapsto \frac2x$, with $0 \mapsto \infty$ and $\infty \mapsto 0$. Use this to explain why an element that keeps three places keeps all. Then show that there are exactly $120$ elements.
+++ A hint
Modulo $5$ one has $\frac21 = 2$ and $\frac23 = 4$. What form have all maps that one gets from $x + 1$ and $\frac2x$ by doing them one after the other?
+++ Another hint
They are fractions $\frac{px + q}{rx + s}$. How many solutions can $\frac{px + q}{rx + s} = x$ have? For the number of elements, look for one that keeps $0$ and $\infty$ and doubles all the others.
+++ Ours
$\frac21 = 2$, $\frac22 = 1$, $\frac23 = 4$ because $3 \cdot 4 = 12$ leaves $2$, and $\frac24 = 3$ because $4 \cdot 3 = 12$. So $b$ exchanges $0$ with $\infty$, $1$ with $2$ and $3$ with $4$. These are the first and the sixth place, the second and the third, the fourth and the fifth.

If one puts such maps into one another, one gets maps $x \mapsto \frac{px + q}{rx + s}$ with $ps - qr \neq 0$. A number $x$ with $rx + s = 0$ goes to $\infty$, and $\infty$ goes to $\frac pr$, or to $\infty$ if $r = 0$.

*Suppose such a map keeps three places.* If $\infty$ is one of them, then $r = 0$, and the map is $x \mapsto \frac psx + \frac qs$. It keeps two of the numbers, so $\bigl(\frac ps - 1\bigr)x + \frac qs = 0$ has two solutions. Then $\frac ps = 1$ and $\frac qs = 0$, and the map keeps everything. If $\infty$ is not kept, then $r \neq 0$. A number $x$ that is kept satisfies $rx^2 + (s - p)x - q = 0$. This is an equation of the second degree modulo the prime $5$, and it has at most two solutions. So three places cannot be kept.

*There are at most $6 \cdot 5 \cdot 4$ elements*, because an element is determined by the places to which it carries three chosen ones.

*All of these occur.* With $a$ and $b$ the place $\infty$ can be carried to all six places. The moves $a, a^2, \dots$ keep $\infty$ and carry $0$ to all five numbers. Now do $b, a, b, a, a, a, b, a$, one after the other. From $x$ one gets $\frac2x$, $\frac{x + 2}x$, $\frac{2x}{x + 2}$, then after three times $a$ the fraction $\frac{5x + 6}{x + 2} = \frac1{x + 2}$, then $2x + 4$, and at last $2x$. This keeps $\infty$ and $0$ and carries $1$ to $2, 4, 3$ and back to $1$ when it is repeated. So a staircase that begins with the cards at $\infty$, $0$ and $1$ has the heights $6$, $5$ and $4$.
:::

So the two moves give all fractions of this kind modulo $5$, and there are $120$. One can take any prime number $p$ in place of $5$, with $p + 1$ cards and *all* maps $x \mapsto \frac{cx + d}{ex + f}$ modulo $p$ with $cf - de \neq 0$. Again [three places decide](A:grp.linear.projective-line-triples-uniquely-related), and they can be carried to any three. So this group has $(p + 1)p(p - 1)$ elements. But the two maps $x + 1$ and $\frac2x$ alone do not always give all of it. For $p = 3$ they give only $12$ of the $24$ elements, and for $p = 2$ the second one makes no sense.

:::answer 1
**What lies between doing nothing and doing everything?** Has your answer changed? You have now seen subgroups as what is kept, and as what a few moves can reach. Which of the two tells you more?
:::

# In the grid
@ How many ways are there to choose every twelfth point?

Take all points of the plane with whole coordinates. One can add them, like arrows. Choose two arrows and mark all points that one reaches with them, going forwards and backwards.

:::piece grid
:::

*Pull the heads of the arrows.* The marked points form a subgroup of the grid. Put two points of the grid into the same class if their difference is marked. The marked points are one class, and the other classes are shifted copies of it. If the arrows do not lie on one line, there are finitely many classes, say $n$. Then we say that *one point in $n$ is marked*. Watch the number $n$, and the area of the shaded field.

Choosing other arrows, one can often mark the same points. So how many *different* subgroups are there in which one point of $n$ is marked?

:::try twocolours
For $n = 2$: in how many ways can one mark every second point, so that the marked points form a subgroup? Think of a floor of square tiles in two colours.
+++ A hint
The arrows $(2, 0)$ and $(0, 2)$ must be marked. Why?
+++ Ours
There are two classes: the marked points and the others. So twice any point is marked. All depends on the points $(1, 0)$, $(0, 1)$ and $(1, 1)$. Not all are marked, and if two of them are, so is the third. As the sum of two unmarked points is marked, exactly one of the three is marked. So there are three ways: stripes in rows, stripes in columns, and the chessboard.
:::

:::law Points by divisors
The number of subgroups of the grid in which exactly one point of $n$ is marked is the sum of the divisors of $n$.
:::

:::try divisors
Prove it. Look at the marked points on the lowest rows.
+++ A hint
Let $d$ be the smallest positive height of a marked point, and let $(a, 0)$ be the first marked point to the right of the origin on its own row.
+++ Another hint
In the row at the height $d$ there is exactly one marked point $(b, d)$ with $0 \le b < a$. Show that the box with the breadth $a$ and the height $d$ contains each class of points once.
+++ Ours
Let one point of $n$ be marked, for a subgroup $H$. So the points fall into $n$ classes. Among $(1, 0), (2, 0), (3, 0), \dots$ two belong to the same class, so there are marked points on the row through the origin. Let $(a, 0)$ be the first to the right. Likewise there are marked points at positive heights. Let $d$ be the smallest such height.

*The rows.* Every marked point has a height that is a multiple of $d$, for otherwise the remainder would be a smaller height. On the row at the height $d$ the marked points follow each other at the distance $a$. So there is exactly one, $(b, d)$, with $0 \le b < a$. The subgroup consists of all $i(a, 0) + j(b, d)$. So it is determined by $a$, $b$ and $d$.

*The box.* Take any point. Subtract a multiple of $(b, d)$ until its height is one of $0, 1, \dots, d - 1$, and then a multiple of $(a, 0)$ until the other coordinate is one of $0, \dots, a - 1$. In both steps there is exactly one choice. So each class has exactly one point in the box, and $n = ad$.

*Counting.* Conversely each choice of $a, d \ge 1$ with $ad = n$ and of $b$ from $0$ to $a - 1$ gives a subgroup, and different choices give different ones. For each divisor $a$ of $n$ there are $a$ choices of $b$. Together this is the sum of the divisors.
:::

So for every twelfth point there are $1 + 2 + 3 + 4 + 6 + 12 = 28$ ways.

*Why is $n$ the area of the field?* For the arrows $(a, 0)$ and $(b, d)$ the area is $ad$, and that is $n$. Let two other arrows mark the same points. Then each pair can be written with whole numbers in terms of the other. So each of the two areas is a whole multiple of the other, and they are equal.

*Two arrows are always enough*, however many one begins with, and also if all marked points lie on one line. The heights of the marked points are closed under addition and subtraction. So they are the multiples of one number $d \ge 0$, by the argument with the remainder. In the same way the marked points on the row through the origin are the multiples of one $(a, 0)$ with $a \ge 0$. Let $(b, d)$ be a marked point at the height $d$. From any marked point one can subtract a multiple of $(b, d)$ and come to the row through the origin. So $(a, 0)$ and $(b, d)$ reach all marked points. The subgroups of the grid are never more complicated than the grid.

## Wells

In a town with square blocks a well shall be dug at some of the crossings, so that from every crossing one has to walk at most one block to a well. No crossing should be near two wells, for wells are expensive.

:::try wells
Find such a plan, as a subgroup of the grid. Then do the same in space, for the points with three whole coordinates, and in $k$ dimensions.
+++ A hint
A well serves its own crossing and the four next to it. So one point in five should be marked.
+++ Another hint
Give the point $(x, y)$ the number $x + 2y$ modulo $5$, and dig where the number is $0$. Which numbers have the five crossings around a well?
+++ Ours
Dig at all $(x, y)$ for which $x + 2y$ is divisible by $5$. From a crossing with the number $r$ one step changes the number by $1, -1, 2$ or $-2$. So among the crossing and its four neighbours each remainder modulo $5$ occurs exactly once. In particular exactly one of the five has the number $0$. That is the well.

In $k$ dimensions take $x_1 + 2x_2 + 3x_3 + \dots + kx_k$ modulo $2k + 1$. The steps change it by $\pm1, \pm2, \dots, \pm k$, and together with $0$ these are all remainders modulo $2k + 1$, each once.
:::

If people are ready to walk two blocks, this still works in the plane: a well can serve $13$ crossings, and there is a plan. In three dimensions nobody found one. Solomon Golomb and Lloyd Welch supposed that from the third dimension on there is *no* such plan for two steps or more, and it stayed a conjecture for more than fifty years. In October 2026 Bocong Chen, Jing Huang and Gaojun Luo [published a proof](https://arxiv.org/abs/2610.34291). As far as we know it has not yet appeared in a journal.

:::try thirteen
Find the plan in the plane for two blocks: a subgroup in which one point of $13$ is marked, so that each crossing is at most two blocks from exactly one well.
+++ A hint
Try $x + cy$ modulo $13$, and look for a $c$ for which the thirteen steps of length at most two give all remainders.
+++ Ours
With $c = 5$ the steps of the length one give $\pm1, \pm5$. Those of the length two give $\pm2, \pm10$ and $\pm1 \pm 5$, that is $\pm6, \pm4$. As $10$ is $-3$, we have $0, \pm1, \pm2, \pm3, \pm4, \pm5, \pm6$: all thirteen remainders, each once. So dig where $x + 5y$ is divisible by $13$.
:::

# Can smaller ones fill it?
@ How many subgroups does it take to cover the whole?

Every element lies in some subgroup, for instance in the one that it generates itself. So a group that is not generated by a single element is the union of smaller subgroups. Here *smaller* means: not the whole group. How few will do?

:::try two
Show that a group is never the union of two of its subgroups, unless one of them is the whole group.
+++ A hint
Take $x$ in the first but not in the second, and $y$ in the second but not in the first. Where is $xy$?
+++ Ours
Suppose $H$ and $K$ together are everything, and neither is. Then there is an $x$ outside $K$, so it is in $H$, and a $y$ outside $H$, so it is in $K$. If $xy$ were in $H$, then $y = x^{-1}(xy)$ would be too. If it were in $K$, then $x = (xy)y^{-1}$ would be too. So $xy$ is in neither.
:::

Three can be enough. The tile gives an example. Leave it alone, turn it by a half, turn it over about the upright or the level axis: these four movements form a group, and it is the union of three subgroups with two elements each. Gaetano Scorza [found in 1926](https://arxiv.org/abs/1001.3984) that this is the only pattern. A group is the union of three smaller subgroups exactly if it can be mapped *onto* this group of four elements in such a way that products go to products. The four elements are then a coarse picture of the whole group. They need not be a part of it. Take the eight elements $\pm1, \pm i, \pm j, \pm k$ with $i^2 = j^2 = k^2 = ijk = -1$. The multiples of $i$, of $j$ and of $k$ by $\pm1$, each together with $\pm1$, are three subgroups that cover it. If one forgets the signs, four elements remain. But inside the eight there is no such group of four, because only $-1$ is its own inverse, apart from $1$.

:::piece lines
:::

*Press a point to mark the line through it.* The board is a clock in two directions: with $p$ hours to the right and $p$ hours up, one goes on from the edge on the opposite side. A line consists of all multiples of a point other than the origin. So the origin lies on every line. How many lines do you need to cover the board?

:::try smallestprime
Let the group have $n > 1$ elements, and let $p$ be the smallest prime that divides $n$. Show that at least $p + 1$ smaller subgroups are needed to cover it. Show that for the board with $p \cdot p$ points this number is enough.
+++ A hint
How large can a subgroup be if it is not everything? And which element lies in all of them?
+++ Ours
The size of a subgroup divides $n$. If it is not $n$, it is at most $\frac np$. Every subgroup contains $1$. So $k$ smaller subgroups contain together at most $1 + k\bigl(\frac np - 1\bigr)$ elements. For $k \le p$ this is at most $1 + n - p$, and that is less than $n$.

On the board each point other than the origin lies on exactly one line, and each line has $p - 1$ points beside the origin. So there are $\frac{p^2 - 1}{p - 1} = p + 1$ lines, and together they cover everything.
:::

Which numbers can occur as the *smallest* number of smaller subgroups that cover some group? The boards with $p = 2, 3, 5$ give $3$, $4$ and $6$. The twelve even shuffles of four cards give $5$. Among them are eight that send three cards round. They lie in four subgroups with three elements, and each of these four is needed, because no other smaller subgroup contains its elements. The remaining four even shuffles form a fifth subgroup. But $7$ cannot occur: there is no group for which seven smaller subgroups are enough and six are not. Martino Garonzi, Luise-Charlotte Kappe and Eric Swartz [found for all numbers up to $129$](https://arxiv.org/abs/1805.09047) whether they occur.

## Shifted copies

One can also cover with the shifted copies $xH$ of subgroups. (They are called cosets.) For the whole numbers these are the progressions: the even numbers and the odd numbers cover everything. With infinite groups there is a surprise. Finitely many copies of *thin* subgroups cannot do it, however cleverly they are shifted.

:::law Thin copies never fill
Let a group be the union of finitely many shifted copies $x_1H_1, \dots, x_kH_k$ of subgroups. Then at least one of the subgroups has finite index: finitely many of its own copies fill the group.
:::

Bernhard Neumann proved this in 1954.

:::try neumann
Prove it by counting how many *different* subgroups occur in the list.
+++ A hint
If only one subgroup occurs, there is nothing to do. Otherwise choose one of them, $H$. If its copies in the list do not fill the group, some copy $yH$ is missing. Who covers it?
+++ Another hint
If $yH$ is covered by certain copies of other subgroups, how can one cover $xH$ for any other $x$?
+++ Ours
If only one subgroup occurs, finitely many of its copies fill the group, and it has finite index.

Let several occur, and let $H$ be one of them. If the copies of $H$ in the list fill the group, we are done. If not, some copy $yH$ is not in the list. Different copies of $H$ have no element in common. So $yH$ is covered by the copies of the *other* subgroups in the list. Multiply by $xy^{-1}$ from the left: $xH$ is covered by finitely many copies of the other subgroups as well, because $xy^{-1}$ carries a copy $zK$ to the copy $xy^{-1}zK$. Do this with each of the finitely many copies of $H$ in the list. So the group is filled by finitely many copies of the other subgroups. There is one subgroup less in the new list. Go on until a subgroup of finite index is found or only one is left.
:::

:::try plane
Show with this law: finitely many straight lines do not cover the plane, and one can place a point in space so that it lies on none of a given finite number of planes. Can countably many lines cover the plane?
+++ A hint
A line through the origin is a subgroup of the plane, if points are added like arrows. What is any other line?
+++ Ours
A line is a shifted copy of the line through the origin with the same direction. That line is a subgroup, and infinitely many shifted copies are needed to fill the plane. So by the law finitely many lines, in whatever directions, do not cover it. The same works for planes in space.

Countably many are not enough either, but the law does not say so. Take a line in a direction that does not occur in the list. (There are uncountably many directions.) Each line of the list meets it in at most one point. So only countably many of its points are covered, and it has more.
:::

# Almost closed
@ What if a set only nearly has the property?

A subgroup is closed: products of its elements are again in it. Suppose a set is only nearly closed. Write $AA$ for the set of all products $xy$ with $x$ and $y$ in $A$. For a finite subgroup, $AA = A$. For a few elements that are chosen at random from a large group, $AA$ is usually much larger than $A$. What if it is only a little larger?

This asks how much the set *grows*, and not whether the products lie in $A$ itself. The odd hours of a clock with $12$ hours have only six sums, as many as there are odd hours. But all these sums are even. The odd hours are a shifted copy of a subgroup.

:::piece sums
:::

*Choose some hours of the clock.* The piece adds each to each and counts. For most choices the sums are many. Look for sets with *few* sums, compared with the number of chosen hours. What do they look like?

:::try integers
On an infinite line there is no finite subgroup but $\{0\}$. Show that $k \ge 1$ different whole numbers always have at least $2k - 1$ different sums $x + y$ (where $x = y$ is allowed), and that this can happen.
+++ A hint
Write the numbers in order, $x_1 < x_2 < \dots < x_k$, and find a long rising row of sums.
+++ Ours
$$x_1 + x_1 < x_1 + x_2 < x_2 + x_2 < x_2 + x_3 < \dots < x_k + x_k .$$
These are $2k - 1$ sums. The numbers $1, 2, \dots, k$ have the sums $2, 3, \dots, 2k$, exactly as many.
:::

So a large set of whole numbers has at least almost twice as many sums as elements, and often far more. If in some group a set grows by less than one half, there must be a subgroup behind it.

:::law Less than one half more
Let $A$ be a finite non-empty set in a group, and suppose that $AA$ has less than $\frac32$ times as many elements as $A$. Then the elements $x^{-1}y$ with $x$ and $y$ in $A$ form a subgroup $H$. The set $A$ lies in a shifted copy of $H$ and is more than half of it, and $AA$ has exactly as many elements as $H$.
:::

:::try half
Prove it. Let $|A|$ be the number of elements of $A$.
+++ A hint
Let $x$ and $y$ be in $A$. Then $xA$ and $yA$ both lie in $AA$. How many elements have they at least in common?
+++ Another hint
Show first that $x^{-1}y$ can be written in more than $\frac{|A|}2$ ways as $cd^{-1}$ with $c, d$ in $A$. Then take two such elements $u$ and $v$ and show that $u^{-1}v$ is again of this kind.
+++ Ours
*Many ways.* $xA$ and $yA$ have $|A|$ elements each and lie in $AA$, which has less than $\frac32|A|$. So they have more than $\frac12|A|$ elements in common. Each of these is $xc = yd$, and gives $x^{-1}y = cd^{-1}$. So every element $u = x^{-1}y$ has more than $\frac12|A|$ forms $cd^{-1}$, that is, more than half of the elements $d$ of $A$ have $ud$ in $A$ again. In particular every $x^{-1}y$ is some $cd^{-1}$. If one compares $Ax$ and $Ay$ instead, one sees in the same way that every $xy^{-1}$ is some $c^{-1}d$. So the set $H$ of all $x^{-1}y$ is also the set of all $xy^{-1}$.

*A subgroup.* Let $u$ and $v$ be in $H$. For more than half of the $d$ in $A$ the element $ud$ is in $A$, and for more than half of them $vd$ is. So there is a $d$ for which both are in $A$. Then $(ud)(vd)^{-1} = uv^{-1}$ is in $H$. And $1$ is in $H$. So $H$ is a subgroup.

*The sizes.* Fix $x$ in $A$. For each $y$ in $A$ the element $x^{-1}y$ is in $H$, so $A$ lies in $xH$, and likewise in $Hx$. There are $|A|^2$ pairs $(c, d)$, and each element of $H$ uses more than $\frac12|A|$ of them. So $H$ has fewer than $2|A|$ elements.

*The products.* $x^{-1}A$ and $Ax^{-1}$ are both more than half of $H$. If $h$ is in $H$, then the elements $c^{-1}h$ with $c$ in $x^{-1}A$ and the elements of $Ax^{-1}$ are together more than $H$ has. So some element lies in both, and $h$ is a product. So $x^{-1}AAx^{-1} = H$, and $AA$ has as many elements as $H$.
:::

The number $\frac32$ cannot be improved. The set $\{0, 1\}$ on a long clock has the three sums $0, 1, 2$, and it is not more than half of any copy of a subgroup.

What if one allows more, say $|AA| \le 10\,|A|$? Then there are other examples, like progressions, and boxes in several dimensions. For one family of groups the answer is again only about subgroups. Take the clocks with two hours in many directions, where one adds rows of zeros and ones modulo $2$. Katalin Marton supposed that a non-empty set with $|A + A| \le K\,|A|$ is covered by at most $CK^c$ copies of a subgroup that is not larger than $A$, with two numbers $C$ and $c$ that are the same for all sets and all numbers of directions. Timothy Gowers, Ben Green, Freddie Manners and Terence Tao [proved it in 2023](https://arxiv.org/abs/2311.05762), with $2K^{12}$ copies. It [appeared in 2025](https://annals.math.princeton.edu/2025/201-2/p05).

So the number of sums can reveal a subgroup that one does not see in the set itself.

:::answer 2
**What lies between doing nothing and doing everything?** The question has changed its meaning: sets that are not subgroups, but nearly. What do you now think is the reason that there is so little in between?
:::

# Without a bottom
@ What is different when the group is infinite?

In a finite group every ladder of subgroups ends. In infinite groups it need not, neither upwards nor downwards.

## On the line

Take two lengths, say a step of $1$ and a step of $\alpha$. Walk with these steps, forwards and backwards. Which points of the line can you reach?

:::piece steps
:::

*Change the second step.* The marks show what can be reached with at most a certain number of steps of each kind. For some lengths the marks stay apart. For others they come nearer and nearer to each other, as one allows more steps.

:::law Grid or dust
A subgroup of the line, with addition, that contains more than $0$ either consists of the multiples of one length, or has elements in every interval of positive length, however short.
:::

:::try dust
Prove it. And say which of the two one gets with the steps $1$ and $\alpha$.
+++ A hint
Is there a smallest positive element?
+++ Another hint
If there is none, there are arbitrarily small ones. Walk with one of these.
+++ Ours
If $x$ is in the subgroup $H$, so is $-x$. So there are positive elements.

*Suppose there is a smallest positive element $d$.* Take any $x$ in $H$. Subtract the largest multiple $kd$ that is not above $x$. The rest $x - kd$ is in $H$, at least $0$ and smaller than $d$. So it is $0$, and $x$ is a multiple of $d$.

*Suppose there is none.* Then below every positive element there is a smaller one. We need elements below every bound. Let $c$ be the largest number that lies below or at all positive elements. If $c$ were positive, it would not belong to $H$, as there is no smallest element. So there would be infinitely many elements of $H$ just above $c$, two of them at a distance less than $c$. The distance is a positive element of $H$ smaller than $c$, a contradiction. So $c = 0$. Now let an interval of the length $\varepsilon > 0$ be given, anywhere on the line. Choose an element $x$ of $H$ with $0 < x < \varepsilon$ and walk with the step $x$. The multiples of $x$ are all in $H$, and they cannot jump over the interval.

*The steps $1$ and $\alpha$.* If all are multiples of $d$, then $1 = md$ and $\alpha = kd$ with whole numbers $m$ and $k$, so $\alpha = \frac km$ is a fraction. Conversely, if $\alpha = \frac km$, then all reachable points are multiples of $\frac1m$. So one gets dust exactly if $\alpha$ is not a fraction.
:::

Every subgroup of the whole numbers consists of the multiples of one number, which may be $0$. For the grid of points with whole coordinates two arrows are enough. Is a subgroup always simpler than its group?

:::try notfinite
No. Let two movements of the line be given: the shift $x \mapsto x + 1$ and the stretching $x \mapsto 2x$. Consider the group of all movements that one can compose from these and their inverses. Show that the *shifts* in it form a subgroup that cannot be generated by finitely many elements.
+++ A hint
What do you get if you first halve $k$ times, then shift by $1$, then double $k$ times? And the other way round?
+++ Ours
First double $k$ times, then shift by $1$, then halve $k$ times: $x \mapsto \frac{2^kx + 1}{2^k} = x + \frac1{2^k}$. So all shifts by $\frac1{2^k}$ occur, and with them all shifts by $\frac m{2^k}$. No others occur, because every movement in the group has the form $x \mapsto 2^jx + \frac m{2^k}$.

Finitely many shifts $\frac{m_1}{2^{k_1}}, \dots$ are all multiples of $\frac1{2^k}$, where $k$ is the largest of the exponents. So everything that they generate is a multiple of $\frac1{2^k}$, and $\frac1{2^{k+1}}$ is missing.
:::

So two elements can generate a group in which something is hidden that no finite number of elements can generate. The staircase of the six cards went from generators of a group to generators of a subgroup. The formula gave finitely many, because the first card could reach only finitely many places. It still works for every subgroup with finitely many shifted copies. But the shifts have infinitely many copies here: the stretchings by $1, 2, 4, 8, \dots$ all lie in different ones. So already the first step down can fail.

And at the other end there are infinite groups with almost nothing in between. In 1979 Alexander Olshanskii [announced infinite groups](https://www.mathnet.ru/eng/dan42623) in which every subgroup other than $\{1\}$ and the whole group has a prime number of elements. There these primes may differ from subgroup to subgroup. In 1982 he [constructed such groups](https://www.mathnet.ru/eng/al1786) for every large enough prime $p$, in which all these subgroups have exactly $p$ elements. Any two elements that do not lie together in one of these small subgroups generate the whole infinite group. Nothing lies between $p$ and infinity.

# Your turn
@ What must be there, and what cannot?

## Four problems

:::try sixofthem
**A gap.** Four cards have $24$ shuffles, and $12$ of them are even. The number $6$ divides $12$. Show that there is no subgroup with $6$ elements among the even ones.
+++ A hint
If $H$ has half of all elements, there are two shifted copies. Where does $x^2$ lie?
+++ Another hint
Which even shuffles of four cards are squares?
+++ Ours
Suppose $H$ has $6$ of the $12$ elements. Let $x$ be outside $H$. The two sets $H$ and $xH$ have no element in common, so together they are everything. If $x^2$ were in $xH$, then $x$ would be in $H$. So $x^2$ is in $H$. For $x$ in $H$ this is clear anyway. So all squares are in $H$.

But each shuffle that sends three cards round is a square, namely of the one that sends them round in the other direction. There are $8$ of these: four choices of the card that stays, and two directions. They do not fit into a set with $6$ elements.
:::

:::try halves
**How many halves?** How many subgroups of a finite group can have exactly half of its elements? Show that their number is always $0, 1, 3, 7, 15, \dots$, that is, one less than a power of $2$.
+++ A hint
Give the elements of such a subgroup the colour $0$ and the others the colour $1$. What is the colour of $xy$?
+++ Another hint
If two such colourings are given, add them, element by element, modulo $2$.
+++ Ours
Let $H$ be a half, and let $c(x) = 0$ in $H$ and $c(x) = 1$ outside. Then $c(xy) = c(x) + c(y)$ modulo $2$. This is clear if one of the two is in $H$. If both are outside, then $x^{-1}$ is outside too, and $H$ and $x^{-1}H$ are everything. So $y = x^{-1}h$ with $h$ in $H$, and $xy = h$ is in $H$.

Conversely, a colouring with $0$ and $1$ that satisfies this rule and is not $0$ everywhere gives a half: the elements with the colour $0$ are a subgroup, and multiplying by an element with the colour $1$ exchanges the two colours.

The sum of two such colourings satisfies the rule again. So all these colourings, with the one that is $0$ everywhere, form a group in which each element is its own inverse. Such a finite group has $2^k$ elements: each new generator doubles the number. Take away the colouring that is $0$ everywhere, and $2^k - 1$ remain.
:::

:::try fewsubgroups
**Very few.** Which groups have exactly two subgroups? Exactly three? Exactly four? The group itself and $\{1\}$ count.
+++ A hint
Every element generates a subgroup. If there is an element that lies in no smaller subgroup, then it generates everything.
+++ Another hint
With at most four subgroups there are at most two that are neither $\{1\}$ nor everything. Can these two cover the group?
+++ Ours
With at most four subgroups there are, beside the group itself, at most two that are not $\{1\}$. Two smaller subgroups never cover a group, so some element lies in no smaller subgroup, and it generates everything. So the group consists of the powers of one element. It is not infinite, since otherwise the powers of $x^2$, of $x^3$ and so on would all be different subgroups. So it is a clock.

A clock with $n$ hours has [exactly one subgroup for each divisor](A:grp.foundations.subgroups-of-cyclic) of $n$. *Two* divisors have exactly the primes. *Three* have the squares of primes. *Four* have the numbers $p^3$ and the numbers $pq$ with two different primes.

With five the argument breaks down: three subgroups can cover a group, and the group of four movements of a tile, each its own inverse, has just five subgroups.
:::

:::try neverneeded
**Never needed.** Call an element $x$ of a finite group *superfluous* if it can always be left out: whenever $x$ and some other elements together generate the group, the others alone do. Show that the superfluous elements form a subgroup. Which are they on a clock with $12$ hours?
+++ A hint
If $x$ and $y$ are superfluous and $xy$ together with a set $S$ generates everything, what do $x$, $y$ and $S$ generate?
+++ Ours
$1$ is superfluous. Let $x$ and $y$ be superfluous, and let $xy$ and the elements of $S$ generate the group. Then $x$, $y$ and $S$ do so as well. Leave out $x$, and then $y$. So $S$ alone generates the group. If $x$ is superfluous, so is $x^{-1}$, since the two generate the same.

On the clock with $12$ hours some hours generate exactly the multiples of the greatest common divisor of them and $12$. So they generate everything if and only if they and $12$ have no common divisor above $1$, so if not all are even and not all are divisible by $3$. An hour that is divisible by $6$ never helps with this. So $0$ and $6$ are superfluous. Any other hour is needed at some time. An odd hour is needed beside $2$. An even hour that is not divisible by $3$ is needed beside $3$.
:::

## Still open

*Covering numbers.* For every whole number up to $129$ it is known whether it is the smallest number of smaller subgroups that cover some group. Beyond that nobody knows a rule. It is not even proved, as far as we know, that infinitely many numbers fail to occur. The authors named above showed that infinitely many numbers do not occur [for one large family](https://arxiv.org/abs/1805.09047): the finite groups whose proper coarse pictures are all *solvable*, that is, built from commutative groups in finitely many steps. Other groups could still fill the gaps.

*How many wells?* From the third dimension on, and for walks of two blocks or more, no plan has exactly one well near each crossing, if the new proof stands. So if nobody shall walk more than two blocks in three dimensions, some crossings have two wells nearby. The town has no edge, so every plan needs infinitely many wells. But one can ask for the smallest *density*: what share of the crossings in a large box must have a well? Here any plan is allowed, not only subgroups. How small can this share be, in three, four, five dimensions and for longer walks? For most cases only bounds are known.

:::answer 3
**What lies between doing nothing and doing everything?** Give your answer for the last time. A good one says what a subgroup is, how one can get hold of one, and why there are so few of them.
:::

:::ours
**Our answer.** Between nothing and everything lies what some picture keeps. Paint a tile, draw arrows, name rows of things: what leaves the picture as it is forms a subgroup, and every group of shuffles of finitely many things arises in this way, if one may look at enough things at once.

From below, it is what a few moves can reach. For shuffles of finitely many things one can climb down a staircase, one card at a time, and then knows everything: how many there are, and for each one whether it belongs to it.

There is little in between, because being closed is a strong demand. The shifted copies of a subgroup never overlap in part, so in a finite group its size divides the whole. In the grid the subgroups with $n$ classes are only as many as the sum of the divisors of $n$. Two smaller subgroups never fill a group, and finitely many copies of thin ones never do. Even a finite set that only grows by less than one half, when it is multiplied by itself, is more than half of a copy of a subgroup.

In infinite groups the order is lost at both ends. A subgroup can be more complicated than the group in which it lies. And there are infinite groups in which between a few elements and all of them there is nothing.
:::

:::found
- What a picture keeps is a subgroup, and each subgroup of the movements of a tile is kept by a painting of its eight triangles
- The even shuffles of $n \ge 3$ things cannot be recognised by looking at fewer than $n - 1$ things at a time
- Every finite group is what a net of points and lines keeps
- The staircase counts what a few shuffles can reach, and decides for each order whether it can be reached
- The subgroups of the grid with $n$ classes are as many as the sum of the divisors of $n$
- No group is the union of two smaller subgroups, and a finite one with more than one element not of $p$ or fewer, where $p$ is the smallest prime that divides its size
- Finitely many copies of subgroups of infinite index never fill a group
- A finite non-empty set $A$ with $|AA| < \frac32|A|$ is more than half of a copy of a subgroup
:::
