title: Rare because it is symmetric
question: How often does a thing occur?
design: aut
needs: counting orders, groups and homomorphisms, remainders
colour: #7a2f5b
form: chapters

# Five towns
@ Which network turns up most often?

Five towns are to be joined by four roads, so that one can get from each town to each other one. There are many ways to do it. Somebody chooses one of them blindly, and each is as likely as each other one.

:::piece towns
:::

*Let a few hundred networks come.* If one forgets the names of the towns, there are only three shapes. In the *star* one town is joined to all the others. In the *chain* all lie one behind the other. The third shape is the *fork*. How often does each of them come? Why not equally often?

:::try count
How many networks have the shape of a star, how many are chains, and how many are forks?
+++ A hint
For a chain write down the five towns in their order. Which orders give the same network?
+++ Another hint
For a fork choose first the town with three roads. Then choose the town that has two.
+++ Ours
A star is known if one knows the town in the middle. So there are $5$.

A chain is an order of the five towns, and there are $5! = 120$ orders. If one reads a chain from its other end, the roads are the same. So there are $60$ chains.

For a fork there are $5$ choices for the town with three roads. One of its three neighbours has a second road, and there are $4$ choices for it. This road leads to one of the other three towns, so there are $3$ choices. The last two towns hang on the first one. So there are $5 \cdot 4 \cdot 3 = 60$ forks.
:::

Together these are $125$ networks. ([For $n$ towns there are always $n^{n-2}$](A:comb.graphs.cayley), and $5^3 = 125$.) So a star comes only once in $25$ times.

What is special about the star? One can exchange its four outer towns as one likes, and the network does not notice. Let us give this a name. *A symmetry of a network is a way to rearrange its towns so that roads become roads.* To change nothing is always one.

:::try sym
How many symmetries have the star, the chain and the fork? Compare with the numbers of the last task.
+++ Ours
In the star the middle must stay, and the four others can go anywhere. So there are $4! = 24$.

A chain can be turned round, and nothing else is possible, because an end must go to an end and then its neighbour follows. So there are $2$.

In the fork the town with three roads stays, and so does its neighbour with two roads, and the town behind it. Only the last two can be exchanged. So there are $2$.

And now
$$5 \cdot 24 = 120, \qquad 60 \cdot 2 = 120, \qquad 60 \cdot 2 = 120 .$$
:::

Three times the same number! This cannot be chance.

:::answer 0
What is symmetric is rare. The star has twelve times as many symmetries as the chain, and it comes only a twelfth as often.
:::

# Names
@ Why is the product always the same?

Draw a fork without any names, five points and four lines. Now give the five names to the points. There are $5! = 120$ ways to do it. But there are only $60$ forks. So different ways must give the same network.

:::piece names
:::

*Press two names, and they change places.* When does the network stay the same, although the names have moved?

:::try same
Let a network without names have $s$ symmetries. Show that each network with names arises from exactly $s$ of the $120$ ways to give the names.
+++ A hint
Two ways to give names lead to the same network. How do you get from the point that is called $x$ in the first to the point that is called $x$ in the second?
+++ Another hint
Is this a symmetry of the drawing without names?
+++ Ours
Let $a$ and $b$ be two ways, so $a(P)$ and $b(P)$ are the names of the point $P$. Let $\sigma$ carry each point $P$ to the point that has in $b$ the name that $P$ has in $a$. So $b(\sigma(P)) = a(P)$.

The two networks are the same exactly if two names are joined in the first when they are joined in the second. That means: $P$ and $Q$ are joined exactly if $\sigma(P)$ and $\sigma(Q)$ are joined. So $\sigma$ is a symmetry of the drawing.

So if $a$ is given, there is for each symmetry $\sigma$ exactly one $b$ that leads to the same network, namely $b(\sigma(P)) = a(P)$. These are $s$ ways, $a$ itself included.
:::

It was not important that we had five towns or that they were joined by roads. It was only important that the names can be exchanged, and that one can say whether two results are the same. Let us say it once for all cases.

Some *things* are given, and a finite group $\Gamma$ of *renamings*. Each renaming turns each thing into a thing, and to do one after the other is the same as to do their product. Two things have the same *shape* if a renaming turns one into the other. The renamings that leave a thing as it is are its *symmetries*.

:::law How many forms
If $\Gamma$ has $g$ elements and a thing has $s$ symmetries, there are exactly $\frac gs$ things of its shape.
:::

:::try law
Prove it.
+++ A hint
When do two renamings $\sigma$ and $\tau$ make the same out of the thing $T$?
+++ Ours
$\sigma T = \tau T$ means $\tau^{-1}\sigma T = T$, so $\tau^{-1}\sigma$ is a symmetry, $\sigma = \tau\alpha$. For a given $\tau$ there are exactly $s$ such $\sigma$, one for each symmetry $\alpha$. So the $g$ renamings make $\frac gs$ different things. ([The usual name of this law](A:grp.actions.orbit-stabiliser-finite-count) is *orbit and stabiliser*.)
:::

So we can weigh things. Let a shape with $s$ symmetries have the *weight* $\frac1s$. If one adds the number of things over all shapes, $\frac g{s_1} + \frac g{s_2} + \dots$, one gets the number of all things. Hence:

:::law Weights
If there are $N$ things and $g$ renamings, the weights of all shapes together are $\frac Ng$.
:::

For the five towns it says $\frac1{24} + \frac12 + \frac12 = \frac{125}{120}$.

## Is one missing?

Here are four points. Two of them can be joined by a line or not, for each of the six pairs. So there are $2^6 = 64$ drawings if the points have names. How many shapes are there?

:::piece shapes
:::

*Find them all.* Whoever only searches never knows whether one is missing. But here the weights tell it: together they must be $\frac{64}{24} = \frac83$. As long as something is missing on the scales, a shape is missing.

:::try eleven
List the shapes with the numbers of their symmetries, and show that you have all.
+++ A hint
Order them by the number of lines. A drawing with four lines is what one gets if one exchanges "joined" and "not joined" in a drawing with two.
+++ Ours
| lines | shapes | symmetries |
|---|---|---|
| $0$ | nothing | $24$ |
| $1$ | one line | $4$ |
| $2$ | two that meet, two that do not | $2$, $8$ |
| $3$ | a chain, a star, a triangle | $2$, $6$, $6$ |
| $4$ | the opposites of those with $2$ lines | $2$, $8$ |
| $5$ | all but one | $4$ |
| $6$ | all | $24$ |

The weights are
$$2 \cdot \left(\tfrac1{24} + \tfrac14 + \tfrac12 + \tfrac18\right) + \tfrac12 + \tfrac16 + \tfrac16 = \tfrac{11}6 + \tfrac56 = \tfrac83 .$$
So these eleven are all. If a twelfth existed, the sum would have to be larger.
:::

This is how lists are checked in earnest. For some things that nobody can see all at once one has a formula for the total weight, and one searches until it is reached.

:::try corners
Each corner of a square is painted black or white. There are $16$ ways, and the square has $8$ motions. But $\frac{16}8 = 2$, and there are more than two shapes. What does the number $2$ count?
+++ Ours
The weights. The motions of the square are the renamings now, and the symmetries of a painted square are the motions that keep the colours. All white and all black have $8$ symmetries each. One black corner has $2$, three black corners $2$, two black neighbours $2$, and two black corners opposite each other $4$. So
$$\tfrac18 + \tfrac18 + \tfrac12 + \tfrac12 + \tfrac12 + \tfrac14 = 2 .$$
There are six shapes. One must not divide the number of things by $8$ to get the number of shapes. One gets their *weight*.
:::

## All finite sets

The simplest thing of all is a set with $n$ elements and nothing else. Every rearrangement is a symmetry, so its weight is $\frac1{n!}$. And how heavy are *all* finite sets together, one of each size? That is
$$1 + \frac1{1!} + \frac1{2!} + \frac1{3!} + \dots$$

:::found
All finite sets together weigh $e = 2.71828\dots$
:::

:::try twosorts
Now each element is red or blue, and a symmetry must keep the colours. How heavy are all finite sets of this kind? You can find the result without any calculation.
+++ A hint
A set of this kind is a pair of sets. What are its symmetries?
+++ Ours
With $a$ red and $b$ blue elements there are $a!\,b!$ symmetries. The sum of all $\frac1{a!\,b!}$ is the product of the sum of all $\frac1{a!}$ with the sum of all $\frac1{b!}$. So it is $e \cdot e = e^2$.

Two things side by side that have nothing to do with each other have the product of their weights. So weights behave as one expects of a number that counts pairs.
:::

:::answer 1
If all forms with names are equally likely, then each shape occurs in proportion to its weight, one divided by the number of its symmetries.
:::

# Heads or tails
@ How symmetric is a drawing made by chance?

Take $n$ points. For each pair toss a coin. If it shows heads, draw a line. What sort of drawing does one get? Most drawings in books are symmetric. One would expect to meet a symmetry now and then.

:::piece coin
:::

*First guess, then try it, beginning with few points.* What happens to the drawings that have no symmetry except to change nothing?

:::try six
With five points or less, but more than one, every drawing has a second symmetry. Find a drawing with six points that has none.
+++ A hint
Take a triangle, and hang something on it.
+++ Another hint
Take a chain with five points, and join the sixth point to the second and the third.
+++ Ours
Let the chain be $1, 2, 3, 4, 5$, and let $6$ be joined to $2$ and $3$. Only $1$ and $5$ have one line, only $2$ and $3$ have three, and $4$ and $6$ have two. The neighbour of $1$ has three lines, and the neighbour of $5$ has two. So a symmetry leaves $1$ and $5$ in their places, and with them their neighbours $2$ and $4$. Then $3$ stays, since it is the only other point with three lines, and so does $6$.
:::

But a large drawing seems never to have a symmetry. Can one *prove* this? Nobody can look at all of them. With $40$ points there are $2^{780}$.

Let us turn the question round. Do not take a drawing and ask for its symmetries. *Take a rearrangement $\sigma$ of the points, and ask how likely it is that a random drawing agrees with it.*

:::try kept
Let $\sigma$ move $m$ of the $n$ points, $m \ge 1$, and leave the others alone. Show that $\sigma$ is a symmetry of a random drawing at most with the probability $2^{-m(n-2)/4}$.
+++ A hint
$\sigma$ also moves pairs of points. The pairs are carried round in circles. What must the coins of all pairs in one circle show?
+++ Another hint
How many pairs does $\sigma$ move? A pair is not moved if both points stay, or if they are exchanged.
+++ Ours
$\sigma$ is a symmetry exactly if all pairs in the same circle get the same toss. In a circle with $c$ pairs this has the probability $2^{-(c-1)}$. If $c \ge 2$, then $c - 1 \ge \frac c2$. So altogether the probability is at most $2^{-M/2}$, where $M$ is the number of pairs that are moved.

Now count $M$. There are $m(n - m)$ pairs of a point that moves and one that stays, and all are moved. Of the $\frac{m(m-1)}2$ pairs of points that both move, at most $\frac m2$ are only exchanged. So
$$M \ge m(n-m) + \frac{m(m-1)}2 - \frac m2 = m\left(n - 1 - \frac m2\right) \ge m \cdot \frac{n-2}2 ,$$
because $m \le n$. So $\frac M2 \ge \frac{m(n-2)}4$.
:::

:::try most
Show that the probability that a random drawing with $n$ points has a symmetry other than to change nothing goes to $0$ as $n$ grows. Is it less than one in a hundred for $n = 40$?
+++ A hint
How many rearrangements move exactly $m$ points? A rough bound is enough.
+++ Another hint
Add the probabilities for all $\sigma$. You get a geometric series.
+++ Ours
If $\sigma$ moves exactly $m$ points, one can choose these points in $\binom nm$ ways and then rearrange them in at most $m!$ ways. So there are at most $\binom nm m! = n(n-1)\cdots(n-m+1) \le n^m$ such $\sigma$. And $m = 1$ is not possible.

So the probability that *some* $\sigma$ is a symmetry is at most
$$\sum_{m \ge 2} n^m\, 2^{-m(n-2)/4} = \sum_{m \ge 2} q^m \le \frac{q^2}{1 - q} \qquad\text{with}\quad q = n \cdot 2^{-(n-2)/4} ,$$
as long as $q < 1$. The power of $2$ wins against $n$, so $q$ goes to $0$. For $n = 40$ one has $q = 40 \cdot 2^{-9.5} < 0.056$, and the bound is less than $0.004$. So less than one drawing in $250$ has a symmetry.
:::

So symmetry is not only rare. *It dies out.* What we find in books was not made by tossing coins.

And this answers another question. How many shapes are there?

:::try shapes
(a) Show for any things and renamings: the number of shapes is $\frac Ng$ times the average number of symmetries of a thing. (b) What does this say about drawings with many points?
+++ A hint
For (a): add the numbers of symmetries of all things, shape by shape.
+++ Ours
(a) A shape with $s$ symmetries consists of $\frac gs$ things, each with $s$ symmetries. So it adds $g$ to the sum. The sum over all things is therefore $g$ times the number of shapes. Divide by $g$, and write the sum as $N$ times the average.

For the painted square the average is $\frac{6 \cdot 8}{16} = 3$, and $2 \cdot 3 = 6$.

(b) In the last task we have bounded the average number of symmetries besides the trivial one, since the sum of the probabilities is this average. So the average number of symmetries goes to $1$. So for large $n$ the number of shapes is nearly $\frac{2^{n(n-1)/2}}{n!}$, and the quotient of the two numbers goes to $1$.
:::

For ten points the true number of shapes is $12\,005\,168$, and $\frac{2^{45}}{10!}$ is about $9\,695\,870$. For twenty points the two differ by less than one in a thousand.

:::read R:dev.grp.actions.orbit-counting.colourings | How does one count the shapes exactly?
Add the symmetries the other way round: for each renaming count the things that it leaves alone.
:::

# Tables
@ How many multiplication tables are there?

Four elements are called $a, b, c, d$. Write a table with four rows and four columns, and put one of the four letters in each place. How many of the $4^{16}$ tables are the table of a *group*?

It seems that one has to test a great many. But we know what a group with four elements looks like. There are only two shapes. One is the clock with four hours, $\mathbb Z/4$, and the other the motions of a rectangle, $\mathbb Z/2 \times \mathbb Z/2$. The table only depends on who gets which name.

:::piece tables
:::

*Here are all $24$ ways to give the names, for each of the two groups.* The four letters are four colours. Press a table, and all tables that are the same light up. How many different ones are there?

A symmetry of a group is a rearrangement $f$ of its elements that respects the table, $f(xy) = f(x)f(y)$. (The usual word is *automorphism*.) So the law says: *a group with $n$ elements and $s$ symmetries has $\frac{n!}s$ different tables.*

:::try fourtables
How many of the tables with four letters are groups?
+++ A hint
What can a symmetry do with an element that gives everything if one adds it to itself again and again?
+++ Ours
In $\mathbb Z/4$ the $1$ generates everything. A symmetry carries it to an element that also generates everything, so to $1$ or $3$, and then all is fixed. Both are possible, $x \mapsto x$ and $x \mapsto -x$. So $s = 2$, and there are $12$ tables.

In $\mathbb Z/2 \times \mathbb Z/2$ each element other than $0$ gives $0$ if one adds it to itself, and the sum of two different ones is the third. This rule does not prefer any of the three. So all $6$ rearrangements of them are symmetries, and there are $4$ tables.

Together there are $16$.
:::

So if one meets a group table with four letters by chance, it is three times as likely the clock.

To use the law for larger groups one must be able to count symmetries. It is enough to follow a few elements that generate the group. If one knows where they go, one knows where everything goes. How many choices are there?

:::try vector
Let $p$ be a prime number. Count the symmetries (a) of $\mathbb Z/p^k$ with $k \ge 1$, (b) of $(\mathbb Z/p)^r$, the rows of $r$ remainders.
+++ A hint
For (b): the $r$ rows with a single $1$ can go to any $r$ rows that also generate everything. Choose them one after the other.
+++ Ours
(a) The $1$ goes to an element $u$ that generates the group. These are the remainders that are not divisible by $p$, and $x \mapsto ux$ is then a symmetry. So there are $p^k - p^{k-1}$.

(b) A symmetry respects sums, so it is a linear map over the field with $p$ elements. The first basis row can go to any row except $0$, so there are $p^r - 1$ choices. The second one can go to any row that is no multiple of the image of the first, so $p^r - p$, the next to any row outside the $p^2$ combinations of the first two, and so on. Each choice gives a basis again, and so a symmetry. So there are
$$(p^r - 1)(p^r - p)(p^r - p^2)\cdots(p^r - p^{r-1}) .$$
For $(\mathbb Z/2)^3$ these are $7 \cdot 6 \cdot 4 = 168$.
:::

There are [five groups with eight elements](A:grp.classification.order-8). Their numbers of symmetries are $4$ for $\mathbb Z/8$, $8$ for $\mathbb Z/4 \times \mathbb Z/2$, $8$ for the motions of a square, $24$ for the quaternions $\pm1, \pm i, \pm j, \pm k$, and $168$ for $(\mathbb Z/2)^3$. So the group tables with eight letters are
$$8! \cdot \left(\tfrac14 + \tfrac18 + \tfrac18 + \tfrac1{24} + \tfrac1{168}\right) = 10\,080 + 5\,040 + 5\,040 + 1\,680 + 240 = 22\,080 .$$
Among them the most symmetric group comes only once in $92$ times.

:::read R:dev.grp.zoo.q8-automorphisms.names-on-a-cube | How does one find all symmetries of a group?
There the $24$ symmetries of the quaternions are seen on a cube.
:::

:::try inside
Many groups make symmetries by themselves. Let $G$ have $n$ elements, and let only $1$ commute with all of them. Show that $G$ has at least $n$ symmetries, and so at most $(n-1)!$ tables.
+++ A hint
What does $x \mapsto gxg^{-1}$ do?
+++ Ours
For each $g$ in $G$ the map $c_g(x) = gxg^{-1}$ is a symmetry, because $gxg^{-1} \cdot gyg^{-1} = gxyg^{-1}$, and $c_{g^{-1}}$ undoes it. If $c_g = c_h$, then $h^{-1}g$ commutes with every $x$, so $h^{-1}g = 1$ and $g = h$. So these are $n$ different symmetries, and $\frac{n!}s \le \frac{n!}n = (n-1)!$.
:::

Which weights are possible? The group with one element has the weight $1$, and so has $\mathbb Z/2$. The clock $\mathbb Z/4$ has the weight $\frac12$. But *no group has the weight $\frac13$.*

:::read R:dev.grp.self.no-three.exactly-three | Why does no group have exactly three symmetries?
Each group brings some symmetries with it, and with three it would have to do without all of them.
:::

# Coloured paper
@ What if nobody gives names?

Up to now the names were there from the beginning, and we counted ways to give them. Here is something without names. Take squared paper that goes on for ever, and colour its squares. The colours are the elements of a commutative group $G$ with a finite number of elements, written with plus. The square in the middle gets the colour $0$. If one goes one step to the right, the colour changes by $a$, and if one goes one step up, by $b$. So the square $(x, y)$ has the colour $xa + yb$.

:::piece paper
:::

*Choose a group and the two colours $a$ and $b$.* Then forget which colour is which, and look only at the *pattern*: which squares have the same colour? How many different patterns can you make with two colours, with three, with four?

:::try pattern
Let two colourings with the group $G$ both use all colours. Show that they have the same pattern exactly if a symmetry of $G$ turns the one into the other.
+++ A hint
Suppose that the patterns are the same. Try to define a map: the colour of a square in the first goes to its colour in the second.
+++ Ours
Let $f(x, y) = xa + yb$ and $f'(x, y) = xa' + yb'$. These are homomorphisms from the group $\mathbb Z^2$ of all squares to $G$, and each reaches everything.

If $f' = \varphi f$ with a symmetry $\varphi$ of $G$, then $f'(v) = f'(w)$ exactly if $f(v) = f(w)$. So the patterns are the same.

Now let the patterns be the same. For each colour $c$ of $G$ choose a square $v$ with $f(v) = c$ and put $\varphi(c) = f'(v)$. It does not matter which square one takes, for squares with the same colour in the first have the same colour in the second. In the same way different colours go to different ones. And $\varphi(f(v) + f(w)) = \varphi(f(v + w)) = f'(v + w) = \varphi(f(v)) + \varphi(f(w))$. So $\varphi$ is a symmetry, and $f' = \varphi f$.
:::

So the renamings are the symmetries of $G$, and the things are the colourings that use all colours. How many renamings leave such a colouring as it is? *Only the one that changes nothing*, since each colour occurs somewhere. So here every thing has the weight $1$, and we can simply divide.

:::law Patterns
Let $G$ have $s$ symmetries, and let $E$ be the number of pairs $(a, b)$ that generate $G$. Then exactly $\frac Es$ patterns belong to $G$.
:::

:::try fewcolours
How many patterns are there (a) with $p$ colours, if $p$ is a prime number, (b) with four colours?
+++ A hint
For four colours there are two groups.
+++ Ours
(a) The only group is $\mathbb Z/p$. Every pair except $(0, 0)$ generates it, so $E = p^2 - 1$. There are $p - 1$ symmetries. So there are $\frac{p^2-1}{p-1} = p + 1$ patterns. For two colours these are three: stripes, stripes the other way, and the chessboard.

(b) In $\mathbb Z/4$ a pair generates everything if $a$ or $b$ is odd. These are $16 - 4 = 12$ pairs, and with $2$ symmetries they give $6$ patterns. In $\mathbb Z/2 \times \mathbb Z/2$ one can choose two different elements other than $0$, so there are $3 \cdot 2 = 6$ pairs, and with $6$ symmetries they give $1$ pattern. Together there are $7$.
:::

The numbers $3$, $4$, $7$, $6$ for two, three, four and five colours look strange. But one can also count the patterns without any group.

:::try divisors
A pattern is known if one knows the squares of colour $0$. (a) Show that they form a subgroup $N$ of $\mathbb Z^2$, and that every subgroup $N$ for which $\mathbb Z^2/N$ has $n$ elements belongs to exactly one pattern with $n$ colours. (b) Show that the number of these subgroups is the sum of the divisors of $n$.
+++ A hint
For (b): which squares of the lowest row lie in $N$? Let $(d, 0)$ be the first one to the right of the middle. Then look for the lowest row above it that contains something of $N$.
+++ Ours
(a) The squares of colour $0$ are the kernel of $f$. Two squares have the same colour exactly if their difference lies in $N$, so $N$ determines the pattern. If $N$ is given, colour each square with its class in $\mathbb Z^2/N$.

(b) As $\mathbb Z^2/N$ is finite, some $(d, 0)$ with $d \ge 1$ lies in $N$. Let $d$ be the smallest one. Then the squares of $N$ in this row are the multiples of $(d, 0)$. The rows that contain something of $N$ are the multiples of a smallest number $h \ge 1$. Let $(t, h)$ be in $N$. One can change $t$ by multiples of $d$, and by nothing else. So there is exactly one such $t$ with $0 \le t < d$. Then $N$ consists of all sums of multiples of $(d, 0)$ and $(t, h)$. Conversely all $d, h \ge 1$ and $0 \le t < d$ give a subgroup in this way.

In each class there is exactly one square $(x, y)$ with $0 \le y < h$ and $0 \le x < d$. So $n = dh$. For each divisor $d$ of $n$ there are $d$ choices for $t$. So the number is the sum of all divisors.
:::

Now two counts stand side by side. *If one adds $\frac Es$ over all commutative groups with $n$ elements, one gets the sum of the divisors of $n$.* On one side there are groups and their symmetries. On the other side nobody has thought of a symmetry. Four colours give $6 + 1 = 1 + 2 + 4$.

This will be useful. Keep it in mind that the way to count was a corner of a triangle: $d$ below, $h$ above, and $t$ free.

:::answer 2
The weight also counts where nobody gives a name. If the colours cannot be seen, the number of patterns is the number of colourings divided by the number of symmetries.
:::

# Numbers by chance
@ Which group comes out most often?

Now we make groups by chance. Take $n$ elements $x_1, \dots, x_n$ that commute with each other, and a prime number $p$. Then choose $n$ *rules* by chance. Each rule says that a certain sum is $0$, for example
$$3x_1 + 7x_2 = 0, \qquad 6x_1 + 2x_2 = 0 .$$
The numbers in the rules are chosen among $0, 1, \dots, p^k - 1$, all equally likely. And $p^k$ times any element is to be $0$ as well. *What is left of the group?*

In other words: take the group $(\mathbb Z/p^k)^n$ of all rows, choose $n$ rows by chance, and divide by the subgroup that they generate. We think of $k$ as large.

:::piece rules
:::

*First make one after the other, and look at the numbers. Then let thousands come.* Which group wins? How often comes $\mathbb Z/4$, and how often $\mathbb Z/2 \times \mathbb Z/2$?

:::try onerule
Let $n = 1$. How likely is each group?
+++ Ours
One divides $\mathbb Z/p^k$ by the multiples of a random number $r$. If $r$ is divisible by $p^j$ and not by $p^{j+1}$, with $j < k$, the result is $\mathbb Z/p^j$. The probability is $\frac1{p^j}\left(1 - \frac1p\right)$. For $p = 2$ these are $\frac12, \frac14, \frac18, \dots$
:::

With one rule there is nothing special yet. With more rules other numbers appear. For $p = 2$ and many rules the trivial group and $\mathbb Z/2$ come equally often, $\mathbb Z/4$ half as often, and $\mathbb Z/2 \times \mathbb Z/2$ only a sixth as often. One, one, two, six! *These are the numbers of their symmetries.*

But who has given names here? And who has looked for symmetries? Nobody. Let us see how they come in. We need three small facts.

:::try basis
Choose $n$ rows of $(\mathbb Z/p)^m$ by chance, with $n \ge m$. Show that they generate everything with the probability
$$\left(1 - \frac1{p^{n}}\right)\cdots\left(1 - \frac1{p^{n-m+1}}\right) .$$
+++ A hint
Write the $n$ rows under each other. When do they generate everything? Look at the $m$ columns.
+++ Ours
The rows generate everything exactly if the $m$ columns are linearly independent, because the rank of the rows is the rank of the columns. The columns are random elements of $(\mathbb Z/p)^n$. The first one must not be $0$, and this has the probability $1 - \frac1{p^n}$. The second must not be one of the $p$ multiples of the first, probability $1 - \frac p{p^n}$. The third must not be one of the $p^2$ combinations of the first two, and so on up to the $m$th.
:::

:::try modp
Let $N$ be a finite commutative group in which $p^kx = 0$ for all $x$. Let $pN$ be the group of all $px$. Show that some elements of $N$ generate $N$ exactly if their classes generate $N/pN$.
+++ A hint
Let $H$ be the subgroup that they generate. Then $N = H + pN$. Put this equation into itself.
+++ Ours
One direction is clear. Now let the classes generate $N/pN$, so $N = H + pN$. Then $pN = pH + p^2N$, and so $N = H + pH + p^2N = H + p^2N$. If one goes on, $N = H + p^3N$ and so on, up to $N = H + p^kN = H$.
:::

:::try kernelsize
Let $N$ be a subgroup of $R = (\mathbb Z/p^k)^n$, and let $A = R/N$ be a group in which already $p^{k-1}x = 0$ for all $x$. Show that $N/pN$ has exactly $p^n$ elements.
+++ A hint
Look at the map $x \mapsto px$ from $N$ to $N$. How many elements go to $0$?
+++ Ours
The map $x \mapsto px$ has the image $pN$. So the kernel has as many elements as $N/pN$. The kernel consists of all $x$ in $N$ with $px = 0$. In $R$ the elements with $px = 0$ are the rows whose entries are all multiples of $p^{k-1}$. There are $p^n$ of them. And they are $p^{k-1}$ times something, so in $A$ they become $0$. That means that all of them lie in $N$.
:::

:::try probability
Let $A$ be a commutative group with $|A|$ elements and $s$ symmetries, in which $p^{k-1}x = 0$ for all $x$. Let $A/pA$ have $p^r$ elements, with $r \le n$. How likely is it that $n$ random rules give the group $A$?
+++ A hint
For how many subgroups $N$ is $R/N$ the same as $A$? That is a question about patterns, with $R$ in place of the squared paper.
+++ Another hint
If $N$ is given, all $n$ rules must lie in $N$, and they must generate it.
+++ Ours
*How many $N$ are there?* The reasoning on patterns works for $R$ in place of $\mathbb Z^2$. A homomorphism from $R$ to $A$ is given by $n$ elements of $A$, the images of $x_1, \dots, x_n$, and any elements are allowed, because $p^k$ times each of them is $0$. So the number of subgroups $N$ is $\frac Es$, where $E$ is the number of lists of $n$ elements that generate $A$. By the second fact these are the lists whose classes generate $A/pA$, which looks like $(\mathbb Z/p)^r$. By the first fact
$$E = |A|^n \cdot \left(1 - \frac1{p^n}\right)\cdots\left(1 - \frac1{p^{n-r+1}}\right) .$$

*How likely is each $N$?* That a random row lies in $N$ has the probability $\frac{|N|}{|R|} = \frac1{|A|}$. So all $n$ lie in $N$ with the probability $\frac1{|A|^n}$. Then they are random elements of $N$. By the second and the third fact they generate $N$ if $n$ random rows of $(\mathbb Z/p)^n$ generate everything. The probability of this is $\left(1 - \frac1p\right)\left(1 - \frac1{p^2}\right)\cdots\left(1 - \frac1{p^n}\right)$.

If one multiplies, $|A|^n$ cancels, and the probability is
$$\frac1s \cdot \left(1 - \frac1p\right)\cdots\left(1 - \frac1{p^n}\right) \cdot \left(1 - \frac1{p^n}\right)\cdots\left(1 - \frac1{p^{n-r+1}}\right) .$$
:::

There it stands, $\frac1s$. The size of $A$ has cancelled, and only the symmetries are left. If $n$ is large, the last product is nearly $1$, and the one before is nearly the infinite product
$$c_p = \left(1 - \tfrac1p\right)\left(1 - \tfrac1{p^2}\right)\left(1 - \tfrac1{p^3}\right)\cdots .$$
For example $c_2 = 0.2887\dots$ and $c_3 = 0.5601\dots$

:::law By chance
The more elements and rules one takes, the closer the probability of the group $A$ comes to $\frac{c_p}s$, where $s$ is the number of symmetries of $A$.
:::

And now one sees where the symmetries come from. Nobody has given names. But to know $A$ from the outside means to have a map *onto* $A$. The same subgroup $N$ can be described by $s$ such maps. *The symmetries of $A$ count how often we say the same.*

:::try moment
Let $B$ be a commutative group in which $p^kx = 0$ for all $x$. In how many ways can one map the random group onto $B$? Of course that depends on chance. Show that the *average* number is nearly $1$ for large $n$, whatever $B$ is.
+++ A hint
A homomorphism from $R/N$ onto $B$ is one from $R$ onto $B$ that sends all $n$ rules to $0$.
+++ Ours
From $R$ onto $B$ there are $E$ homomorphisms, one for each list of $n$ elements that generates $B$. A given one sends a random row to a random element of $B$, so all $n$ rules go to $0$ with the probability $\frac1{|B|^n}$. So the average number is $\frac E{|B|^n}$. That is the probability that $n$ random elements generate $B$, and it goes to $1$.
:::

A large group $B$ is hard to hit. But if one hits it, there are so many ways that on average it is always one.

# All groups together
@ How heavy are they all?

Each group with $p^m$ elements has a weight. If we have not forgotten anything, the probabilities $\frac{c_p}s$ for all commutative groups of this kind together should be $1$. So the weights of all these groups together should be $\frac1{c_p}$. For $p = 2$ this is $3.4627\dots$

But careful. For each fixed number $n$ of rules the probabilities add up to $1$. If $n$ grows, something could move away to larger and larger groups, and in the end it would be missing. So we need another way to count. *We have it already.* It is the corner of the triangle.

:::try triangle
Show that the number of subgroups $N$ of $\mathbb Z^n$ for which $\mathbb Z^n/N$ has $p^m$ elements is the sum of
$$p^{(n-1)e_1 + (n-2)e_2 + \dots + 1 \cdot e_{n-1}}$$
over all lists of whole numbers $e_1, \dots, e_n \ge 0$ with $e_1 + \dots + e_n = m$.
+++ A hint
For $n = 2$ you know it: $d = p^{e_1}$ and $h = p^{e_2}$, with $d$ choices for $t$.
+++ Ours
Look at the elements of $N$ in which only the first entry is not $0$. They are the multiples of some $(d_1, 0, \dots, 0)$ with $d_1 \ge 1$. Then look at those in which only the first two entries can be different from $0$. Their second entries are the multiples of some $d_2 \ge 1$. Choose one element with the second entry $d_2$. Its first entry can be changed by multiples of $d_1$, so there is exactly one with a first entry from $0$ to $d_1 - 1$. Go on in this way. The $i$th element has $d_i$ at the place $i$, zeros behind it, and at each place $j < i$ an entry from $0$ to $d_j - 1$, which is fixed by $N$. These elements generate $N$, and all choices are possible.

As before each class contains exactly one row with entries $0 \le x_i < d_i$, so $d_1d_2\cdots d_n = p^m$. So $d_i = p^{e_i}$, and the sum of the $e_i$ is $m$. The number $d_1$ bounds a free entry in each of the $n - 1$ later elements, $d_2$ in $n - 2$, and so on. So there are $d_1^{n-1}d_2^{n-2}\cdots d_{n-1}$ choices.
:::

Now count the same subgroups by their groups $A = \mathbb Z^n/N$, as with the coloured paper. For each $A$ there are $\frac Es$, where $E$ is the number of lists of $n$ elements that generate $A$.

:::try strange
Divide both counts by $p^{nm}$ and let $n$ grow, while $m$ stays fixed. What do you get on the two sides?
+++ A hint
On the side of the groups there are only finitely many $A$ with $p^m$ elements. What happens to $\frac E{|A|^n}$?
+++ Another hint
On the other side $nm = ne_1 + ne_2 + \dots + ne_n$. What is left in the exponent?
+++ Ours
*The groups.* $|A|^n = p^{nm}$, and $\frac E{|A|^n}$ is the probability that $n$ random elements generate $A$, which goes to $1$. So this side goes to the sum of the weights $\frac1s$ of all commutative groups with $p^m$ elements.

*The triangles.* The exponent is $(n - i)e_i - ne_i = -ie_i$ for each $i$. So one gets the sum of
$$p^{-(e_1 + 2e_2 + 3e_3 + \dots + ne_n)}$$
over all lists with $e_1 + \dots + e_n = m$. If $n$ grows, more lists are allowed, and the sum goes to the one over all lists $e_1, e_2, e_3, \dots$ with the sum $m$.
:::

What does such a list mean? Take $e_1$ copies of $\mathbb Z/p$, $e_2$ copies of $\mathbb Z/p^2$, $e_3$ copies of $\mathbb Z/p^3$, and so on. That is a commutative group $B$ with $m$ cyclic pieces, and it has $p^{e_1 + 2e_2 + 3e_3 + \dots}$ elements. So the term is $\frac1{|B|}$! And [every commutative group whose number of elements is a power of $p$ is such a product in exactly one way](A:grp.abelian.type-of-p-group-unique).

:::law A strange formula
Take all commutative groups whose number of elements is a power of $p$, one of each shape. Then the sum of $\frac1{\text{number of symmetries}}$ is equal to the sum of $\frac1{\text{number of elements}}$.
:::

Philip Hall found this in $1938$. For a single group the two numbers have little to do with each other. $(\mathbb Z/2)^3$ has $8$ elements and $168$ symmetries, and $\mathbb Z/8$ has $8$ elements and $4$ symmetries. Only the sums agree. More exactly, the groups with $p^m$ elements on the one side weigh as much as the groups with $m$ cyclic pieces on the other.

:::try check
Check it for $m = 1$ and $m = 2$.
+++ A hint
For $m = 1$ there is one group on the left, and on the right there are infinitely many.
+++ Ours
$m = 1$: on the left $\mathbb Z/p$ with the weight $\frac1{p-1}$. On the right all $\mathbb Z/p^i$ with $i \ge 1$, and $\frac1p + \frac1{p^2} + \dots = \frac1{p-1}$.

$m = 2$: on the left $\mathbb Z/p^2$ and $(\mathbb Z/p)^2$,
$$\frac1{p^2-p} + \frac1{(p^2-1)(p^2-p)} = \frac{p^2}{(p^2-1)(p^2-p)} = \frac p{(p^2-1)(p-1)} .$$
On the right all $\mathbb Z/p^i \times \mathbb Z/p^j$ with $i \ge j \ge 1$. Put $i = j + l$. The sum over all $j \ge 1$ and $l \ge 0$ of $p^{-2j}p^{-l}$ is
$$\frac1{p^2-1} \cdot \frac p{p-1} .$$
:::

:::try product
Show that the weights of all these groups together are $\frac1{c_p}$. So nothing is lost: the probabilities $\frac{c_p}s$ add up to $1$.
+++ A hint
Calculate the sum of all $\frac1{|B|}$ as a product, one factor for each kind of cyclic piece.
+++ Ours
The sum of $p^{-e_1}p^{-2e_2}p^{-3e_3}\cdots$ over all lists is the product of the sums over each $e_i$, because all terms are positive and one can multiply out. The sum over $e_i$ is $1 + p^{-i} + p^{-2i} + \dots = \frac1{1 - p^{-i}}$. So one gets
$$\frac1{1 - p^{-1}} \cdot \frac1{1 - p^{-2}} \cdot \frac1{1 - p^{-3}} \cdots = \frac1{c_p} .$$
(With $e_1, \dots, e_n$ alone one gets the product of the first $n$ factors, and these grow to $\frac1{c_p}$.)
:::

## Where it ends

The weight is not a law of nature. It counts how often a shape occurs *if all forms are equally likely*. That is an assumption, and it can be wrong.

:::try grow
A network of five towns grows. First there is one town. Each new town is joined to one of the older ones, each equally likely. How often does one get a star, a chain, a fork?
+++ A hint
There are $1 \cdot 2 \cdot 3 \cdot 4 = 24$ ways to grow, all equally likely. How many of them give a star? How many a chain?
+++ Ours
*A star.* The second town is joined to the first. Then either all later ones are joined to the first or all to the second. So there are $2$ ways.

*A chain.* It has two ends at each moment. The third town can go to either end, and so can the fourth and the fifth. So there are $2 \cdot 2 \cdot 2 = 8$ ways.

*A fork.* The other $14$.

So the star comes with the probability $\frac1{12}$, and not $\frac1{25}$, and fork and chain do not come equally often.
:::

Here not all networks with names are equally likely, because the age of the towns plays a part. In nature things usually grow. So one must first ask how they were made.

And there are other limits.

- *Without end.* The group $\mathbb Z$ has two symmetries, so its weight would be $\frac12$. But with infinitely many elements there are infinitely many ways to give the names, and the law says nothing about how often $\mathbb Z$ occurs.
- *Without order.* For all groups with $n$ elements, commutative or not, the weights give the number of tables divided by $n!$. But nobody knows a simple formula for it. The way over the triangles used that the groups are commutative.
- *Without weights.* If one counts shapes and does not weigh them, there is usually no nice formula. For the drawings on $n$ points the weights together are simply $\frac{2^{n(n-1)/2}}{n!}$, and for the number of shapes one needs a long sum.

:::answer 3
Symmetries say how often the same thing is described. So one divides by them. This is right wherever all descriptions are equally likely, for networks, for tables, and for groups made of random numbers, even for all of them at once.
:::

# Your turn
@ What must be divided by what?

:::try sixtowns
Six towns are joined by five roads, so that one can get from each to each. There are $6^4 = 1296$ such networks. Find all shapes, and prove that none is missing.
+++ A hint
Order them by the largest number of roads at a town.
+++ Ours
The weights must add up to $\frac{1296}{720} = \frac95$.

The star has $5! = 120$ symmetries. If one town has four roads, one of its neighbours has another road, and the three other neighbours can be exchanged: $6$. If two towns have three roads each, they are joined, and each has two more neighbours: $2 \cdot 2 \cdot 2 = 8$. If exactly one town has three roads, three chains with the lengths $1, 1, 3$ or $1, 2, 2$ go out from it, and there are $2$ symmetries in each case. The chain has $2$. So
$$\tfrac1{120} + \tfrac16 + \tfrac18 + \tfrac12 + \tfrac12 + \tfrac12 = \tfrac{1 + 20 + 15 + 180}{120} = \tfrac{216}{120} = \tfrac95 .$$
These six are all.
:::

:::try fewclasses
In a finite group $G$ call two elements *alike* if $y = gxg^{-1}$ for some $g$ in $G$. Let there be $k$ classes of elements that are alike. Show that for a given $k$ there are only finitely many finite groups, if one counts groups of the same shape once.
+++ A hint
The renamings are now the maps $x \mapsto gxg^{-1}$, one for each $g$. What is the total weight?
+++ Another hint
$1 = \frac1{c_1} + \dots + \frac1{c_k}$ with whole numbers. How large can the smallest of them be?
+++ Ours
The things are the $|G|$ elements of $G$, and there are $|G|$ renamings, one for each $g$. The symmetries of $x$ are the $g$ that commute with $x$. If $c_1, \dots, c_k$ are their numbers for the $k$ classes, the weights give
$$\frac1{c_1} + \dots + \frac1{c_k} = \frac{|G|}{|G|} = 1 .$$

A positive fraction $q$ can be written as a sum of $k$ fractions $\frac1c$ in only finitely many ways. For $k = 1$ that is clear. In general the largest of the $k$ fractions is at least $\frac qk$, so its $c$ is at most $\frac kq$. For each of these finitely many $c$ the rest $q - \frac1c$ is a sum of $k - 1$ such fractions, in finitely many ways.

So for a given $k$ only finitely many numbers $c$ can occur. The element $1$ commutes with everything, so one of them is $|G|$. So $|G|$ is bounded. And there are only finitely many tables with a given number of letters. ([Edmund Landau proved this in $1903$.](A:grp.actions.finitely-many-groups-with-k-classes))
:::

:::try polynomials
Let $p$ and $r$ be prime numbers. The field with $p^r$ elements has the $r$ symmetries $x \mapsto x, x^p, x^{p^2}, \dots, x^{p^{r-1}}$, and exactly the elements of the small field $\mathbb Z/p$ stay in their places under all of them. How many irreducible polynomials $X^r + \dots$ of degree $r$ are there with coefficients in $\mathbb Z/p$? You may use that each of them has a root in the field with $p^r$ elements.
+++ A hint
Take an element $x$ that does not lie in $\mathbb Z/p$. Which symmetries leave it alone?
+++ Another hint
What are the coefficients of $(X - x)(X - x^p)\cdots(X - x^{p^{r-1}})$?
+++ Ours
There are $p^r - p$ elements outside $\mathbb Z/p$. The symmetries that leave such an $x$ alone form a subgroup of a group with $r$ elements. As $r$ is prime and $x^p \ne x$, only the trivial one does. So these elements fall into $\frac{p^r-p}r$ classes with $r$ elements each.

Let $x, x^p, \dots$ be a class, and let $F$ be the product of all $X - x^{p^i}$. The map $x \mapsto x^p$ only rearranges the factors, so the coefficients stay in their places and lie in $\mathbb Z/p$. If a polynomial with coefficients in $\mathbb Z/p$ has the root $x$, it has all of the class as roots, so it is a multiple of $F$. So $F$ is irreducible. And each irreducible polynomial $X^r + \dots$ has a root $x$ in the large field. This $x$ is not in $\mathbb Z/p$, because $r \ge 2$. So the polynomial is a multiple of the $F$ for the class of $x$, and has the same degree. So it is $F$.

So there are $\frac{p^r - p}r$. For $p = 2$, $r = 3$ there are two, $X^3 + X + 1$ and $X^3 + X^2 + 1$.
:::

:::try nineteen
Let $S$ be the group of the $60$ even rearrangements of five things. It is simple, not commutative, and [it has $120$ symmetries](A:grp.zoo.a5-automorphisms). Of the $3600$ pairs of elements, [$2280$ generate $S$](A:comb.chains.eg-a5). Let $S^k$ be the group of all lists of $k$ elements of $S$. For which $k$ can one generate $S^k$ with only two elements?
+++ A hint
Two elements of $S^k$ are $k$ pairs of elements of $S$. What happens if a symmetry of $S$ carries one of the pairs to another one?
+++ Another hint
How many pairs that generate $S$ are really different?
+++ Ours
*For $k \le 19$ and no others.*

Two elements of $S^k$ are $k$ pairs $(a_1, b_1), \dots, (a_k, b_k)$. If they generate $S^k$, each pair generates $S$. And no symmetry $\varphi$ of $S$ carries a pair $(a_i, b_i)$ to another one $(a_j, b_j)$. For otherwise $x_j = \varphi(x_i)$ would be true for all lists that one can make, and that is not all of $S^k$. A symmetry that leaves a generating pair alone changes nothing. So the $2280$ pairs form $\frac{2280}{120} = 19$ classes, and $k \le 19$.

Conversely take $k$ pairs from different classes, and let $H$ be the group that they generate. We show by induction that $H = S^k$. For $k = 1$ this is clear. By induction $H$ gives every list in the first $k - 1$ places. The elements $y$ for which $(1, \dots, 1, y)$ lies in $H$ form a normal subgroup of $S$, because $H$ gives every element in the last place. As $S$ is simple, it is $S$ or $1$. If it is $S$, then $H = S^k$.

If it is $1$, the first $k - 1$ entries determine the last one, and this gives a homomorphism $f$ from $S^{k-1}$ onto $S$. The image of each of the $k - 1$ factors is a normal subgroup of $S$, so it is $S$ or $1$. The images of different factors commute, and $S$ is not commutative. So only one factor, say the $i$th, has the image $S$, and $f$ is a symmetry $\varphi$ of $S$, applied to the $i$th entry. So $\varphi$ carries $(a_i, b_i)$ to $(a_k, b_k)$, and they lie in the same class, against our choice.
:::

So two elements can generate a group with $60^{19}$ elements, and for one factor more, two are not enough. Philip Hall found this in $1936$.

## Still open

To each whole number $d \ge 1$ that is not divisible by a square belongs a finite commutative group, the *class group* of the numbers made of $\sqrt{-d}$. It says how far these numbers are from having unique prime factors. One can calculate it for many $d$, and there is nothing random in it. Around $1983$ Henri Cohen and Hendrik Lenstra looked at tables of such groups. They saw that the number of elements was divisible by $3$ in about $43$ of a hundred cases, and not in a third of the cases, as one might think. But $1 - c_3 = 0.4398\dots$!

So they supposed: *for each odd prime number $p$ the $p$-part of the class group behaves like a group made of random rules. Each group occurs in proportion to $\frac1s$.* More than forty years later this is, in the words of [a survey of 2026](https://arxiv.org/abs/2606.06024), for the most part still unproven. A small part is known. The average number of ways to map the class group onto $\mathbb Z/3$ is $1$, as in our task on averages. Harold Davenport and Hans Heilbronn proved this in $1971$.

And what about all finite groups? Of the nearly fifty thousand million shapes of groups with at most $2000$ elements, [more than $99$ of a hundred have exactly $1024$ elements](A:grp.classification.eg-census-of-small-groups). It is believed that nearly all finite groups have a power of $2$ as the number of their elements. Nobody has proved it.

:::ours
How often does a thing occur? First count its descriptions. If every description is equally likely, a thing with $s$ symmetries has an $s$th part of what it would have without any. So the star is rare, and so is the table of the most symmetric group.

One need not see the names. A group that comes out of random numbers has never been given a name. But we know it only by the maps that lead to it, and these are repeated by its symmetries. So the same $\frac1s$ appears.

If one adds one divided by the symmetries, one gets simple results: $e$ for all finite sets, a product for all commutative groups with a power of $p$ elements. If one adds $1$ for each shape, the results are seldom simple. The symmetries are not an ornament of the things. They belong to the way in which one counts them.

And if the descriptions are not equally likely, all this is wrong.
:::
