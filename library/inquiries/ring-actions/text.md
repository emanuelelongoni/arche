title: A ring at work
question: What is a ring, seen through what it acts on?
design: ring-actions
needs: remainders (clock arithmetic), complex numbers as points of the plane, two by two matrices, derivatives of polynomials, abelian groups and additive maps; the reading dev.mod.first.action.what-a-ring-does helps
colour: #84322b
form: chapters

# Nine at the table
@ Who sits with whom?

Nine friends want to play bridge. Four people sit at a table, two against two. So in each round there are two tables, and one person looks on. After nine rounds everybody should have looked on once. And they want it to be fair: *every two of them play together as partners exactly once, and against each other exactly twice.*

Is that possible? At least the numbers allow it. In nine rounds there are eighteen tables with two partnerships each, and $36$ partnerships is just what nine people can form. One could write down one round after the other and hope. It is easy to get stuck.

There is a better way. Sit down only once. For the following rounds everybody *moves on*.

Begin with five friends. They have the numbers $0$ to $4$, like the hours on a small clock. In the first round $0$ looks on, and the others sit at one table. In the next round everybody takes the seat of the person whose number is one lower: where $1$ sat, now $2$ sits, and after $4$ comes $0$.

:::piece seats
:::

*Tap the players in turn: two partners, then the two who play against them. Then look at all the rounds.* With nine players the numbers are pairs, and each round adds the same pair to all of them, where after $2$ comes $0$ again. The thick lines join partners, the thin ones join opponents.

:::try five
There are three ways to divide $1, 2, 3, 4$ into two pairs of partners. Which of them is fair, and why only this one?
+++ A hint
When do $3$ and $4$ play together, if $1$ and $2$ did in the first round?
+++ Ours
Partners $1, 4$ against $2, 3$.

Moving on does not change the *difference* of two players. If $1$ and $2$ are partners in the first round, then later $2$ and $3$ are, $3$ and $4$, $4$ and $0$, $0$ and $1$: all pairs with the difference $1$ or $-1$, each once. So the two pairs of partners must have different differences, one $\pm1$ and the other $\pm2$.

With $1, 2$ and $3, 4$ the differences are $\pm1$ and $\pm1$. With $1, 3$ and $2, 4$ they are $\pm2$ and $\pm2$. With $1, 4$ and $2, 3$ they are $\pm3$, which is $\pm2$ on this clock, and $\pm1$. So this is the only way. The four pairs of opponents are then $1, 2$ and $1, 3$ and $4, 2$ and $4, 3$, with the differences $\pm1, \pm2, \pm2, \pm1$: each twice, as it should be.
:::

So one need not look at all the rounds. One round is enough, if one looks at differences.

:::try differences
Let the players be the elements of any finite collection in which one can add and subtract, and let everybody move on by adding the same element. What must hold for the differences at the tables of the first round, so that everything is fair?
+++ Ours
Two players $x$ and $y$ are partners in some round exactly if there is a pair of partners $a, b$ in the first round and an $s$ with $x = a + s$ and $y = b + s$, or the other way round. Then $x - y = \pm(a - b)$. And if $x - y = a - b$, there is exactly one such $s$, namely $x - a$.

So count for each pair of partners in the first round both differences, $a - b$ and $b - a$. *Every element except $0$ must occur exactly once in this list.* In the same way one lists both differences for all pairs of opponents, and there every element except $0$ must occur exactly twice.
:::

With nine friends one now has to choose well only once. Trying is allowed, and there are not too many cases. But there is a choice that one can see at once, if the players stand in a square, and then the same idea seats thirteen.

:::try nine
Find a fair first round for the nine pairs $(a, b)$ with $a, b \in \{0, 1, 2\}$. The player $(0, 0)$ looks on.
+++ A hint
In the solution for five, partners are opposite: $4 = -1$ and $3 = -2$. Put opposite players together here too. That makes four pairs. Which two pairs sit down at one table?
+++ Another hint
Write the numbers as $0, 1, -1$. Then the players stand on a small square grid round $(0, 0)$. What moves this grid without moving the middle?
+++ Ours
Turn the square by a quarter turn. It carries $(a, b)$ to $(-b, a)$. Somebody at $(1, 0)$ comes to $(0, 1)$, then to $(-1, 0)$, then to $(0, -1)$. These four sit at one table, each opposite to the partner. The other table consists of the four corners $(1, 1), (-1, 1), (-1, -1), (1, -1)$.

The partners have the differences $\pm(2, 0), \pm(0, 2), \pm(2, 2), \pm(-2, 2)$. These are all eight elements other than $(0, 0)$, each once. The opponents at the first table have the differences $\pm(1, -1)$ and $\pm(1, 1)$, each at two pairs, and at the second table $\pm(2, 0)$ and $\pm(0, 2)$, each at two pairs. So every element occurs twice.
:::

What did the work here? A way of moving the players that, done twice, sends everybody to the opposite one. On the clock with five hours "times $2$" does that, since $2 \cdot 2 = 4 = -1$. On the clock with thirteen hours it is "times $5$", since $5 \cdot 5 = 25 = -1$. Nobody is turned on a clock in the ordinary sense. But whoever does it twice has reversed the sign of everything.

Call a map $f$ of a collection to itself a **quarter turn** if $f(x + y) = f(x) + f(y)$ for all $x, y$ and $f(f(x)) = -x$ for all $x$.

:::law Tables from a quarter turn
Let $G$ be a finite abelian group with an odd number of elements, more than one, and let $f$ be a quarter turn of $G$. In the first round $0$ looks on. For every $x \ne 0$ the four elements $x, f(x), -x, -f(x)$ sit at a table, with $x$ and $-x$ as partners. In the other rounds all players move on by adding the same element, and each element of $G$ has its round. Then every two players are partners exactly once and opponents exactly twice.
:::

:::try law
Prove it. First show that there really are four different people at each table, and that nobody has two seats.
+++ A hint
If $2x = 0$ and the number of elements is odd, then $x = 0$.
+++ Another hint
For the opponents look at $f - 1$, the map that sends $x$ to $f(x) - x$. What is $(f - 1)$ followed by $(f + 1)$?
+++ Ours
In a group with an odd number $n$ of elements $nx = 0$ for all $x$. So $2x = 0$ gives $x = 0$, and "times $2$" is one to one, so it reaches everything.

*Four people.* Let $x \ne 0$. If $x = -x$, then $2x = 0$. If $f(x) = x$, then $-x = f(f(x)) = x$. If $f(x) = -x$, then $-x = f(f(x)) = f(-x) = x$. None of this is possible. So $x, f(x), -x, -f(x)$ are different. The map $f$ leads round in this circle of four, and two such circles are equal or have nothing in common.

*Partners.* The partners $x, -x$ have the differences $2x$ and $-2x$, and $f(x), -f(x)$ have $2f(x)$ and $-2f(x)$. Over all tables this is the list of all $2y$ with $y \ne 0$, each once. So it is every element other than $0$, once.

*Opponents.* Put $d = f(x) - x$. Then $f(d) = -x - f(x)$. Neighbours in the circle $x, f(x), -x, -f(x), x$ have the differences $d, f(d), -d, -f(d)$, taken in the direction of the circle. Together with the opposite signs each of these four occurs twice. And $d$ runs through everything when $x$ does: from $d$ one gets back $d + f(d) = -2x$, so $x \mapsto d$ is one to one. So every element other than $0$ occurs exactly twice.
:::

So thirteen friends can play too, and $25$, and $169$. The law was invented for a game of cards. But it has a strange guest: a map whose square is $-1$.

[The question of fair tables](https://arxiv.org/abs/1911.07189) was asked by E. H. Moore in 1896, for the game of whist. Since the 1970s one knows that there are such plans for all numbers of players that leave $0$ or $1$ on division by $4$. (If the number is divisible by $4$, nobody looks on.)

:::answer 0
Numbers are there for counting and calculating. Here the numbers $2$ and $5$ did something else: they moved people. **What is a ring, seen through what it acts on?** If you do not know the word "ring", write down what a collection of such moves must be able to do, to deserve a name.
:::

# A root of minus one
@ Where is there a quarter turn?

Seven friends cannot play in this way, since seven is not one more than a multiple of four. But perhaps there is a quarter turn among the seven all the same, and only the tables are missing?

:::piece turns
:::

*Look for a quarter turn on the clocks with $7$, $10$, $17$, $21$ and $25$ hours.*

On a clock each map that respects addition is "times $m$", where $m$ is the hour to which $1$ goes. So one can go through all of them. On the clock with seven hours there is none. On the one with $21$ there is none either, though $21 = 4 \cdot 5 + 1$.

But a collection need not be a clock. There are others with $9$ elements, with $25$, with $49$.

:::try count
Let $p$ be a prime number that leaves $3$ on division by $4$, and let $G$ be an abelian group with $p^k$ elements that has a quarter turn. Show that $k$ is even. For $21 = 3 \cdot 7$, which elements of the group would you look at?
+++ A hint
The circles of four from the tables.
+++ Ours
The number $p^k$ is odd. So all elements other than $0$ stand in circles of four, and $p^k$ leaves $1$ on division by $4$. Now $p$ leaves $3$, $p^2$ leaves $1$, $p^3$ leaves $3$, and so on. So $k$ is even.

In a group with $21$ elements look at those with $3x = 0$. There are $3$ of them. If $3x = 0$, then $3f(x) = f(3x) = 0$. So $f$ stays within these three, and would be a quarter turn of them. But $3$ is not $1$ more than a multiple of $4$.
:::

The same step works for every size. In a finite abelian group $G$ the elements that are killed by some power of $p$ form a group of their own, and its size is [the largest power of $p$](A:grp.abelian.primary-decomposition-finite-components) that divides the size of $G$. A quarter turn of $G$ does not lead out of it.

:::law Which sizes have a quarter turn
Let $n \ge 1$. There is an abelian group with $n$ elements and a quarter turn if and only if every prime number that leaves $3$ on division by $4$ divides $n$ an even number of times.
:::

:::try sizes
One half is done. For the other half, find a quarter turn for $2$ elements, for $p$ elements if $p$ leaves $1$ on division by $4$, and for $q^2$ elements for every prime $q$. How does one put them together?
+++ A hint
For $p$ look up [when $-1$ is a square](A:nt.reciprocity.minus-one). For $q^2$ you know it from $q = 3$.
+++ Ours
On the clock with $2$ hours $-x = x$. So the map that changes nothing is a quarter turn.

If $p$ leaves $1$ on division by $4$, then there is an $m$ with $m^2 = -1$ on the clock with $p$ hours, and "times $m$" is a quarter turn.

For $q^2$ take the pairs $(a, b)$ of hours on the clock with $q$ hours and the map $(a, b) \mapsto (-b, a)$.

From two groups one makes the group of all pairs, with a quarter turn in each place. Its size is the product. If $n$ is as in the law, it is a product of factors $2$, factors $p$ and factors $q^2$, and for $n = 1$ there is nothing to do.
:::

## One move makes many

With a quarter turn $f$ one has more than one map. One can do nothing, which we write as $1$. One can do $f$ twice, which is $-1$. And one can *add* maps: $2 + f$ is the map that sends $x$ to $2x + f(x)$.

:::try combine
Let $f$ be a quarter turn of an abelian group, and let $a, b, c, d$ be whole numbers. Do first $c + df$ and then $a + bf$. Write the result again in the form "number plus number times $f$". Which calculation do you recognise?
+++ Ours
The map $a + bf$ sends $cx + df(x)$ to
$$acx + adf(x) + bcf(x) + bd f(f(x)),$$
and $f(f(x)) = -x$. So
$$(a + bf)(c + df) = (ac - bd) + (ad + bc)f .$$
This is how complex numbers are multiplied. Nobody has invented a number whose square is $-1$. There is a *move* whose square is $-1$, and all the rest follows.
:::

On the clock with $5$ hours $f$ is "times $2$" and $1 + 2f$ is "times $5$", so it crushes everything to $0$. In the square of nine no $a + bf$ does that, unless $a$ and $b$ are both divisible by $3$. In the plane, with the real quarter turn, only $0$ does it. It is always the same calculation, and it is at work in different places.

What did we need, to calculate in this way with moves?

:::try additive
Let $G$ be an abelian group. We look at all maps $f : G \to G$ with $f(x + y) = f(x) + f(y)$. Show that the sum $f + g$ is such a map again. At which point do you need that $x + y = y + x$? Then decide which of these two rules needs that the maps are additive, and which holds for all maps:
$$(f + g)h = fh + gh, \qquad f(g + h) = fg + fh .$$
+++ Ours
$(f + g)(x + y) = f(x) + f(y) + g(x) + g(y)$, and this should be $f(x) + g(x) + f(y) + g(y)$. So the two terms in the middle have to change places. That is allowed since $G$ is abelian.

*First rule.* $(f + g)h$ sends $x$ to $f(h(x)) + g(h(x))$, by the definition of a sum. So does $fh + gh$. This holds for all maps.

*Second rule.* $f(g + h)$ sends $x$ to $f(g(x) + h(x))$. That this is $f(g(x)) + f(h(x))$ is just what it means that $f$ is additive.
:::

So the additive maps of an abelian group to itself can be added, subtracted and done one after the other. There is a map $1$ that changes nothing, the brackets in a product do not matter, and the two rules just proved hold. *These are the laws of a ring, and here none of them had to be demanded.* Only one law that one knows from numbers is missing: $fg$ and $gf$ may be different.

:::read R:dev.mod.first.action.what-a-ring-does | What does it mean that a ring acts?
Every ring is a ring of additive maps, and the group on which it acts can be the ring itself. That is the other half of the story.
:::

A ring can act on a group in several ways, or not at all. Two examples show how different this can be.

:::try ways
How many quarter turns has the clock with $5$ hours? How many has the square of nine? Then the other question: a *half* is an additive map $h$ with $h + h = 1$. How many halves can an abelian group have?
+++ A hint
In the square of nine a quarter turn is known if one knows where $(1, 0)$ goes. Where may it not go?
+++ Another hint
Let $h$ and $k$ be halves. Write $h = h(k + k)$.
+++ Ours
On the clock with $5$ hours there are two, "times $2$" and "times $3$".

In the square let $e = (1, 0)$. If $f(e) = ce$ with a number $c$, then $-e = f(f(e)) = c^2e$, and no square is $-1$ on a clock with $3$ hours. So $f(e)$ is one of the $9 - 3 = 6$ elements that are not multiples of $e$. Each of them is possible: if $u$ is not a multiple of $e$, every element is $ae + bu$ in exactly one way, and $ae + bu \mapsto au - be$ is a quarter turn. So there are six.

Halves: $h = h1 = h(k + k) = hk + hk = (h + h)k = 1k = k$. So there is *at most one*. In the square of nine it is "times $2$", and on the clock with two hours there is none.
:::

A half has no choice, because it is tied to what is already there. A quarter turn is something new, and its place has to be chosen.

:::found
- The additive maps of an abelian group to itself form a ring
- A root of $-1$ that is a move, and the sizes of the groups on which there is one
- Some rings act on a given group in many ways, some in at most one
:::

# A grid that fits into itself
@ Which drawings know more than whole numbers?

Draw a regular grid of dots on paper, and the same grid once more on a transparent sheet, larger and turned. Put it on the paper so that the two middle dots coincide. Can it happen that *each* dot on the sheet lies on a dot of the paper?

With an enlargement by $2$ or $3$ and no turn it is always so. With a turn it depends on the grid.

:::piece grid
:::

*Tap the dot to which the dot $1$ beside the middle shall go. The whole grid is turned and stretched with it. Find all the dots that one may choose, for each of the five grids.*

Let us describe the plane by complex numbers. Then "turn and stretch" is multiplication by a complex number $z$. We scale and turn the grid so that one of its dots next to the middle is $1$. With a second dot $\tau$ that is not real, the grid is
$$L = \{\, p + q\tau : p, q \text{ whole numbers} \,\}.$$
We ask for which $z$ each $z \cdot v$ with $v \in L$ lies in $L$ again. Such a $z$ is itself a dot, because $1$ goes to $z$. We say that $z$ *fits*.

If $z$ and $w$ fit, so do $z + w$, $-z$ and $zw$. So the $z$ that fit are a ring again. The whole numbers always belong to it. In the grid of squares all $a + bi$ do.

:::try root
Suppose that some $z$ fits that is not a whole number. Show that $\tau$ is a root of a quadratic equation $a\tau^2 + b\tau + c = 0$ with whole numbers $a, b, c$ and $a \ne 0$.
+++ A hint
$z = p + q\tau$, and $z\tau$ is a dot too.
+++ Ours
Let $z = p + q\tau$ and $z\tau = r + s\tau$. Since $z$ is not a whole number, $q \ne 0$. Then $p\tau + q\tau^2 = r + s\tau$, that is
$$q\tau^2 + (p - s)\tau - r = 0 .$$
:::

:::try slanted
Now let $a\tau^2 + b\tau + c = 0$, where $a > 0$ and no whole number greater than $1$ divides all three of $a, b, c$. Show that $p + q\tau$ fits exactly if $a$ divides $q$. In the piece, which of the grids has an $a$ that is not $1$?
+++ A hint
It is enough to look at $q\tau \cdot \tau$.
+++ Ours
The number $p$ fits. So $p + q\tau$ fits if and only if $q\tau$ does. It sends $1$ to the dot $q\tau$, and $\tau$ to
$$q\tau^2 = -\frac{qb}a\tau - \frac{qc}a .$$
This is a dot if and only if $a$ divides $qb$ and $qc$. (A point of the plane is $x + y\tau$ with real $x, y$ in only one way.) If $a$ divides $q$, that is so. Conversely let $a$ divide $qb$ and $qc$. It divides $qa$ anyway. Since $a, b, c$ have no common divisor, there are whole numbers $u, v, w$ with $ua + vb + wc = 1$. So $a$ divides $q = uqa + vqb + wqc$.

It is the slanted grid. There $2\tau^2 + \tau + 2 = 0$, and only the dots in every second row can be chosen.
:::

:::law Which grids know more than whole numbers
For the grid $L$ of all $p + q\tau$ with a $\tau$ that is not real, only the whole numbers fit, unless $\tau$ is a root of a quadratic equation with whole coefficients. If it is, with $a\tau^2 + b\tau + c = 0$, $a > 0$ and no common divisor of $a, b, c$ greater than $1$, then the numbers that fit are $p + q \cdot a\tau$ with whole $p, q$.
:::

The last grid in the piece has $\tau = i\sqrt[3]2$. Its square is $-\sqrt[3]4$, which is not a fraction. If $a\tau^2 + b\tau + c = 0$, then the imaginary part gives $b = 0$, and then $a\sqrt[3]4 = c$ gives $a = 0$. So nothing fits there but whole numbers, though the eye sees no difference from its neighbour, the grid of rectangles $1$ by $\sqrt2$.

There are only countably many quadratic equations with whole coefficients. So *nearly all grids know only whole numbers*. For an additive group alone this cannot be seen: as groups all these grids are the same, pairs of whole numbers. Only when one asks which turns and stretchings work on them do they show who they are.

## Back to the table

The larger grid, lying on the paper, leaves many dots uncovered. The piece says how many.

:::try share
Let $z \ne 0$ fit. Show that the dots of $L$ fall into $|z|^2$ classes, where two dots are in the same class if their difference is a dot of $zL$. (So one dot in $|z|^2$ is hit.)
+++ A hint
Count dots in a large disc. How many dots has a grid with cells of area $A$ there, roughly?
+++ Ours
Let $A$ be the area of a cell of $L$. In a disc with a large radius $R$ there are about $\pi R^2/A$ dots of $L$: each dot has its cell, and the cells fill the disc up to a strip along the rim, whose area is at most a fixed number times $R$.

The grid $zL$ is turned and stretched by the factor $|z|$. Its cells have the area $|z|^2A$. So it has about $\pi R^2/(|z|^2A)$ dots in the disc. Each class is a copy of $zL$, moved by some dot. So it has about equally many, in the same sense.

If there were more than $|z|^2$ classes, say $k$ of them with $k > |z|^2$, they would together have more dots than there are, as soon as $R$ is large. So there are finitely many classes, and their number is the quotient, $|z|^2$.
:::

Take the grid of squares and $z = 2 + i$. Then $|z|^2 = 5$. There are five classes of dots. They can be added, as hours can. And the quarter turn of the paper moves the classes, because $i \cdot zL = zL$. *So these classes are five players with a quarter turn.* If you paint the dots of the paper with five colours, each colour a class, and walk round the middle on the four nearest dots, then you meet the four colours other than that of the middle: a table of four, and the partners are opposite.

:::try thirteen
Seat thirteen players with the help of the paper. Which $z$ do you take? What about $9$ players, and what about $25$?
+++ Ours
$z = 3 + 2i$ with $|z|^2 = 13$. The thirteen classes have a quarter turn, and this gives the tables.

For $9$ players $z = 3$. Two dots are in the same class if both coordinates differ by multiples of $3$. That is the square of nine.

For $25$ one may take $z = 5$ or $z = 3 + 4i$. With $z = 5$ one gets pairs of hours on the clock with five hours. With $3 + 4i$ one gets a clock with $25$ hours: the class of $1$ runs through all classes, because $m$ lies in $zL$ only if $m(3 - 4i)/25$ is a dot, and so only if $25$ divides $m$. These are two different groups, each with a quarter turn.
:::

Every sum $a^2 + b^2$, other than $0$, is the size of a group with a quarter turn, by $z = a + bi$. That all sizes in the law arise in this way is an old theorem: [which numbers are sums of two squares](A:nt.q-series.two-squares).

:::answer 1
You have seen one ring on several collections, and one collection on which different rings can work. **What is a ring, seen through what it acts on?** What does the collection tell about the ring, and what does the ring tell about the collection?
:::

# Two buttons
@ How much can one do with two moves?

A machine stands in front of you, with a small screen of nine dots, the square of nine from the table. It has two buttons. Each button is a map of the nine dots to themselves that respects addition. You may press them one after the other, in any order, as often as you like. You may also add results, and subtract them. *What can one do with two such buttons?*

An additive map of this square is known as soon as one knows where $(1, 0)$ and $(0, 1)$ go. Both can go anywhere. So there are $9 \cdot 9 = 81$ maps.

:::piece maps
:::

*Choose two buttons, perhaps twice the same. Each of the $81$ cells is a map: its column says where $(1, 0)$ goes, its row where $(0, 1)$ goes. The cells in colour are the maps that one can make.* The buttons are

- *quarter turn*, $(a, b) \mapsto (-b, a)$,
- *mirror*, $(a, b) \mapsto (a, -b)$,
- *shear*, $(a, b) \mapsto (a + b, b)$,
- *forget*, $(a, b) \mapsto (a, 0)$,
- *turn and add*, $(a, b) \mapsto (a - b, a + b)$.

:::try two
Show by hand that with the quarter turn and the mirror one can make all $81$ maps.
+++ A hint
What does "one plus mirror" do?
+++ Ours
Let $T$ be the quarter turn and $M$ the mirror. $1 + M$ sends $(a, b)$ to $(2a, 0)$. Twice this map sends $(a, b)$ to $(4a, 0) = (a, 0)$. So we have "forget", $E$.

Now $TE$ sends $(a, b)$ to $(0, a)$. And $ET$ sends it to $E(-b, a) = (-b, 0)$, and $TET$ to $(0, -b)$. So we have four maps, each of which takes one coordinate and puts it into one place, up to sign. Every additive map $(a, b) \mapsto (ra + sb, ta + ub)$ is a sum of multiples of these four.
:::

Other pairs of buttons make much less. Look at mirror and shear. Both send $(1, 0)$ to itself. So whatever one makes from them by adding and composing sends $(1, 0)$ to a multiple of $(1, 0)$. The line $(0, 0), (1, 0), (2, 0)$ is *kept*, and nobody will ever get out of it. This is an obstacle that one sees. *Are there others?*

The quarter turn keeps no line. But alone it makes only $9$ of the $81$ maps.

:::try alone
Show that the maps $a + bT$ with $a, b \in \{0, 1, 2\}$ are the nine maps one can make from the quarter turn alone. Show that each of them except $0$ can be undone by another one of them. What does this mean for the picture in the piece?
+++ A hint
$(a + bT)(a - bT)$
+++ Ours
Sums and products of such maps are such maps, because $T^2 = -1$. So there are no others.

$(a + bT)(a - bT) = a^2 - b^2T^2 = a^2 + b^2$. On the clock with three hours a square is $0$ or $1$, and it is $0$ only for $0$. So $a^2 + b^2$ is $1$ or $2$ if $a, b$ are not both $0$. Both numbers can be undone: $1 \cdot 1 = 2 \cdot 2 = 1$.

In the picture there is exactly one coloured cell in each column: where $(1, 0)$ goes may be prescribed, and then the map is known. For if $r$ and $s$ send $(1, 0)$ to the same place, then $r - s$ sends it to $0$, so it cannot be undone, and so $r - s = 0$.
:::

So these nine maps are a little world in which one can add, subtract, multiply and divide by everything but $0$: a *field* with nine elements. And that is the only thing that can happen besides a kept line.

:::law Everything, or a field
Let $K$ be a field, for example the clock with $p$ hours for a prime number $p$, or the real or the complex numbers. Let $A$ be a collection of two by two matrices over $K$ that contains $1$ and all multiples of its elements, and with any two its sum and its product. If $A$ keeps no line through $0$, then either $A$ contains all matrices, or $A$ is a field, and then for any two vectors $v \ne 0$ and $w$ there is exactly one element of $A$ that sends $v$ to $w$.
:::

To *keep* a line means that every element of $A$ sends the line into itself.

:::try either
Prove it. First show that from each $v \ne 0$ one can reach every $w$. Then distinguish: does every element of $A$ other than $0$ have an inverse, or is there one that has none?
+++ A hint
The places that one can reach from $v$ form a subspace, and $A$ keeps it.
+++ Another hint
Suppose $a \ne 0$ has no inverse. Then $a$ sends $x$ to $\varphi(x)y$, with a fixed vector $y$ and a linear function $\varphi$ that takes numbers as values. What do you get if you let other elements of $A$ work before it and after it?
+++ Ours
*Reaching.* Let $v \ne 0$. The places $av$ with $a \in A$ form a subspace that contains $v$ and is kept by $A$. It is not a line. So it is everything.

*First case: every $a \ne 0$ in $A$ has an inverse.* If $av = bv$, then $a - b$ sends $v$ to $0$, so $a = b$. So to each $w$ there is exactly one $a$ with $av = w$. This means that $A$ has just as many dimensions as the plane, two. Let $a \in A$ be not a multiple of $1$. Then all elements of $A$ are $x + ya$ with $x, y \in K$, and such matrices commute with each other. The inverse of $a \ne 0$ lies in $A$: there is a $b \in A$ with $b(av) = v$, so $ba$ and $1$ agree at $v$, and so $ba = 1$. So $A$ is a field.

*Second case: some $a \ne 0$ has no inverse.* Then its image is a line, and $ax = \varphi(x)y$ with $y \ne 0$ and a linear function $\varphi \ne 0$. For $s, r \in A$ also $sar$ lies in $A$, and it sends $x$ to $\varphi(rx) \cdot sy$. Here $sy$ can be any vector. And $x \mapsto \varphi(rx)$ can be any linear function. For these functions form a subspace of the two-dimensional space of all linear functions, and it is not $0$. If it were only the multiples of $\varphi$, then $\varphi(x) = 0$ would give $\varphi(rx) = 0$ for all $r \in A$, and the line $\varphi = 0$ would be kept. So $A$ contains all maps $x \mapsto \psi(x)w$, and every two by two matrix is a sum of two of these.
:::

So two buttons fail to do everything only for a reason that one can name: they both keep a line, or together they are as tame as the numbers of a field.

:::try fiveclock
The matrix of the quarter turn also works on the clock with $5$ hours, on a square of $25$ dots. Does it keep a line there? What becomes of the little field?
+++ Ours
$T(1, 2) = (-2, 1) = (3, 1)$, and this is $3 \cdot (1, 2) = (3, 6)$. So the line through $(1, 2)$ is kept, and in the same way the one through $(1, 3)$, where $T$ is "times $2$". The maps $a + bT$ are now $25$. But they are not a field: $(T - 2)(T + 2) = T^2 - 4 = -5 = 0$, and neither factor is $0$.

That is so because $-1$ has the roots $2$ and $3$ on this clock. In the square over the clock with three hours there was no root, and so $T$ had to be something new.
:::

Over the complex numbers every matrix keeps some line, because it has an eigenvector. So one button alone never does, and the case of the field cannot occur, since every element of such a field, taken as a button by itself, would already keep a line. There, and for spaces of any finite dimension other than $0$, [Burnside's theorem](A:ring.noncomm.burnside) holds: matrices that together keep no subspace, except $0$ and the whole space, make everything.

:::found
- What one can reach from one element, and what one can do with all at once, are two questions
- In the plane there are only two reasons why one cannot do everything
:::

# Endless rooms
@ What if the space has no end?

Take now all polynomials in $x$ with rational coefficients, and two buttons. One differentiates: $D$ sends $f$ to $f'$. The other one multiplies by $x$. Besides, one may multiply by rational numbers and add, as before.

:::try reach
Show that from every polynomial $f \ne 0$ one can reach every polynomial $g$. So no subspace is kept, except $0$ and everything.
+++ A hint
First go down.
+++ Ours
Let $f$ have the degree $n$ and the leading coefficient $a \ne 0$. After $n$ derivatives there is the number $n!\,a$, and it is not $0$. Divide by it. Now there is $1$. From $1$ one gets $x$, $x^2$, and so on, and with sums and rational multiples every polynomial.
:::

In the plane this was nearly the whole story. Whoever reached everything could also do everything, or was in a field. Here the next surprise is waiting.

:::try value
Show that one *cannot* make the map that sends $f$ to its value $f(0)$, as a constant polynomial. First bring every map that one can make into the form
$$L = q_0(x) + q_1(x)D + q_2(x)D^2 + \dots + q_n(x)D^n,$$
where the $q_j$ are polynomials.
+++ A hint
Apply $D$ to $x f$. What does this say about the order in which one presses?
+++ Another hint
The map that sends $f$ to $f(0)$ sends $x, x^2, x^3, \dots$ all to $0$. Calculate $L(x^m)$ and look at the coefficient of $x^{m - k}$ for a fixed $k$. How does it depend on $m$?
+++ Ours
*The form.* By the product rule $(xf)' = f + xf'$. So $Dx = 1 + xD$. With this one can bring every $D$ behind every $x$, and a sum of terms $x^iD^j$ remains.

*The coefficient.* $D^j$ sends $x^m$ to $m(m - 1)\cdots(m - j + 1)x^{m - j}$. For a fixed whole number $k$, which may be negative, the coefficient of $x^{m - k}$ in $L(x^m)$ is
$$P_k(m) = \sum_j c_{j, k}\, m(m - 1)\cdots(m - j + 1),$$
where $c_{j, k}$ is the coefficient of $x^{j - k}$ in $q_j$. This is a polynomial in $m$.

Suppose that $L(x^m) = 0$ for $m = 1, 2, 3, \dots$ Then each $P_k$ has infinitely many zeros, so it is $0$ everywhere, and so also for $m = 0$. So $L(1) = 0$. But the map $f \mapsto f(0)$ sends $1$ to $1$.
:::

So there is a linear map that one cannot make, though one reaches everything from everywhere. What goes wrong is only that one wants to prescribe *infinitely many* values. For finitely many there is no obstacle.

:::law Any finite task can be done
Let $f_1, \dots, f_n$ be polynomials with rational coefficients, none of which is a combination of the others, and let $g_1, \dots, g_n$ be any polynomials. Then with $D$, $x$, rational numbers and sums one can make one map that sends $f_1$ to $g_1$, $f_2$ to $g_2$, and so on up to $f_n$ to $g_n$.
:::

This is a case of [the density theorem](A:ring.noncomm.density), which Nathan Jacobson found for all rings. It has one condition: nothing but numbers may stand in the way. For suppose that a linear map $c$ of the space *commutes* with both buttons. Then it commutes with everything one can make. If somebody asks to send $f$ to $g$, then $c(f)$ has to go to $c(g)$, and one has no choice any more.

:::try commuting
Show that the only additive maps $c$ of the polynomials to themselves that commute with $D$, with $x$ and with all rational numbers are "times a rational number". Which maps commute with the quarter turn of the square of nine? What does this have to do with the field of nine elements?
+++ A hint
Where does $c$ send the polynomial $1$?
+++ Ours
$D(c(1)) = c(D(1)) = c(0) = 0$. So $c(1)$ is a number $r$. Then $c(x^k) = x^kc(1) = rx^k$, and since $c$ commutes with sums and numbers, $c$ is "times $r$".

If $c$ commutes with the quarter turn $T$ and $c(1, 0) = (a, b)$, then $c(0, 1) = c(T(1, 0)) = T(a, b)$. So $c$ and $a + bT$ agree on $(1, 0)$ and on $(0, 1)$, and $c = a + bT$. So the nine maps that one can make are just the nine that commute with the button. They stand in their own way: if one knows where $(1, 0)$ goes, one knows everything.
:::

So a ring has a shadow, the maps that commute with all it does. *The smaller the shadow, the more the ring can do.*

## One button

With two buttons one can thus reach everything. Is one enough? With $D$ alone one does not get far: whoever begins with $x^2$ never sees $x^3$. And a button in a space of finite dimension over the complex numbers keeps a line.

For endless spaces this is one of the famous questions of the last century. Take all endless rows $(x_0, x_1, x_2, \dots)$ of complex numbers for which the sum of all $|x_k|^2$ is finite. A button shall be a linear map $T$ that makes no row longer than some fixed multiple of its length. What one can reach from a row $v$ now means: what one can come as near to as one likes, with $v$, $Tv$, $T^2v$ and their combinations. *Is there always a row $v \ne 0$ from which one cannot reach everything?* In other words, does each such $T$ keep a closed subspace, other than $0$ and the whole space?

For many kinds of maps the answer is yes. For other spaces Per Enflo and Charles Read found maps that keep nothing, the first of them in the 1970s. For this space, the most important one, nobody knew. In December 2026 a counterexample appeared: one button from which *every* row other than $0$ reaches everything. It was found by a machine, Anthropic's Claude, with a proof that another program has checked step by step. Terence Tao has written [an explanation of how one could have come upon it](https://arxiv.org/abs/2612.21477), and there the history can be read too. His first step is the one we took: do not look at subspaces, look at what one can reach.

:::answer 2
Some collections of maps can do everything, some only look as if they could, some are fields. **What is a ring, seen through what it acts on?** Try to include what the ring *cannot* do.
:::

:::found
- Two buttons from which one reaches every polynomial, and which still cannot do everything
- The maps that commute with a ring say what it cannot do
:::

# Two in one
@ Is twice as much always more?

Here is a trick with two boxes. An endless row $r_0, r_1, r_2, \dots$ of numbers can hold two endless rows: the first one in the places $0, 2, 4, \dots$ and the second one in the places $1, 3, 5, \dots$ Nothing is lost, and nothing is left over.

Write the moves down. $S_0$ puts a row into the even places and fills the odd ones with $0$. $S_1$ does the same with the odd places. $P_0$ and $P_1$ read the even and the odd places. Then
$$P_0S_0 = P_1S_1 = 1, \quad P_0S_1 = P_1S_0 = 0, \quad S_0P_0 + S_1P_1 = 1 .$$

From now on forget the rows, and keep the rules.

:::try pack
Let $R$ be any ring with four elements that satisfy these rules. Show that one element $c$ of $R$ can hold two elements $a, b$ of $R$: give a formula for $c$, and say how $a$ and $b$ are read from it. Can every element of $R$ be unpacked in this way?
+++ Ours
$c = S_0a + S_1b$. Then $P_0c = a$ and $P_1c = b$ by the first rules. Conversely every $c$ is packed in this way, with $a = P_0c$ and $b = P_1c$, for $S_0P_0c + S_1P_1c = c$ by the last rule. So elements of $R$ and pairs of elements of $R$ correspond to each other, and the correspondence respects sums.
:::

:::try room
In which rings is there no room for this? Show that the rules are impossible in a ring with $1 \ne 0$ in which $ab = ba$ always holds, and also in the ring of all $n$ by $n$ matrices over a field, $n \ge 1$.
+++ A hint
In both cases show first that $S_0P_0 = 1$.
+++ Ours
If multiplication is commutative, $S_0P_0 = P_0S_0 = 1$. For square matrices over a field [also](A:lin.exterior.surjective-injective) $P_0S_0 = 1$ implies $S_0P_0 = 1$.

Then the last rule gives $S_1P_1 = 0$. So $1 = 1 \cdot 1 = P_1S_1P_1S_1 = P_1(S_1P_1)S_1 = 0$. That is impossible.
:::

So a ring in which one thing holds two needs endless room to work in, and it needs moves whose order matters.

:::read R:dev.mod.free.rank.how-many | How many elements does a basis have?
A hotel with endless rooms, and why over the rings of ordinary arithmetic twice as much is always more.
:::

If one thing is as good as two, then two are as good as three, since one of the two may be split again. So one is as good as three, and as every number. *But what if one thing is as good as three, and not as two?*

Imagine sheets of paper that can be torn into three sheets, each just as good as the whole. Tearing is the only thing that may happen, and it may be undone: three sheets can be glued together to one.

:::piece tear
:::

*Tap a sheet to tear it. Try to make the two rows equally long. Then tear into two.*

:::try odd
When can one turn $m$ sheets into $n$ sheets, if one may tear into three and glue three together? And if one tears into $k$?
+++ Ours
Each tearing makes two more, and each glueing makes two fewer. So whether the number is odd or even never changes. From $1$ one reaches $3, 5, 7, \dots$, but never $2$. And if $m$ and $n$, both at least $1$, are both odd or both even, tearing leads from the smaller number to the larger one.

If one tears into $k \ge 2$, each step changes the number by $k - 1$. So it is possible exactly if $m - n$ is divisible by $k - 1$.
:::

It is a game for children. But it is also a theorem about rings. We look for a ring in which one element is as good as three, and as five, but not as two.

:::law One is three, but never two
There is a ring $R$ with the following property. For $m, n \ge 1$ there are an $m$ by $n$ matrix $X$ and an $n$ by $m$ matrix $Y$ with entries in $R$ such that $XY$ and $YX$ are both identity matrices, if and only if $m - n$ is even.
:::

With such $X$ and $Y$ one can turn a list of $m$ elements into a list of $n$ elements and back: multiply the list from the right by $X$, and then by $Y$.

Let us build it. Take endless words in the three letters $0, 1, 2$, and all finite sets of such words. Two sets are added by taking the words that lie in exactly one of them, so that a word and the same word once more cancel. The moves are: $S_i$ puts the letter $i$ in front of every word. $P_i$ looks at the first letter: if it is $i$, it is taken away, and otherwise the word disappears. Let $R$ consist of all maps that one can make from $S_0, S_1, S_2, P_0, P_1, P_2$ and $1$ by adding and composing.

:::try rules
Which rules hold between these moves? Write down $X$ and $Y$ for $m = 1$ and $n = 3$.
+++ Ours
$P_iS_i = 1$, and $P_iS_j = 0$ for $i \ne j$. And $S_0P_0 + S_1P_1 + S_2P_2 = 1$, because each word begins with exactly one of the three letters.

$X = (S_0, S_1, S_2)$, one row, and $Y$ is the column with the entries $P_0, P_1, P_2$. Then $XY = S_0P_0 + S_1P_1 + S_2P_2 = 1$, and $YX$ has the entries $P_iS_j$, so it is the identity matrix with three rows. For $m$ and $m + 2$ one splits one of the $m$ entries and leaves the others alone. Several such steps one after the other give every even difference.
:::

Now for the *never*. For a finite word $u$ let $S_u$ be the move that puts $u$ in front, and $P_u$ the one that takes $u$ away, if the word begins with $u$, and lets it disappear otherwise. Each element of $R$ is a finite sum of moves $S_uP_v$: "if the beginning is $v$, replace it by $u$". For in a product $S_uP_vS_wP_y$ the part $P_vS_w$ is $0$, or some $S$, or some $P$.

Each such replacement can be torn:
$$S_uP_v = S_{u0}P_{v0} + S_{u1}P_{v1} + S_{u2}P_{v2},$$
because after $v$ there comes some letter. This is the sheet that is torn into three.

:::try trace
*Count the replacements $S_uP_v$ with $u = v$, and keep only whether their number is odd or even.* Call this $t(r)$ for an element $r$ of $R$. Show that it does not depend on how one writes $r$. Then show that $t(rs) = t(sr)$.
+++ A hint
Tear until all the $v$ have the same length $N$. Then how many ways are left to write $r$? To see it, apply $r$ to the word that begins with $v$ and goes on with a tail that never repeats.
+++ Another hint
For $t(rs) = t(sr)$ it is enough to take $r = S_uP_v$ and $s = S_wP_y$. When is $P_vS_w$ not $0$?
+++ Ours
*Does not depend.* Tearing replaces one $S_uP_v$ by three. If $u = v$, all three count, and if $u \ne v$, none of them does. Since $3$ is odd, $t$ stays the same. So we may suppose that in both ways of writing $r$ all $v$ have the same length $N$. Terms that occur twice cancel, and two are even. Now choose an endless word $z$ that does not repeat itself from any point on. Let $r$ work on the word $vz$. The terms with this $v$ give the sum of the words $uz$, and the others give nothing. For different $u$ the words $uz$ are different: if $uz = u'z$ with $u \ne u'$, then $u$ and $u'$ have different lengths, and $z$ would repeat itself after the difference of the lengths. So one can read off from $r$ which $u$ occur together with $v$, and there is only one way to write $r$ with words $v$ of the length $N$.

*The exchange.* Let $r = S_uP_v$ and $s = S_wP_y$. If neither of $v, w$ is a beginning of the other, then $rs = 0$. Let $w = vg$. Then $P_vS_w = S_g$ and $rs = S_{ug}P_y$. So $t(rs)$ is odd exactly if $w = vg$ and $y = ug$ for some word $g$. Let $v = wg$. Then $P_vS_w = P_g$ and $rs = S_uP_{yg}$, and $t(rs)$ is odd exactly if $v = wg$ and $u = yg$.

So $t(rs)$ is odd if and only if there is a word $g$ with $w = vg, y = ug$, or with $v = wg, u = yg$. If one exchanges $r$ and $s$, one exchanges $u$ with $w$ and $v$ with $y$. The first condition becomes $u = yg, v = wg$, which is the second, and the second becomes the first. So $t(rs) = t(sr)$. Since $t$ of a sum is the sum of the $t$, where odd and odd make even, this holds for all $r$ and $s$.
:::

:::try never
Finish the proof. Suppose that $XY$ and $YX$ are identity matrices with $m$ and $n$ rows. Apply $t$ to the sum of all $X_{ij}Y_{ji}$.
+++ Ours
The entry of $XY$ at the place $(i, i)$ is the sum of the $X_{ij}Y_{ji}$ over $j$. It is $1$, and $t(1)$ is odd, since $1 = S_uP_u$ with the empty word $u$. So the sum over all $i$ and $j$ has the same $t$ as $m$ ones: odd if $m$ is odd, and even if $m$ is even.

In the same way the sum of all $Y_{ji}X_{ij}$ has the $t$ of $n$ ones. But $t(X_{ij}Y_{ji}) = t(Y_{ji}X_{ij})$. So $m$ and $n$ are both odd or both even.
:::

Such rings were found by [William Leavitt in 1962](https://www.ams.org/journals/tran/1962-103-01/S0002-9947-1962-0132764-X). On the sheet of paper the whole proof is one line, *a tearing makes two more*. All the rest shows that in the ring nothing else can happen either.

:::found
- One element can hold two, but not in a commutative ring, and not in matrices over a field
- A ring in which three are as good as one and two are not
:::

# A knot asks for a turn
@ What can one ask of a collection?

Up to now a ring was given, or some buttons. One can also begin at the other end, with a question, and see what must act for it to have an answer.

Here is such a question. Draw a knot, a closed rope lying on the table. Where the rope passes below itself, the drawing is broken. So the drawing consists of several *arcs*, each from one lower passage to the next. Give each arc a colour. But the colours shall be points of the plane, and at each crossing there is a rule.

Choose a complex number $t$ other than $0$. Walk along the rope. When you pass below an arc with the colour $x$, your own colour $y$ is turned and stretched about the point $x$ by the factor $t$:
$$y \ \longmapsto\ x + t(y - x) .$$
That holds if the upper rope goes from your left to your right. If it goes from right to left, the factor is $\frac1t$. And when you have gone all the way round, *you must come back with the colour with which you began*.

:::piece knot
:::

*The arcs $0$ and $1$ have the colours $0$ and $1$ of the plane. Pull the colour of arc $2$. This decides the factor $t$, and the other colours follow. Find the places where the knot closes.* If all arcs have the same colour, the rule always holds. So we look for more than that.

:::try three
Take the knot with three crossings. Arc $0$ passes below arc $1$ and becomes arc $2$. Arc $1$ passes below $2$ and becomes $0$. Arc $2$ passes below $0$ and becomes $1$. All upper ropes go from left to right. For which $t$ does it close, and what do the three colours look like?
+++ A hint
Write $c_0 = 0$, $c_1 = 1$. What is $c_2$? What does the second crossing say?
+++ Ours
From $0$ about $1$ one comes to $c_2 = 1 + t(0 - 1) = 1 - t$. From $c_1 = 1$ about $c_2$ one must come to $0$:
$$(1 - t) + t\bigl(1 - (1 - t)\bigr) = t^2 - t + 1 = 0 .$$
The third crossing demands that from $c_2$ about $0$ one comes to $1$: $t(1 - t) = 1$. That is the same equation.

The solutions are $t = \frac{1 \pm i\sqrt3}2$. These are turns by $60^\circ$, without stretching. So $0$, $1$ and $c_2$ are the corners of an *equilateral triangle*. Each of them, turned about the next by $60^\circ$, comes to the third.
:::

So the knot demands something of the plane: a turn with $t^2 - t + 1 = 0$. Whoever has such a turn can colour it, and nobody else.

:::try polygon
Now the knots with $n = 5, 7, \dots$ crossings. In a suitable order $c_0, c_1, c_2, \dots$ of the arcs each crossing says that $c_{k - 1}$ passes below $c_k$ and becomes $c_{k + 1}$, and after $n$ steps everything begins again. What happens to the step $c_{k + 1} - c_k$? Which figures do the colours form?
+++ A hint
Calculate $c_{k + 1} - c_k$ from $c_k - c_{k - 1}$.
+++ Ours
$c_{k + 1} = c_k + t(c_{k - 1} - c_k)$, so $c_{k + 1} - c_k = -t(c_k - c_{k - 1})$. *Each step is the one before, turned and stretched by $-t$.* After $n$ steps the same steps must come again, so $(-t)^n = 1$, and the walk must be closed, so $-t \ne 1$. Conversely, if $(-t)^n = 1$ and $-t \ne 1$, then the sum $1 + (-t) + \dots + (-t)^{n - 1}$ is $0$, and the walk closes.

So the steps all have the same length, and from one to the next one turns by the same angle, a multiple of $\frac{360^\circ}n$. The colours are the corners of a *regular polygon* with $n$ corners, or, for the larger angles, of a star. (If $n$ is a prime number, there are really $n$ different corners.)
:::

With five crossings the piece has four solutions: two pentagons and two pentagrams. The rope knows nothing of pentagons. It asks for a move whose fifth power is $-1$, and that is not $-1$ itself, and the plane answers.

:::try eight
The fourth knot in the piece is the figure eight. Its crossings, each with the colours before and after: from $0$ below $1$ to $2$ with the factor $t$; from $2$ below $0$ to $3$ with $\frac1t$; from $3$ below $2$ to $1$ with $t$; from $1$ below $3$ to $0$ with $\frac1t$. What does this knot ask for?
+++ Ours
With $c_0 = 0$ and $c_1 = 1$ one gets $c_2 = 1 - t$ and $c_3 = \frac{1 - t}t$. The third crossing says
$$1 = c_2 + t(c_3 - c_2) = (1 - t) + (1 - t) - t(1 - t) = (1 - t)(2 - t),$$
that is $t^2 - 3t + 1 = 0$. The last one says $0 = c_3 + \frac1t(1 - c_3)$, so $1 = (1 - t)c_3$, or $t = (1 - t)^2$, and this is the same equation.

So $t = \frac{3 \pm \sqrt5}2$. This is a real number: nothing turns, everything lies on a line and is stretched. And $t$ is the square of the golden ratio $\frac{1 + \sqrt5}2$, or $1$ divided by this square.
:::

Does this belong to the drawing or to the knot? If one pulls at the rope, arcs appear and disappear. But to each colouring of the one drawing there belongs exactly one of the other. The reason is a fact about turning.

:::try carry
Let $T_x$ be the map $y \mapsto x + t(y - x)$. Show that $T_x(x) = x$ and
$$T_x T_y = T_{T_x(y)}\, T_x .$$
What does the second formula say in words? Where does one need it when one pushes a rope across a crossing of two others?
+++ Ours
The first is clear. For the second, both sides turn and stretch by $t$ twice. So both have the form $w \mapsto t^2w + \text{const}$, and it is enough to compare them at one place. Take $w = y$. On the left $T_xT_y(y) = T_x(y)$. On the right $T_x(y)$ is turned about itself, and stays. So they agree.

In words: first turn about $y$ and then about $x$, or first turn about $x$ and then about the place *to which $y$ has been carried*. When a rope lies below the crossing of two others, it passes below both. If one pushes it across the crossing, it meets them in the other order. But in between, the middle rope has passed below the upper one, and has the colour $T_x(y)$ instead of $y$. So the lowest rope comes out with the same colour.
:::

The first formula takes care of a small loop, and that $T_x$ can be undone takes care of two ropes that are laid over each other. Together these three moves are enough, and [the complete statement](A:top.knots.alexander) is in the library.

## The same question, asked elsewhere

Nothing in these calculations used that the colours are points of the plane. One needs things that can be added, and a move $t$ that can be undone.

:::try seven
Colour the knot with three crossings with hours of the clock with $7$ hours, where $t$ is "times $3$". Then find out on which of the clocks with $2, 3, 5, 7$ hours there is some $t$ with which it has a colouring with different colours.
+++ A hint
In the calculation one may begin with any two different colours instead of $0$ and $1$.
+++ Ours
$t^2 - t + 1 = 9 - 3 + 1 = 7 = 0$ on this clock. With $c_0 = 0$, $c_1 = 1$ one gets $c_2 = 1 - 3 = 5$. Test: from $1$ about $5$ one comes to $5 + 3(1 - 5) = -7 = 0$.

If $c_0 = c_1$, then $c_2$ is the same colour too. So let $c_1 \ne c_0$. The same calculation as before gives $(t^2 - t + 1)(c_1 - c_0) = 0$, and on a clock with a prime number of hours this means $t^2 - t + 1 = 0$. With $t = 1, 2, 3, 4, 5, 6$ the value is $1, 3, 7, 13, 21, 31$. Modulo $2$: only $t = 1$ is possible, with the value $1$. So no. Modulo $3$: $t = 2$ works. Modulo $5$: the values are $1, 3, 2, 3$. So no. Modulo $7$: $t = 3$ and $t = 5$ work.
:::

So a question was put to all collections on which some $t$ acts that can be undone. And the answer did not depend on the collection, but only on one thing: whether $t^2 - t + 1$ sends some element other than $0$ to $0$ there. This polynomial belongs to the knot. It is named after James Alexander. *A collection is asked, and a ring answers, here the ring of all sums of powers of $t$ and $\frac1t$ with whole coefficients.*

:::found
- The colours of a rope with $n$ crossings are the corners of a regular polygon or a star
- The figure eight asks for the golden ratio
- A question about unknown elements is a question to all collections on which a ring acts
:::

# Your turn
@ What would you let work?

## Four problems

Nowhere is it said which move helps.

:::try triples
**Tables of three.** Thirteen people meet for a game for three. Find a list of groups of three such that every two people are together in exactly one group. Then do it for seven people, and for twenty-five.
+++ A hint
For partners we needed a move $f$ with $f^2 = -1$. What kind of move leads round in a circle of three?
+++ Another hint
On the clock with $13$ hours "times $3$" has the third power $27 = 1$. Look at $1, 3, 9$ and their differences.
+++ Ours
Let $g$ be an additive map with $g^2 + g + 1 = 0$. Then $g^3 - 1 = (g - 1)(g^2 + g + 1) = 0$, so $g^3 = 1$. Look at the group $x, g(x), g^2(x)$. With $d = g(x) - x$ the differences round the circle are $d, g(d), g^2(d)$, and the others are their negatives. If all six are different and not $0$, one needs one such group for every six elements other than $0$, and lets everybody move on.

*Thirteen.* $g$ is "times $3$", for $9 + 3 + 1 = 13 = 0$. The group $1, 3, 9$ has the differences $\pm2, \pm6, \pm8$, that is $2, 11, 6, 7, 8, 5$. The group $2, 6, 18 = 5$ has twice these: $4, 9, 12, 1, 3, 10$. Together they are all $12$ elements other than $0$. So one adds each of the $13$ hours to both groups and gets $26$ groups.

*Seven.* $g$ is "times $2$", since $4 + 2 + 1 = 7$. The group $1, 2, 4$ has the differences $\pm1, \pm2, \pm3$. This gives $7$ groups.

*Twenty-five.* Take pairs of hours of the clock with $5$ hours and $g(a, b) = (-b, a - b)$. Then $g^2(a, b) = (b - a, -a)$, and the sum of $(a, b)$, $g(a, b)$ and $g^2(a, b)$ is $0$. For $x \ne 0$ the element $g(x)$ is not $x$: otherwise $3x = 0$. And it is not $-x$: otherwise $0 = x + g(x) + g^2(x) = g^2(x)$, which is not possible, since $g$ can be undone. So the six elements $\pm x, \pm g(x), \pm g^2(x)$ are different, for $g^2(x) = \pm x$ would give $g(x) = g^3(g(x)) = g^2(g^2(x)) = x$. So the $24$ elements other than $0$ fall into four sixes. In the same way one sees that $d = g(x) - x$ is not $0$, and $x \mapsto d$ is one to one and carries sixes to sixes. So one group $x, g(x), g^2(x)$ from each six gives all differences once. These are four groups, and $100$ after moving on.
:::

:::try hand
**The hand of a clock.** A hand stands at some fraction of a full turn. Two positions are added as angles, and a full turn is $0$. All positions that are a fraction of a full turn, $\frac12$, $\frac13$, $\frac57$ and so on, form an abelian group. Can one invent a multiplication that makes it a ring with a $1$? Has it a ring of additive maps?
+++ A hint
Suppose that the position $1_R$ is the one of the ring. What happens if one adds it to itself several times?
+++ Ours
No. Let the position $e$ be the one of the ring. As a fraction of a turn with the denominator $n$ it satisfies $ne = 0$. Then for each position $x$
$$nx = (e + e + \dots + e)x = (ne)x = 0 .$$
But the position $\frac1{n + 1}$ does not give $0$ if one takes it $n$ times.

Its additive maps do form a ring, as for every abelian group, for example "times $5$". So rings can work on this group, but it cannot be made into a ring itself.
:::

:::try down
**Only down.** Which subspaces of the polynomials with rational coefficients are kept by $D$ alone? And which additive maps of the polynomials commute with $D$ and with rational numbers? Find one that is not a finite sum $a_0 + a_1D + \dots + a_nD^n$.
+++ A hint
Suppose that the subspace contains a polynomial of the degree $n$. What else does it contain?
+++ Another hint
For the second question: $f(x) \mapsto f(x + 1)$.
+++ Ours
If $U$ is kept and contains $f$ of the degree $n$, it also contains $f', f'', \dots$, of the degrees $n - 1, n - 2, \dots, 0$. With these one can combine every polynomial of degree at most $n$. So $U$ is $0$, or consists of all polynomials of degree at most $n$ for some $n$, or is everything.

The shift $E$ with $E(f)(x) = f(x + 1)$ commutes with $D$. By Taylor $f(x + 1) = f(x) + f'(x) + \frac{f''(x)}2 + \frac{f'''(x)}{6} + \dots$, so
$$E = 1 + D + \frac{D^2}2 + \frac{D^3}6 + \dots$$
This is an endless sum. But for each polynomial only finitely many terms are not $0$. It is not equal to a finite sum $a_0 + \dots + a_nD^n$: with $x^{n + 1}$ the constant term of $E(x^{n+1})$ is $1$, and that of the finite sum is $0$.

In general every endless sum $a_0 + a_1D + a_2D^2 + \dots$ is allowed, and these are all maps that commute with $D$ and with numbers. Indeed let $c$ be such a map, and let $b_k$ be the value of $c(x^k)$ at $0$. The constant term of $D^jx^k$ is $k!$ for $j = k$ and $0$ otherwise. So $s = \sum_k\frac{b_k}{k!}D^k$ has the same constant terms as $c$. The map $c - s$ commutes with $D$, and sends each polynomial $f$ to one with the constant term $0$. Applied to $D^jf$ this says that all derivatives of $(c - s)(f)$ have the value $0$ at $0$. So $(c - s)(f) = 0$.
:::

:::try sixtyfive
**Four ways to turn.** How many quarter turns has the clock with $65$ hours? Find them. Then find the number of quarter turns of the clock with $5 \cdot 13 \cdot 17 = 1105$ hours without a search.
+++ A hint
$65 = 64 + 1$
+++ Another hint
An hour on the clock with $65$ hours is known if one knows its remainders on division by $5$ and by $13$.
+++ Ours
One needs $m$ with $m^2 = -1$ modulo $65$. Since $65$ is the product of $5$ and $13$, this says $m^2 = -1$ modulo $5$ and modulo $13$. Modulo $5$ there are the two solutions $2, 3$, and modulo $13$ there are $5, 8$. Each pair of remainders belongs to exactly one $m$. So there are $2 \cdot 2 = 4$: besides $8$ and $-8 = 57$ also $18$ and $47$. For $18^2 + 1 = 325 = 5 \cdot 65$.

Modulo $17$ the solutions are $4$ and $13$, two again. (A square root of $-1$ modulo an odd prime has at most one partner, its negative.) So modulo $1105$ there are $2 \cdot 2 \cdot 2 = 8$.

With $8$ and $18$ one can do something strange: $8 \cdot 18 = 144 = 14$, and $14 \cdot 14 = 196 = 1$. So $14$ is a square root of $1$ that is neither $1$ nor $-1$. It is $-1$ modulo $5$ and $1$ modulo $13$. This clock is two clocks at once.
:::

## Still open

**Do the two buttons come back?** Let $P$ and $Q$ be two maps that one can make from $D$, $x$ and rational numbers, with $PQ - QP = 1$, just as $Dx - xD = 1$. Can one make $D$ and $x$ from $P$ and $Q$? Jacques Dixmier asked this in 1968. The corresponding question for several pairs of buttons is closely tied to an old question about polynomial maps, the [Jacobian conjecture](https://en.wikipedia.org/wiki/Dixmier_conjecture). For one pair a proof was announced in 2024, and it has not been generally accepted so far.

**Tables on a clock.** There are fair tables for every number of players that leaves $1$ on division by $4$. But can they always be found on a clock, with one good first round, after which everybody moves on by one hour? If $-1$ is a square on the clock, and the number of hours is odd, our law does it. For the other clocks [the question is far from settled](https://arxiv.org/abs/1911.07189).

:::answer 3
**What is a ring, seen through what it acts on?** Answer for the last time. Say what a ring is, what it means that it acts, and what one can learn from the action about the ring and about the collection.
:::

:::ours
**Our answer.** A ring is a collection of moves. They work on something that can be added, they respect the adding, and one can add the moves themselves, subtract them and do them one after the other. All the laws of a ring say nothing else than this. Whether the order matters is left open, because it does matter with moves.

One and the same ring can be at work in many places. A root of $-1$ seats five friends at a table, turns a sheet of dotted paper, and makes a field of the square of nine. Where it can work, and in how many ways, says something about the place: seven players have no quarter turn, and nearly every grid knows only whole numbers.

Conversely a place tells something about the ring. From every element but $0$ one may reach everything, and there may still be things that the ring cannot do. What stands in its way are the maps that commute with it, and if the space is endless, also that one can prescribe only finitely many things. And some rings are so roomy that one of their elements holds three, and not two.

At last, a question about unknown things, such as the colours of a knot, needs no numbers to be asked. It needs only moves. So one puts it to all collections at once, and the ring says which of them can answer.
:::

:::found
- A plan for five, nine or thirteen friends from a single round
- The sizes of the groups in which something squares to $-1$
- Which grids fit into themselves after a turn
- When two moves together can do everything, in the plane
- A ring in which one is three but not two
- What a knot demands, and why the plane answers with polygons
:::
