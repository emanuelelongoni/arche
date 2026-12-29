title: More moves than things
question: How does one count things that a group confuses?
design: orbit-counting
needs: permutations and simple counting, powers, a little probability
colour: #2a5a7a
form: chapters

# Four digits in a square
@ How can there be fewer things than moves, and still two kinds?

Write the digits $1, 2, 3, 4$ into a square of four rows and four columns. Each row, each column and each of the four blocks in the corners shall contain every digit once. It is a small sudoku.

:::piece sudoku
:::

*Press two digits, and they change their roles in the whole square. Or exchange lines with the buttons.* All this makes one correct square from another.

If one has seen a square, one does not find it new when all $1$ and all $2$ have changed places. Nor when the first two rows have, or the upper and the lower half, or when the square is turned over so that rows become columns. Two squares are of the same **kind** if such moves lead from one to the other. How many kinds are there?

First the squares themselves. Call a way of dividing the four digits into two pairs a *pairing*. There are three: $12 \mid 34$, $13 \mid 24$ and $14 \mid 23$. Each block has a pairing by its rows and another one by its columns. The third one is found on its diagonals.

:::try squares
Let the first block have the rows $1\,2$ and $3\,4$. Show that it can be completed in exactly $12$ ways. So there are $4 \cdot 3 \cdot 2 \cdot 12 = 288$ squares.
+++ A hint
What do two blocks that stand side by side have in common? What do two blocks have in common of which one stands above the other?
+++ Another hint
The block on the right has a choice for its pairing by columns, and the block below a choice for its pairing by rows. Can both choose as they like?
+++ Ours
Blocks side by side have the same pairing by rows: if the upper row of the first is $1\,2$, that of the second contains $3$ and $4$. Blocks one above the other have the same pairing by columns.

The first block has $12 \mid 34$ by rows and $13 \mid 24$ by columns. The block on the right has $12 \mid 34$ by rows, and by columns $13 \mid 24$ or $14 \mid 23$. The block below has $13 \mid 24$ by columns, and by rows $12 \mid 34$ or $14 \mid 23$. The last block gets its rows from the block below and its columns from the block on the right. The two pairings must be different. So $14 \mid 23$ for both is impossible, and three of the four choices remain.

After the choice the block on the right can still be written in $2$ ways, because its two columns can change places. The same holds for the block below. Then the last one is fixed: for each cell there is a pair left by the row and a pair left by the column, from different pairings, and they have exactly one digit in common. So there are $3 \cdot 2 \cdot 2 = 12$ ways.
:::

Now the moves. The rows can be moved in $8$ ways: exchange the first two or not, the last two or not, the two halves or not. The same goes for the columns. One can turn the square over or not, and one can give the digits new names in $24$ ways. That makes $8 \cdot 8 \cdot 2 \cdot 24 = 3072$ moves. (No two of them do the same to all squares. We have let a machine compare them.)

So there are more than ten times as many moves as squares. One would think that every square can be moved into every other.

:::try kinds
Find out how many kinds there are, and how many squares belong to each.
+++ A hint
Look at the pairing on the diagonals of each of the four blocks. What do the moves do to it?
+++ Ours
There are two kinds. In some squares all four blocks have the *same* pairing on their diagonals. In the others two blocks have one pairing and two blocks another. No move changes this. Exchanging rows or columns within a half leaves the three pairings of each block what they are, exchanging halves exchanges blocks, turning over exchanges rows and columns and leaves the diagonals alone. And a new name for the digits treats all blocks in the same way.

With the first block fixed, the first case is one of the three choices, the others are the second case. So $24 \cdot 4 = 96$ squares are of the first kind and $192$ of the second.

And within each of the two all can be moved into one another. Give the digits such names that the first block has the rows $1\,2$ and $3\,4$. Exchange the last two columns, if needed, and the last two rows. In the first case only one square is left. In the second there are two, one with a choice on the right and one with a choice below. Turning over exchanges them, after which $2$ and $3$ must change their names.
:::

So dividing is of no use at all: $288 : 3072$ is $\frac{3}{32}$. The reason is that many moves do nothing to a square. If a square is left alone by $s$ moves, the $3072$ moves lead it to only $3072 : s$ different squares. For the first kind this is $96$, so $s = 32$, and for the second kind $s = 16$.

## Count pairs instead

What does come out evenly? Not the things, and not the moves, but the pairs of a move and a thing that it leaves alone.

:::law The mean
Let a finite group $G$ act on a finite set. Then for each kind there are exactly as many pairs $(g, x)$ with $gx = x$ and $x$ of this kind as $G$ has elements. So the number of kinds is the mean, over all $g$, of the number of things that $g$ leaves alone.
:::

:::try pairs
Prove it.
+++ A hint
Let $x$ be left alone by $s$ moves. How many things are of the same kind as $x$, and by how many moves is each of them left alone?
+++ Ours
Two moves $g$ and $g'$ lead $x$ to the same thing exactly if $g^{-1}g'$ leaves $x$ alone. So each thing of the kind is reached by $s$ moves, and there are $|G| : s$ of them. For each of them we can say the same, with its own number of moves in the place of $s$. As the number of things of the kind is the same, this number is $s$ again. So the kind has $\frac{|G|}{s} \cdot s = |G|$ pairs.

All kinds together have $|G|$ times the number of kinds. If one counts the same pairs move by move, one gets the sum of the numbers of things left alone. Divide by $|G|$.
:::

:::read R:dev.grp.actions.burnside.counting-orbits | How do you count orbits of different sizes?
The same counting in a small table, where each pair is a mark that one can see.
:::

In our example $2574$ of the $3072$ moves leave no square alone, and one move leaves all $288$ alone. The mean must be $2$, and it is.

With this law [Ed Russell and Frazer Jarvis](https://en.wikipedia.org/wiki/Mathematics_of_Sudoku) counted the kinds of the usual sudoku with nine digits. There are $6\,670\,903\,752\,021\,072\,936\,960$ squares and $1\,218\,998\,108\,160$ moves. Dividing gives about $5\,472\,447\,994$. The true number of kinds is $5\,472\,730\,538$. This time dividing is not useless. It is wrong by about one part in twenty thousand. When is it useless, and when is it nearly right?

:::answer 0
**How does one count things that a group confuses?** A first answer, however rough: what goes wrong with dividing, and what can be counted instead?
:::

:::found
- $288$ squares, $3072$ moves, two kinds
- Each kind has the same number of pairs
- The number of kinds is a mean
:::

# What may be forgotten
@ Which moves may one allow?

A machine has looked into a body and has measured, at each point of a grid, how dense it is. A doctor wants to see the surface of a bone. So one asks at each point of the grid: is it inside or outside? Then one goes from cube to cube. A small cube has eight corners, some inside and some outside, and the surface must pass between them. For each of the $2^8 = 256$ patterns one has to say which small pieces of surface to draw.

Nobody wants to draw $256$ pictures by hand. William Lorensen and Harvey Cline published [such a method in 1987](https://en.wikipedia.org/wiki/Marching_cubes). They used that a cube can be turned, and that inside and outside can change their roles. With this their table needed only $15$ patterns.

:::piece cube
:::

*Press corners, to fill or to empty them.* Choose which moves are allowed. The piece keeps count of the kinds you have found.

:::try fifteen
Count the kinds of patterns, first if only the $24$ turns of the cube are allowed. Then allow in addition that inside and outside are exchanged.
+++ A hint
A turn leaves a pattern alone if each of its cycles of corners is entirely inside or entirely outside. When does a turn, together with the exchange, leave a pattern alone?
+++ Another hint
There are $6$ quarter turns about the middle of a face, $3$ half turns about it, $8$ turns about a corner and $6$ half turns about the middle of an edge.
+++ Ours
The corners fall into cycles as follows. The quarter turns have two cycles with four corners, the half turns about a face four cycles with two, the turns about a corner two cycles with three and two single corners, the half turns about an edge four cycles with two. So the number of kinds under turns is
$$\frac{256 + 6 \cdot 4 + 3 \cdot 16 + 8 \cdot 16 + 6 \cdot 16}{24} = \frac{552}{24} = 23 .$$

A turn with the exchange leaves a pattern alone if inside and outside alternate along each cycle. This is possible if all cycles have even length, and then there are two ways for each cycle. The identity and the turns about a corner have a cycle of odd length and leave nothing alone. The others give $6 \cdot 4 + 3 \cdot 16 + 6 \cdot 16 = 168$. Now there are $48$ moves, and the mean is $\frac{552 + 168}{48} = 15$.
:::

So the number in the table is right. (If reflections were allowed as well, there would be only $14$.) And with only $15$ pictures there were surfaces with holes. In 1988 Martin Dürst pointed out that the table is not complete, and that some patterns allow several surfaces. We want to see what has happened. For this it is enough to look at one face between two cubes.

:::piece face
:::

*Press the corners of the face that two cubes share.* The lines are the edges of the two surfaces on this face, and they should be the same lines. If the four corners alternate, the surface on the left cuts off the corners that are inside, and the one on the right those that are outside. On every other face there is only one way to draw the line.

If on a face two *opposite* corners are inside and the others are outside, there are two ways to draw the lines. Both are reasonable. But two neighbours must take the same one.

:::law Too much forgotten
Suppose that for each pattern of the corners a rule says which lines the surface makes on each face, and that on a face whose corners alternate it is one of the two ways to cut off two corners. Let the lines of two neighbouring cubes always fit together. If the rule gives turned lines for a turned pattern, then it does not give the same lines after inside and outside are exchanged.
:::

:::try holes
Prove it.
+++ A hint
A face has alternating corners. How much of the rest of the cube can the lines on it depend on?
+++ Another hint
Turn the cube by a quarter about the middle of this face.
+++ Ours
Take a face with alternating corners. On each side of it any cube can stand that has these four corners. All cubes on the one side must fit to each cube on the other side. So the lines depend only on the four corners of the face.

Let the rule cut off, say, the corners that are inside. A quarter turn about the middle of the face takes the pattern of the face to the one in which inside and outside are exchanged. The turned lines cut off the corners to which the inner corners have been turned, and those are again inside. So in the new pattern the inner corners are cut off as well.

If the lines remained the same when inside and outside are exchanged, then in the new pattern the *old* inner corners would be cut off, and these are now outside. That is a contradiction. If the rule cuts off the corners that are outside, the same reasoning holds.
:::

So there is nothing wrong with the counting. But the exchange is not a move that one may use for this purpose. It confuses patterns that must be told apart. With turns alone there are $23$ pictures to be drawn, and this contradiction does not arise. (One still has to draw them so that the lines of neighbours agree on every face.)

:::try mirror
If reflections of the cube are allowed besides the turns, and no exchange, there are $22$ kinds. How many patterns, up to turns, are different from their mirror image? Find one.
+++ A hint
A reflection moves the kinds under turns. What does it do to them, one by one?
+++ Ours
A reflection takes turned patterns to turned patterns, so it moves the $23$ kinds. Done twice, it changes no kind. So it leaves some kinds alone and exchanges others in couples, and $22$ is the number of the kinds left alone plus the number of couples. That makes exactly one couple, two kinds that are mirror images of each other.

Here is one of them. Start at a corner and go along three edges in the three different directions, first to the right, then to the back, then up. The four corners on this way are inside. The three steps, right, back and up, lie like thumb, first and middle finger of one hand. In the mirror image they lie like those of the other hand. A turn of the cube does not change the hand. Nor does it help to walk the same way from its other end: then the steps are down, to the front and to the left. All three are reversed, and the first and the last have changed places, and these two changes together give the same hand again.
:::

Before counting one has to say which differences do not matter. The group is this decision, written down. If one allows more moves, the number of kinds can only become smaller or stay the same. It becomes smaller exactly if a new move leads some thing to one that was of another kind. Then there is less to draw, and a difference has been lost.

:::found
- $23$ patterns up to turns, and $15$ if inside and outside may be exchanged
- With $15$ pictures the surfaces do not always fit
- Up to turns, just two patterns differ from their mirror image, and they are the images of each other
:::

# When dividing is nearly right
@ How large is the mistake?

Take $n$ points and join some of them by lines. Such a net is a choice of pairs. There are $\frac{n(n-1)}{2}$ pairs, and we write $e$ for this number. So there are $2^e$ nets on points with names. Now forget the names. Then two nets are of the same kind if a move of the points leads from one to the other. There are $n! = 1 \cdot 2 \cdots n$ moves.

:::piece nets
:::

*Choose the number of points.* For four points, [as one can draw](A:grp.actions.eg-graphs-on-four-vertices), there are $11$ kinds, while dividing gives $64 : 24$, less than three. For five points dividing is wrong by a factor of almost $4$, namely $\frac{255}{64}$. But then something happens.

:::try eleven
How does one find such numbers? A move of the points moves the pairs. Let $c$ be the number of cycles of pairs. Then it leaves $2^c$ nets alone. Find $c$ for each kind of move of $5$ points, and show that there are $34$ kinds of nets.
+++ A hint
Sort the $120$ moves by the lengths of their cycles. For a cycle with $4$ points and one point that rests, follow the pairs.
+++ Ours
There are ten pairs.

- The move that does nothing: $c = 10$.
- $10$ moves exchange two points. Four pairs stay, the pair itself and the three among the other points. The remaining six are exchanged in couples. $c = 7$.
- $15$ moves exchange two points and two others. Two pairs stay, the others form four couples. $c = 6$.
- $20$ moves have a cycle with three points. The three pairs in it form a cycle, the pair outside stays, and the six pairs between form two cycles. $c = 4$.
- $20$ moves have in addition an exchange. Three pairs in the first cycle, one pair in the second, and six pairs between them in one cycle. $c = 3$.
- $30$ moves have a cycle with four points. Its sides form a cycle, its two diagonals another, the four pairs with the point that rests a third. $c = 3$.
- $24$ moves have one cycle with five points: $c = 2$.

The sum is $1024 + 10 \cdot 128 + 15 \cdot 64 + 20 \cdot 16 + 20 \cdot 8 + 30 \cdot 8 + 24 \cdot 4 = 4080$, and $4080 : 120 = 34$.
:::

The number of kinds is the mean of the $2^c$. The move that does nothing contributes $2^e$, and if this were all, dividing would be right. So the mistake is the contribution of the other moves. There are many of them, but each leaves few nets alone.

:::try few
A move of $n \ge 2$ points moves exactly $m \geq 2$ of them. Show that at least $\frac{m(n-2)}{2}$ pairs are moved, and that it leaves at most $2^{\,e - m(n-2)/4}$ nets alone.
+++ A hint
A pair stays if both points rest, or if the two change places.
+++ Ours
The number of pairs with at least one point among the $m$ is $\frac{m(m-1)}{2} + m(n - m) = \frac{m(2n - m - 1)}{2}$. Of these at most $\frac m2$ stay, namely those whose two points change places. So at least
$$\frac{m(2n - m - 1)}{2} - \frac m2 = \frac{m(2n - m - 2)}{2} \ge \frac{m(n - 2)}{2}$$
pairs are moved, since $m \leq n$. The moved pairs lie in cycles with at least two pairs, so they form at most half as many cycles as they are. A pair that stays is a cycle by itself. So the number of cycles is at most $e$ less half the number of moved pairs, which is at most $e - \frac{m(n-2)}{4}$.
:::

:::try sum
Show that the number of kinds divided by $\frac{2^e}{n!}$ is at least $1$ and at most
$$1 + q^2 + q^3 + \dots + q^n \quad\text{with}\quad q = n \cdot 2^{-(n-2)/4} .$$
+++ A hint
How many moves are there that move exactly $m$ points?
+++ Ours
One chooses the points that are moved and says for each where it goes. This can be done in at most $n(n-1) \cdots (n - m + 1) \le n^m$ ways, for a move is known if one knows which $m$ points it moves and how, and there are $\frac{n(n-1)\cdots(n-m+1)}{1 \cdot 2 \cdots m}$ choices of points with at most $1 \cdot 2 \cdots m$ moves each. (No move moves exactly one point.)

The number of kinds times $n!$ is the sum of the $2^c$ over all moves. The move $1$ contributes $2^e$, and the others contribute something positive. So the quotient is at least $1$. By the last task the moves with $m$ moved points contribute at most $n^m \cdot 2^{\,e - m(n-2)/4} = 2^e q^m$.
:::

For large $n$ the power of two wins against $n$, and $q$ becomes as small as one likes. As soon as $q < \frac12$, the sum $q^2 + q^3 + \dots + q^n$ is less than $2q^2$, so it becomes as small as one likes too. For $n = 50$ we have $q \approx 0.012$, and the sum is about $0.00015$.

:::law Nearly right
The number of kinds of nets with $n$ points, divided by $2^e/n!$, tends to $1$ as $n$ grows.
:::

This is a statement about the quotient of the two numbers. Their difference does not become small. It even grows without bound, for the exchanges of two points alone contribute $\frac{n(n-1)}2 \cdot 2^{e - (n - 2)} : n!$ to it.

:::try worst
In other cases dividing gets worse and worse. Take rows of $n$ coins, each showing heads or tails, and let all $n!$ moves of the places be allowed. How many kinds are there, and what does dividing give for $n = 10$?
+++ Ours
Two rows are of the same kind if they show the same number of heads. So there are $n + 1$ kinds. Dividing gives $2^n : n!$. For $n = 10$ this is $1024 : 3\,628\,800$, less than $\frac1{3000}$, instead of $11$.
:::

What makes the difference? For each move take the share of all things that it leaves alone, and add up these shares over all moves. By the law of the mean this sum tells how many times too small the simple quotient is. The move that does nothing contributes $1$. So dividing is nearly right exactly if the shares of all other moves *together* are small.

In both cases there are $n!$ moves. But a net has about $\frac{n^2}{2}$ places where one can see a move, and a row of coins has only $n$. If two coins change places, half of all rows do not notice. If two points of a net change places, $n - 2$ pairs of lines would have to agree. So for nets the shares are so small that even all of them together do not matter. For the great sudoku they are small too.

It is not enough that hardly any thing is left alone by a move other than $1$. Let $n$ places in a ring be turned, in $n$ ways, and let one more place rest in the middle. Only this one is left alone by a real turn, one of $n + 1$ places. But there are two kinds, and dividing gives $\frac{n+1}n$. For large $n$ this is wrong by a factor of nearly $2$.

:::found
- $34$ kinds of nets with five points
- For nets the number of kinds divided by the simple quotient tends to $1$ as $n$ grows
- For rows of coins it grows without bound
:::

# A fair choice
@ How does one choose a kind by chance?

Throw four coins and count the heads. There are five kinds of results, from $0$ to $4$. But they do not have the same chance: two heads come up six times in sixteen, four heads only once. Whoever chooses a thing by chance and then looks at its kind prefers the large kinds. How does one give all kinds the same chance?

For the coins one can simply choose a number from $0$ to $4$. But for nets with $20$ points nobody can write a list of the kinds. There are more than $6 \cdot 10^{38}$.

:::try pairchoice
Suppose that you could choose one of all the pairs $(g, x)$ with $gx = x$, each with the same chance. Show that then the kind of $x$ has the same chance as every other kind. Would the pair also be chosen fairly if one first chose a move $g$, each with the same chance, and then something that $g$ leaves alone?
+++ A hint
For the second question take two coins.
+++ Ours
Each kind has $|G|$ pairs, so the same number. That is the law of the mean once more.

The second way is wrong in general. Often it cannot be carried out at all, because the chosen move leaves nothing alone. And if it can, it need not be fair. For two coins there are two moves. Nothing: then all four rows have the chance $\frac14$. Exchange: then there are two rows, both with equal coins. So two heads have the chance $\frac12 \cdot \frac14 + \frac12 \cdot \frac12 = \frac38$, and one head has only $\frac14$. Moves that leave much alone have more pairs. For a fair pair they would have to be chosen more often, in proportion to the number of things that they leave alone.
:::

:::try cut
Here is another way. Choose a thing $x$ by chance, all with the same chance. Let it be left alone by $s$ moves. Keep it with the chance $\frac{s}{|G|}$, and otherwise throw it away and begin again. Show that this is fair. Why is it hopeless for nets with $20$ points?
+++ A hint
How many things does the kind of $x$ have?
+++ Ours
The kind of $x$ has $\frac{|G|}{s}$ things. So the chance that $x$ is of a given kind and is kept is, for a set of $N$ things, $\frac{|G|}{sN} \cdot \frac{s}{|G|} = \frac1N$. It is the same for all kinds.

In one attempt the chance of keeping something is the number of kinds divided by $N$. For nets with $20$ points the number of kinds is only about $1.0007$ times the simple quotient $N : 20!$, as the piece shows. So the chance is hardly more than $\frac1{20!}$, and $20!$ is more than $2 \cdot 10^{18}$.
:::

To get a fair pair, one would have to choose $g$ according to how much it leaves alone. For this one must know these numbers, and there may be too many moves to go through. In 1993 Mark Jerrum proposed to walk instead of choosing.

:::law The walk
Let a finite group $G$ act on a finite set. Begin with any thing $x$. Then repeat: choose by chance one of the moves that leave $x$ alone, all with the same chance. Then choose by chance one of the things that this move leaves alone, all with the same chance, and call it $x$. After $t$ rounds each kind has the same chance, up to a mistake of at most $\left(1 - \frac{1}{|G|}\right)^t$.
:::

For four coins this means: mix the coins that show heads among themselves, and those that show tails among themselves. This gives a move of the four places. Then throw one coin for each cycle of this move, and give all places in the cycle its result.

:::piece fair
:::

*Do one round after the other, and then a thousand.* The dotted line marks the share $\frac15$. The walk begins with four heads, and only after many rounds the chances are near to $\frac15$. Compare with throwing four coins.

:::try walk
Prove the law in two steps. First: if the pair $(g, x)$ is chosen fairly among all pairs and one does a round, the new pair is again chosen fairly. Second: it does not matter for long where one began.
+++ A hint
For the first step: what does one have if one knows $x$, but has forgotten $g$?
+++ Another hint
For the second step let two people walk with different beginnings. Each time the first person happens to take the move that does nothing ...
+++ Ours
First. Let the pair be fair. If one knows only $x$, each move that leaves $x$ alone is equally likely as $g$. So if one forgets $g$ and chooses a new one among them, the pair is fair as before. In the same way one can forget $x$ and choose a new one among the things that $g$ leaves alone.

Second. The first person begins with the given thing, the second with a fair pair. By the first step the second person always has a fair pair, and so a fair kind. In each round both choose the move that does nothing with a chance of at least $\frac1{|G|}$. Of this chance set apart exactly $\frac1{|G|}$ for each of them, and let one common throw decide about this part: with the chance $\frac1{|G|}$ both take the move that does nothing together. Otherwise each chooses with what is left of their own chances. It leaves everything alone, so both choose from the whole set, and again they do it with the same throw. From then on they are at the same place, and can go on together. So after $t$ rounds they are at different places with a chance of at most $\left(1 - \frac1{|G|}\right)^t$. For each kind their chances differ by no more than this.
:::

The bound is poor, for $|G|$ is large. Often the walk is much faster. But [not for all groups](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/burnside-process-converges-slowly/2552810B02E0F60DEC16965562652559): Leslie Ann Goldberg and Mark Jerrum studied words with $m$ letters, where a group moves the $m$ places of the letters. They found groups for which the walk among the words mixes slowly. There is a beginning for which, after a number of rounds that grows faster than every power of $m$, some event still has a chance that is wrong by more than $\frac13$.

:::try coinfair
Check one case for four coins by calculation. If each number of heads has the chance $\frac15$, and all rows with the same number are equally likely, what is the chance that the next row shows four heads?
+++ A hint
If $x$ has $h$ heads, one mixes $h$ places and the other $4 - h$. For four heads each cycle must get heads. What is the mean of $\left(\frac12\right)^c$ over all moves of $h$ things, where $c$ is the number of cycles?
+++ Another hint
Build a move of $h$ things step by step: the thing number $j$ is put behind one of the $j - 1$ earlier ones in its cycle, or it begins a new cycle.
+++ Ours
In the step number $j$ there are $j$ possibilities, and one of them makes a new cycle. So the mean of $\left(\frac12\right)^c$ is the product of the factors $\frac{(j - 1) + \frac12}{j}$ for $j = 1, \dots, h$. This gives $a_0 = 1$, $a_1 = \frac12$, $a_2 = \frac38$, $a_3 = \frac5{16}$, $a_4 = \frac{35}{128}$.

With $h$ heads the chance for four heads in the next round is $a_h \cdot a_{4-h}$. The mean over the five kinds is
$$\frac15\left(2 \cdot \frac{35}{128} + 2 \cdot \frac12 \cdot \frac5{16} + \frac38 \cdot \frac38\right) = \frac15 \cdot \frac{70 + 40 + 18}{128} = \frac15 .$$
:::

:::answer 1
**How does one count things that a group confuses?** You now have a mean, a warning about the choice of the group, a case in which dividing is nearly right, and a fair choice. What do the pairs have to do with each of them?
:::

:::found
- A fair pair gives a fair kind
- One can walk from pair to pair without knowing any numbers
- Five kinds of rows with four coins, and a walk that comes near to the chance $\frac15$ for each
:::

# Fewer than no colours
@ What does the formula say for $-2$ colours?

Take a ring of $n$ beads in $k$ colours, or a cube with coloured faces, or anything with $n$ places that a finite group $G$ moves. If a move $g$ has $c(g)$ cycles of places, it leaves $k^{c(g)}$ colourings alone, for each cycle must have one colour. So the number of kinds is the mean
$$P(k) = \frac1{|G|}\sum_{g} k^{c(g)} .$$
[This is a polynomial in $k$.](A:grp.actions.colouring-count) One can put anything into a polynomial, for example $k = -2$. That there are colourings with $-2$ colours is nonsense. But the result is a whole number. What does it count?

Begin with the smallest example. Two places may change places, as with a domino stone. If there are $k$ sorts of halves, the number of dominoes is $P(k) = \frac{k^2 + k}{2}$, and
$$P(-k) = \frac{k^2 - k}{2} .$$
That is the number of dominoes whose two halves are *different*.

:::piece minus
:::

*Choose a figure and a number of colours.* All kinds are shown. Those with a frame of dashes are not counted for the negative number. What is wrong with them?

An exchange of two places is called a *swap*. A move that can be made of an even number of swaps is called **even**, the others are **odd**. A cycle with $l$ places can be made of $l - 1$ swaps. So a move of $n$ places with $c$ cycles is made of $n - c$ swaps. (That no move is both even and odd [is a theorem of its own](A:grp.permutations.sign).)

:::law Minus
Let a finite group $G$ move $n$ places. Then $(-1)^n P(-k)$ is the number of kinds of colourings with $k$ colours that are left alone by *no odd* move.
:::

:::try minus
Prove it.
+++ A hint
$(-1)^n(-k)^{c(g)}$ is $k^{c(g)}$ with a sign. Which one?
+++ Another hint
Count the pairs $(g, x)$ with $gx = x$ once more, but let a pair count $-1$ if $g$ is odd.
+++ Ours
$(-1)^n (-k)^{c} = (-1)^{n - c} k^{c}$, and $(-1)^{n - c}$ is $1$ for an even move and $-1$ for an odd one. So $(-1)^nP(-k)$ is $\frac{1}{|G|}$ times the number of pairs $(g, x)$ with $gx = x$, if pairs with an odd $g$ are counted with $-1$.

Now count colouring by colouring. If $x$ is left alone by no odd move, it contributes the number of moves that leave it alone. If there is an odd move $u$ among them, then $g \mapsto gu$ exchanges the even and the odd ones among them. So there are as many of the one as of the other, and $x$ contributes $0$.

Within a kind all colourings contribute the same: if $g$ leaves $x$ alone, $hgh^{-1}$ leaves $hx$ alone, and it is even exactly if $g$ is. So a kind contributes $|G|$, as before, or $0$.
:::

The number of colours was only a letter in a formula, and with a minus before it the formula answers another question.

:::try heap
Take $n$ places and allow all $n!$ moves. Then $P(k)$ is the number of ways to fill a bag with $n$ things of $k$ sorts, where each sort may occur several times. What does the law say?
+++ A hint
Which colourings are left alone by no odd move?
+++ Another hint
There is a formula: $P(k) = \frac{k(k+1)\cdots(k+n-1)}{1 \cdot 2 \cdots n}$.
+++ Ours
If two places have the same colour, their swap leaves the colouring alone, and it is odd. If all colours are different, only the move that does nothing leaves it alone. So $(-1)^nP(-k)$ is the number of ways to choose $n$ *different* things from $k$. This is $\frac{k(k-1)\cdots(k-n+1)}{1 \cdot 2 \cdots n}$, and it is what one gets if one puts $-k$ into the formula and changes the sign $n$ times.

(The formula for $P$ is quickly found. Lay the $n$ things of the bag in a row, sorted, with $k - 1$ sticks between the sorts. One has to choose the places of the sticks among $n + k - 1$.)
:::

So choosing with repetition and choosing without belong to one and the same polynomial. $P(k)$ counts the first, and $(-1)^nP(-k)$ counts the second.

:::try faces
The faces of a cube are coloured with $k$ colours. For the $24$ turns one finds $P(k) = \frac{k^6 + 3k^4 + 12k^3 + 8k^2}{24}$. So there are $P(2) = 10$ kinds in black and white. Calculate $P(-2)$. Which turns are odd on the faces? Which cubes are the ones that are counted?
+++ A hint
How many cycles of faces has a quarter turn? A half turn about the middle of an edge?
+++ Ours
$P(-2) = \frac{64 + 48 - 96 + 32}{24} = 2$.

A move of six places is odd if it has an odd number of cycles. These are the quarter turns, with three cycles, and the half turns about an edge, also with three. The half turns about a face have four cycles, and the turns about a corner two.

With three black faces there are two kinds: three faces at one corner, or two opposite ones and one between them. The first is left alone by the turns about its corner, the second by the half turn about the middle of its middle face. All of these are even. In each case there are no other turns besides the one that does nothing. The other eight kinds have $0$, $1$, $2$, $4$, $5$ or $6$ black faces, and each of them is left alone by some odd turn. For example, if two neighbouring faces are black, the half turn about their common edge exchanges them.
:::

:::try rings
A ring of $n$ beads may only be turned, not turned over. Turn it by one place. Is this an even or an odd move? Which rings are not counted by the law of the minus if $n$ is odd? And which for $n = 4$ in black and white?
+++ Ours
All beads form one cycle, so $n - c = n - 1$. The turn is even for odd $n$ and odd for even $n$. If $n$ is odd, all turns are made of even ones, so no ring is left out, and $-P(-k) = P(k)$.

For $n = 4$ the turns by one and by three places are odd, and the turn by two places is even. An odd turn leaves only the rings of one colour alone. There are $6$ kinds in black and white, and the two with one colour are left out. Indeed $P(k) = \frac{k^4 + k^2 + 2k}{4}$ gives $P(2) = 6$ and $P(-2) = 4$.
:::

What does $k = -1$ say? With one colour there is one colouring, and all moves leave it alone. So $(-1)^nP(-1)$ is $1$ if all moves of $G$ are even, and otherwise $0$. The polynomial knows whether there is an odd move in the group.

The same thing happens in other places where one counts. If one counts whole points in polygons whose corners are whole points, blown up $k$ times, a polynomial arises too, and at $-k$ it counts the points without the border. One calls such statements *reciprocity*.

:::found
- For dominoes $P(-k)$ counts those with two different halves
- $(-1)^nP(-k)$ counts the kinds of colourings that no odd move leaves alone
- One polynomial gives the number of choices with repetition at $k$ and without repetition, up to the sign, at $-k$
:::

# Nobody stays
@ How often does a move leave nothing alone?

Up to now we wanted to know the number of kinds, and moves were the means. Turn this round. Suppose that there is only *one* kind: every place can be reached from every other. Then the mean of the law is $1$. On average a move leaves exactly one place alone.

:::piece stay
:::

*Choose a group.* The bars show how many moves leave $0, 1, 2, \dots$ places alone. In all these examples there is one kind of places.

The move that does nothing leaves all $n$ places alone, which is far more than the mean, if $n \ge 2$. So there must be a move that leaves less than one alone, that is, none. That is a known theorem of Camille Jordan. But how many are there? Is there perhaps only a single one among very many?

:::try square
Let $f(g)$ be the number of places that $g$ leaves alone. Show that the mean of $f(g)^2$ is the number of kinds of *pairs* $(p, q)$ of places, where the order matters and $p = q$ is allowed. Conclude that for $n \ge 2$ it is at least $2$, if all places are of one kind.
+++ A hint
Let the group move pairs $(p, q)$ of places. Which pairs does $g$ leave alone?
+++ Ours
$g$ takes $(p, q)$ to $(gp, gq)$. It leaves the pair alone if it leaves $p$ and $q$ alone. So $f(g)^2$ is the number of pairs that $g$ leaves alone. Its mean is the number of kinds of pairs by our law. A pair with $p = q$ never becomes a pair with $p \ne q$, and for $n \geq 2$ both occur. So there are at least two kinds.
:::

Now comes a little trick. We know the mean of $f$ and something about the mean of $f^2$. We want to know how often $f = 0$. For this look at the product $(f - 1)(f - n)$.

:::try trick
Let $n \geq 2$, and let all $n$ places be of one kind. What values can $(f - 1)(f - n)$ have, and where is it positive? Show that at least the $n$th part of all moves leaves no place alone.
+++ A hint
$f$ is a whole number from $0$ to $n$.
+++ Ours
For $1 \le f \le n$ one factor is at least $0$ and the other at most $0$, so the product is at most $0$. For $f = 0$ it is $n$. Let $s$ be the share of the moves with $f = 0$. Then the mean of the product is at most $s \cdot n$.

On the other hand the product is $f^2 - (n + 1)f + n$. Its mean is the mean of $f^2$, less $n + 1$, plus $n$. As the mean of $f^2$ is at least $2$, this is at least $2 - 1 = 1$. So $sn \geq 1$.
:::

:::law One in $n$
Let a finite group move $n \ge 2$ places so that each can be reached from each. Then at least the $n$th part of its elements leaves no place alone.
:::

This proof is of 1992. Hendrik Lenstra had asked the question [at the end of May 1991](https://arxiv.org/abs/2611.21894), because he needed the answer for a new method to divide large numbers into factors. Peter Cameron and Arjeh Cohen answered it. For Lenstra the places were the solutions of an equation, and a move that leaves none alone meant a prime number $p$ for which the equation has no solution among the remainders modulo $p$. He needed such a prime, and he wanted to find it by trying. The law says that good primes are not rare. Let the equation have the degree $n \geq 2$, whole numbers as coefficients and the highest coefficient $1$, and let it not be divisible into factors of this sort. Among the primes up to a bound take the share of the good ones. As the bound grows, this share tends to a limit, and the limit is at least $\frac1n$. (For this one also needs a theorem of Nikolai Chebotarev, which leads from the moves to the primes. How long one has to wait for the first good prime, this does not say.)

:::try sharp
Can it be exactly the $n$th part? Let $p$ be a prime, and take as places the remainders modulo $p$. The moves are $x \mapsto ax + b$ with $a \ne 0$. How many of them leave nothing alone?
+++ Ours
There are $p(p - 1)$ moves. If $a \neq 1$, the equation $x = ax + b$ has exactly one solution, since one can divide by $1 - a$. If $a = 1$ and $b \neq 0$, there is none. These are $p - 1$ moves, and their share is $\frac{p-1}{p(p-1)} = \frac1p$.
:::

:::try patience
Moves are chosen by chance, one after the other. Each time all moves of the group have the same chance, whatever has been chosen before. One knows only that there are $n = 5$ places of one kind. After how many attempts can one be sure, whatever the group is, that one has found a move that leaves nothing alone with a chance of more than $99$ in $100$?
+++ Ours
In each attempt one fails with a chance of at most $\frac45$. So one fails $21$ times in succession with a chance of at most $\left(\frac45\right)^{21}$, less than $0.0093$. Fewer attempts are not always enough: for the moves $x \mapsto ax + b$ modulo $5$ the chance to fail is exactly $\frac45$, and $\left(\frac45\right)^{20}$ is more than $0.0115$.

For any $n$ it is enough that the number $t$ of attempts is at least $4.61 \cdot n$. For $\left(1 - \frac1n\right)^{t}$ is less than $e^{-t/n}$ with $e = 2.718\dots$, and $e^{-4.61}$ is less than $\frac1{100}$.
:::

So the law cannot be improved for prime $n$. But what if all $n!$ moves are allowed? Count all moves, take away those that leave a chosen place alone, add those that leave two chosen places alone, which have been taken away twice, and so on. In this way one finds the share
$$1 - 1 + \frac1{2!} - \frac1{3!} + \dots \pm \frac1{n!} .$$
For $n = 2$ and $n = 3$ this is exactly $\frac1n$. But as $n$ grows, it tends to $\frac1e = 0.367\dots$, while $\frac1n$ tends to $0$. And in between there is much to discover.

:::try letters
Let all moves of $n \geq 2$ places be allowed. Show that $f$ has the mean $1$ and that the mean of $(f - 1)^2$ is $1$ too, whatever $n$ is.
+++ A hint
How many kinds of pairs are there now?
+++ Ours
All places are of one kind, so the mean of $f$ is $1$. All pairs of different places are of one kind, and all pairs of equal places too, so the mean of $f^2$ is $2$. Then the mean of $(f - 1)^2 = f^2 - 2f + 1$ is $2 - 2 + 1 = 1$.
:::

If a million people get back their hats by chance, one of them on average gets the right one, and the standard deviation is one. That does not depend on the million.

:::answer 2
**How does one count things that a group confuses?** The mean has now been used in the other direction. What can one learn about the moves if one knows the number of kinds?
:::

:::found
- The mean of $f$ counts the kinds of places, the mean of $f^2$ the kinds of pairs $(p, q)$, with $p = q$ allowed
- With $n \ge 2$ places of one kind, at least one move in $n$ leaves nothing alone
- It can be exactly one in $n$
:::

# Your turn
@ Four problems, and what nobody knows.

## Four problems

:::try tables
**All ways to multiply.** A *multiplication* on a set with $n$ elements is any table that gives a result $x * y$ in the set for each $x$ and $y$. No rule has to hold. Two tables are of the same kind if one becomes the other when the elements get new names. How many kinds are there for $n = 2$? Show that for $n = 3$ there are more than $3280$.
+++ A hint
When does the exchange of the two names leave a table with $n = 2$ alone?
+++ Ours
For $n = 2$ there are $2^4 = 16$ tables and two moves. The exchange of the names $a$ and $b$ leaves a table alone if $b * b$ is the other element than $a * a$, and $b * a$ the other one than $a * b$. So two results can be chosen, and the others follow: $4$ tables. The mean is $\frac{16 + 4}{2} = 10$.

For $n = 3$ there are $3^9 = 19\,683$ tables and $6$ moves. The move that does nothing contributes $19\,683 : 6 = 3280.5$ to the mean, and the others contribute at least $0$. (An exchange of two names leaves $3^4 = 81$ tables alone: $c * c$ must be $c$, for it has to rest, and the other eight results form four couples. A cycle of the three names leaves $3^3 = 27$ alone. So the number is $\frac{19\,683 + 3 \cdot 81 + 2 \cdot 27}{6} = 3330$.)
:::

:::try twokinds
**Without the hypothesis.** A finite group moves $n \ge 2$ places, and now there are exactly two kinds of places, or three. Must there be a move that leaves no place alone?
+++ A hint
For two kinds let one place be alone. For something better take a group with four moves, and let each of the three moves other than $1$ rest somewhere else.
+++ Ours
No. If one place is left alone by all moves, there is no such move. That is cheap. But there are examples in which no place is left alone by all moves. Take six places in three couples, and the four moves that turn over an *even* number of couples: none, or two of them. Each move leaves at least one couple alone. The kinds are the three couples. The mean is $\frac{6 + 2 + 2 + 2}{4} = 3$.

With two kinds that have at least two places each it is possible too. Let all six moves of three things act on the three things and also on two further places, which are exchanged by the odd moves. A swap leaves one of the three alone. A move that turns the three round is even and leaves the two further places alone.
:::

:::try oddgroup
**Odd groups.** A finite group with an *odd* number of elements moves $n$ places. Show that in its polynomial $P(k)$ only the powers $k^n, k^{n-2}, k^{n-4}, \dots$ occur. What does this mean for the number of kinds of colourings that an odd move leaves alone? Test it with a ring of three beads.
+++ A hint
Can such a group contain an odd move?
+++ Ours
Let $g$ be a move, and let $m$ be the smallest positive number with $g^m = 1$. The moves $1, g, \dots, g^{m-1}$ are a group with $m$ elements, and its lots $h, hg, \dots, hg^{m-1}$ divide the whole group into parts with $m$ elements each. So $m$ divides the number of elements, and it is odd. If $g$ were odd, $g^m$ would be a product of an odd number of odd moves, so odd. But $1$ is even. So all moves are even, $n - c(g)$ is even for all of them, and only powers $k^{c}$ occur for which $n - c$ is even.

So no kind is lost in the law of the minus: $(-1)^nP(-k) = P(k)$. For the ring with three beads and its three turns $P(k) = \frac{k^3 + 2k}{3}$, and indeed $P(-k) = -P(k)$.
:::

:::try manycycles
**Many cycles are rare.** All $n!$ moves of $n$ things are equally likely. Show that the chance that a move has at least $c$ cycles is at most $\frac{n+1}{2^c}$. Conclude that of all moves of $1000$ things less than one in a hundred has $17$ or more cycles.
+++ A hint
How many kinds of rows of $n$ coins are there, if all places may be moved?
+++ Ours
A move with $c(g)$ cycles leaves $2^{c(g)}$ rows of coins alone. The mean of these numbers is the number of kinds of rows, $n + 1$. If the share $s$ of all moves has at least $c$ cycles, these alone contribute at least $s \cdot 2^c$ to the mean. So $s \cdot 2^c \le n + 1$.

For $n = 1000$ and $c = 17$ this is $\frac{1001}{131\,072}$, less than $0.008$.
:::

## Still open

**The number of nets.** With our formula one can calculate the number of kinds of nets with $n$ points. One goes through all types of moves, that is, through all ways to write $n$ as a sum. Their number grows faster than every power of $n$: already the numbers $2, 3, \dots, s$ with $s^2 \le n$ can be used or left out as one likes, and the rest is filled with ones, and this gives $2^{s-1}$ ways. Is there a way for which the number of steps is bounded by a power of $n$? [Herbert Wilf asked this in 1982](https://arxiv.org/abs/1803.06636), when he considered what one should call an answer to a question of counting. We have found no decision. Here one knows an exact formula, and does not know whether it is a good one.

**One net or two.** Counting the kinds is one thing. Another is to decide for two given nets whether they are of the same kind. In 2015 László Babai [showed](https://arxiv.org/abs/1512.03547) that a number of steps of at most $2^{(\log n)^c}$ is enough, with a fixed number $c$. This bound grows a little faster than every power of $n$, but much more slowly than $2^n$. Whether a power is enough is not known.

:::answer 3
**How does one count things that a group confuses?** Give your answer for the last time. What is counted, what must be decided before one counts, and what else can the mean do?
:::

:::ours
**Our answer.** One does not count the things, and one does not simply divide their number by the number of moves. That is right only if no move except $1$ leaves anything alone. One counts pairs of a move and a thing that it leaves alone. Of these each kind has the same number, as many as there are moves. So the number of kinds is a mean, and to find it one need not see a single kind. One has to know what each move leaves alone.

Before counting one has to decide which moves are allowed. This decision does not come from the counting. The number $15$ was right, and it was the wrong question for a surface without holes.

Take for each move except $1$ the share of the things that it leaves alone. If all these shares together are small, the mean is nearly the simple quotient, as for nets with many points. With a sign for odd moves the same pairs count the kinds of things without an odd symmetry. If one chooses the pairs by chance, one gets a fair choice of a kind. And read backwards, the mean says something about the moves. If all places are of one kind, a move leaves one place alone on average, and if there are $n \ge 2$ places, at least one move in $n$ leaves nothing alone.
:::

:::found
- $10$ and $3330$ kinds of tables
- A group in which each move leaves something alone, though no place is left alone by all
- A move of $1000$ things rarely has many cycles
- Two questions about nets that are open
:::
