title: One colour more
question: Why are fewer colours not enough?
design: colouring
needs: induction, powers of two and binary digits, binomial coefficients, polynomials
colour: #5a6a00
form: chapters

# Nineteen coins
@ Are three colours enough?

Nineteen equal coins lie on a table. Paint them so that two coins that touch have different colours.

:::piece coins
:::

*Press a coin to change its colour.* Try with three colours for a while before you allow yourself a fourth.

With four colours it is easy, and the coins are the proof. With three one gets very near. But there is always a spot where it goes wrong, and if one mends it, the fault turns up somewhere else. That you have not found a colouring proves nothing. There are $3^{19}$ ways to paint the coins, more than a billion, and you have tried twenty.

:::answer 0
**When fewer colours are not enough, what is the reason?** Write down what a reason could look like. Would you know it if you saw it? And must there always be one?
:::

## Enough

Begin with the easier half. How does one see that some number of colours is enough, for *every* heap of coins on a table, a million if you like?

A coin can touch six others, and no more. So seven colours are certainly enough: paint one coin after another, and there is always a colour that none of the neighbours has. But that is careless. A coin does not mind how many neighbours it has. It minds only those that were painted *before* it.

:::try leftmost
Show that four colours are enough for every finite heap.
+++ A hint
Which coin would you paint last?
+++ Another hint
Look at a coin at the edge of the heap, for example the one farthest to the left. If there are several, take the lowest of them. In which directions can it have neighbours?
+++ Ours
Take the coin farthest to the left, and among several the lowest. Its neighbours lie to the right of it, or straight above it. Seen from its centre, two neighbours are at least $60°$ apart, because their coins do not overlap. All directions from straight up over the right to straight down, without straight down itself, are less than $180°$. Four neighbours would need three gaps of $60°$, so $180°$. So there are at most three.

Take this coin away. The rest is a heap again, so it has such a coin too. Take it away, and go on until the table is empty. Now put the coins back in the opposite order and paint each one when it comes back. At this moment at most three of its neighbours are there. So one of the four colours is free.
:::

Nothing in the second half has to do with coins. Let us call any finite number of points a *graph* if some pairs of them are joined by a line. Two points that are joined are *neighbours*. A *colouring* gives each point a colour, so that neighbours have different colours. The coins are the points, and those that touch are joined.

:::law The order in which one paints
If in each part of a graph some point has at most $c$ neighbours within the part, then $c + 1$ colours are enough for the graph.
:::

A part means here: some of the points, at least one, with all lines between them.

:::try easyfirst
So the most comfortable points come *last*. It sounds more natural to do the easy ones first, those with few neighbours. Here is a graph with eight points: $r$ is joined with $a$, $b$ and $d$, then $b$ with $c$, $d$ with $e$ and with $f$, and $f$ with $g$. Always take a point with the fewest neighbours among those that are not painted yet, count all its lines, and give it the first colour that is free, from the list $1, 2, 3, \dots$ How many colours do you use? How many are needed?
+++ Ours
The points $a, c, e, g$ have one neighbour, and all get the colour $1$. Next come $b$ and $f$ with two neighbours each. Both have a neighbour with the colour $1$, so they get $2$. Now $d$ and $r$ are left, with three neighbours each. Each of them has neighbours with the colours $1$ and $2$. So the one that comes first gets $3$, and the other one, which sees $1$, $2$ and $3$, gets the colour $4$.

Two colours are enough: $1$ for $r, c, e, f$ and $2$ for $a, b, d, g$. And if one begins with $r$ and always goes on to a neighbour of a painted point, two are all that one uses. An easy point is easy because few neighbours can stand in its way. That helps only if they are there already.
:::

## Not enough

Now the other half, and the nineteen coins. Four colours are enough for them. Why are three too few?

One reason would be plain. If four coins all touched each other, they would need four colours. But four equal coins on a table never do this. The reason must lie somewhere else.

:::try nineteen
Find it. Look at two coins that touch, and at the two that touch both of them.
+++ A hint
Four coins lie like this, in a rhombus. Paint three of them. What do you know about the fourth?
+++ Ours
Let two coins $a$ and $b$ touch each other, and let $p$ and $p'$ both touch $a$ and $b$. With three colours, $a$ and $b$ use up two of them. So $p$ and $p'$ *both* have the third. The two tips of a rhombus have the same colour.

The ring consists of six rhombi, and each begins at the tip where the one before it ends. So all seven tips have the same colour. But the first and the last tip touch each other.
:::

That is a reason, and it is of another kind than four mutual neighbours. No single place is to blame. A colour is handed on from one place to the next, by force, until it arrives where it must not be. Leave any one coin unpainted, and three colours are enough for the others, as you can try above.

So there are at least two reasons for many colours, and they do not look alike. For the next graph one might need a third, and a fourth. Or is there one that always works?

# One way
@ How short can the longest drive be?

In a town every street is to become one-way. A *drive* follows the arrows and passes no crossing twice. The mayor does not want long drives.

:::piece streets
:::

*Press a street to turn its arrow round.* The longest drive is drawn in gold. Make it as short as you can, first in the town with four crossings, then in the others.

:::try everybody
In the first town each of the four crossings is joined with each other one. Show that in such a town, with any number $n \ge 1$ of crossings, *some* drive passes all of them, however the arrows point.
+++ A hint
Leave out one crossing $x$, and suppose that there is a drive $a_1 \to a_2 \to \dots \to a_{n-1}$ through all others. Where can $x$ be put in?
+++ Ours
For one crossing nothing is to be shown. Let there be a drive $a_1 \to \dots \to a_{n-1}$ through all crossings but $x$.

If the street between $x$ and $a_1$ points to $a_1$, begin at $x$. Otherwise it points from $a_1$ to $x$. Let $a_i$ be the last one on the drive whose street points *to* $x$. If $i = n - 1$, put $x$ at the end. If not, the street between $x$ and $a_{i+1}$ points to $a_{i+1}$, and one can drive $a_i \to x \to a_{i+1}$.
:::

If each crossing is a player and each arrow points from the winner to the loser, this says: after a tournament in which each has played against each, one can put all players in a row such that everybody has beaten the next one.

So $q$ mutual neighbours, which need $q$ colours, also force a drive through $q$ crossings. Is that an accident? The third town, the wheel, has no four crossings that are all joined with each other. Yet you will not get below four there either. And four colours are what the wheel needs: a ring of five needs three, and the hub is joined with all of them.

## From colours to streets, and back

:::try colourstreets
A town can be coloured with $q$ colours. Point the arrows so that no drive passes more than $q$ crossings.
+++ A hint
The colours may be numbers.
+++ Ours
Let the colours be $1, \dots, q$. Two crossings that are joined have different numbers. Let each arrow point to the larger one. On a drive the numbers grow with each street, so there are at most $q$.
:::

That is how the net of triangles does it, and it would work just as well with a million crossings: three colours, and no drive passes more than three.

Now the other direction. Let someone have pointed the arrows, and let no drive pass more than $q$ crossings. Can we find $q$ colours? There is a natural attempt. Write at each crossing how many crossings the longest drive has that *ends* there. These are numbers from $1$ to $q$.

:::try heights
Suppose first that one can never drive round in a circle: there is no *round trip*. Show that then the numbers are a colouring.
+++ Ours
Let a street lead from $u$ to $v$, and let the longest drive that ends in $u$ have $k$ crossings. It does not pass $v$. If it did, one could drive from $v$ to $u$ along its last part, and then by the street back to $v$, a round trip. So it can be continued to $v$, and the number of $v$ is at least $k + 1$. Neighbours have different numbers.
:::

With round trips this breaks down. In a triangle whose arrows go round, each crossing gets the number $3$. The drive that ends in $u$ has already been at $v$, and cannot be continued.

:::try repair
Mend the proof. The numbers should come from only *some* of the streets.
+++ A hint
Close streets until there is no round trip any more, but do not close more than necessary. What does that mean for a street that you closed?
+++ Another hint
Let the street from $u$ to $v$ be closed, and suppose that opening it would create a round trip. Then the open streets lead from $v$ to $u$. Compare the numbers of the two.
+++ Ours
Open as many streets as possible without a round trip. Now count only drives on open streets, and write their numbers at the crossings. By the last task the two ends of an *open* street have different numbers.

Let the street from $u$ to $v$ be closed. If one opens it too, there is a round trip, because no more streets could be open. It uses this street, so the rest of it is a way along open streets from $v$ to $u$. Along open streets the numbers grow. So the number of $u$ is larger than the number of $v$, and again they are different.

All numbers lie between $1$ and $q$, since drives on open streets are drives. So $q$ colours are enough.
:::

:::law Colours are a length
Let a graph need exactly $q$ colours. However its lines are directed, some drive passes at least $q$ different points. And the lines can be directed so that no drive passes more than $q$.
:::

The theorem was found by several people in the nineteen-sixties, among them Tibor Gallai, Maria Hasse, Bernard Roy and L. M. Vitaver. It turns a question about painting into a question about distances. For the nineteen coins it says: draw an arrow at each contact, in any way you like. There is a chain of four different coins along the arrows.

## Work that has to wait

A house is built. There are many jobs, some of which must be finished before others can begin. If $a$ must be before $b$, and $b$ before $c$, then $a$ must be before $c$. Each job takes a day, and there are as many workers as one likes.

:::try house
How many days does the house need? Why can no plan be faster, and why is there a plan as fast as this?
+++ A hint
Days are colours. Which jobs must not have the same colour?
+++ Ours
Join two jobs if one of them has to wait for the other. If $k$ jobs form a chain, each waiting for the one before, no plan has fewer than $k$ days. Now let $k$ be the length of a longest chain. Give each job the day that is the number of jobs in the longest chain that ends with it. If $a$ must be before $b$, then $b$ has a later day than $a$, because each chain that ends with $a$ can be continued with $b$. This plan respects everything, and it has $k$ days.
:::

Here the longest drive is itself a set of mutual neighbours, since of any two jobs in a chain one waits for the other. In an order the plain reason is always the true one. In a graph without an order it need not be: the wheel has a drive with four crossings, but no four that are all joined.

:::found
A reason that is never wrong: *in whatever way you direct the lines, there is a long drive*. It gives the exact number for each graph. But to use it one has to speak about all directions at once, and a graph with $m$ lines has $2^m$ of them.
:::

:::answer 1
**When fewer colours are not enough, what is the reason?** You have now seen mutual neighbours, a colour that is handed on, and a drive that cannot be avoided. Which of them would convince somebody who has only a minute?
:::

# Fourteen
@ How many ways are there?

One can also ask for more than yes or no. In how many ways can one paint the four corners of a square with three given colours, if corners that are joined by a side have to differ?

:::try square
Find the number. Then find it for $q$ colours.
+++ A hint
Go round. The first corner has $3$ choices, the second $2$, the third $2$. And the last one?
+++ Another hint
The last corner has two neighbours. Do they have the same colour, or not? Treat the two cases separately.
+++ Ours
Let the corners be $A, B, C, D$. The corner $D$ has the neighbours $A$ and $C$.

*$A$ and $C$ have the same colour.* That is $q$ choices, and then $B$ and $D$ have $q - 1$ choices each. Together $q(q-1)^2$.

*They have different colours.* That is $q(q-1)$ choices, and then $B$ and $D$ have $q - 2$ choices each. Together $q(q-1)(q-2)^2$.

The sum is $q(q-1)\bigl(q - 1 + (q-2)^2\bigr) = q(q-1)(q^2 - 3q + 3)$. For $q = 3$ this is $6 \cdot 3 = 18$.
:::

The useful question was whether two points that are *not* joined have the same colour. If they have the same, one may just as well unite them to one point. If they have different colours, one may as well join them by a line. Read backwards, this takes a line away.

:::try takeaway
Let $e$ be a line of a graph $G$. Let $G - e$ be the graph without this line, and let $G/e$ be the graph in which moreover its two ends are united to one point. If this makes two lines out of one, keep one of them. Let $P_G(q)$ be the number of colourings of $G$ with $q$ given colours. Show that
$$P_G(q) = P_{G-e}(q) - P_{G/e}(q) ,$$
and that $P_G(q)$ is a polynomial in $q$.
+++ Ours
A colouring of $G - e$ gives the ends of $e$ either different colours or the same. The first ones are the colourings of $G$. The second ones are the colourings of $G/e$: give the united point the common colour. So $P_{G-e} = P_G + P_{G/e}$.

Both graphs on the right have fewer lines than $G$. Go on until no lines are left. A graph with $n$ points and no lines has $q^n$ colourings. So $P_G(q)$ is a sum and difference of powers of $q$, with whole numbers that do not depend on $q$.
:::

:::law One polynomial for all numbers of colours
For each graph $G$ there is a polynomial $P_G$ whose value at $q = 0, 1, 2, \dots$ is the number of colourings with $q$ given colours. For each line $e$ we have $P_G = P_{G-e} - P_{G/e}$.
:::

George David Birkhoff introduced this polynomial in 1912, for maps, in the hope of proving that four colours are always enough for them.

:::try ringcount
Find the polynomial of a ring with $n \ge 3$ points. What does it say about rings and two colours?
+++ A hint
Take one line away. What is left is a chain of $n$ points, with $q(q-1)^{n-1}$ colourings. What is $G/e$?
+++ Ours
Without one line the ring is a chain. Its first point has $q$ choices and each further one $q - 1$. If one unites the ends of the line, one gets a ring with $n - 1$ points. So $R_n = q(q-1)^{n-1} - R_{n-1}$, and $R_3 = q(q-1)(q-2)$.

The answer is $R_n = (q-1)^n + (-1)^n (q-1)$. For $n = 3$ this is $(q-1)\bigl((q-1)^2 - 1\bigr) = (q-1)\,q\,(q-2)$, as it should be. And if it holds for $n - 1$, then
$$\begin{aligned} R_n &= q(q-1)^{n-1} - (q-1)^{n-1} - (-1)^{n-1}(q-1) \\ &= (q-1)^n + (-1)^n (q-1) . \end{aligned}$$
For two colours this is $1 + (-1)^n$. A ring with an even number of points has two colourings with two colours, and one with an odd number has none.
:::

So the polynomial knows when the colours are too few: then its value is $0$. It is a strange kind of reason, though. A sum of many numbers with signs happens to vanish, and one does not see why.

## Minus one colour

A polynomial has a value at every number, also where nobody asked for one. The square has $(q-1)^4 + (q-1)$ colourings. For $q = 3, 2, 1$ these are $18$, $2$ and $0$. For $q = -1$ the value is
$$(-2)^4 + (-2) = 14 .$$
*Fourteen of what?* There are not minus one colours. The triangle has $q(q-1)(q-2)$ colourings, and for $q = -1$ this is $-6$.

:::try fourteen
Forget the sign. What are there six of in a triangle, and fourteen in a square?
+++ A hint
Think of streets.
+++ Another hint
The square has $2^4 = 16$ ways to put an arrow on each side. Which two are missing?
+++ Ours
The directions without a round trip. A square has $16$ directions, and in two of them one can drive round, one way or the other. A triangle has $8$, and again two go round.
:::

That could be chance. To see that it is not, compare how the two numbers behave when a line is taken away.

:::try lastline
Direct all lines of $G$ except $e$, without a round trip. In how many ways can one now direct $e$, so that there is still none? Show that for the number $A(G)$ of directions without a round trip
$$A(G) = A(G - e) + A(G/e) .$$
+++ A hint
Let $e$ join $u$ and $v$. The arrow from $u$ to $v$ is forbidden if one can drive from $v$ to $u$. Can both arrows be forbidden?
+++ Another hint
Both arrows are allowed if no drive leads from one end to the other. What happens then if one unites the ends?
+++ Ours
The arrow $u \to v$ closes a round trip exactly if there is already a drive from $v$ to $u$. The arrow $v \to u$ does so exactly if there is a drive from $u$ to $v$. Both drives cannot exist, because one after the other would contain a round trip. So *at least one* arrow is always allowed. This gives $A(G-e)$ directions, and one more for each direction of $G - e$ in which *both* arrows are allowed.

These are the directions without a drive between $u$ and $v$ in either sense. Unite $u$ and $v$. A round trip of the new graph through the united point would come from a round trip of $G - e$ or from a drive between $u$ and $v$. So there is none. If both $u$ and $v$ were joined with $w$, the two lines point the same way at $w$, since otherwise one could drive over $w$ from one end to the other. So they may be made one line. Conversely, each direction of $G/e$ without a round trip comes from exactly one such direction of $G - e$. So there are $A(G/e)$ of them.
:::

Now lay the two rules beside each other:
$$\begin{aligned} P_G &= P_{G-e} - P_{G/e} , \\ A(G) &= A(G-e) + A(G/e) . \end{aligned}$$
They differ by a sign. And in $G/e$ there is one point less.

:::try minusone
Show that $A(G) = (-1)^n P_G(-1)$ for each graph $G$ with $n$ points.
+++ Ours
By induction on the number of lines. Without lines $P_G(-1) = (-1)^n$, and there is exactly one way to direct nothing. So both sides are $1$.

Let $e$ be a line, and let the claim hold for graphs with fewer lines. The graph $G - e$ has $n$ points and $G/e$ has $n - 1$. So
$$\begin{aligned} (-1)^n P_G(-1) &= (-1)^n P_{G-e}(-1) + (-1)^{n-1} P_{G/e}(-1) \\ &= A(G-e) + A(G/e) = A(G) . \end{aligned}$$
:::

:::law Colouring with minus one colour
Let $G$ be a graph with $n$ points. Up to the sign $(-1)^n$, the value $P_G(-1)$ is the number of ways to direct all lines without a round trip.
:::

Richard Stanley found this in 1973. The arrows have come back by themselves. First they told us the least number of colours. Now we counted colours, went one step too far, below nothing, and there they were again.

## Heights

One can see all fourteen in one picture. Give the corners of the square four heights, not all the same, and let water run down along the sides. If neighbours have different heights, each side gets an arrow, and there is no round trip, since water does not come back to where it was.

:::piece fourteen
:::

*Pull the point.* Each place in the picture stands for heights of the four corners. On each of the four circles two neighbours have the same height, and when you cross it, one arrow turns round. If one raises all four corners by the same amount, or stretches all differences by the same factor, no arrow changes. So the picture needs only two dimensions.

:::try fields
Count the fields, and do not forget the one outside. Why does each direction without a round trip have a field?
+++ A hint
Given the arrows, you have to find heights. You had such numbers in your hand when streets became colours.
+++ Ours
There are fourteen: thirteen that are bounded by circles all around, and the outside. To find heights for given arrows without a round trip, give each corner the number of corners on a longest drive that *begins* there. As before, neighbours have different numbers, and along each arrow the number becomes smaller. So the water runs as wanted.

Two different directions cannot share a field, because within a field no arrow turns. As there are fourteen directions and fourteen fields, each has exactly one.
:::

For $n$ points that are all joined with each other, a direction without a round trip is simply an order of the points. There are $n!$ of them, and indeed $P(-1) = (-1)(-2)\cdots(-n)$. *Colouring with minus one colour is sorting.*

Counting has given us something beautiful, and it has not given us a reason. For that we have to go back to a graph and look at it. What can it hide?

# Tickets
@ Can every small part be harmless?

A railway line has $1000$ stations. For each pair of stations there is a ticket from the one to the other, always from left to right. Two tickets must have different colours if the one ends where the other begins, so that nobody confuses them when changing trains.

:::piece tickets
:::

*Press a field to give the ticket a colour.* The stations stand on the diagonal. Right of a station are the tickets that begin there, and above it are those that end there. No colour may stand both above a station and right of it. Two colours are enough for four stations. Try five.

Three tickets of which any two meet do not exist. In the order of their beginnings, the first would end where the second begins, and the second where the third begins. Then the first has ended before the third begins.

So the plain reason asks for only two colours. How many are needed?

:::try stationsets
You have $q$ colours for all tickets. For each station write down the *set* of colours of the tickets that begin there. Show that any two stations have different sets. What follows for the number of stations?
+++ A hint
Take two stations, $i$ to the left of $j$. There is a ticket from $i$ to $j$. In which of the two sets is its colour?
+++ Ours
The ticket from $i$ to $j$ begins at $i$. So its colour is in the set of $i$. No ticket that begins at $j$ may have this colour, because one could change from the first to the second. So the colour is not in the set of $j$, and the two sets are different.

There are $2^q$ sets of colours. So there are at most $2^q$ stations. For $1000$ stations nine colours are too few, because $2^9 = 512$.
:::

That is why five stations cannot do with two colours: there are only four sets. The reason for many colours does not sit in any place on the line. *The stations run out of sets.*

:::try digits
Show that ten colours are enough for $1000$ stations, and even for $1024$.
+++ A hint
Number the stations $0, 1, 2, \dots$, and write the numbers with ten binary digits. A ticket goes from a smaller number to a larger one. In which digit does one see that it is larger?
+++ Ours
Compare the two numbers from the left, and take the first digit in which they differ. It is $0$ at the beginning of the ticket and $1$ at its end. Let the colour be the place of this digit. There are ten places. If a ticket with the colour $c$ ends at $j$, then the digit $c$ of $j$ is $1$. If a ticket with the colour $c$ begins at $j$, this digit is $0$. So never do both happen.
:::

:::law Tickets
All tickets between $n$ stations on a line can be coloured with $q$ colours, such that no ticket ends where one of the same colour begins, if and only if $n \le 2^q$.
:::

## A station at every point

What if there is a station at every point of an endless straight line, and a ticket for each pair of points? There are more tickets than one could ever number.

:::try everywhere
Show that nevertheless the colours $1, 2, 3, \dots$ are enough, if one may use all of them.
+++ A hint
All fractions can be numbered. What does one find between two points?
+++ Ours
The fractions can be numbered, so let them be the colours. For the ticket from $x$ to $y$ choose a fraction $r$ with $x < r < y$. A ticket from $y$ to $z$ gets a fraction larger than $y$, so a different one.
:::

## One change

So there are graphs without three mutual neighbours that need as many colours as one likes. But the tickets have small rings of five that already need three colours. Somebody who tests all parts with five points finds out that two colours are not enough. Could a graph need a thousand colours, and *every* part with at most a hundred points be content with two?

Look again at how the tickets were made. We had the stations, all joined with each other, and with an arrow on each line. Then the *arrows* became the new points, and two of them were joined if one ended where the other began. We can do that again. Two tickets that meet are a journey with one change: from $a$ over $b$ to $c$. The journeys $(a,b,c)$ and $(b,c,d)$ are joined, with an arrow from the first to the second. And so on: journeys with two changes, with three.

:::try logarithm
Let $D$ be a graph with an arrow on each line, and let $D'$ be the graph of its arrows. Show: if $D'$ can be coloured with $q$ colours, then $D$ can be coloured with $2^q$. So what happens to the number of colours when one goes from tickets to journeys?
+++ A hint
The same sets as before, now at the points of $D$.
+++ Ours
Give each point of $D$ the set of colours of the arrows that begin there. If an arrow leads from $u$ to $v$, its colour is in the set of $u$ and not in the set of $v$. So neighbours have different sets, and the $2^q$ sets are a colouring of $D$.

So if $D$ needs more than $2^q$ colours, then $D'$ needs more than $q$. For $1000$ stations the tickets need ten colours, more than $2^3$. So the journeys with one change need at least four. The number falls quickly, but with enough stations at the start it is as large as one likes, however often one repeats the step.
:::

With each step the number of colours shrinks, and we need more stations to make up for it. What do we gain? Look at closed walks. A walk goes from a point to a neighbour, along an arrow or against it, and it is closed if it ends where it began.

:::piece turns
:::

*Each point of the ring is a journey, and neighbours fit together.* A step with the arrow is a step forward, one against it a step back. At some points the walk turns round: it comes with a step forward and leaves with a step back, or the other way. Strike out the turns, and see what is left.

:::try turnsout
Between two neighbours on the walk stands what they have in common. For two tickets it is a station, for two journeys with one change it is a ticket. Show: these common parts form a closed walk one level lower, and its length is the length of the old walk, less the number of its turns.
+++ A hint
Let the walk come to a ticket from $a$ to $b$, and leave it. What is common with the ticket before, and what with the ticket after? Compare a turn with a point that is not a turn.
+++ Ours
A point of the walk is an arrow of the lower graph, from $a$ to $b$. A step forward *to* it comes from an arrow that ends in $a$, so $a$ is what the two have in common. A step forward *from* it goes to an arrow that begins in $b$, and the common part is $b$. For steps back it is the other way: coming back to it the common part is $b$, and going back from it, it is $a$.

So where the walk does not turn, one common part is $a$ and the other $b$, and these are neighbours in the lower graph. At a turn both are the same, and one of them can be struck out. What remains is a closed walk in the lower graph, with one step for each point that is not a turn.
:::

:::try shorter
Suppose that a closed walk of odd length exists among the journeys with $k$ stations. Show that it has at least $2k + 1$ steps.
+++ A hint
How often does a closed walk turn? Can it turn never?
+++ Another hint
From forward to back, and from back to forward: along a closed walk these alternate. So the number of turns is even. If there were no turns at all, all steps would go forward, or all back.
+++ Ours
The number of turns is even, because the two kinds alternate. It is not $0$: in a step forward the first station moves to the right, so with steps in one sense only one does not come back. So there are at least two turns. If one strikes them out, the length stays odd, and it becomes shorter by at least two. We are one level lower, with $k - 1$ stations.

After $k - 1$ levels we are at the stations themselves. A closed walk of odd length has at least three steps there, since no station is its own neighbour. So at the beginning there were at least $3 + 2(k-1) = 2k + 1$.
:::

And two colours fail only where there is a ring of odd length. Here is the reason, in case you want it: in a connected piece without such a ring, choose a point $o$ and give each point the colour $1$ or $2$, according to whether its distance from $o$ is even or odd. If two neighbours had the same colour, the ways from $o$ to them and the line between them would form a closed walk of odd length, and such a walk contains a ring of odd length: cut it where it meets itself, and one of the two parts is odd again.

:::law Every small part is harmless
For all $q$ and $m$ there is a graph that needs more than $q$ colours, although each part with at most $m$ points needs at most two.
:::

:::try assemble
Put the proof together.
+++ Ours
Choose $k \ge 2$ with $2k \ge m$, and take the journeys that pass $k$ stations. A part with at most $2k$ points contains no ring of odd length, since such a ring would be a closed walk of odd length with at most $2k$ steps. So two colours are enough for it.

The whole needs more than $q$ colours if the graph one level below needs more than $2^q$, and that one needs so many if the graph below it needs more than $2^{2^q}$, and so on. At the bottom are the stations. All are joined with each other, so they need as many colours as there are stations. Take enough.
:::

So nobody who sees only small parts can say how many colours a graph needs. No list of forbidden small patterns can be the reason. In the nineteen coins the colour was handed on around the ring. Here everything is locally as harmless as it can be, and the trouble is only in the whole.

These graphs still have rings of *four*, for example the tickets $(1,3), (3,4), (2,3), (3,5)$. Is it perhaps the short even rings that force the colours? No. Paul Erdős proved in 1959 that [there are graphs that need more than $q$ colours and have no ring of any kind with at most $m$ points](A:comb.graphs.girth). He did not show one. He let chance draw the lines, took a point out of each short ring, and proved that what is left can need as many colours as one likes.

:::read R:dev.comb.graphs.colouring.how-few-colours | How few colours keep neighbours apart?
Two colours and rings of odd length in full, and why a colouring is a map from one graph to another.
:::

:::answer 2
**When fewer colours are not enough, what is the reason?** Has your answer survived the tickets? Try to say in one sentence where the reason was, if it was in no part.
:::

# Groups of ninety
@ How many boxes do you need?

Two hundred people form all possible groups of ninety. Each group is written on a card. Sort the cards into boxes, so that any two groups in the same box have a member in common.

The box of Anna is a good beginning. Into it go all groups to which Anna belongs. That is $45$ percent of all cards, because each group contains $90$ of the $200$ people.

:::try fill
Continue in this way, and find $22$ boxes that take all cards.
+++ A hint
A box for Anna, one for Boris, one for Clara. How long do you have to go on? When do the groups that are left have a member in common in any case?
+++ Ours
Give $21$ people a box each, and put each card into the first of these boxes that belongs to one of its members. The groups that are left consist of people without a box. There are $179$ of these. Two groups of $90$ among $179$ people have a common member, because $90 + 90 > 179$. So one more box takes them all.
:::

After twenty-one boxes only a little more than one card in a million is left over. For this ridiculous rest we need a whole box. Surely a better sorting could save some of the boxes?

As a graph: the cards are the points, and two groups are joined if they have *no* common member. The boxes are the colours. Let us ask our reasons.

Mutual neighbours are groups of which no two have a member in common. Three such groups would need $270$ people. So there are at most two, and they ask for two boxes.

Then there is another one, the simplest of all: count how much goes into a box. If no box can hold more than $45$ percent of the cards, one needs at least three.

:::try circle
Show that no box, however cleverly filled, holds more than $\frac kn$ of all cards, if $n \ge 2k$. Put the people in a circle.
+++ A hint
Look at the $n$ groups of $k$ people who sit next to each other. How many of these can be in one box?
+++ Another hint
Let the people on the seats $1, \dots, k$ be in the box. Every other such group in the box contains some, but not all, of these. So it begins or ends within them. Pair the groups: one ends on the seat $i$, the other begins on the seat $i + 1$.
+++ Ours
*In one circle.* Let one of the groups in the box sit on the seats $1, \dots, k$. Each other group of neighbours that has a member in common with it separates two seats $i$ and $i + 1$ with $1 \le i < k$: it ends on $i$ or it begins on $i + 1$. These two groups have no common member, because together they need $2k \le n$ different seats. So for each $i$ at most one of them is in the box. With the first group this makes at most $1 + (k - 1) = k$ of the $n$ groups.

*In all circles.* Now let the people sit down in all possible ways. In each way at most $\frac kn$ of the groups of neighbours are in the box. Each card appears as a group of neighbours equally often, because no person and no seat is special. So the box has at most $\frac kn$ of all cards.
:::

The argument is due to Gyula Katona, from 1972. The theorem is older: Paul Erdős, Chao Ko and Richard Rado proved it in 1938 and published it in 1961.

So size asks for three boxes, and we have twenty-two. Try a small case, in which one can see everything: groups of two among five people.

:::piece boxes
:::

*Press a pair to put it into another box.* Two pairs are joined if they have nobody in common, and then they must not be in the same box. A box holds at most two fifths of the pairs, so size asks again for three boxes, and here three are enough. But for groups of three among eight, size asks for three boxes and our way of filling uses four.

## If boxes could be shared

Before we look for the reason, a question that shows where it must be. Suppose that boxes are rented by time. A group need not lie in one box all day. It has to be in *some* box at each moment, or let us say: its times in all boxes together make one day.

:::try rent
Show that then $\frac{200}{90}$ box-days are enough, a little more than two, and that less is impossible.
+++ A hint
Rent a box for each of the $200$ people, for the same short time.
+++ Ours
Each person gets a box for $\frac1{90}$ of a day, and in it lie all groups to which this person belongs. A group has $90$ members, so it lies $90$ times for $\frac1{90}$ of a day. The rent is $200 \cdot \frac1{90} = \frac{20}9$ box-days.

Less is impossible. While a box is rented, it holds at most $\frac{90}{200}$ of all cards. All cards together need one day each. So the rent is at least $\frac{200}{90}$.
:::

So counting was not careless. It gives the exact answer to a slightly different question, in which things may be divided. The difference between $2\frac29$ and $22$ is the price of having to decide. A reason for twenty-two boxes must see something that disappears as soon as one may cut a day into pieces.

What can that be? A thing cannot be on both sides at once. One has to change sides somewhere.

# Two teams
@ What cannot be avoided on the way to the other side?

Let $n$ people stand in a row. Some go to the plus team, some to the minus team, and the others watch. Write down a word with $n$ letters: $+$, $-$ or $0$ for each person. At least one person plays, so $00\cdots0$ is not allowed.

If some of those who watch join a team, we say that the word *grows*. So $0{+}0$ can grow to ${-}{+}0$ and further to ${-}{+}{+}$. The *opposite* of a word arises when the teams exchange their names.

Now each word gets a label, a number with a sign, by two rules.

1. Opposite words have opposite labels.
2. If one word grows out of another, their labels are not opposite.

:::piece disc
:::

These are the words with three letters, those with a last letter $0$ or $+$. The other ones are their opposites, so they need no picture. On the edge the last letter is $0$, and there opposite words lie opposite each other. Two words are joined if one grows out of the other. *Press a word to change its label.* A line with opposite labels is red. Can you avoid red lines with the labels $\pm1$ and $\pm2$ alone?

:::try twoletters
Begin smaller, with two letters. Draw the eight words as a ring, so that neighbours grow out of each other. Show that the labels $+1$ and $-1$ are not enough.
+++ Ours
The ring is $+0$, ${+}{+}$, $0+$, ${-}{+}$, $-0$, ${-}{-}$, $0-$, ${+}{-}$, and back to the beginning. Go from $+0$ half round to $-0$. The labels at the two ends are opposite. So on the way the label must change its sign somewhere, between two neighbours. If only $1$ and $-1$ are allowed, these two labels are opposite, against the second rule.
:::

:::law Too few labels
Give each word with $n \ge 1$ letters $+$, $-$, $0$, except $00\cdots0$, a label from $\pm1, \pm2, \dots, \pm m$. If opposite words have opposite labels, and no word grows into one with the opposite label, then $m \ge n$.
:::

One letter needs one number. Two letters need two, as you have seen. The step from each number of letters to the next is the same, and it is a matter of counting something that turns out odd.

Call a row of $n$ words a *ladder* if the first has one player, and each next one grows out of the one before by exactly one player. So the last one has no more zeros. In the picture the ladders are the triangles. Look at the $n$ labels of a ladder. The ladder is *mixed* if they are $n$ different numbers, even without the sign, and if the signs alternate when one puts them in the order of their size. For example, $-1, +2, -3$ and $+2, -3, +7$ are mixed, in whatever order they stand on the ladder. A mixed ladder *begins with plus* if the smallest number has a plus.

If there is one mixed ladder, then there are $n$ different numbers, and the law is proved. We show more: *the number of mixed ladders that begin with plus is odd.*

## Taking one word away

:::try facets
Take a ladder of $n \ge 2$ words, in which no two labels are opposite. Take one word away, so that $n - 1$ are left. In how many ways can one do this, so that the rest is mixed and begins with plus? Show: in exactly one way if the ladder is mixed, and otherwise in two ways or in none.
+++ A hint
First let the whole ladder be mixed, and begin with plus. Which label may go? And if it begins with minus?
+++ Another hint
Let the ladder not be mixed, and let there be one way: without the word $w$ the rest is mixed and begins with plus. Now put the label of $w$ back into the row. Where are two neighbours with the same sign?
+++ Ours
*The ladder is mixed.* If it begins with plus, one may take away only the largest number: without the smallest it begins with minus, and without one in between two equal signs stand beside each other. If it begins with minus, one has to take away the smallest, and then all is well. So there is exactly one way.

*It is not mixed.* Suppose that there is a way, and that the word $w$ is taken away. Then the other labels, in the order of size, are $+, -, +, \dots$ If the label of $w$ is equal to one of them, one can take away either of the two equal ones and nothing else, because a repeated label spoils the rest. These are two ways. If it is a new number, put it into the row at its place. Since the whole is not mixed, either two equal signs stand beside each other now, or the row alternates. The second is impossible here, because then the ladder would be mixed. So there is one pair of equal signs side by side. Only one, for all others alternated before, and between a $+$ and a $-$ a new sign is equal to exactly one of its neighbours. To repair the row, one has to take away one of these two, and either will do. If the pair stands at the beginning, both are plus. So again there are two ways.
:::

Now count on one half of the picture, as if the rest did not exist.

:::try disclemma
Let $n \ge 2$, and suppose that among the words with $n - 1$ letters the number of mixed ladders that begin with plus is always odd. Look only at the words with $n$ letters whose last letter is $0$ or $+$. Show that among these the number of *all* mixed ladders, with plus or minus at the beginning, is odd.
+++ A hint
Count pairs: a ladder, and a word whose removal leaves a rest that is mixed and begins with plus. Count once by ladders, with the last task. Then count by the rests: to how many ladders does a given rest belong?
+++ Another hint
In a rest one step is missing. If the missing word stood somewhere below the top, there are two ways to fill the gap. What if the top word is missing?
+++ Ours
*By ladders.* Each mixed ladder gives one pair, and each other ladder two or none. So the number of pairs is odd exactly if the number of mixed ladders is.

*By rests.* Let a word below the top be missing. The gap lies between two words of which the larger has two more players, or it is at the bottom, below a word with two players. Two people have to join, and one may let the one or the other join first. That makes two ladders. Now let the top word be missing. The highest word of the rest has one zero left. If this zero is not at the end, the person may join the plus team or the minus team, and that makes two ladders again. If it is at the end, only $+$ is allowed in our half. That makes *one* ladder.

So up to an even number, the number of pairs is the number of rests of this last kind. In them all words end with $0$. Without this last letter they are ladders with $n - 1$ letters, mixed and beginning with plus, and the two rules hold for them too. By assumption their number is odd.
:::

In the piece you can check this. As long as no line is red, the number of mixed triangles is odd.

:::try wholecircle
Finish the proof: the number of mixed ladders that begin with plus, now among *all* words with $n$ letters, is odd.
+++ A hint
The top word of a ladder ends with $+$ or with $-$. What does the change of names do to the ladders that begin with minus?
+++ Ours
For $n = 1$ there are two ladders, the word $+$ alone and the word $-$ alone. Their labels are opposite, so exactly one of them has a plus.

Let $n \ge 2$. The top word has no zeros, so it ends with $+$ or $-$, and then all words of the ladder end with this sign or with $0$. So each ladder belongs to exactly one half. The mixed ladders in the first half are odd in number. Some of them begin with plus. Those that begin with minus become ladders of the second half that begin with plus, if one takes the opposite of each word. And each mixed ladder of the second half that begins with plus arises so. Together the number of those that begin with plus is the number of all mixed ladders in the first half, and this is odd.
:::

So nobody can avoid a mixed ladder. The proof does not say where it is. One thing always stays over.

## Back to the boxes

Two teams that have nobody in common: that is what must not happen in a box. Let there be $n$ people, groups of $k$, and $n \ge 2k$. Suppose that $n - 2k + 1$ boxes were enough, one fewer than we used.

:::try labels
Give each word a label, so that both rules hold, with fewer than $n$ numbers. If both teams are small, label by size. If one team has at least $k$ players, there are cards of groups within the team, and they lie in boxes.
+++ A hint
Let at most $2k - 2$ people play. Use the numbers $1, \dots, 2k - 2$. Which sign?
+++ Another hint
Otherwise at least $2k - 1$ people play, so at least one team has $k$ players or more. Among all groups of $k$ within one of the two teams, look for the one whose box has the smallest number. The numbers $2k - 1, 2k, \dots$ are still free.
+++ Ours
Number the boxes $1, \dots, n - 2k + 1$.

*At most $2k - 2$ people play.* The number of the label is the number of players. The sign is plus if the first player in the row is in the plus team, and minus otherwise.

*At least $2k - 1$ people play.* Then at least one team has $k$ players. Among all groups of $k$ within the plus team or within the minus team take one whose box has the smallest number $c$. Let the number of the label be $2k - 2 + c$. The sign tells in which team the group is. It cannot be in doubt: a group in the plus team and one in the minus team have nobody in common, so they are not both in the box $c$.

*First rule.* If the teams exchange their names, the numbers stay and the signs change.

*Second rule.* Let a word grow, and suppose that the labels before and after have the same number. If the number is at most $2k - 2$, both words have equally many players, so nothing has grown. If it is $2k - 2 + c$ and the signs differ, a group of the box $c$ was in one team before, and another group of the box $c$ is in the other team afterwards. Whoever was in a team has stayed there. So the two groups have nobody in common, and they lie in the same box. That is not allowed.

The largest number is $2k - 2 + (n - 2k + 1) = n - 1$. But $n$ letters need at least $n$ numbers. So $n - 2k + 1$ boxes are not enough.
:::

:::law The number of boxes
Let $k \ge 1$ and $n \ge 2k$. Sort all groups of $k$ among $n$ people into boxes, so that any two groups in the same box have a common member. The least number of boxes is $n - 2k + 2$.
:::

For two hundred people and groups of ninety that is $22$. Nobody can save the last box with its handful of cards.

Martin Kneser asked for this number in 1955, and László Lovász proved it in 1978, with topology. The words are the reason: they form a sphere. For three letters, the picture above is the upper half of a ball's surface, flattened, and the opposite words are opposite points. The law about labels is what remains of a theorem on spheres, that a continuous map from the sphere to the plane sends some two opposite points to the same place. Jiří Matoušek found a proof with words only, in 2004.

So the reason for twenty-two boxes is that one cannot come from one side of a sphere to the other without passing something. A graph of cards has a shape, and the colours feel it.

:::found
Five kinds of reason for many colours: mutual neighbours, a colour that is handed on by force, sets that run out, boxes that are too small, and a sphere that one cannot cross. For each of them there are graphs where it stays silent and another one speaks.
:::

# Every reason there is
@ Is there always a reason?

Five reasons, found one after the other, and no end in sight. The long drives of the one-way streets always tell the truth, but who can look at all $2^m$ directions? One wants something that can be written down, line by line, and that anybody can check. A *proof*, for this one graph.

Fix a number $q$, for example $q = 3$. We look for graphs that need more than $q$ colours. The first is plain: $q + 1$ points, all joined with each other. We call it the *block*. From graphs that we have, we make new ones by three rules.

**Add.** Put in further points and lines, as you like.

**Unite.** Unite two points that are not joined to one point, which gets the lines of both. If two lines become one, keep one.

**Couple.** Take two graphs, with a line $xy$ in the first and a line $x'y'$ in the second. Unite $x$ with $x'$. Take both lines away. Join $y$ with $y'$ instead.

:::try safe
Show that each rule leads from graphs that need more than $q$ colours to one that needs more than $q$ colours.
+++ A hint
For the third rule: colour the new graph with $q$ colours. What do you know about the colours of $y$ and $y'$, compared with that of the united point?
+++ Ours
*Add.* A colouring of the larger graph would also colour the smaller one.

*Unite.* If the new graph had a colouring with $q$ colours, one could give both old points the colour of the united one. They are not joined, so this would be a colouring of the old graph.

*Couple.* Let the new graph have a colouring with $q$ colours. The points $y$ and $y'$ are joined, so they have different colours. Then at least one of them has another colour than the united point. If it is $y$, we have a colouring of the first graph, in which also the line $xy$ is respected. If it is $y'$, the same holds for the second graph. Neither exists.
:::

So whatever is built by these rules carries its reason with it. One only has to show how it was built.

:::piece rules
:::

*Here $q = 3$, and the block has four points.* Press a line, and the graph is coupled with a new block at this line. Press two points that are not joined, one after the other, and they are united. The first thing that you get, after one coupling, are two rhombi with a common tip, whose other tips are joined. Then try to build the wheel with five spokes, which gave you trouble as a town.

:::try wheel
How does one get the wheel from two blocks?
+++ A hint
After one coupling there are seven points and eleven lines. The wheel has six points and ten lines.
+++ Ours
Couple two blocks. Let $u$ be the common tip. The first block has the points $u, a, b, y$, where $u$ and $y$ are no longer joined. The second has $u, c, d, y'$, where $u$ and $y'$ are no longer joined, and $y$ is joined with $y'$. Now unite $a$ with $c$, which are not joined. The new point $h$ is joined with $u, b, d, y, y'$, so with all others. The others form a ring: $u, b, y, y', d$, and back to $u$. That is the wheel with the hub $h$.
:::

:::try sixblocks
How were the nineteen coins built?
+++ Ours
One coupling makes a ring of two rhombi, with the contact between the last tips. In general, let there be a ring of $m$ rhombi whose first and last tip, $s$ and $t$, are joined. Couple it with a new block, at the line $st$ and any line $t'y'$ of the block, and unite $t$ with $t'$. The line $st$ goes. The block without its line $t'y'$ is a rhombus with the tips $t$ and $y'$. And $s$ is joined with $y'$. That is a ring of $m + 1$ rhombi. The block itself is a ring of one rhombus. So the nineteen coins are six blocks, coupled five times.
:::

"The colour is handed on" and "four mutual neighbours" were the same reason after all, used once and used six times.

## Nothing is missing

And now the other way round. Can *every* graph that needs more than $q$ colours be built in this way?

Suppose that there is one that cannot, with $n$ points. Among all graphs with the same $n$ points that need more than $q$ colours and cannot be built, choose one with as many lines as possible. Call it $G$. If one adds any line to $G$, the result can be built.

:::try classes
Suppose first that $G$ has this property: if $x$ is not joined with $y$, and $y$ not with $z$, then $x$ is not joined with $z$. Show that $G$ can be built after all.
+++ A hint
Then the points fall into classes. Within a class nobody is joined. And between two classes?
+++ Ours
Put two points into the same class if they are equal or not joined. By the property, this divides the points into classes: within a class no two are joined, and points of different classes are always joined. Give each class a colour of its own. That is a colouring. As $G$ needs more than $q$ colours, there are at least $q + 1$ classes. Choose one point from each of $q + 1$ classes. They are all joined with each other, so they form a block. By adding points and lines one gets $G$.
:::

So this is not the case. There are three points $x$, $y$, $z$ in $G$ such that $x$ is not joined with $y$ and $y$ not with $z$, and yet $x$ is joined with $z$.

:::try gluing
Build $G$.
+++ A hint
The graph $G$ with the line $xy$ in addition can be built. So can $G$ with the line $yz$.
+++ Another hint
Take the second one as a copy, with points $v'$ for the points $v$. Couple the two at the lines $yx$ and $y'z'$. Then there are too many points. Which rule makes them fewer?
+++ Ours
The graph $G$ with the additional line $xy$ can be built, because $G$ has as many lines as possible. The graph $G$ with the additional line $yz$ can be built as well. Take a copy of it, and write $v'$ for the copy of the point $v$.

Couple the two, at the line $yx$ of the first and the line $y'z'$ of the copy. Then $y$ and $y'$ are one point, the two additional lines are gone, and $x$ is joined with $z'$.

Now unite each other point $v$ with its copy $v'$, one pair after the other. Are they not joined? Between the two halves the only new line goes from $x$ to $z'$, and these are not a point and its copy. That other pairs are already united does not change this: it moves only the ends of lines at other points. So the rule may be used.

At the end each point has met its copy. The lines are those of $G$, from both halves, and the line from $x$ to $z$. But this one belongs to $G$. So the result is $G$ itself. It has been built.
:::

:::law Every reason can be built
A graph needs more than $q$ colours if and only if it can be made from blocks of $q + 1$ mutual neighbours by adding, uniting and coupling.
:::

György Hajós published this in 1961. The cards of the two hundred people, the tickets, the journeys, the wheel: whatever needs many colours needs them because of mutual neighbours, put together in a clever way and folded. They need not be *in* the graph. They are where the graph comes from.

## What this is not

The law promises a building plan, and it does not promise a short one. That is where the good news ends.

**Long plans.** A colouring is a short proof that $q$ colours are enough: one checks each line once. The building plan is a proof that they are not enough, and nobody knows a way to keep it short in all cases. Whether there are graphs that need very long plans was asked by Anthony Mansfield and Dominic Welsh. Toniann Pitassi and Alasdair Urquhart showed in 1995 that it is a question about logic: short plans exist for all graphs that need more than three colours if and only if a certain powerful system of logic has a short proof for everything that it can prove. Hardly anybody expects that. As far as we have found, nobody can disprove it.

**Maps.** Let the points be the countries of a map, and join two if they have a border in common. Four colours are always enough. Kenneth Appel and Wolfgang Haken proved this in 1976 with the help of a computer, which had to go through a very long list of cases. That a graph from a map never needs five colours is true. A reason that one could keep in one's head is still missing.

**Two reasons at once.** Let $G$ and $H$ both need many colours, each for its own reason. Take as new points the pairs of a point of $G$ and a point of $H$, and join two pairs if they are neighbours in *both* places.

This graph needs at most as many colours as $G$: give each pair the colour of its first point. In the same way it needs at most as many as $H$. Should it not need exactly the smaller of the two numbers? One would have to spoil the reasons of both graphs at once. Stephen Hedetniemi conjectured in 1966 that this cannot be done. It is true as long as one of the graphs needs at most four colours. In 2019 Yaroslav Shitov found, in a paper of three pages, graphs for which it is false. And in August 2026 Steven Raanes announced a proof of much more: there are $G$ and $H$ that both need more than a million colours, or any other number, while for the pairs *four* are enough. Julius Zeiss found a gap in it, and reported in October that a repaired proof gives *five* in place of four. No referee has confirmed this yet, as far as we know. The proof speaks of shapes, as ours did for the cards. Two excellent reasons, side by side, can nearly cancel each other.

:::read R:dev.comb.graphs.maps.same-graph | What is a graph, and when are two graphs the same?
Maps from one graph to another, the language in which colourings, pairs and copies are all the same kind of thing.
:::

# Your turn
@ Which reason fits?

You know several reasons now. In each problem you have to find out which one speaks.

:::try primes
Join two whole numbers if their difference is a prime number. How many colours are needed for all whole numbers together?
+++ A hint
Which differences are certainly not prime?
+++ Another hint
For the other half look for numbers that are all joined with each other, beginning with $0$ and $2$.
+++ Ours
Four. Colour each number by its remainder on division by $4$. Two numbers with the same colour differ by a multiple of $4$, and this is never a prime number.

Three are not enough: the numbers $0, 2, 5, 7$ have the differences $2, 5, 7, 3, 5, 2$. All are prime, so the four are mutual neighbours.
:::

:::try courts
Twenty-eight players play a tournament, each once against each other, and no game is a draw. Each game takes place on grass, on clay or in a hall. Show that there are four players $a, b, c, d$ such that $a$ has beaten $b$, $b$ has beaten $c$, $c$ has beaten $d$, and all three games were on the same kind of court.
+++ A hint
Look at the games on grass alone. If there is no such row there, how many colours are enough for this graph?
+++ Another hint
Now each player has three colours, one for each kind of court. How many triples are there?
+++ Ours
Suppose that there is no such row. Draw an arrow from the winner to the loser. The games on grass form a graph in which no drive passes more than three players. So it can be coloured with three colours. The same holds for clay and for the hall.

Give each player the triple of the three colours. There are $27$ triples. Two players have met on some kind of court, and there they have different colours. So all $28$ players have different triples, and that is impossible.
:::

:::try networks
Each two of a thousand people are connected by a line of their own, and each line belongs to one of several networks. In no network is there a ring with an odd number of people. How many networks are there at least? Is this number enough?
+++ A hint
How many colours does one network need?
+++ Ours
In a network without a ring of odd length two colours are enough. Call them $0$ and $1$, and write for each person a row of digits, one for each network. Two people are connected in some network, and there their digits differ. So different people have different rows. With $k$ networks there are $2^k$ rows, so $2^k \ge 1000$ and $k \ge 10$.

Ten are enough. Give the people different rows of ten binary digits. The line between two people goes to the network whose number is the first place in which their rows differ. In each network a line connects a $0$ with a $1$ at its place. Around a ring these digits alternate, so its length is even.
:::

:::try stranger
Among $n \ge 1$ people no three know each other mutually. Show that they can be divided into fewer than $2\sqrt n + 1$ groups, so that in no group two people know each other.
+++ A hint
All friends of one person are strangers to each other. Use this as long as somebody has many friends.
+++ Another hint
What does *many* mean? When nobody has many friends any more, paint one after another.
+++ Ours
As long as somebody has at least $\sqrt n$ friends among those who are left, make a group of all these friends, and take them out. No two of them know each other, since together with that person they would be three. Each time at least $\sqrt n$ people go, so this happens at most $\sqrt n$ times.

Then everybody who is left has fewer than $\sqrt n$ friends among them. Let $D < \sqrt n$ be the largest number of friends. Painting one after another needs at most $D + 1$ groups, fewer than $\sqrt n + 1$. Together these are fewer than $2 \sqrt n + 1$.
:::

## Still open

**The plane.** Join any two points of the plane whose distance is exactly $1$. For almost seventy years one knew only that at least four and at most seven colours are needed. The four come from two rhombi with a common tip, the first thing that you built from two blocks. In 2018 Aubrey de Grey found $1581$ points for which four colours fail. In the autumn of 2026 OpenAI published a proof that five are not enough either, together with a version that a computer can check, and we have had it checked too. So the number is six or seven. Some finite set of points must then already need six colours, by a theorem of Nicolaas de Bruijn and Paul Erdős. But unlike de Grey, the new proof does not show one.

**Trees in one-way towns.** A town that needs many colours has long drives. What else can it not avoid? Stefan Burr conjectured in 1980: if a graph needs at least $2k - 2$ colours, then however its lines are directed, it contains *every* tree with $k$ points and with arrows given in advance. For the tree that is a single drive this is the law about lengths, and there $k$ colours are enough. In 2026 a proof for about $k \log k$ colours was announced, up to a constant factor. The conjecture itself is open.

:::answer 3
**When fewer colours are not enough, what is the reason?** You have asked this at the coins, in the one-way town and at the tickets. Write your answer now, and read the earlier ones after it.
:::

:::ours
That a number of colours is enough, one shows with a colouring, and a good order finds one: the comfortable points come last. That fewer are not enough needs a reason, and the reason need not be visible in any part of the graph. The tickets need ten colours, and no three of them are mutual neighbours. There are graphs that need a thousand, and every part with a hundred points is content with two.

Each reason that we met sees something. Mutual neighbours see a crowd in one place. Sizes see how full the boxes can be, and they are exactly right if boxes may be shared. Sets of colours see how many different places there can be. The words with plus and minus see that a graph can have a shape, and that nobody comes from one side to the other unnoticed.

And two reasons are never silent. However one directs the lines, a graph that needs $q$ colours has a drive through $q$ points. And it can be built from $q$ mutual neighbours by adding, uniting and coupling. So there is always a reason, and it is always the same: somewhere in the past of the graph stand $q$ points that all know each other. Only the way from there to the graph may be long, and nobody knows a way to make it short every time.
:::
