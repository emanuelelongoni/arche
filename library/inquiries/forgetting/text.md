title: Backwards
question: What does one see when all arrows are turned round?
design: forgetting
needs: sets and maps, orders, sums and products, slopes of simple functions; groups in the sixth chapter
colour: #8a3324
form: chapters

# The guests and the houses
@ Which way do questions go?

Four guests stay in a village with three houses, $a$, $b$ and $c$. Every guest sleeps in one house. So there is a map from the guests to the houses, and it goes in one direction only. From a guest you get a house. From a house you get nothing definite. It may have two guests, or none.

But now ask a question about *houses* that can be answered with yes or no: Has it a green door? Does it stand by the river? From it you get at once a question about *guests*: Do you sleep in a house with a green door? The map goes from guests to houses, and the questions go from houses to guests. They always do.

So a map gives us a *translation* of questions. Let us forget the map and keep only the translation.

:::piece translate
:::

*Each row says which guests answer yes to the question "Do you sleep in this house?".* Press the places as you like. The piece makes the other questions out of these three and tests whether the translation makes sense.

:::try sense
What must a translation do with "and", "or" and "not", if it comes from a map? When does your table come from a map?
+++ A hint
How often may one guest say yes?
+++ Ours
If a guest sleeps in a house, then the house is "green and by the river" exactly if it is green and it is by the river. The same holds for "or" and "not". So the translation of "$P$ and $Q$" is the translation of $P$ and that of $Q$, and so on. The question "Is it a house at all?", to which every house says yes, gets a yes from every guest.

The table comes from a map if every guest has exactly one yes. With no yes a guest would sleep nowhere, and with two yeses in two houses.
:::

:::try fromtable
A translation turns every yes-or-no question about the houses into one about the guests, and it fits together with "and", "or" and "not". Show that it comes from exactly one map.
+++ A hint
Ask the guest $g$ the three questions "Is it $a$?", "Is it $b$?", "Is it $c$?". What do you know about the "or" of the three, and about the "and" of two of them?
+++ Ours
Let $T$ be the translation. The question "$P$ or not $P$" is answered with yes by every house. It becomes "$T(P)$ or not $T(P)$", and so every guest says yes to it. In the same way a question to which all houses say no becomes one to which all guests say no.

Now "Is it $a$, or $b$, or $c$?" is always yes. So the guest $g$ says yes to at least one of the three translated questions. And "Is it $a$ and is it $b$?" is always no. So $g$ does not say yes to two of them. So there is exactly one house for which $g$ says yes. Call it $f(g)$.

Every question $P$ is an "or" of such single questions, namely over the houses with the answer yes. (If there are none, we have just seen what happens.) So $g$ says yes to $T(P)$ exactly if $f(g)$ says yes to $P$. So $T$ comes from $f$. Another map $f'$ would send some guest to another house, and "Is it this house?" would be translated differently.
:::

:::law Maps are translations
Let $X$ and $Y$ be finite sets. Every map from $X$ to $Y$ translates the yes-or-no questions about $Y$ into questions about $X$, and it respects "and", "or" and "not". Every translation that respects them comes from exactly one map from $X$ to $Y$.
:::

So nothing has been lost. Whoever knows only the questions and their translations knows all maps between finite sets. But everything is seen from the other side: where there was an arrow from $X$ to $Y$, there is now one from the questions about $Y$ to the questions about $X$. What looks different from this side?

:::try sides
A map may send two guests to the same house. It may leave a house empty. What do you notice of it in the translation?
+++ A hint
Is every question about guests a translation? Do two different questions about houses always become different questions?
+++ Ours
If two guests sleep in the same house, no translated question can tell them apart. So the question "Are you this one of the two?" is not a translation. If no two guests share a house, then every question about guests is a translation: ask for the houses in which those with the answer yes sleep. So *the map keeps guests apart exactly if every question is a translation.*

If a house is empty, the question "Is it this house?" and the question that is always no become the same question. If no house is empty, two different questions about houses differ for some house, and so for a guest who sleeps there. So *every house is used exactly if different questions stay different.*
:::

The two words have changed places. "Different things stay different" on one side means "everything is reached" on the other. This will happen again and again.

:::try onlyor
Suppose that a translation respects only "or", and turns the question that is always no into the question that is always no. What does it come from?
+++ Ours
Now a guest can say yes to several of the single questions, or to none. All other translations follow by "or". So one gets for each guest a set of houses, any set: the houses that this guest has a key to, for instance. Every table in the piece gives such a translation. "Do you have a key to a green house or to a house by the river?" is the "or" of the two questions. With "and" this goes wrong, because there may be a key to a green house and a key to a house by the river, but none to a green house by the river.
:::

:::answer 0
A first answer. **What does one see when all arrows are turned round?** Is it something new, or the same once more?
:::

# How far has the house got?
@ Can one read a plan off its interruptions?

A house is being built. There are jobs, and some of them have to be done before others: the walls before the roof, the cable before the plaster. Whoever comes to the building site sees which jobs are finished. Not every set of jobs is possible. If the roof is on, the walls are there. We call a set of jobs a *state* if with each job it contains all those that have to be done before it. The empty site is a state, and so is the finished house.

:::piece cuts
:::

*Press jobs to do them or to undo them.* In the plan a line leads up from a job to a job that has to wait for it. On the right are all states. A line leads upwards from a state to each state that has one job more.

:::try count
How many states has a plan with four jobs that must be done one after the other? With four jobs that do not depend on each other? Which numbers in between do you find in the piece?
+++ Ours
One after the other: $5$ states, since only the number of finished jobs matters. Independent jobs: every set is a state, so $2^4 = 16$. In the piece there are plans with $8$ and with $10$ states as well.
:::

Now somebody loses the plan. A photograph has been taken in every possible state, and of each pair of photographs we know whether everything that is finished on the first is finished on the second. The jobs are not named. Is the plan lost?

:::try recover
Find the jobs again, using only which state is contained in which.
+++ A hint
In the piece, look for the states with only one line leading down from them.
+++ Another hint
For a job $j$ consider the smallest state in which $j$ is done.
+++ Ours
For a job $j$ let $S_j$ be the state that consists of $j$ and all jobs that must be done before it. A state inside $S_j$ that contains $j$ is all of $S_j$. So every smaller state in $S_j$ is contained in $S_j$ without $j$, which is a state itself. So directly below $S_j$ there is exactly one state.

Conversely let $S$ be a state with exactly one state directly below it. If $j$ is a job in $S$ such that nothing in $S$ has to wait for $j$, then $S$ without $j$ is a state directly below $S$. So there is only one such job $j$ in $S$. (There is at least one, as $S$ is finite and not empty.) From every other job in $S$ one gets, by going on to a job that waits for it, to $j$ at last. So all of them come before $j$, and $S = S_j$.

So *the jobs are the states with exactly one state directly below*. And $i$ comes before $j$ or is equal to it exactly if $S_i$ is contained in $S_j$. The plan is there again, up to the names.
:::

:::law The plan is in its states
A finite plan can be recovered from the list of its states, if one knows only which state is contained in which. The jobs are the states that have exactly one state directly below them.
:::

This is a theorem of Garrett Birkhoff, and it also says which lists occur. States can be put together: if $S$ and $T$ are states, then so are the jobs that are done in $S$ *or* in $T$, and the jobs that are done in $S$ *and* in $T$.

:::try planmaps
Let $f$ be a map from the jobs of one plan to those of another, and suppose that it respects the order: if $i$ comes before $j$, then $f(i)$ comes before $f(j)$ or is equal to it. Which way do the states go? Show that every translation of states that respects "and", "or", the empty site and the finished house comes from exactly one such map.
+++ A hint
For a job $j$ of the first plan look at all states of the second plan whose translation contains $j$. Is there a smallest among them?
+++ Ours
A state $T$ of the second plan gives a state of the first: all $j$ with $f(j)$ in $T$. If $i$ comes before $j$, then $f(i)$ comes before $f(j)$ or is equal to it, so it is in $T$ too. So the states go backwards.

Now let $h$ be a translation, and $j$ a job of the first plan. The states $T$ for which $j$ lies in $h(T)$ have a smallest one $T_0$, the "and" of all of them, and there is at least one, the finished house. $T_0$ is not empty. If it were the "or" of two smaller states, then $j$ would lie in the translation of one of these, and $T_0$ would not be the smallest. So $T_0$ has only one state directly below it: two different ones would together give $T_0$. By what we proved $T_0 = S_k$ for exactly one job $k$, and we let $f(j) = k$. Then $j$ lies in $h(T)$ exactly if $S_k$ is contained in $T$, that is, if $k$ is in $T$.

If $i$ comes before $j$, then every state $h(T)$ that contains $j$ contains $i$. With $T = S_{f(j)}$ one sees that $f(i)$ lies in $S_{f(j)}$. So $f$ respects the order. A map with the same translation would give the same $k$ for every $j$.
:::

So plans and maps between them can be seen from behind as well, through their states.

## The film runs backwards

There is a second way to turn a plan round, and one must not mix them up. Let the film run backwards. The house is pulled down. What had to be built first is now pulled down last. The states of this plan are the *complements* of the states of the first: what is still to do in one is done in the other.

:::try film
Which question has the same answer for a plan and for the plan that runs backwards? Look for a plan that is its own reverse, and for one that is not.
+++ Ours
The number of states is the same, since a set is a state of the one plan exactly if its complement is a state of the other. The number of possible orders in which one worker can do all jobs is the same too: read each of them backwards. The length of the longest chain is the same.

A chain is its own reverse. The plan with one job that has to be done before two others is not. In its reverse two jobs have to be done before a third, and that is another plan.
:::

# Walls and corridors
@ Who walks through the walls of a maze?

A maze is made of rooms in rows, with walls between them. If there is no wall between two neighbours, one can go through. The outer wall is closed. In a good maze one can get from every room to every other, and there is only *one* way to do it, if one does not turn back.

:::piece maze
:::

*Press a wall to take it away, press a gap to build a wall.* Rooms from which one can reach each other have the same colour. Walls that are joined to the outer wall are dark, the others are red.

Look at the picture once more, and exchange foreground and background. Now a mouse runs *along the walls*, from post to post, as a mouse may do in an old house. The outer wall counts as one single place for it, a large one. For the mouse the corridors are the obstacles.

:::try ring
Show: one can get from every room to every other exactly if the mouse cannot run round in a ring. (A ring may lead through the outer wall.)
+++ A hint
One direction: what does a ring of walls do to the rooms? For the other direction suppose that the rooms fall into several parts, and follow the walls round one part.
+++ Ours
A ring of walls has rooms inside and rooms outside, and nobody gets from one to the other. If it leads through the outer wall, it cuts the maze into two pieces.

Conversely, suppose that one cannot get from some room to some other. Let $A$ be the set of all rooms that can be reached from the first. Colour these rooms. Wherever a coloured room and an uncoloured one are neighbours, there is a wall between them. Look at a post inside the maze, where four rooms meet. If one goes round it, the colour changes an even number of times. So an even number of these walls meet there. So a mouse that comes along such a wall can always go on along another one, unless it arrives at the outer wall. As there are finitely many posts, it comes to some place for the second time, and then it has run round in a ring. Or it arrives at the outer wall. Then let it start again at the same wall in the other direction. It gets into a ring, or it arrives at the outer wall again, and then it has gone from the outer wall to the outer wall, which is a ring too.
:::

That is one half of it. For the other half one can count.

:::try posts
Let there be $m$ rows of $n$ rooms. How many places for walls are there between the rooms? How many posts are inside? Now let the rooms be connected. Show: there is only one way between any two rooms exactly if the mouse can get from every post to the outer wall.
+++ A hint
A connected net with $k$ points has at least $k - 1$ lines. It has exactly $k - 1$ if it has no rings, and then there is one way between any two points. A net with $k$ points and no rings has at most $k - 1$ lines, and exactly $k - 1$ if it hangs together.
+++ Ours
There are $m(n - 1) + (m - 1)n$ places for walls, and $(m-1)(n-1)$ posts inside. One calculates
$$m(n-1) + (m-1)n = (mn - 1) + (m-1)(n-1) .$$
The rooms with their gaps are a net with $mn$ points. The posts with the walls are a net with $(m-1)(n-1) + 1$ points, as the outer wall counts as one. Each of the places is a gap or a wall. So the formula says: gaps and walls together are as many as two nets without rings need for hanging together, one on the rooms and one on the posts.

Let the rooms be connected. Then the net of walls has no rings, by what we proved. The gaps are at least $mn - 1$, the walls at most $(m-1)(n-1)$, and the sum is fixed. So there are exactly $mn - 1$ gaps if and only if there are exactly $(m-1)(n-1)$ walls. The first means that there is one way between any two rooms, the second that the mouse can get from everywhere to the outer wall.
:::

:::law Walls and corridors
In a maze there is exactly one way between any two rooms if and only if for the mouse in the walls there is exactly one way between any two places, where the outer wall is one place.
:::

The two sentences are the same sentence, once about rooms and once about posts. A net of ways without rings that joins everything is called a *tree*. So the corridors are a tree exactly if the walls are. Every good maze contains two trees, one between the branches of the other. Whoever builds a good maze builds two, and whoever proves something about good mazes has proved it about their walls.

:::try cheap
Taking away a wall costs money, and not every wall costs the same. The rooms are to be connected as cheaply as possible. One can always take away the cheapest wall that joins two parts which are not yet connected. What does this method look like for the mouse?
+++ A hint
Where the cheapest gaps are made, the dearest walls remain.
+++ Ours
Let all prices be positive and different. The cheapest gaps form a tree, because a gap that closes a ring would not be needed. So the walls that remain form a tree of the mouse. The gaps and the walls together cost a fixed sum. So the gaps are as cheap as possible exactly if the remaining walls are as *dear* as possible.

So the mouse looks for its dearest tree. It can begin with everything standing and give up the *cheapest* wall as long as this wall lies in a ring, or it can choose the dearest walls one after the other and leave out those that close a ring. The first of these is what we did with the rooms: a wall lies in a ring of the mouse exactly if there are different parts of the rooms on its two sides. So with one method and one proof that it works one has two.
:::

:::answer 1
**What does one see when all arrows are turned round?** You have had questions, plans, and mazes. What exactly is exchanged in each case, and what remains?
:::

# The bill
@ From which end should one begin to calculate?

A baker makes white loaves and dark ones. For a white loaf one needs $3$ portions of wheat dough and $1$ of rye dough, for a dark one $1$ portion of wheat dough and $4$ of rye dough. A portion of wheat dough needs $5$ spoons of flour and $3$ of water, a portion of rye dough $4$ spoons of flour and $5$ of water.

:::piece bakery
:::

*Set the order on the left and the prices on the right.* Quantities are calculated from left to right, prices from right to left. At each of the three counters one can write the bill.

:::try counters
Why is the bill the same at all three counters? What does a price at the counter for loaves mean?
+++ Ours
At each counter the bill is the sum of quantity times price. Take the counter for dough. The quantity of a dough is the sum over the loaves, "how much of it for each, times how many of these". Its price is the sum over the ingredients, "how much of each, times what it costs". So the bill is a sum over all ways from a loaf through a dough to an ingredient: number of loaves, times portions, times spoons, times price. If one adds up for each dough, or for each loaf, or for each ingredient, it is the same sum.

The price of a loaf says by how much the bill grows if one more is ordered.
:::

The quantities go from the order to the shopping list. The prices go from the shopping list back to the order, through the same recipes, read in the other direction. So which way is better? That depends on what stays the same. If the prices in the market change every hour and the order does not, calculate the quantities once. If a thousand customers come with different orders, calculate the prices once.

:::read R:dev.lin.dual.transpose.all-lamps-on | Can one always switch on all the lamps?
What the same table says when it is read by rows and when it is read by columns, with a proof that uses only this.
:::

:::try ends
One wants to multiply a row with $1000$ numbers by a table with $1000$ rows and columns, then by a second such table, and then by a column with $1000$ numbers. The result is a single number. How many multiplications does it take if one begins at the end with the row? And if one multiplies the two tables first?
+++ Ours
A row times a table takes $1000 \cdot 1000$ multiplications and gives a row. After two tables one has $2$ million, and the last step adds $1000$. In all $2{,}001{,}000$.

The product of the two tables has a million entries, each a sum of $1000$ products. In the usual way this alone takes a thousand million multiplications. So one is about five hundred times slower, for the same result.
:::

## A million slopes

Here is a calculation in small steps. Each step takes two numbers that are already there, inputs, constants or results, and adds, subtracts or multiplies them. At the end there is one number $R$. By how much does $R$ change if one changes the first input a little? The second? The answer is a *slope* for each input, that is, the derivative of $R$ with respect to it.

One can find each slope by itself, by following a small change through the whole calculation. If there are a million inputs, one has to do it a million times. Now go to the baker. The slope of $R$ with respect to an *intermediate result* is a price: how much $R$ grows for each unit more of it. And prices are calculated from the end.

:::piece back
:::

*Four steps lead from $x$, $y$, $z$ to $R$.* Under each number there is room for its price. The price of $R$ itself is $1$. Press the button to go one step back.

:::try steps
A step has calculated $c$ from $a$ and $b$, and the price $p$ of $c$ is known. What do $a$ and $b$ get from it if $c = a + b$, if $c = a - b$, and if $c = a \cdot b$? What does one do with a number that has been used in two steps?
+++ Ours
If $c = a + b$, then one unit more of $a$ gives one unit more of $c$. So $a$ gets $p$, and so does $b$. If $c = a - b$, then $a$ gets $p$ and $b$ gets $-p$. If $c = a \cdot b$, then $c$ grows $b$ times as fast as $a$. So $a$ gets $p \cdot b$ and $b$ gets $p \cdot a$.

A number that is used in several steps gets something from each. These are added, like the bills for the same flour from two doughs. (This is the chain rule for derivatives.) One has to go through the steps in reverse order, so that every price is complete before it is passed on.
:::

:::law All slopes for four times the price
Let a calculation with $s$ steps, each an addition, a subtraction or a multiplication, give a number $R$ from any number of inputs. Then the slopes of $R$ with respect to *all* inputs can be found with at most $4s$ further steps, if one has kept the intermediate results.
:::

:::try four
Prove it.
+++ Ours
Go back through the steps, the last one first, and let all prices be $0$ at the beginning, except that of $R$, which is $1$. For a multiplication one has to form $p \cdot b$ and $p \cdot a$ and add each to the price that is already there. These are two multiplications and two additions. For an addition or a subtraction there are only two additions or subtractions. So one needs at most four for each step.
:::

So it does not matter whether there are three inputs or a million. This is how the large programs of our time learn that recognise pictures or write sentences. They have an enormous number of settings, and one number $R$ says how bad the result is. In one run backwards the program finds out for *every* setting in which direction it should be moved a little. Seppo Linnainmaa published the method in 1976, for errors of rounding. Several people had it at about that time.

There is a price that the law mentions only in passing. *One has to keep the intermediate results.* For the way back one needs the numbers of the way there, in the opposite order. Whoever goes forwards may forget. Whoever wants to come back must remember, or do the same work again.

# The mirror sentence
@ When does one get a second theorem for nothing?

We have turned several things round, and each time there was a proof on one side and a second one on the other. Can one do it once and for all?

Let us say what an arrow is, and no more. There are *things*, and *arrows* from a thing to a thing. If an arrow leads from $A$ to $B$ and another from $B$ to $C$, one can go one after the other, and gets an arrow from $A$ to $C$. For three arrows in a row it does not matter which two one puts together first. For each thing there is an arrow to itself that does nothing. That is a *world*. Sets with their maps are one, plans with the maps that respect the order are another.

Now turn round all arrows of a world. If one goes one after the other, one has to read the names in the opposite order, and nothing else changes. All rules hold again. *So the turned world is a world.*

:::law The mirror sentence
If a sentence about things and arrows follows from these rules alone, then its mirror sentence, in which every arrow is turned round, follows from them too.
:::

The proof is short. A proof from these rules goes from one step to the next. Turn round every arrow in every step. The rules allow the turned steps too, and at the end the mirror sentence stands there.

:::try start
In the world of sets there is a thing $S$ from which exactly one arrow leads to every thing. Which? What is the mirror sentence, and which set does it speak of? Show that in any world two such things are alike in exactly one way.
+++ A hint
Two things $S$ and $S'$ are alike if there are arrows from each to the other which undo each other.
+++ Ours
From the empty set there is exactly one map to every set, since there is nothing to decide. In the mirror one looks for a thing *to* which exactly one arrow leads from every thing. That is a set with one element.

Let $S$ and $S'$ have the property. There is exactly one arrow from $S$ to $S'$ and exactly one from $S'$ to $S$. Go there and back. That is an arrow from $S$ to $S$. There is only one, and "do nothing" is one. So there and back is to do nothing, and the same for $S'$. The mirror sentence is that two things of the second kind are alike in exactly one way. For this we do not have to do anything.
:::

:::try pairs
Two sets $A$ and $B$ have a set of pairs $A \times B$, with an arrow to $A$ (take the first) and one to $B$ (take the second). Describe it with arrows only: what is special about it among all sets with an arrow to $A$ and an arrow to $B$? What do you see in the mirror?
+++ A hint
If there is a set $X$ with a map to $A$ and a map to $B$, how does it come to the pairs?
+++ Ours
A thing $P$ with arrows to $A$ and $B$ is called a *product* if for every $X$ with arrows to $A$ and to $B$ there is exactly one arrow from $X$ to $P$, such that first this one and then those of $P$ are the given ones. For sets: an element of $X$ gives an element $a$ of $A$ and an element $b$ of $B$, and it has to go to the pair $(a, b)$.

In the mirror there is a thing $S$ with arrows *from* $A$ and *from* $B$, and for every $X$ with arrows from $A$ and from $B$ there is exactly one arrow from $S$ to $X$ that fits. For sets put $A$ and $B$ next to each other without letting anything coincide. A map from this set is given by a map on the part $A$ and a map on the part $B$. So the mirror image of the *product* is the *sum* $A + B$. If $A$ has $2$ elements and $B$ has $3$, one has $6$ and the other $5$.
:::

Times and plus are mirror images. Nobody would guess that from the numbers. So each rule for the one that follows from the rules for arrows gives a rule for the other. $A \times B$ and $B \times A$ are alike, so $A + B$ and $B + A$ are.

:::try distribute
For sets $A \times (B + C)$ and $(A \times B) + (A \times C)$ are alike: whether one chooses a dish and then something from the drinks or the desserts, or goes to one of two tables with ready pairs, is the same. Write down the mirror sentence. Is it true for sets?
+++ A hint
Count.
+++ Ours
The mirror sentence says that $A + (B \times C)$ and $(A + B) \times (A + C)$ are alike. If $A$ has $2$ elements, $B$ has $3$ and $C$ has $4$, the first set has $2 + 12 = 14$ elements and the second $5 \cdot 6 = 30$. So it is false.

So the law for sets cannot follow from the rules for arrows alone. We have proved that something cannot be proved. The proof must use something that sets have and that some other world has not. The turned world of sets is such a world.
:::

:::read R:dev.cat.products.comparison.known-by-arrows | What is a product, if one may speak of arrows only?
How a set of pairs is known from its arrows, with the proof that two such things are alike in one way.
:::

## Where there is at most one arrow

In some worlds there is at most one arrow from a thing to another. Take the numbers that divide $60$, and an arrow from $d$ to $e$ if $d$ divides $e$. A product of $a$ and $b$ is then a number that divides both, such that every number that divides both divides it. That is the greatest common divisor. The mirror image is the least common multiple.

:::piece divisors
:::

*Press two numbers.* The greatest common divisor lies where the ways down from both meet, the least common multiple where the ways up meet. Then turn the world round.

:::try sixty
What becomes of $\gcd$ and $\operatorname{lcm}$ if one replaces every divisor $d$ by $\frac{60}d$? Write down the formula.
+++ Ours
If $d$ divides $e$, then $\frac{60}e$ divides $\frac{60}d$. So this map turns all arrows round and sends the world to itself. So it exchanges products and sums:
$$\frac{60}{\gcd(a, b)} = \operatorname{lcm}\left(\frac{60}a, \frac{60}b\right) .$$
:::

:::try distributive
In this world let $a \wedge b$ be the greatest common divisor and $a \vee b$ the least common multiple. Suppose that one knows for all $a, b, c$
$$a \wedge (b \vee c) = (a \wedge b) \vee (a \wedge c) .$$
Derive the mirror law $a \vee (b \wedge c) = (a \vee b) \wedge (a \vee c)$.
+++ A hint
Multiply out the right side of the mirror law with the law that you know. It is useful that $a \wedge (a \vee b) = a$ and $a \vee (a \wedge c) = a$.
+++ Ours
By the law, with $a \vee b$ in the place of $a$,
$$(a \vee b) \wedge (a \vee c) = ((a \vee b) \wedge a) \vee ((a \vee b) \wedge c) = a \vee ((a \vee b) \wedge c) .$$
By the law again $(a \vee b) \wedge c = (a \wedge c) \vee (b \wedge c)$. So the whole is $a \vee (a \wedge c) \vee (b \wedge c) = a \vee (b \wedge c)$.

So here the law brings its mirror image with it. The only things used were rules that hold in every world with at most one arrow between two things and with products and sums of any two.
:::

:::answer 2
**What does one see when all arrows are turned round?** What does the mirror sentence promise, and what does it not promise?
:::

# Worlds with a twin
@ Is there a world that looks the same from behind?

The numbers that divide $60$ look the same from behind. Do sets?

:::try setsno
Show that the world of sets and maps cannot be matched with its turned world so that arrows correspond to arrows.
+++ A hint
There is a set to which hardly any arrow leads. Is there one from which hardly any leads?
+++ Ours
In the world of sets there is a thing $S$ with exactly one arrow from it to every thing, and *no* arrow to it from any thing that is not like it: the empty set. For a map into the empty set can come only from the empty set.

If the world looked the same from behind, there would be a set $E$ to which exactly one arrow leads from every set, and from which arrows lead only to sets that are like $E$. The first says that $E$ has one element. But from a set with one element there are arrows to all sets that are not empty. So there is no such $E$.
:::

But if one allows a guest to have several keys, everything becomes different.

:::try relations
Let the things be sets again, and let an arrow from $A$ to $B$ be any set of pairs $(a, b)$: "$a$ has a key to $b$". One goes from $a$ to $c$ if there is a $b$ in between. Show that this world is its own mirror. What are product and sum of two sets here?
+++ A hint
Read each pair from right to left.
+++ Ours
From an arrow from $A$ to $B$ one gets one from $B$ to $A$ by turning round all pairs. If one goes first one way and then another, the turned arrows go in the opposite order. So the world is matched with its turned world, and each set corresponds to itself.

A keyring for "$A$ next to $B$" is a keyring for $A$ and one for $B$. So $A + B$, with the arrows that connect each element with itself, is a *product* of $A$ and $B$ here. Because the world is its own mirror and each set corresponds to itself, it is the sum as well. In this world plus and times are the same.
:::

This is the reason why tables of numbers behave so well. A table with $m$ rows and $n$ columns can be read as an arrow from $n$ to $m$, and the same table lying on its side is an arrow from $m$ to $n$. The baker used that.

## Groups

A group is a set in which one can multiply, with the usual rules. We look at finite ones in which the order does not matter, $ab = ba$. Such a group has subgroups, small ones and large ones. Is there a mirror that exchanges small and large?

:::piece subgroups
:::

*Press places to make a subgroup.* The piece adds what is needed. On the right is its partner. In the table below you see how many subgroups there are of each size.

:::try partner
Compare the sizes of a subgroup and its partner. What happens to the partner if the subgroup grows? In which way does the piece find it?
+++ A hint
The piece says that a *note* $(u, v)$ is silent at the place $(x, y)$ of the group with $4 \cdot 2$ places if $\frac{ux}4 + \frac{vy}2$ is a whole number.
+++ Ours
The two sizes multiply to the size of the whole group. If the subgroup grows, the partner shrinks. The partner of a subgroup $H$ consists of all notes that are silent on all of $H$. The more places there are to be silent at, the fewer notes can do it.
:::

What is a note? A map $\chi$ from the group $G$ to the complex numbers of length $1$ with $\chi(ab) = \chi(a)\chi(b)$. Notes can be multiplied, and so they form a group too, $\hat G$. For the group of $n$ remainders a note is decided by where it sends $1$, and this can be any of the $n$ numbers with $z^n = 1$. So there are $n$ notes. For pairs of remainders, a note is given by a note for the first and a note for the second place. And every finite group with $ab = ba$ is made of groups of remainders in this way. This is a well-known theorem, which we use here. So *$\hat G$ has as many elements as $G$*, always.

:::try mirror
Let $H^\perp$ be the set of all notes of $G$ that are $1$ on all of $H$. Show that $H^\perp$ has $\frac{|G|}{|H|}$ elements, and that different subgroups have different partners.
+++ A hint
A note that is $1$ on $H$ is a note of the group $G/H$.
+++ Another hint
If $H^\perp = K^\perp$, what is the partner of the subgroup $HK$ of all products?
+++ Ours
A note that is $1$ on $H$ has the same value on $a$ and on $ah$ for $h$ in $H$. So it is a note of $G/H$, and every note of $G/H$ gives one of this kind. $G/H$ is a group with $ab = ba$ and has $\frac{|G|}{|H|}$ elements, so it has as many notes.

Let $H^\perp = K^\perp$. A note is $1$ on $HK$ exactly if it is $1$ on $H$ and on $K$. So $(HK)^\perp = H^\perp$, and by the formula $HK$ has as many elements as $H$. As it contains $H$, it is equal to $H$. In the same way it is equal to $K$. So $H = K$.
:::

:::law As many small ones as large ones
Let $G$ be a finite group in which $ab = ba$ always holds, with $n$ elements, and let $d$ divide $n$. Then $G$ has exactly as many subgroups with $d$ elements as subgroups with $\frac nd$ elements.
:::

:::try bothways
Finish the proof. Then look at the six maps that turn or reflect a triangle to itself.
+++ Ours
Every subgroup $H$ of $G$ with $d$ elements gives a subgroup $H^\perp$ of $\hat G$ with $\frac nd$ elements, and different ones give different ones. So $\hat G$ has at least as many subgroups with $\frac nd$ elements as $G$ has with $d$. But $\hat G$ is made of groups of remainders of the same sizes as $G$, because it is for one group of remainders and one can do it for each place. So $G$ and $\hat G$ have equally many subgroups of each size. So for every $d$ the group $G$ has at least as many subgroups with $\frac nd$ elements as with $d$. Use this also for $\frac nd$ in the place of $d$.

The six maps of the triangle have three subgroups with $2$ elements, one for each reflection, but only one with $3$ elements, the turns. There the order matters, and the mirror is broken.
:::

# What the mirror does not show
@ When is something lost on the way?

For finite sets we could forget the maps and keep only the translations of questions. Does it work for infinite sets?

Let the houses now be numbered $0, 1, 2, \dots$ without end. And let us begin with modest questions: we allow only those to which *finitely many* houses say yes, or finitely many say no. If one puts "and", "or" or "not" to such questions, one gets such questions again.

:::try newhouse
There is one guest. Let the translation of a question be yes if only finitely many houses say no to it, and no if only finitely many houses say yes. Show that it respects "and", "or" and "not". In which house does the guest sleep?
+++ A hint
What does the guest say to "Is it house $17$?"
+++ Ours
Not both can happen, since there are infinitely many houses. If finitely many say no to $P$ and finitely many to $Q$, then finitely many say no to "$P$ and $Q$". If only finitely many say yes to one of them, then only finitely many say yes to "$P$ and $Q$". So "and" is respected. "Not" exchanges yes and no, and it is respected as well. "Or" can be said with "and" and "not".

To "Is it house $17$?" only one house says yes. So the guest says no, and in the same way to every other number. This guest sleeps in *no* house, and still gives sensible answers to everything.
:::

The questions have seen a place that was not there. It lies beyond all numbers. Everything that is true for all but finitely many houses is true there.

:::try onlyone
Show that with these questions there is only one additional place.
+++ Ours
Let a translation for one guest be given that respects "and", "or" and "not". If the guest says yes to "Is it house $n$?" for some $n$, then to every question $P$ the guest gives the answer of the house $n$: if $n$ says yes to $P$, then "Is it $n$?" is the same as "Is it $n$, and $P$?", so the guest says yes to $P$; and if $n$ says no, use "not $P$".

Otherwise the guest says no to all of these. A question with finitely many yeses is an "or" of finitely many of them (or it is always no), and so the answer is no. To a question with finitely many noes the answer is yes, because of "not". That is our guest.
:::

So whoever turns round to the questions and back gets *more* than there was: the numbers and a place at infinity. One could feel cheated by that, or enriched. In many parts of mathematics one begins with the questions, the functions that one can measure, and takes as points whatever can answer them sensibly.

:::try infinitely
Now allow all questions about the numbers. Suppose that a translation for one guest respects "not" and also the "or" of *infinitely* many questions. Show that the guest sleeps in a house.
+++ Ours
To the question "$P$ or not $P$" the guest says yes. It is the "or" of all questions "Is it house $n$?", for $n = 0, 1, 2, \dots$. So the guest says yes to one of them. "And" can be said with "or" and "not", so it is respected too, and with the argument from before the guest gives the answers of this house to all questions.
:::

If all questions are allowed, but only "and", "or" and "not" of finitely many are respected, then there are again guests who sleep in no house. We build the list of the questions to which such a guest says yes, by adding questions as long as it goes. Call a list of questions *possible* if for any finitely many of them there is a house that says yes to all of these.

:::try longest
Begin with all questions to which only finitely many houses say no. Show that this list is possible. Suppose then that it is part of a possible list to which no further question can be added so that it stays possible. Let a guest say yes to the questions of this longest list, and no to all others. Show that the translation respects "and", "or" and "not", and that the guest sleeps in no house.
+++ A hint
If $P$ is not in the longest list, some questions of the list are to blame. Put them together with "and".
+++ Ours
If only finitely many houses say no to each of finitely many questions, then only finitely many houses say no to one of them, and some house is left. So the first list is possible.

Let $R$ and $S$ be in the longest list. A house that says yes to $R$, to $S$ and to finitely many others says yes to "$R$ and $S$" as well. So this question can be added, and that means that it is in the list. In the same way: if $R$ is in the list, and every house that says yes to $R$ says yes to $P$, then $P$ is in the list. So "$P$ and $Q$" is in the list exactly if both are.

The questions $P$ and "not $P$" are not both in the list, because no house says yes to both. Suppose that $P$ is not in it. Then $P$ cannot be added, so there are finitely many questions in the list to which no house says yes that says yes to $P$. Put them together with "and", and call the result $R$. It is in the list. Every house that says yes to $R$ says yes to "not $P$", so "not $P$" is in the list. So exactly one of the two is in it, and "not" is respected. "Or" can be said with "and" and "not".

To "Is it house $n$?" only one house says yes. So "not" of this question was in the list from the beginning, and the guest says no, for every $n$.
:::

That there is a longest list follows from [Zorn's lemma](A:grp.order.zorn): if possible lists are given, and of any two of them one contains the other, then everything that is in one of them is a possible list again, because finitely many questions already lie together in one of the lists. [The same argument](A:top.compact.ultrafilter) works for any list that is possible at the beginning. One may also begin with the question "Is the number even?" in addition. Then the guest says yes to it, and another guest, who begins with "Is it odd?", says no. The proof says that such guests exist, but it does not say how they answer all the other questions.

So the first law was a law about *finite* sets, and it can be saved for infinite ones only if one demands more. Something similar happens to the groups. For finite ones with $ab = ba$ the notes of the notes are the group again. For infinite ones the notes have to be given an idea of what is near and what is far, or one does not come back.

## What becomes worse

A mirror exchanges things. If something is easy on one side, it may be hard on the other, and that is exactly why one uses it. But one can also be unlucky.

:::try worse
Let a plan have $n$ jobs. How many states can it have? You want to store a map between two plans with $50$ jobs each. What do you store: the map, or the translation of the states?
+++ Ours
There can be up to $2^n$ states, namely if the jobs do not depend on each other. For $50$ jobs that is more than $10^{15}$. The map is a list with $50$ entries. The mirror knows the same, but it says it in $10^{15}$ sentences.

It is enough to store the translations of the states $S_k$, one for each job $k$, because all others are an "or" of these. That is a table with $50$ rows and $50$ columns, and it is the map again.
:::

And one must not think that everything has a mirror image that is worth looking at. "From every set there is an arrow to every set that is not empty" is a sentence about sets, and its mirror sentence is a sentence about the turned sets. It says the same again and nothing new. One gets something new when the turned world is an *old acquaintance*: questions, prices, walls.

:::answer 3
**What does one see when all arrows are turned round?** Answer for the last time. When is it the same, when is it something new, and what can be lost?
:::

# Your turn
@ From which side is it easier?

In each of these problems one can work from two sides. Try the one that you did not think of first.

## Four problems

:::try half
**At least half.** A plan has finitely many jobs, and at least one. Show that some job is done in at least half of all states. What is the mirror sentence?
+++ A hint
Take a job for which nothing has to be done before.
+++ Ours
Let $m$ be a job before which nothing has to be done. (There is one, because one cannot go back to earlier and earlier jobs for ever.) To each state without $m$ add $m$. That gives a state again, and different states without $m$ give different states with $m$. So there are at least as many states with $m$ as without.

In the mirror the film runs backwards, and states become complements: some job is done in at *most* half of all states. Take one for which nothing has to wait.

Now ask for less. Take a finite list of different sets that is closed under "or", and let at least one of them not be empty. Must some element be in at least half of the sets? Nobody knows.
:::

:::try votes
**Three votes.** Three people vote yes or no, and a rule makes a decision from the three votes. If somebody changes from no to yes, the decision must not change from yes to no. And if all three turn their votes round, the decision must be turned round. How many rules are there?
+++ A hint
What does the rule say to three noes? How many of the three votes with a single yes can lead to a yes?
+++ Ours
If three noes led to yes, then three yeses would lead to no. But on the way from three noes to three yeses the decision never changes from yes to no. So three noes lead to no and three yeses to yes.

Suppose that a single yes from the first person leads to yes. Then yes from the first and second leads to yes, so by turning round a single yes from the third leads to no. In the same way a single yes from the second leads to no. So at most one of the three can win alone. If the first can, everything is decided: the first alone always decides, because two yeses from the others are the reverse of a single yes from the first. If nobody can, then two yeses always lead to yes, since they are the reverse of a single yes. That is the majority.

So there are four rules: one person decides, or the majority does.
:::

:::try planning
**The slack.** Five jobs take $A$: $3$, $B$: $2$, $C$: $4$, $D$: $1$ and $E$: $2$ days. $C$ has to wait for $A$, $D$ for $A$ and $B$, and $E$ for $C$ and $D$. There are enough workers. When can the work be finished, and by how many days can each job be late without delaying the end?
+++ A hint
Calculate the earliest beginnings from the front and the latest ones from the back.
+++ Ours
From the front: $A$ and $B$ can begin on day $0$, $C$ on day $3$, $D$ on day $3$, and $E$ when both are finished, on day $7$. The end is on day $9$.

From the back, if the end is to be on day $9$: $E$ must begin on day $7$, $C$ on day $3$, $D$ on day $6$. $A$ must be finished on day $3$, so it must begin on day $0$. $B$ must be finished on day $6$, so it must begin on day $4$.

So $B$ has $4$ days of slack and $D$ has $3$. $A$, $C$ and $E$ have none. They form a chain of $3 + 4 + 2 = 9$ days. Each job was looked at twice, once from the front and once from the back. If one had asked for each job what happens to the whole when it is late, one would have had to calculate the whole plan five times.
:::

:::try leaveout
**Leave one out.** Given $n \geq 3$ numbers, one wants the $n$ products in which one factor is left out. Dividing is forbidden, since some number may be $0$. Show that $3n - 6$ multiplications are enough.
+++ A hint
Walk from the left and from the right.
+++ Ours
From the left calculate $x_1x_2$, $x_1x_2x_3$ and so on up to $x_1 \cdots x_{n-1}$. These are $n - 2$ multiplications, and the last result is one of the wanted products. From the right in the same way $x_{n-1}x_n$ and so on up to $x_2 \cdots x_n$, again $n - 2$ and again the last one is wanted. For each $i$ from $2$ to $n - 1$ multiply what is to the left of $x_i$ with what is to its right. These are $n - 2$ more, and $3(n - 2) = 3n - 6$ in all.

These products are the slopes of $x_1x_2 \cdots x_n$. The way from the left is the calculation itself, and the rest is its way back.
:::

## Still open

**Ten questions.** $n$ people vote, and a rule makes a decision. If somebody changes from no to yes, the decision must not change from yes to no. How many such rules are there? They are the states of a plan with $2^n$ jobs, the possible sets of yeses, turned round in a suitable way. For $n = 0, 1, 2, 3, 4$ there are $2, 3, 6, 20, 168$. Richard Dedekind asked for these numbers in 1897. The one for $n = 9$ has $42$ digits and was found in 2023, by two groups independently. The one for $n = 10$ nobody knows.

**Between two groups.** The subgroups of a finite group form a picture like that of the numbers which divide $60$. If one looks only at the subgroups that lie between two given ones, one gets many different pictures. Does one get *every* finite picture in which any two things have a product and a sum? For a very long time this was not known. Péter Pál Pálfy and Pavel Pudlák showed in 1980 that it is the same question as one about all finite sets with operations, so the answer matters for algebra in general. A preprint that the company OpenAI published in September 2026 claims a proof that the answer is *no*, that some finite picture never occurs. A computer has checked a formal version of only a part of the work, and this conclusion is not in it. William DeMeo, who has worked on this question himself, published an account of the proof in October. The parts about pictures were gone through there line by line, by an AI system, and no mistake was found. The decisive part, a theorem about finite groups, was not checked, and we know of nobody else who has done it.

:::ours
**Our answer.** When one turns all arrows round, one sees a world with the same things and the same rules. So everything that follows from the rules for arrows alone holds twice. Times becomes plus, the empty set becomes a set with one element, the greatest common divisor becomes the least common multiple. "Different things stay different" becomes "everything is reached". What is known only for one particular world has a mirror sentence that may be false there, as the law for $A \times (B + C)$ shows.

It becomes interesting when one recognises the world on the other side. Finite sets from behind are the questions about them, and plans are their possible states. In a maze the corridors become walls and the walls corridors. Quantities become prices. For these there is no general sentence that gives them to us. Each time one has to prove that nothing has been lost, and for infinite sets something is different: the questions see places that were not there.

Some worlds look the same from both sides, like the divisors of a number and the relations between sets. There each theorem has a twin in the same world. And in a finite group with $ab = ba$ there are as many small subgroups as large ones.

And it is useful. A calculation with a million inputs and one result is better begun at the result. A plan is best looked at from the front and from the back. If a question is hard, one can ask what it looks like from the other side. Sometimes it is easier there, and sometimes it is much worse.
:::
