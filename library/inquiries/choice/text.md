title: The left sock
question: What does it cost to choose?
design: choice
needs: sets and maps, one-to-one maps, endless lists, that the fractions can be listed, how to follow a proof
colour: #7a4a00
form: chapters

# Four things, or three
@ Can one name a thing without its name?

For every two things in the world a coin has been tossed. It has decided, once and for all, which of the two is to be taken if one is offered both. These decisions can be looked up. Nobody may toss again.

Now somebody puts four things in front of you, and you must take one. But you may not say "the round one" or "the one on the left". You may use only what the coin has decided. I must do the same with three things. Whose task is harder?

:::piece votes
:::

*Press a line to turn the decision round.* An arrow points away from the thing that is taken. The number at a thing says how often it is taken from a pair.

:::try four
Find a rule that names one of the four things, whatever the coin has decided.
+++ A hint
Four things form six pairs. So there are six votes for four candidates. What can never happen?
+++ Another hint
Look at the things with the most votes. How many can there be? What do you do with two of them, and with three?
+++ Ours
The six votes cannot be shared equally among four things, because $6$ is not a multiple of $4$. So the things with the most votes are one, two or three, and not all four.

If it is one, take it. If there are two, the coin has decided between them, so take the one it has chosen. If there are three, take the one that is *not* among them.
:::

With three things there are three votes, and that is exactly one for each. Of course the coin can also fall in such a way that one thing gets two votes, and then I take that one. But I need a rule for every case.

:::try knockout
I propose a knock-out. Two of the things meet, the winner meets the third, and who wins then is taken. What do you say to this?
+++ Ours
Let the decisions run in a circle: $A$ is taken before $B$, $B$ before $C$, and $C$ before $A$. If $A$ and $B$ begin, $A$ wins and then loses against $C$. If $B$ and $C$ begin, the winner is $A$. So the result depends on who begins, and nothing tells me who is to begin. I have hidden the choice in the word "two".
:::

:::try circle
Show that no rule at all can name one of three things when the decisions run in a circle. What exactly do you demand of a rule?
+++ A hint
Turn the picture by a third.
+++ Ours
A rule sees only the decisions. So if the things are exchanged among themselves and all decisions remain right, then it sees the same as before, and it must name the same thing.

Put $B$ in the place of $A$, $C$ in the place of $B$, and $A$ in the place of $C$. That $A$ is taken before $B$ becomes that $B$ is taken before $C$, and so on. All decisions remain right. But every thing has moved. Whichever thing the rule names, it would have to name another one now.
:::

This demand is all we need. Call a rule *fair* if it obeys it: whenever the things can be exchanged so that all decisions remain right, the thing that it names stays where it is.

:::try which
For which other numbers of things is there a fair rule that uses only the decisions between pairs?
+++ A hint
Seat five things round a table. Arrange the decisions so that nothing changes when everybody moves on by one seat.
+++ Another hint
For six things take two tables with three seats each.
+++ Ours
There is one for one thing and for two things, and we have found one for four. *There is none for any other number.*

Let the number be odd, $n = 2m + 1$ with $m \ge 1$. Seat the things round a table, and let each be taken before the next $m$ on its right. Of any two things exactly one is among the next $m$ after the other, so this decides every pair. If all move on by one seat, all decisions remain right, and nobody stays in place. So there is no fair rule.

An even number from $6$ on is $3$ plus an odd number that is at least $3$. Set two tables with so many seats. At each table decide as before, and let everybody at the first table be taken before everybody at the second. Now one can turn the first table alone, or the second alone, and all decisions remain right. A fair rule would have to name somebody who stays in place in both cases. There is nobody.
:::

:::law The fair rule
Let the decision between any two of $n \ge 1$ things be given. A fair rule that names one of the things, whatever the decisions are, exists if $n$ is $1$, $2$ or $4$, and for no other $n$.
:::

This is a strange list, and it says something about choosing. If a rule does it, choosing costs nothing. I can apply your rule to a thousand sets of four, or to infinitely many of them at the same moment. Nobody has to go from one to the next. What we have used is only that somebody had chosen from the pairs.

:::law Four from two
Suppose that from each set of two things one can choose, for all of them at once. Then one can also choose from each set of four things, for all of them at once.
:::

Alfred Tarski found this. *On trust:* in the same way one cannot get from the pairs to the sets of three. Our table with three seats shows that no fair rule does it. To show that no other proof does it either is harder.

:::answer 0
You have four things and a rule, I have three things and none. If I have only one set of three, I shut my eyes and take something. **What does it cost to choose?** Say what comes to your mind.
:::

# The lamp
@ What if nobody has tossed the coin?

In a staircase there is a lamp with several switches. Whoever moves one of them, whichever it is, changes the lamp: if it was on it goes off, and if it was off it goes on. Each switch can be up or down. With three switches there are eight positions. They are the corners of a cube, and moving a switch is walking along an edge.

:::piece cube
:::

*Say for each corner whether the lamp is on.* At the two ends of an edge it must not be the same.

:::try stairs
In how many ways can a lamp be wired so that each of its $n$ switches changes it?
+++ A hint
Decide one corner. What is then free?
+++ Ours
In two ways. Let the lamp be on, or let it be off, when all switches are down. Every other position is reached from there by moving some switches, one after the other, and each move changes the lamp. So the first decision settles everything.

And both decisions work. Let the lamp be on exactly if the number of switches that are up is even, or exactly if it is odd. One move changes this number by one.
:::

Now let the staircase be endless, with a switch on each floor, one for each of the numbers $1, 2, 3, \dots$ In a position each of them is up or down, in any way at all. We want the same: *a lamp that changes whenever one switch is moved.*

"Even" and "odd" do not help, because infinitely many switches may be up. Can there be such a lamp?

:::try wiring
Call two positions *related* if they differ at finitely many switches only. Show that the positions fall apart into families, and that one can wire the lamp for each family by itself. In how many ways?
+++ A hint
By moving one switch after the other, for as long as one likes but finitely often, where can one get?
+++ Ours
If $p$ and $q$ differ at finitely many switches, and $q$ and $r$ do, then so do $p$ and $r$. So the positions fall apart into families, and within a family everybody is related to everybody. Moving one switch never leads out of the family.

Take one family, and in it one position $p$. Every other position in it differs from $p$ at finitely many switches, so we can count these. Let the lamp be the same as in $p$ if the number is even, and the opposite if it is odd. If one moves one switch, this number changes by one. So this is a right wiring for the family. It is settled by what the lamp does in $p$, so there are *two* wirings, and in one of them the lamp is on exactly where it is off in the other.
:::

So nothing is wrong with the lamp. For each family there are two wirings, and we need one of them. In one family there is a good reason to prefer one, namely in the family of the position in which all switches are down. There the lamp could be off. But most families have no position that stands out, and the two wirings of a family look at each other like two mirror images.

Bertrand Russell put it in terms of shoes and socks. From infinitely many pairs of shoes one can take one each: the left one. From infinitely many pairs of socks one would like to do the same, but which is the left sock?

:::try rules
For which of these can you give a rule that chooses an element from *every* set of the kind?

1. non-empty sets of whole numbers, negative ones included
2. non-empty sets of fractions
3. intervals of real numbers that have a length greater than $0$
4. finite, non-empty sets of real numbers
5. non-empty sets of real numbers
+++ A hint
For fractions "the smallest" does not work. But they can be put on a list.
+++ Ours
1. Take the element closest to $0$, and if there are two, the positive one.
2. All fractions can be written on one list. Choose a list once. From each set take the fraction that comes first on it.
3. Each such interval contains a fraction. Again take the first one on the list.
4. Take the smallest.
5. Here nobody has a rule. The set of all positive numbers has no smallest element, and there is no list. And whoever had a rule would also have a lamp: write each position of the switches as a number, such as $0.0110\dots$ with $1$ for up and $0$ for down. A family is then a set of real numbers. The rule names one position in each family, and we let the lamp be off there.
:::

:::law The axiom of choice
Let a collection of non-empty sets be given. Then there is a map that assigns to each of these sets one of its elements.
:::

If the collection is finite, one can prove this: take an element of the first set, then one of the second, and one comes to an end. If there is a rule, one can prove it too. For all other cases it is an *axiom*, which means that one may grant it or not. Ernst Zermelo stated it in 1904. Whoever grants it has a lamp for the endless staircase. *On trust:* whoever does not grant it cannot prove from the other axioms that there is one.

What have we got? Try to use the lamp.

:::try look
Somebody claims to have wired the lamp. For every position that you describe to them, they ask how some of the switches stand, one after the other, as many as they like but finitely many, and then they say "on" or "off". Show that they are wrong.
+++ Ours
Take a position in which they have said "on" or "off". There is a switch about which they have not asked. Move it. Now they would ask the same questions, hear the same answers and say the same. But the lamp has changed.
:::

So the lamp hangs on all of its switches at once. No finite number of questions is ever enough for it.

## A game that nobody can win on purpose

Two players, First and Second, set the switches of the endless staircase, beginning at the bottom. They move in turn. In each move one sets the *next* few switches, up or down as one likes, at least one and as many as one likes, but finitely many. When all are set, after endlessly many moves, one looks at the lamp. If it is on, First has won, and otherwise Second.

A game with an end is a simple matter.

:::try backwards
Let a game for two be given, without chance and without a draw, in which everybody sees everything. In each position there are finitely many moves, and after at most a hundred moves the game is over. Show that one of the two has a plan that wins against every play of the other.
+++ A hint
Begin with the last positions.
+++ Ours
Mark each position with the player who can force a win from there. The final positions are marked by the rules. Now go backwards. If it is somebody's turn, and one of the moves leads to a position with their own mark, they can force a win: they make this move. If all moves lead to positions with the mark of the other, the other can force a win. So each position gets one mark, the first one too.
:::

For the endless game there is no last position with which to begin. Still one would think that one of the two must have a plan, and that it is only hard to find.

Suppose that First had one. It says how to begin, and it answers each move of Second. You are Second, and you play against it *on two boards at the same time*.

:::piece boards
:::

*Your aim is that at the end the two rows differ at exactly one switch.* The plan begins on both boards in the same way. You move on one board and then on the other, and the plan answers each time.

:::try steal
How do you have to play? What follows for the plan? Then show that Second has no winning plan either.
+++ A hint
On the one board set a single switch up. On the other board you would like to have it down, and after that everything as on the first board.
+++ Another hint
What the plan answers on one board, you can use as your own next move on the other.
+++ Ours
The plan begins with the same switches $s$ on both boards. On the first board set one switch up. The plan answers with some switches $u$. On the second board set one switch *down*, and in the same move copy $u$. The plan answers with $v$. Now on the first board play $v$. The plan answers with $w$, you copy $w$ on the second board, and so on. The boards become
$$\begin{aligned} & s\ \ \text{up}\ \ u\ \ v\ \ w\ \dots\\ & s\ \ \text{down}\ \ u\ \ v\ \ w\ \dots\end{aligned}$$
They differ at one single switch. So the lamp is on at the end of the one and off at the end of the other. So the plan has lost on one of the boards. It is not a winning plan.

If Second has a plan, be First on two boards. Begin on the one with one switch up, and wait for the answer $u$. Begin on the other with this switch down and then $u$. The answer $v$ is your next move on the first board, and so on. Again the plan loses once.
:::

:::law No plan
Let a lamp be given that changes whenever one of its endlessly many switches is moved. Then neither of the two players has a plan that wins the game against every play of the other.
:::

At the end of each game one of them has won. But neither could have made sure of it. It is not that the plan is hard to find: *there is none*. This is the price of the lamp, or its beauty.

:::answer 1
Finitely many choices, choices by a rule, and choices with neither an end nor a rule. **What does it cost to choose?** Has your answer changed?
:::

# After all steps
@ Can one not simply take one after the other?

Let us try to choose without an axiom. There are infinitely many pairs of socks, and we have time. Take a sock from the first pair, then one from the second, and so on. We never get stuck. So in the end we have chosen from every pair?

:::try deadend
A town has a square in the middle, and from there infinitely many streets lead away. The first street has one more square, the second has two, the third has three, and so on, one behind the other, and each street ends at its last square. All streets are one-way and lead away from the middle. Show that from the middle there are walks of every length, and yet no endless one. What does this say about the socks?
+++ Ours
For a walk with $n$ steps take the street number $n$. But whoever begins to walk has to take one of the streets, and it has an end.

So "for every $n$ there is a walk with $n$ steps" and "there is an endless walk" are two different statements. With the socks we have shown: for every $n$ one can choose from the first $n$ pairs. Each of these choices is finite. We wanted a choice from *all* pairs at once, and it is none of these.
:::

There is a difference, of course. In the town one gets stuck, and with the socks one does not. So one may demand it as a principle of its own: *if from each square at least one street leads on, there is an endless walk.* This is called the principle of dependent choice. Paul Bernays stated it in 1942. It follows from the axiom of choice: choose for each square one of the streets that lead on, all at once, and then walk by this rule. It is a cheaper axiom, and a large part of analysis needs no more.

But for the lamp it is not enough. The families of positions cannot be written on a list. (Each single family can, but not all positions together.) So after the first, the second, the third and all the further steps nearly everything would still be left. We would have to go on *after* infinitely many steps. What is the next step, if there was no last one?

## A rule that looks at everything

Here is a game with an answer in it. Give each of the eight parts of $\{1, 2, 3\}$ one of the numbers $1, 2, 3$ as its name. The empty part gets a name too.

:::piece names
:::

:::try eight
However you give the names, there are two different parts with the same name. That is no wonder, with eight parts and three names. But there are always two of them such that *one lies in the other, and their common name belongs to the larger one and not to the smaller one*. Show it. How many names does one have to ask for in order to find them?
+++ A hint
Begin with the empty part. Its name is an element. Which part would you ask next?
+++ Ours
Ask for the name of the empty part. Say it is $2$. Ask for the name of $\{2\}$. If it is $3$, ask for the name of $\{2, 3\}$. Always *add the name that you have heard*, and ask again. The parts become larger, so at some time a name must come that is already there, at the latest with $\{1, 2, 3\}$. That is after at most four questions.

Let $W$ be this last part and $x$ its name. As $x$ belongs to $W$, it was added at some time. At that time it was the name of the part $V$ that one had until then. So $V$ and $W$ have the same name $x$, and $x$ belongs to $W$ and not to $V$.
:::

The rule for the next step has not looked at the last step. It has looked at *the set of everything collected so far*. And such a rule does not stop after infinitely many steps. For example, let the name of a set of the numbers $0, 1, 2, \dots$ be the smallest even number that is missing in it, and if no even one is missing, the smallest odd number that is missing. Begin with the empty set. One collects
$$0,\ 2,\ 4,\ 6,\ \dots$$
After all these steps one has the set of the even numbers. It has a name too, and that is $1$. So one goes on:
$$0,\ 2,\ 4,\ 6,\ \dots,\ 1,\ 3,\ 5,\ \dots$$

We need a word for such an order. Say that a set is *well-ordered* if its elements stand in an order in which every non-empty part has a first element. The numbers $0, 1, 2, \dots$ are well-ordered, and so is the order above. The fractions in their usual order are not. In a well-ordered set there need not be an element just *before* each one, but as long as something is left, there is always a next one.

Let $f$ give each part of a set $X$ a name, and let the name be an element of $X$. A *climb* is a part $A$ of $X$ with a well-ordering, in which each $x$ is the name of the set of those that come before it. So its first element is $f(\varnothing)$. The empty set counts as a climb.

:::try twoclimbs
Let $A$ and $B$ be two climbs for the same $f$. Show that one of them is a beginning of the other.
+++ A hint
Call an element *common* if it is in both climbs, and the same elements come before it in $A$ as in $B$, in the same order. What can you say about the set $C$ of the common elements?
+++ Another hint
Suppose that $C$ is neither all of $A$ nor all of $B$. Which element comes next in $A$, and which in $B$?
+++ Ours
If $x$ is common and $y$ comes before $x$, in $A$ or in $B$, then it does so in both, and what comes before $y$ is the same in both. So $y$ is common too. So $C$ is a beginning of $A$ and a beginning of $B$, with the same order.

Suppose that something of $A$ and something of $B$ is left. Let $a$ be the first element of $A$ that is not in $C$, and $b$ the first of $B$. Exactly the elements of $C$ come before $a$ in $A$, and before $b$ in $B$. As both are climbs, $a = f(C) = b$. So this element is in both, and the same comes before it. So it is common, and belongs to $C$, which is not so.

So $C$ is all of $A$ or all of $B$.
:::

Two people who follow the same rule never part. One of them may only have come further.

:::try allclimbs
Put all climbs together to one set $W$. Show that $W$ is a climb, and that $f(W)$ belongs to $W$.
+++ A hint
For the first part: if $s$ belongs to the climb $A$, where are the elements of $W$ that come before $s$?
+++ Ours
Any two elements of $W$ lie in one common climb, the longer one, and all climbs that contain both agree on their order. So $W$ is ordered. If $s$ belongs to the climb $A$, then everything that comes before $s$ in $W$ belongs to $A$ too, because of two climbs one is a beginning of the other. So $s$ is the name of the set of those before it. Now take a non-empty part of $W$ and an element $s$ of it, from the climb $A$. If it contains nothing before $s$, then $s$ is its first element. Otherwise all that it contains before $s$ lies in $A$, and has a first element there. So $W$ is a climb.

Suppose that $f(W)$ does not belong to $W$. Then put it behind all elements of $W$. This is a longer climb. But $W$ contains all climbs, so it would contain $f(W)$.
:::

:::law The end of the climb
Let $f$ assign to each part of a set $X$ an element of $X$. Then there is a well-ordered part $W$ of $X$ in which each $x$ is the name $f(A)$ of the set $A$ of those that come before it, and the name of $W$ itself belongs to $W$.
:::

Nothing had to be chosen for this. And with it the little game is won for every set. Let $x$ be the name of $W$, and let $V$ be the set of those before $x$. Then $V$ and $W$ have the same name. So *the parts of a set can never all have different names in the set*. There are more parts than elements, and here one even sees two parts with the same name.

:::try order
Now let a choice be given: for each non-empty part $B$ of $X$ an element $c(B)$ of $B$. Show that $X$ can be well-ordered.
+++ A hint
The climb should not end before everything is used up. Which name do you give?
+++ Ours
If $A$ is not all of $X$, let $f(A)$ be the chosen element of *what is left*, $c(B)$ for the set $B$ of all elements that are not in $A$. If $A = X$, let $f(X)$ be any element. (If $X$ is empty, there is nothing to do.)

As long as something is left, the name is new. But the name of $W$ is not new. So nothing is left, and $W = X$.
:::

:::law Zermelo's theorem
If the axiom of choice is granted, every set can be well-ordered.
:::

That was what Zermelo needed his axiom for. All choices are made *once*, beforehand, one for each part. Then the rule climbs by itself, through all endless lists and past them, until nothing is left.

There is a well-ordering of the real numbers, then. Each non-empty set of real numbers has a first element in it. So whoever could write down this order would have a rule for the fifth line of our little table, and a lamp. Do not wait for it.

# What the past tells
@ Can one know what comes next if there is no law?

A lamp goes on and off without any law. It is not that we do not know the law: there is none. You know the whole past, and you must say whether the lamp is on now.

Let us begin with single moments, one after the other. A forecaster has made a method beforehand. You are the lamp.

:::piece forecast
:::

*Decide at each moment whether the lamp is on, and try to make the forecaster look foolish.* The forecaster has a list of all $4096$ possible histories, the simple ones first, and at each moment believes the first one on the list that fits the past.

:::try enemy
Show that no method helps against you at the moments $0, 1, 2, \dots$
+++ Ours
At each moment let the method say what it says, and do the opposite. This gives a history for which it is wrong at every moment. We may even do this beforehand, if we know the method.
:::

So there is nothing to be done. But look at the number of the history that the forecaster believes. It never goes down. Each error drives the belief further down the list.

Now let time be as it is, a line without gaps, with a moment for every real number. At every moment the lamp is on or off, and it may change as wildly as it likes. A *history* says for every moment whether the lamp is on. There are immensely many histories, and no list in the usual sense can hold them. But they are a set, and so they can be well-ordered. Fix such an order once and for all, and use the old method: *believe the first history that fits the past, and say what it says about now.*

There is always a history that fits, namely the true one. We look at the moments at which the forecaster is wrong.

:::try errors
Let the forecaster be wrong at the moment $s$, and let $t$ be a later moment. Compare the history that is believed at $s$ with the one that is believed at $t$. Then show that the errors, in the order of time, are well-ordered.
+++ A hint
Does the history that is believed at $t$ also fit the past of $s$?
+++ Ours
Let $h_s$ and $h_t$ be the two histories. What fits everything before $t$ fits everything before $s$. As $h_s$ is the *first* that fits the past of $s$, it does not come after $h_t$. And they are different: at the moment $s$ itself $h_t$ is right, because $s$ belongs to the past of $t$, and $h_s$ is wrong. So $h_s$ comes before $h_t$. *After an error the belief has moved on.*

Take a non-empty set of errors. Among the histories that are believed at these moments there is a first one in the order, say at the moment $t$. If there were an earlier error $s$ in the set, $h_s$ would come before $h_t$. So $t$ is the earliest error in the set.
:::

:::try gaps
Show that a set of real numbers that is well-ordered in the usual order can be written on a list, and so in particular the errors.
+++ A hint
After each error, except perhaps a last one, there is a next one. What lies between them?
+++ Ours
Let $s$ be an element that is not the last. The set of the later ones is not empty, so it has a first element $s'$. Between $s$ and $s'$ there is no other element of the set. But there are fractions between them. Give to $s$ the first one on a list of all fractions that lies there. Different elements get different fractions, since the gaps do not overlap. So the elements can be listed, by the places of their fractions, and the last one, if there is one, is put in front.
:::

:::law The theorem of Hardin and Taylor
Grant the axiom of choice. Then there is a method that says at every moment, from the past alone, whether the lamp is on, and that is wrong only at moments that can be written on a list, whatever the history is.
:::

A set of points that can be written on a list has the length $0$. So the forecaster is *nearly always right*, about a lamp without any law. Christopher Hardin and Alan Taylor proved it in 2008. The lamp may also have a thousand colours, or show a different picture at every moment. Nothing in the proof has asked what it shows.

That is hard to swallow, so let us see what is not said.

:::try sure
Somebody asks the forecaster to name one moment, beforehand, at which they will certainly be right. Can they? And how do the two theorems fit together, that at the moments $0, 1, 2, \dots$ one can be wrong every time, and that on the line one is nearly always right?
+++ A hint
The forecaster is right at nearly all moments of each history. Is there a moment at which they are right for all histories?
+++ Ours
There is no such moment. For any moment $t$ take any past, listen to what the method says about $t$, and let the lamp do the opposite. In this history the forecaster is wrong at $t$. Who is asked at one single moment has no advantage at all.

The moments $0, 1, 2, \dots$ can be written on a list. On them the forecaster may be wrong every time, on the line too. The promise is only that there are not more errors than a list can hold. After each error there is some peace, until the next one. On the line there is room for peace. Between the moment $0$ and the moment $1$, if nothing else counts, there is none.
:::

So the method is of no use. Nobody can carry it out, because nobody can show the order of the histories. And whoever could would be right at nearly every moment, without ever knowing at which. The order knows nothing about the lamp. It is only a preference, fixed once and never changed.

:::read R:dev.set.maps.choice.hats-in-a-line | What does a choice function give?
Endlessly many people name the colour of a hat they cannot see, and only finitely many are wrong. There the relation from the lamp is at work.
:::

:::answer 2
A lamp that nobody can see, an order that nobody can write down, a forecaster who is nearly always right. **What does it cost to choose?** And what does one get for it?
:::

# The railway
@ Is there a cheaper way?

One pays with an axiom, and some of the goods are strange. Perhaps one could do without. One would grant only what everybody finds harmless, and never speak of choosing. Here is something harmless.

A railway joins many towns with the capital. Each town has some stations. From each station one line goes to its town and one to the capital. This is more than one needs. Close some lines, so that every place can still be reached from every other one, and so that no round trip is left.

:::piece railway
:::

*Press a line to close it or to open it again.* A round trip leads through different places back to the beginning, and uses no line twice.

:::try railway
When you have finished, each town has chosen one of its stations. How? Show that it must be so, with any number of towns and stations.
+++ A hint
How many ways are there now from a town to the capital?
+++ Ours
In what is left exactly one way leads from the town to the capital, if one does not visit a place twice. There is one, because everything can be reached. And if there were two, one would leave the other at some place and come back to it at a later one, and that would be a round trip.

This one way begins with a line from the town. All lines of a town go to its own stations. So the first stop is a station of this town. That is the station that has been chosen.
:::

Now let there be infinitely many towns, with any stations. The towns can be any non-empty sets, and the stations their elements, separately for each town. Say that a *net* consists of places and of lines, each of which joins two places, never more than one line for the same two, and that one can get from each place to every other one by finitely many lines. A *tree* in the net is a part of the lines without a round trip by which one can still get everywhere. We have shown:

*If every net contains a tree, then the axiom of choice holds.*

The harmless sentence was not harmless. It was the axiom in a railway uniform. Is it also true the other way round, that the axiom gives a tree in every net? One would close lines until no round trip is left. Or better, one starts with no line and adds lines as long as no round trip arises. But when is one finished? For such work there is a tool, and we have it nearly in hand. It is a climb that always goes upwards.

Let some things be ordered, but perhaps not all of them be comparable. For example, sets can be ordered by "is contained in". A *chain* is a part in which any two are comparable. An element is an *upper bound* of a chain if everything in the chain is smaller than it or equal to it. An element is *maximal* if nothing at all is larger than it.

:::law Always upwards
Grant the axiom of choice. Let a non-empty set be ordered so that every chain in it has an upper bound. Then it has a maximal element.
:::

:::try upwards
Prove it with the climb. Which name does a part $A$ get?
+++ A hint
If there are elements that are larger than all of $A$, let one of them be chosen. And if there are none?
+++ Another hint
Show that the end $W$ of the climb is a chain. Take an upper bound $u$ of $W$, and suppose that something is larger than $u$.
+++ Ours
If some elements are larger than everything in $A$, let $f(A)$ be a chosen one among them. If there are none, let $f(A)$ be a fixed element $x_0$. For the empty set *every* element is larger than all of its elements, for there are none. Let $x_0$ be the one chosen there, so $f(\varnothing) = x_0$.

Let $W$ be the end of the climb. Its first element is $x_0$. Every other $x$ in $W$ is the name of the set of those before it, and it is not $x_0$, so it is larger than all of them. So $W$ is a chain.

Let $u$ be an upper bound of $W$. Suppose that $z$ is larger than $u$. Then $z$ is larger than everything in $W$. So $f(W)$ is a chosen element that is larger than everything in $W$, and so it does not belong to $W$. But at the end of the climb it does. So nothing is larger than $u$.
:::

This is known as Zorn's lemma, after Max Zorn, who proposed it in 1935 as an axiom. Kazimierz Kuratowski had proved something very close to it in 1922.

:::try tree
Show that the axiom of choice gives a tree in every net.
+++ A hint
Take all sets of lines that contain no round trip, ordered by "is contained in". What is an upper bound of a chain?
+++ Another hint
Suppose that a maximal one does not reach every place. Which line would you add?
+++ Ours
Take a chain of such sets of lines, and put them all together. A round trip has finitely many lines. Each of them lies in one of the sets, and of finitely many sets in a chain one contains all the others. So it would contain the round trip. So there is none in all of them together, and this is an upper bound. (For the empty chain take the set without lines.)

So there is a maximal set $M$ of lines without a round trip. Suppose that with $M$ one cannot get from some place $a$ to every other one. In the net one can. On the way there is a line from a place that one reaches with $M$ to a place that one does not. Add this line to $M$. It is the only line between the two parts, so no round trip uses it. This contradicts the choice of $M$.
:::

:::law Trees and choices
That every net contains a tree is equivalent to the axiom of choice.
:::

There is a whole company of such sentences. That every vector space has a basis is one of them, by a theorem of Andreas Blass from 1984. Another is that one can give every non-empty set a product that makes it a group.

:::read R:dev.grp.order.every-set-a-group.some-operation | Can every set be made into a group?
How a product on a set chooses from other sets.
:::

Tarski found in 1924 that the axiom follows if every infinite set $A$ has as many elements as there are pairs of its elements. He told later how he had tried to publish this in Paris. Maurice Fréchet answered that an implication between two well-known truths is nothing new. Henri Lebesgue answered that an implication between two false sentences is of no interest.

*On trust:* neither is right. The axiom of choice can neither be refuted from the other axioms nor be proved from them, if these do not contradict themselves. Kurt Gödel showed the first and Paul Cohen, in 1963, the second.

## Used, and needed

Does everybody who finds a tree have to pay, then?

:::try listed
Let the places of a net be written on a list: place $1$, place $2$, and so on, perhaps without end. Give a rule that finds a tree in it, without any axiom.
+++ A hint
Let place $1$ be the capital. How far is each place from it? What is the first step of a shortest way home?
+++ Ours
Let the *distance* of a place be the smallest number of lines by which one gets to place $1$. Each place other than place $1$ has neighbours whose distance is smaller by one. Among these let it take the one that comes first on the list. Keep the line to it, and no others.

By these lines each place gets home, so one gets everywhere. Suppose that there were a round trip. Each kept line joins two places whose distances differ by one, and it was kept by the farther one. Take a place on the round trip with the largest distance. Two lines of the round trip meet there, and both lead to a smaller distance. So this place has kept both. But each place has kept only one.
:::

A proof may use the axiom although the theorem does not need it. To see that a theorem needs it one has to get the axiom back from it, as with the railway. The price depends on what is given: a list is worth a great deal, because it is a rule for everything that is on it.

# Two shoes each
@ When does one pay for nothing?

Two crowds stand on a field, $A$ and $B$. Everybody has taken off their shoes, a left one and a right one. Now each shoe of the crowd $A$ is tied to a shoe of the crowd $B$, and no shoe is left over. Are the two crowds equally large?

If they are finite, of course. There are as many shoes on the one side as on the other, and one divides by two. If they are infinite, "equally large" shall mean that one can pair the people of $A$ with the people of $B$ so that nobody is left over. The shoes are paired. Can one pair the people?

"Everybody goes to the person to whom their left shoe is tied" does not work. Two of them may come to the same person, one to each shoe.

:::try rows
Begin with one person. Go from their right shoe along the string to a shoe of the other crowd, from there to the *other* shoe of the same person, along the string again, and so on. Do the same with the left shoe. In which figures do all the people stand?
+++ A hint
Can such a way end? Can it run into its own middle?
+++ Ours
Each person has two shoes, so each has exactly two strings, and one always gets on. The way never runs into its own middle, because there both shoes are already used. So either it comes back to the beginning, and the people stand in a *ring*. Or it never comes back, and they stand in a *row* without an end on either side. In both cases people of $A$ and of $B$ alternate. So the number of people in a ring is even. (The smallest ring has two people, who have tied both their shoes to each other.)
:::

So everybody has two neighbours, both from the other crowd. In one row it is easy now. Choose one of the two directions, and let everybody of $A$ go to the next person in this direction. Then nobody is left over.

But there may be infinitely many rows, and for each of them we must choose one of two directions. They are the socks again. It looks as if we had to pay.

Yet there is more to see. The shoes are not socks. Draw each person as an arrow, from the left shoe to the right one. Then a row is an endless row of arrows, and some point this way and some that way.

:::piece arrows
:::

*Press a person to turn them round, and find a rule that makes couples, each with one of $A$ and one of $B$.* The rule may not say "to the right". If somebody looks at the row from behind, the same couples must come out.

:::try couples
Two neighbours who point *at each other* are a couple. Take out all such couples. Then others become neighbours, and some of them point at each other, so do it again, and again, without end. Show that each couple consists of one of $A$ and one of $B$. What can those that remain look like?
+++ A hint
How many people have stood between the two of a couple?
+++ Another hint
Suppose that in the end somebody who points to the right remains, and further right somebody who points to the left. There were finitely many between them.
+++ Ours
In the row the people of $A$ and $B$ alternate. If one takes out two neighbours, they still alternate. So neighbours are always from different crowds, and each couple is as it should be.

Look at a row from one side. Suppose that one who points to the right remains, and somewhere to the right of them one who points to the left. Of the finitely many between them some are taken out, and at some time all of these are gone. Go through those that remain, from the first to the second. At first an arrow points to the right, at last one to the left. So somewhere two neighbours point at each other, and they would have been taken out.

So among those that remain nobody who points to the right has anybody to their right who points to the left. *First come those that point to the left, if there are any, and then those that point to the right, if there are any.* In a ring this can happen only if all that remain point the same way round.
:::

:::try direction
Finish the proof. Find in each row and each ring a pairing, or else a direction, by a rule that does not depend on the side from which one looks.
+++ A hint
Three cases: nobody remains, all that remain point the same way, or both kinds remain.
+++ Another hint
In the third case there is exactly one place where the two kinds meet. Who stands there?
+++ Ours
*Nobody remains.* Then the couples are the pairing.

*All that remain point the same way.* Then this is the direction. Forget the couples, and let everybody of $A$ in this row or ring go to the next person in this direction.

*Both kinds remain.* This happens only in a row. Then there is exactly one place where they turn their backs on each other: the last one that points to the left, and next to them, among those that remain, the first one that points to the right. They are neighbours when all couples are gone, so one of them is from $A$ and the other from $B$. Let the direction be the one *from the one of $A$ to the one of $B$*, and go on as before.

Nobody has said "to the right" for good. Whoever looks from the other side finds the same couples, the same direction and the same place. So the rule works in all rows at once, and there is nothing to choose.
:::

:::law Half of the same
Let $A$ and $B$ be sets. If two copies of $A$ can be paired with two copies of $B$, then $A$ can be paired with $B$. The axiom of choice is not needed.
:::

Felix Bernstein showed this in 1901, in his dissertation. With the axiom it would be quick, for with it every infinite set has as many elements as two copies of it. But then one would hold a pairing that nobody can show. Here one can show it: give me the strings, and I give you the couples.

What about three shoes each? The theorem is still true without the axiom, and it is much harder. Adolf Lindenbaum and Tarski announced it in 1926 without a proof. Wacław Sierpiński, who had found a simpler proof for two, tried for a long time to do it for three. When Tarski published a proof in 1949, he could no longer remember Lindenbaum's. Peter Doyle and John Conway have written down what they believe it was.

We have learned to look twice. An endless number of choices between two seemed to need an axiom, until one looked at the shoes. What is to be chosen often carries a mark that one has not used. Only where every mark is missing does one have to pay, and to see *that* one needs a symmetry, like the turning table with the three things, or a railway that gives the axiom back.

# Your turn
@ Is there a mark, or must one pay?

In each case first look for a rule. If you find none, ask what exactly you would have to be given.

## Four problems

:::try sixeight
**Pairs and triples.** Now decisions are given for every two things and also for every three. Name one of six things by a fair rule, and one of eight. Show that for five things there is none.
+++ A hint
How many votes from pairs are there for six things? Can they be shared equally?
+++ Another hint
Look at the group with the most votes, or at the rest, whichever is more convenient. For five things use the table.
+++ Ours
*Six.* There are $15$ pairs, and $15$ is not a multiple of $6$. So the group $M$ with the most votes has one to five members. With one member take it. With two or three there is a decision given. With four, two others are left, and with five, one.

*Eight.* There are $28$ pairs, and $28$ is not a multiple of $8$. So $M$ has one to seven members. With one, two or three it is as before. With four use the rule for four things. With five, six or seven, three, two or one are left.

*Five.* Seat them round a table, and let each be taken before the next two. A step by one seat respects this. It carries each triple to another one, and only after five steps does a triple come back to itself. So the ten triples form two rounds of five. In each round decide for one triple as you like, and for the others so that the decisions move along with the steps. Now the step respects all decisions, and nobody stays in place.
:::

:::try future
**A little of the future.** The forecaster from the line of time wants more: to be right not only about now, but about everything from now until some later moment, however soon it may come. Show that the same method can do this at all moments, except for some that can be written on a list.
+++ A hint
The forecaster has a whole history to believe in. Let them announce all of it.
+++ Another hint
Call a moment $t$ *bad* if the history believed at $t$ makes an error at $t$ or arbitrarily soon after it. Compare two bad moments.
+++ Ours
Let $h_t$ be the history that is believed at $t$. Call $t$ *bad* if $h_t$ makes an error at $t$ or arbitrarily soon after it. Let $s$ be bad and $t$ any later moment. Then $h_s$ is wrong at some moment $r$ with $s \le r < t$. But $h_t$ is right there, because $r$ belongs to the past of $t$. So $h_s$ and $h_t$ are different, and as before $h_s$ comes earlier in the order.

So among the bad moments a later one has a later history. As before it follows that they are well-ordered, and so they can be listed. At every other moment $t$ the history $h_t$ is right from $t$ until some later moment.
:::

:::try twocolours
**Two colours.** A net may now consist of several parts between which there is no line, even of infinitely many. Suppose that no round trip in it has an odd number of lines. One wants to paint each place red or blue so that every line joins two different colours. What does this cost? Find exactly the axiom that one needs.
+++ A hint
In how many ways can one paint a single part? Where have you painted such a net before?
+++ Ours
*One needs exactly the choice from pairs.*

Take one part, and in it a place $a$. Paint $a$ red, and each other place red or blue, according to whether the ways from $a$ to it have an even or an odd number of lines. All ways to the same place are of the same kind. For if one were even and one odd, there and back would be a closed way with an odd number of lines. If it visits a place twice, it splits there into two shorter closed ways, and one of them is odd again. In the end one has an odd round trip. (There and back along the same line has two lines, so it is not odd.) So this is a right painting. The part has exactly two, this one and the one with the colours exchanged. Whoever can choose from pairs chooses one of the two for each part.

Conversely let a collection of pairs be given. Make a place for each member of each pair, separately for each pair, and join the two of a pair by a line. There is no round trip at all. In a painting one of each pair is red. So one has chosen from all pairs.

The lamp was a problem of this kind. The positions are the places, moving a switch is a line, and the parts are the families.
:::

:::try listinside
**A list inside.** Every infinite set contains an endless list of different elements. The usual proof takes one element, then another one, and so on, and each choice depends on the earlier ones. Show that it is enough to make endlessly many choices, for the numbers $1, 2, 3, \dots$, that do *not* depend on each other.
+++ A hint
Do not choose elements. What else can one choose for the number $n$?
+++ Ours
Let the set be $X$. For each $n$ there are lists of $n$ different elements of $X$, because a list with fewer elements does not exhaust an infinite set and can be continued. So for each $n$ the set of all such lists is not empty. Choose for each $n$ one list $s_n$, all at once.

Write $s_1, s_2, s_3, \dots$ one behind the other, and strike out each element that has come before. Can the rest be finite? No, for $s_n$ contains $n$ different elements, and each of them stands somewhere in the rest. So an endless list of different elements remains.
:::

## Still open

**From above and from below.** Let there be a map from $A$ *onto* $B$, so that every element of $B$ is reached. With the axiom of choice $B$ then fits into $A$: choose for each element of $B$ one that is sent to it. Now suppose that this holds for *all* sets $A$ and $B$, that whenever $A$ can be mapped onto $B$, then $B$ fits into $A$. Does the axiom of choice follow? This is called the partition principle. The question is old, and in the summer of 2026 it was still open. In September a proof was announced that the axiom does *not* follow: if the usual axioms without choice do not contradict themselves, then neither do they together with the partition principle and the opposite of the axiom of choice. The formal version has been checked by computer. As far as we know, no expert has yet published a review of the written proof.

**Endless descent.** With the axiom of choice the sizes of sets are well-ordered. In particular there is no endless list of sets, each of which is smaller than the one before. Suppose that one grants only this, for all sets. Does it give the axiom back? As far as we know, this is open as well, in several forms (December 2026).

:::answer 3
**What does it cost to choose?** Say when it costs nothing, what one pays otherwise, and what one gets.
:::

:::ours
**Our answer.** Nothing, if there are finitely many choices, or if a rule makes them. A rule may use every mark that the things carry: the smallest, the first on a list, the left shoe, the votes from a coin that has already been tossed. It may not use a name that nobody has given. Whether there is a mark is worth a long look, for it is often well hidden.

That there is none, one can often see by a symmetry that moves the things and leaves every mark as it was.

Endless choices without a rule cost an axiom. It is paid once, and then it lasts for ever: with one map that chooses from every part, one climbs through any set, past all endless lists, until nothing is left. There are smaller coins, for choices from pairs and for choices one after the other, and they buy less.

What one gets exists, and nobody can show it. One gets a lamp with endless switches, a game that one of the two will win and neither can be sure to win, an order in which every set of numbers has a first, and a forecaster who is nearly always right and never knows when. One also gets a tree in every net and a basis in every space. The same axiom buys the strange goods and the useful ones, and whoever pays for it gets both.
:::

:::found
- A fair rule for four things, and why there is none for three
- A lamp with endless switches, and a game without a plan
- The difference between every finite length and an endless one
- How to go on after infinitely many steps, and two parts of a set with the same name
- Why every set can be well-ordered if one may choose
- A forecaster who is wrong only on a list of moments
- Sentences that give the axiom back, and theorems that only seem to need it
- How to divide by two without choosing
:::
