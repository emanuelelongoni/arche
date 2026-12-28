title: Under any name
question: What must a rule give up, if it is to be the same everywhere?
design: same-everywhere
needs: lists, increasing functions, triangles and coordinates in the plane, permutations, first ideas of chance; vectors in the seventh chapter
colour: #44562a
form: chapters

# Four wires
@ How can one test a rule that never says what it sees?

Four numbers run along four wires, from left to right. Between two wires one can put a gate. It compares the two numbers, sends the smaller one to the upper wire and the larger one to the lower wire, and says nothing about it to anybody. At the right end the numbers should come out in order, the smallest on top, whatever they were on the left.

:::piece network
:::

*Press two wires to put a gate between them.* The piece tries the network on lists that consist of zeros and ones only, and shows one that comes out wrong.

:::try five
Build a network that sorts four numbers. How few gates do you need?
+++ A hint
How do you get the smallest number to the top? How do you get the largest to the bottom at the same time?
+++ Another hint
For the question whether fewer would do, count the possible orders of four different numbers. How many cases can four gates tell apart?
+++ Ours
Five gates: first wires $1, 2$ and wires $3, 4$, then $1, 3$ and $2, 4$. Now the smallest number is on top and the largest at the bottom. At last compare the wires $2$ and $3$.

Fewer are not enough. Four different numbers can come in $24$ orders. Each gate either exchanges its two numbers or it does not. So four gates can treat the numbers in at most $2^4 = 16$ different ways. But two different orders have to be treated in different ways, if both are to come out sorted. So one needs at least five gates.
:::

The piece has made a claim without saying so. It tried only zeros and ones, sixteen lists, and then said that the network sorts *everything*, numbers with commas, dates and names in the alphabet. Is that allowed?

## Before or after

Take any function $f$ that never falls: if $a \leq b$, then $f(a) \leq f(b)$. Apply it to the numbers on the wires. One can do it before the gate or after it.

:::try gate
Show that it makes no difference.
+++ Ours
Let $a \leq b$ be the two numbers. If one goes through the gate first, $a$ comes out on top and $b$ below, and then they become $f(a)$ and $f(b)$. If one applies $f$ first, the gate gets $f(a) \leq f(b)$ and puts $f(a)$ on top. If these two are equal, it does not matter which is which.
:::

So the gate *fits together* with every function that never falls. A network consists of gates only, so it does too. This is a simple sentence, and it is strong.

:::law Zeros and ones are enough
If a network of gates sorts every list of zeros and ones, then it sorts every list of numbers.
:::

:::try zeroone
Prove it.
+++ A hint
Suppose that some list comes out wrong, with a number $c$ directly above a smaller number $d$. Which function $f$ makes a list of zeros and ones from it?
+++ Ours
Suppose that a list $x$ comes out as $y$, and that in $y$ somewhere a number $c$ stands above a smaller number $d$. Let $f(t) = 1$ if $t \geq c$, and $f(t) = 0$ if $t < c$. This function never falls. Send the list $f(x)$, which consists of zeros and ones, through the network. As the network fits together with $f$, what comes out is $f(y)$. There $f(c) = 1$ stands above $f(d) = 0$. So a list of zeros and ones comes out wrong.
:::

For ten wires there are $3{,}628{,}800$ orders of ten different numbers, and only $1024$ lists of zeros and ones. The network has been tested on the poorest lists that there are, and nothing can go wrong with the rich ones.

Look at why this works. The gate does not know what a number is. It can only compare. Because it treats all numbers by the same rule, we know everything about it from a few cases. That is what a rule *gains* by being the same everywhere. But it also has to pay. There are many things that a gate cannot do.

:::answer 0
A first answer, however rough. **What must a rule give up, if it is to be the same everywhere?** Can a network of gates find out the average of four numbers? Whether two of them are equal?
:::

# Rules that do not look
@ What can one do with a list, if one may not read it?

Now the rules get lists of any length and give back a list. The entries may be letters, numbers, photographs. The rule must work for all of them alike, and so it is not allowed to look at an entry. It may only move the entries about, drop some, and copy some. How does one say this exactly?

Think of a *replacement* $f$ that replaces every entry by something else, always the same thing by the same thing. We demand: whether one replaces first and applies the rule afterwards, or the other way round, the result is the same. We call a rule *blind* if this is so for every replacement $f$.

:::piece blind
:::

*Four boxes, and each contains a rule.* Press letters to make a list. You see what the box makes of it. Then every $a$ is replaced, once before the box and once after it. You can choose by what.

:::try boxes
Which of the four boxes are blind? For the blind ones say what they do with a list of ten entries.
+++ A hint
For a box that is not blind one good list is enough to prove it. For a blind one, use lists in which all letters are different.
+++ Ours
The first box turns the list round and drops its last entry. The fourth looks at the length: a list of even length has its two halves exchanged, and in a list of odd length the entry in the middle is doubled. Both do not care what the entries are, so they are blind. Of ten entries the first box gives the tenth, the ninth, and so on down to the second. The fourth gives the entries $6$ to $10$ and then $1$ to $5$.

The second box drops an entry if it is equal to the one before it. From $a, b$ it gives $a, b$, and after the replacement $b, b$. But from $b, b$ it gives $b$ only. The third box sorts by the alphabet. From $c, a$ it gives $a, c$, and after the replacement $b, c$. That does not show anything, since from $c, b$ it gives $b, c$ as well. But take a replacement that turns $a$ into $d$ instead.
:::

The rules of the two honest boxes were found from a single list each. This is no accident.

:::law One list for each length
Let a rule be blind. If one knows what it makes of the list $1, 2, 3, \dots, n$, then one knows what it makes of every list with $n$ entries. Its answer to $1, 2, \dots, n$ is a list whose entries are among these numbers. And every choice of such an answer, one for each $n$, gives a blind rule.
:::

:::try onelist
Prove it.
+++ A hint
Let $x_1, \dots, x_n$ be any list. Which replacement makes it out of $1, 2, \dots, n$?
+++ Another hint
For the second sentence: suppose that some other thing $z$ occurs in the answer. Use a replacement that changes only $z$.
+++ Ours
Let $f$ be a replacement with $f(i) = x_i$ for $i = 1, \dots, n$. It makes the list $x$ out of $1, 2, \dots, n$. If the rule answers $1, \dots, n$ with the list $r_1, \dots, r_k$, then it has to answer $x$ with $f(r_1), \dots, f(r_k)$.

If something else, $z$, occurred in the answer to $1, \dots, n$, then replace $z$ by something else and leave everything else as it is. The question stays the same, so the answer must stay the same, but $z$ has been replaced. That is a contradiction.

Now choose for each $n$ an answer $r_1, \dots, r_k$ made of the numbers $1, \dots, n$, and let the rule answer $x_1, \dots, x_n$ with $x_{r_1}, \dots, x_{r_k}$. If one replaces by $f$, one gets $f(x_{r_1}), \dots$ both ways.
:::

So there are, for example, exactly $27$ blind rules that make a list of three entries out of a list of three entries. Among *all* rules there are incomparably more. The blind ones are few, and each of them is completely known from one case. It is the case in which nothing is said about the entries except that they stand in different places.

This is of use to people who write programs. In some languages one can say of a program "it takes a list of things of any kind and gives a list of things of the same kind", and the language makes sure that it is true. Then one knows a law about the program without having read it. For instance: if one doubles all numbers in a list and then applies the program, one gets the same as in the other order. And one test for each length is enough.

## A list is a map

There is another way to look at the same proof, and it says where the numbers $1, \dots, n$ come from. A list with $n$ entries tells for each place what stands there. So it *is* a map from the set of places $\{1, \dots, n\}$ to the set of things. The list $1, 2, \dots, n$ is the map that sends each place to itself. To replace the entries by $f$ means to go on with $f$ after the list.

A blind rule that answers $1, \dots, n$ with $r_1, \dots, r_k$ has given us a map $r$ from $k$ places to $n$ places. The answer to a list $x$ is: first $r$, then $x$. Now it is clear why it does not matter whether $f$ comes before or after. One goes first $r$, then $x$, then $f$, and there is nothing to do in another order.

:::try undo
Which blind rules make a list of $n$ entries out of every list of $n$ entries, and can be undone by another blind rule? How many are there?
+++ A hint
What has happened to an entry that does not occur in the answer?
+++ Ours
If the entry at place $i$ is dropped, then two lists that differ only at this place get the same answer, and nobody can undo that. So every place must be used. As the answer has only $n$ entries, each place is used exactly once, and $r$ is a rearrangement of the places. Such a rule is undone by the opposite rearrangement. There are $n!$ of them, among $n^n$ blind rules in all.
:::

:::try twice
Two blind rules are applied one after the other, first the one with $r$, then the one with $s$. Which map belongs to the two together? Test your answer with lists of three entries, where $r$ exchanges the first two places and $s$ exchanges the last two.
+++ Ours
From $x$ the first rule makes "first $r$, then $x$", and from this the second makes "first $s$, then $r$, then $x$". So the map is: *first* $s$, *then* $r$. The order has been turned round.

In the example $a, b, c$ becomes $b, a, c$ and then $b, c, a$. The map "first $s$, then $r$" sends place $1$ to $1$ and then to $2$, place $2$ to $3$ and then to $3$, and place $3$ to $2$ and then to $1$. So the answer has the entries at the places $2, 3, 1$, that is $b, c, a$. The other order would give $c, a, b$.
:::

:::read R:dev.cat.maps.known-by-maps.ask-the-identity | Can a thing be known from the maps into it?
The same proof for all worlds in which there are maps, where the list $1, \dots, n$ becomes the map that does nothing.
:::

## Fewer maps, more rules

We demanded a lot. A replacement may turn different things into equal ones, and this killed the second box. Suppose that we demand less, namely that the rule fits together with those replacements that keep different things *different*. Then a rule may ask whether two entries are equal, but still not what they are.

:::try fewer
Show that the second box is now allowed, and the third is still forbidden. What can a rule of this kind find out about a list?
+++ Ours
If different things stay different, two neighbours are equal after the replacement exactly if they were equal before. So the same entries are dropped. The sorting box is still forbidden: exchange $a$ and $c$.

A rule of this kind knows the *pattern* of a list: which places have equal entries. Two lists with the same pattern can be turned into each other by such a replacement. (If something is to be replaced by a thing that is already in use, exchange the two.) So the answers for one of them give the answers for the other.
:::

So there is a scale. *The more maps a rule has to fit together with, the fewer rules there are, and the fewer cases one needs to know them.* The gates on the wires had to respect only the functions that do not fall, so they may compare. On this scale one can place almost everything that people mean when they say "the same everywhere".

# The middle of a triangle
@ Which middle survives when the picture is pushed aslant?

Where is the middle of a triangle? There are several candidates. The point where the three lines from the corners to the middles of the opposite sides meet. The centre of the circle through the corners. The centre of the circle that touches the sides. The point where the three heights meet. In a triangle with three equal sides all of them are the same point, and otherwise they are not.

:::piece middle
:::

*Push the picture aslant or stretch it, and choose a middle.* The ring shows where the old middle has gone with the picture. The point shows the middle that the same rule finds in the new triangle.

:::try which
Which of the four rules fits together with pushing and stretching? If one only turns the picture, makes it larger, or reflects it, which rules fit?
+++ Ours
Only the first. Pushing and stretching send straight lines to straight lines, parallels to parallels, and middles of segments to middles of segments. So the three lines from the corners to the middles of the sides become the three lines of the new triangle. The other rules speak of circles or of right angles, and these are destroyed.

Turning, reflecting and changing the size keep circles, right angles and equal lengths. With these maps all four rules fit together.
:::

Perhaps there is a fifth rule that nobody has thought of, a very complicated one, which also fits with pushing and stretching. The maps in question are all those of the form
$$(x, y) \mapsto (ax + by + p,\; cx + dy + q), \qquad ad - bc \neq 0 .$$
Let us call them *slanting* maps. They are exactly those which send $(0,0), (1,0), (0,1)$ to three points that are not on one line, and for any three such points there is exactly one map that does this.

:::try only
A rule gives every triangle a point of the plane, without regard to the order of the corners. Show that if it fits together with all slanting maps, it is the first one.
+++ A hint
Every triangle is the picture of every other one. So look for the triangle for which the answer is easiest to see.
+++ Another hint
Take the triangle with three equal sides. It has a turn that sends it to itself.
+++ Ours
Let $T$ be a triangle with equal sides, and $P$ the point that the rule gives it. The turn by $120$ degrees about the centre of $T$ is one of our maps, and it sends $T$ to itself. So it must send $P$ to $P$. But this turn leaves only the centre where it is. So $P$ is the centre, the point where the three lines meet.

Let $S$ be any other triangle. There is a slanting map $f$ that sends the corners of $T$ to those of $S$. As the rule fits, it gives $S$ the point $f(P)$. The first rule fits as well and gives $T$ the same point. So for $S$ the two rules agree.
:::

This is the same proof as for the lists. There is one triangle from which one gets all others, as there was one list from which one got all others with $n$ entries. What the rule does with this one decides everything. And here even this one answer was forced, because the triangle has twins of itself: it can be turned, and nobody notices.

## Prove it where it is easiest

One can use this the other way round. Whatever is true for *one* triangle, and is said only in words that survive slanting, is true for all. Straight lines survive, and parallels, and ratios of lengths on one line. Areas do not, but *ratios* of areas do, because all areas are multiplied by the same number $|ad - bc|$.

:::try seventh
In a triangle $ABC$ let $D$ lie on $BC$, one third of the way from $B$ to $C$. Let $E$ lie on $CA$, one third of the way from $C$ to $A$, and $F$ on $AB$, one third of the way from $A$ to $B$. The three lines $AD$, $BE$ and $CF$ enclose a small triangle. Which part of the large one is it?
+++ A hint
Choose the triangle that makes the calculation short, for instance $A = (0,0)$, $B = (3, 0)$, $C = (0, 3)$.
+++ Ours
In this triangle $D = (2, 1)$, $E = (0, 2)$, $F = (1, 0)$. The lines are $AD$ with $x = 2y$, $BE$ with $2x + 3y = 6$, and $CF$ with $3x + y = 3$. They meet in the points
$$\left(\tfrac{12}7, \tfrac67\right), \quad \left(\tfrac37, \tfrac{12}7\right), \quad \left(\tfrac67, \tfrac37\right).$$
Two sides of the small triangle are, from the first point, $\left(-\frac97, \frac67\right)$ and $\left(-\frac67, -\frac37\right)$. Its area is half of $\frac{27}{49} + \frac{36}{49} = \frac97$, so $\frac9{14}$. The large triangle has the area $\frac92$. So the small one is exactly *one seventh*. The question speaks only of lines, of thirds and of a ratio of areas. So the answer is the same for every triangle.
:::

:::try fourcorners
For figures with four corners there are many rules that fit together with all slanting maps. Give three different ones. Why does the proof not work here?
+++ Ours
For figures with four corners that bulge nowhere inwards one can take the crossing of the diagonals, or the average of the four corners, or the centre of gravity of the area. All three are said in words that survive slanting. They are different: for the corners $(0,0), (2,0), (1,1), (0,1)$ the diagonals cross in $\left(\frac23, \frac23\right)$, the average of the corners is $\left(\frac34, \frac12\right)$, and the centre of gravity is $\left(\frac79, \frac49\right)$.

The proof does not work because not all figures with four corners are pictures of one. A slanting map is decided by where three corners go, and then there is no freedom for the fourth. For each kind the rule may have its own answer.
:::

# Pounds and metres
@ What do the units have to do with it?

Somebody measures in metres and somebody else in feet. A law of nature should be the same for both. That sounds like a formality. It is a rule that has to fit together with a family of maps, and we know by now that such rules are few.

A weight hangs on a thread and swings a little to and fro. How long does a swing last? It could depend on the length $l$ of the thread, on the mass $m$, and on the strength $g$ of gravity.

:::try pendulum
Suppose that the time is given by some law $T = F(l, m, g)$, the same in all units, where all quantities are positive. The unit of $g$ is metres per second and per second. Find $F$ up to a constant factor, without any physics.
+++ A hint
If one takes a unit of length that is $a$ times smaller, all numbers for lengths become $a$ times larger. What happens to $g$? What happens to $T$?
+++ Another hint
Choose units in which $l = 1$, $m = 1$ and $g = 1$.
+++ Ours
Let the numbers for lengths be multiplied by $a$, those for masses by $b$ and those for times by $c$. Then $g$ is multiplied by $\frac a{c^2}$. That the law is the same in all units means
$$c\,F(l, m, g) = F\!\left(al,\; bm,\; \tfrac{a}{c^2}\,g\right) .$$
Choose $a = \frac1l$, $b = \frac1m$ and $c = \sqrt{\frac gl}$. On the right there stands $F(1, 1, 1)$, a constant $k$. So $T = k\sqrt{\frac lg}$.

The mass is not in it. A heavy weight swings as fast as a light one, and a thread that is four times as long doubles the time.
:::

Physics is needed only for the number $k$ (it is $2\pi$ for small swings), and for the conviction that nothing else has an influence. If the swings are wide, the angle comes in as well. It is a pure number, the same in all units, and so the units say nothing about it.

:::try pythagoras
The oldest theorem of geometry can be proved in this way. The area of a triangle with a right angle is known if one knows the longest side $c$ and one of the other two angles, $\alpha$. How does it depend on $c$? Then draw the height on the longest side.
+++ Ours
If one doubles the unit, or enlarges the triangle, areas change with the square of lengths, while angles stay the same. So the area is $c^2 \cdot h(\alpha)$ with some function $h$ that we do not need to know. It is positive.

The height on the longest side divides the triangle into two smaller ones. Each has a right angle, and each has the angle $\alpha$: one shares it with the large triangle, and in the other it is what is left at the right angle. Their longest sides are the two other sides $a$ and $b$ of the large triangle. The areas add up:
$$c^2h(\alpha) = a^2h(\alpha) + b^2h(\alpha) .$$
Divide by $h(\alpha)$.
:::

## What is an average?

Two thermometers show $x$ and $y$ degrees. What is the temperature in between? Whoever measures in Fahrenheit must get the same answer, translated. The translation is $t \mapsto 1.8\,t + 32$.

:::piece means
:::

*Choose a rule that makes one number from two, and a change of scale.* On one way the rule comes first, on the other the change comes first.

:::try temperature
A rule $M$ makes a number $M(x, y)$ from two numbers. It fits together with every change of scale $t \mapsto at + b$ with $a > 0$. Find all such rules.
+++ A hint
Every pair $x < y$ comes from the pair $0, 1$ by a change of scale.
+++ Ours
Let $x < y$. With $a = y - x$ and $b = x$ the pair $0, 1$ becomes $x, y$. So $M(x, y) = x + (y - x)\,c$ with $c = M(0, 1)$. For $x > y$ one gets $M(x, y) = y + (x - y)\,c'$ with $c' = M(1, 0)$. For $x = y$ the changes $t \mapsto at + (1 - a)x$ leave the pair $x, x$ as it is, so they leave $M(x, x)$ as it is, and so $M(x, x) = x$. The two numbers $c$ and $c'$ can be chosen freely.

If it is to make no difference which thermometer is the first, then $c = c'$. If moreover the scale may be turned round, $t \mapsto -t$, then $1 - c = c$, and there is only the ordinary average.
:::

:::try increasing
Now demand much more: the rule shall fit together with *every* function that grows, however crooked. Which rules are left?
+++ A hint
Let $c = M(0, 1)$. Is there a growing function that leaves $0$ and $1$ where they are and moves $c$?
+++ Ours
If $c$ is neither $0$ nor $1$, there is a growing function $f$ with $f(0) = 0$, $f(1) = 1$ and $f(c) \neq c$: bend the straight line a little near $c$. But $M(0, 1) = M(f(0), f(1)) = f(c)$. So $c$ would be equal to $f(c)$. So $c$ is $0$ or $1$, and in the same way $c' = M(1, 0)$ is $0$ or $1$. Every pair $x < y$ comes from $0, 1$ by a growing function, so $M(x, y)$ is always the smaller or always the larger one for $x < y$, and the same for $x > y$. For $x = y$ nothing but $x$ itself is possible, since a growing function can keep $x$ and move everything else.

That gives four rules: the smaller number, the larger number, the first, the second.
:::

These are the two exits of a gate, and the two wires if there is no gate. So a gate is not a poor invention. Among the rules that do not care for the scale at all there are no others. And a network of gates cannot calculate the average of two numbers, because the average does not survive a crooked scale.

:::answer 1
**What must a rule give up, if it is to be the same everywhere?** You have seen lists, triangles, and thermometers. What do the proofs have in common?
:::

# As many, and yet not the same
@ When are two kinds of things alike?

Three guests stand at a door. In how many orders can they go in? In $6$. Three guests sit on three chairs, and each may change to another chair or stay. In how many ways can they change places? Also in $6$. For $n$ guests both numbers are $n! = 1 \cdot 2 \cdots n$. So one can match the orders with the rearrangements, one to one. Is there a way to do it which is the same for everybody, that is, which does not depend on what the guests are called?

:::piece orders
:::

*On the left are the six orders, on the right the six rearrangements, where $1 \to 2$ says that the first guest goes to the chair of the second.* Give the guests other names. What has kept its place is marked. On all others you see what has become of them.

:::try notsame
Let there be at least two guests. Show that no way to match orders with rearrangements fits together with all changes of names.
+++ A hint
Which rearrangement is untouched by every change of names? Which order?
+++ Ours
The rearrangement in which everybody stays is untouched, whatever the guests are called. If the matching fits together with changing names, then the order that belongs to it must be untouched as well. But if one exchanges the names of the first two in a line, one gets another order. So no order is untouched.
:::

There is a perfect matching for people who have names or numbers. "The third goes first" is a rearrangement of $1, 2, 3$ and also an order. But one has to have an order already before one can turn rearrangements into orders. The numbers are equal, and still the two are not the same kind of thing.

## A difference that helps

One could think that this is a defect. André Joyal turned it into a proof. A *tree* on $n$ points is a net that hangs together and has no closed way. There are exactly $n^{n-2}$ trees on the points $1, \dots, n$. Carl Wilhelm Borchardt found this in 1860, and it is named after Arthur Cayley, who wrote about it in 1889.

Take a tree and mark two of its points, a *head* and a *tail*. They may be the same point. There are $n^2$ ways to mark them. So the sentence says that there are $n^n$ marked trees. That is also the number of all maps from the set $1, \dots, n$ to itself, because each of the $n$ points may go to any of the $n$ points. *So marked trees should be matched with maps.*

:::piece joyal
:::

*On the left is a map: from each point an arrow goes to another point or back to itself.* Press a point, then press where its arrow shall go. On the right is the marked tree that belongs to it.

:::try cycles
Follow the arrows from some point, again and again. What happens in the end? Which points are visited again and again, and how does the map move them?
+++ Ours
As there are only finitely many points, some point is reached a second time, and from then on one goes round in a circle. Let $S$ be the set of all points that lie on such circles. The map moves the points of $S$ among themselves and hits each of them exactly once. So on $S$ it is a rearrangement. From every other point the arrows lead into $S$ after some steps.
:::

:::try joyal
Now match the maps with the marked trees.
+++ A hint
In a marked tree there is exactly one way from the head to the tail. What does it give for its points?
+++ Another hint
The way is an *order* of its points. The circles of a map are a *rearrangement* of their points. All other points hang on these like trees, in both cases.
+++ Ours
Let a marked tree be given, and let $S$ be the set of the points on the way from the head to the tail. The way puts $S$ into an order. Each other point is joined to $S$ by exactly one way, so it has a next point in the direction of $S$. Let its arrow go there.

What is left is to give arrows to the points of $S$. The tree has given us an order of $S$. A map needs a rearrangement of $S$. For each finite set $S$ of numbers there are as many orders as rearrangements, so choose once and for all a matching between them. (With numbers one is easily found: let the smallest number of $S$ go to the first in the order, the second smallest to the second, and so on.) So one gets a map.

Conversely, from a map take the set $S$ of the points on circles, the rearrangement on it, the order that is matched with it, and draw this order as a way. The other arrows become lines. The result hangs together. It has $n$ points and $n - 1$ lines, $|S| - 1$ on the way and one for each other point, so it is a tree. The two procedures undo each other. So there are $n^n$ marked trees.
:::

:::law Cayley's number
There are exactly $n^{n-2}$ trees on the points $1, 2, \dots, n$, for every $n \geq 1$.
:::

See where the numbers were needed. Everything in this proof is the same under all names, except a single step, the one that turns an order into a rearrangement. There one has to look at the names, and we know that it cannot be avoided. But for *counting* it does no harm. Equal numbers are all that counting asks for.

# A ring of twins
@ What do you do if nobody is different?

Some computers stand in a ring. Each is joined to its two neighbours. All of them are built in the same way, and all run the same program. They have no names and no numbers. They work in step: in each second everybody sends something to the left and to the right, gets something from both sides, and thinks. They are to choose a leader among themselves, exactly one, so that at the end one of them says "I am the leader" and all others "I am not".

:::try twins
Show that no program can do it, if there are at least two computers and if the program does not toss coins.
+++ A hint
What does each computer know after one second? After two?
+++ Ours
At the beginning all are in the same state, since they are built alike and run the same program. Suppose that at some moment all are in the same state. Then all send the same to the left and the same to the right. So all receive the same from the left and the same from the right. The program tells all of them to do the same with it, and so they are again in the same state one second later. So this is so for ever. If one says "I am the leader", all say it.
:::

Dana Angluin wrote down this argument in 1980, for rings and for other nets. It is the turn of the triangle again. The ring can be turned by one place, and nothing changes. So whatever the program does must be unchanged by the turn, and *one leader* is not.

One needs something that breaks the likeness. Names would do. If each has a different number, they compare their numbers, and the largest wins. But it is enough if each has a coin.

:::piece leader
:::

*In each round everybody who is still in the race tosses a coin.* Whoever has a one stays in the race. The others drop out, unless nobody has a one. Then the round does not count. It is over when a single one is left.

:::try coins
How many rounds does it take on average with two computers, and with three?
+++ A hint
With two, how likely is it that exactly one has a one? If something has the probability $p$ in each round, one waits $\frac1p$ rounds on average.
+++ Ours
With two computers the four results of the coins are equally likely, and in two of them exactly one has a one. So each round decides with probability $\frac12$, and one waits $2$ rounds on average.

With three, let $E$ be the average. In one of eight cases all have a one, and in one of eight nobody, and then nothing has changed. In three of eight exactly one has a one, and it is over. In three of eight two are left, and it takes $2$ more rounds on average. So $E = 1 + \frac28E + \frac38 \cdot 2$, and $E = \frac73$.
:::

The computers must know how many they are, so that they can pass the results round the ring and know when they have heard from everybody. What if nobody has told them?

:::try unknown
The program may toss coins now, but it does not get the number $n$ of computers. Suppose that in some ring with $n$ computers it can happen that it stops with exactly one leader. Show that in the ring with $2n$ computers it can happen that it stops with two leaders.
+++ A hint
Let the coins fall so that computers that stand opposite each other always see the same.
+++ Ours
Take the ring with $n$ computers and the tosses with which it stops with one leader. In the ring with $2n$ let the computers $i$ and $i + n$ both have the tosses that $i$ had in the small ring. At the beginning $i$ and $i + n$ are in the state that $i$ has in the small ring. If this is so at some moment, then both have neighbours in the states of the neighbours of $i$, receive the same as $i$ did, and with the same tosses go on to the same state. So it stays so, and at the end there are two leaders. It needs finitely many tosses, so it happens with a probability that is not $0$.
:::

## A net that finds its own middle

Not every net has twins everywhere. Suppose that the same computers are joined to a *tree*, a net that hangs together and has no closed way. They still have no names, and they do not know how many they are. But each sees how many neighbours it has, and it notices from which of them a message comes.

:::try peel
In each second all computers that have only one neighbour left drop out together and tell this neighbour so. How does it end? Can one get a leader in this way?
+++ A hint
Try a line of four computers and a line of five. In general: what is left if one takes all ends away from a tree with at least three points?
+++ Ours
A tree with at least two points has an end, since on a longest way the last point has no other neighbour. If there are at least three points, then two ends are not joined to each other, because these two would be a whole tree by themselves. So all neighbours of ends remain. What remains hangs together, since no way between two remaining points leads through an end, and it has no closed way. So it is a smaller tree. So the peeling goes on until one point is left or two that are joined.

If one is left, it notices that nobody is left around it, and it is the leader. If two are left, each hears from the other that it drops out in the same second. Then they know that they are the last two, and either both are the leader or they toss coins between them.
:::

So a rule that is the same under all names finds in every tree a middle, which is one point or one line. Without coins it cannot do better: a line with two computers can be turned round, and each is the twin of the other. That is all that is left of the difficulty. In the ring everything was a twin of everything else.

## A map between rings

Back to the rings, of $2n$ and of $n$ computers. There is a map from the large ring to the small one that sends $i$ and $i + n$ to $i$. Near each computer it changes nothing. Somebody who sees only the neighbours cannot tell the two rings apart, and a program that is the same everywhere fits together with this map.

:::answer 2
**What must a rule give up, if it is to be the same everywhere?** Think also of what one can do about it: names, coins, or asking for less.
:::

# Too much and too little
@ Is there a rule at all?

Sometimes one looks for a rule, and there is none that fits, except a useless one. Here is an example that has occupied many people without their noticing it.

A shopping basket says how much one takes of each of $n$ goods. A price list says what each of them costs. Both are lists of $n$ numbers. Are they the same kind of thing? One can multiply a price list $p$ with a basket $x$, and gets a sum of money, $p(x) = p_1x_1 + \dots + p_nx_n$. This is a rule that fits with every change of units. If one counts sugar in grams and not in kilograms, the number in the basket becomes a thousand times larger and the number in the price list a thousand times smaller, and one pays the same.

:::try basket
Is there a rule that turns each basket $x$ into a price list $\theta(x)$, in the same way in all units, if $\theta(x)$ depends on $x$ linearly, that is, $\theta(x + y) = \theta(x) + \theta(y)$ and $\theta(tx) = t\,\theta(x)$?
+++ A hint
Take a unit that is half as large, for all goods at once. What must happen to the money $\theta(x)(y)$ for two baskets $x$ and $y$?
+++ Ours
Only the useless rule $\theta(x) = 0$. If all units are halved, the numbers in all baskets are doubled. A rule that is the same in all units must give the same sum of money: $\theta(2x)(2y) = \theta(x)(y)$. But $\theta(2x) = 2\,\theta(x)$, and a price list applied to twice a basket gives twice the money. So the left side is $4\,\theta(x)(y)$. So $\theta(x)(y) = 0$ for all $x$ and $y$.
:::

So baskets and price lists are as different as orders and rearrangements, though both are lists of the same length. Now do the same step twice. A price list is a rule that turns baskets into money. What turns *price lists* into money? A basket does: from $p$ make $p(x)$. No unit has to be chosen for this. So a basket *is* a rule on price lists, in all units alike, and from a basket one comes back to baskets by going twice.

:::read R:dev.lin.dual.second.baskets-and-prices | Why does only the second dual come back by itself?
The same thought for all spaces of vectors, with the proof that in finite dimension one gets every rule on price lists in this way.
:::

## Too little

It can also happen that a rule is the same for all things and still does not fit together with all maps. A group is a set in which one can multiply, and its *centre* consists of those elements that commute with everything. That is one definition for all groups, and nobody has to choose anything. If one gives the elements other names, the centre goes along. But look at a map from one group to another.

:::try centre
Let $G$ consist of the two maps of a triangle that leave a chosen corner where it is: the identity and one reflection. Let $H$ consist of all six maps that turn or reflect the triangle to itself. $G$ lies in $H$. What are the centres?
+++ Ours
In $G$ the two elements commute, so all of $G$ is its centre. In $H$ the reflection $s$ does not commute with the turn $r$ by $120$ degrees, because $sr = r^{-1}s$. So $s$ is in the centre of $G$ and not in the centre of $H$. Whether an element is in the centre depends on who else is there.
:::

So a rule may be the same under all *renamings* and still not fit together with all *maps*. It is the difference between the second box and the first one, and between the four middles of a triangle and the one. The first demand is the least that one can ask for, and whoever does without it is speaking of names and not of things. How much more one may ask depends on what the rule is for.

## Names that leave no trace

And what if one has a good rule that uses names? There is an old way out. Use it with *all* names, and take the average.

:::try average
Somebody has a procedure that gives a number to each net with $n$ points, if the points are numbered from $1$ to $n$. The number may depend on how one has numbered them. Show that the average over all $n!$ numberings gives the same number for nets that are the same up to the names. What can one do if the result is not a number but a point of the net?
+++ Ours
If one gives the points other names first, then as the numbering runs through all $n!$ possibilities, one gets the same $n!$ results in another order. So the average is the same.

One cannot take the average of points. But one can say how often each point is the result, and this list of frequencies does not depend on the names. In a ring every point is equally frequent. If one *draws* a point with these frequencies, one has tossed a coin.
:::

So one always gets a rule that is the same everywhere, if one is content with less than a decision.

# Your turn
@ Which maps does it fit with?

In each of these problems one can say in a word what kind of maps matter. The rest is short.

## Four problems

:::try columns
**Rows and columns.** Numbers stand in a table. First sort each row, so that the numbers do not fall from left to right. Then sort each column, so that they do not fall from top to bottom. Show that the rows are still sorted.
+++ A hint
Both steps fit together with every function that never falls. So for which tables is it enough to show it?
+++ Ours
If in the end some row had a number $c$ directly before a smaller $d$, replace every number $t$ of the table by $1$ if $t \geq c$, and by $0$ otherwise. Sorting fits together with this. So one would have a table of zeros and ones for which the claim is false. So it is enough to look at zeros and ones.

After sorting the rows each row is a block of zeros and then a block of ones. So if a row has a one in some column, it also has a one in the next column. So the next column has at least as many ones. Now sort the columns: each has its ones at the bottom, and the heights of these piles do not fall from left to right. So if a place has a one, the place to the right of it has one too. The rows are sorted.
:::

:::try ellipse
**An ellipse in a triangle.** Show that in every triangle there is an ellipse that touches the three sides exactly in their middles. Which part of the triangle does it fill?
+++ A hint
For which triangle is it easy?
+++ Ours
In the triangle with three equal sides the inscribed circle touches the sides in their middles. A slanting map sends this triangle to any other one. It sends the circle to an ellipse, middles to middles, and a line that touches the circle to a line that touches the ellipse. So the ellipse does what is wanted.

Ratios of areas do not change. With sides of length $2$ the triangle has the height $\sqrt3$ and the area $\sqrt3$. The circle has a third of the height as its radius, $\frac1{\sqrt3}$, and the area $\frac\pi3$. So the part is $\frac{\pi}{3\sqrt3} = 0.6046\dots$ in every triangle.
:::

:::try necklace
**Coloured computers.** Again $n$ equal computers stand in a ring, they know $n$, and they toss no coins. But now each has a colour, and it can see its own. Several may have the same colour. For which colourings can one program choose a leader?
+++ A hint
For which colourings does the first proof still work? In the other cases, what can each computer find out if it lets its colour go round the ring?
+++ Ours
If the ring of colours can be turned by one or more, but fewer than $n$ places so that it looks the same, then computers that go to each other under this turn have the same colour, their neighbours have too, and so on. As before they stay in the same states for ever. So there is no single leader.

Otherwise let everybody pass on to the left what comes from the right. After $n - 1$ seconds each computer knows the list of all colours, beginning with its own and going round to the right. All these $n$ lists are different, because two equal ones would give a turn under which the ring looks the same. The colours have an order that is written into the program. So the lists can be ordered like words in a dictionary, and everybody can calculate which of the $n$ lists is the first. Whose list this is, is the leader.

So a leader can be chosen exactly if the coloured ring has no turn but the full one that leaves it unchanged. The program must be told only the colours and $n$.
:::

:::try three
**Three thermometers.** A rule makes one number $M(x, y, z)$ from three. It does not matter in which order they come, and the rule fits together with $t \mapsto at + b$ for all $a \neq 0$ and all $b$. Must it be the average? Show that it must, if one also demands
$$M(x + x', y + y', z + z') = M(x, y, z) + M(x', y', z') .$$
+++ A hint
For the first question think of the number in the middle.
+++ Ours
No. The number that is second in size, the *median*, does not care for the order, and it fits with all these changes, also with $a < 0$, where the largest and the smallest exchange their places and the middle one stays in the middle.

Now let $M$ respect sums. Write $u = M(1, 0, 0)$. Since the order does not matter, $M(0, 1, 0) = M(0, 0, 1) = u$. So $M(1, 1, 1) = 3u$. On the other hand the changes $t \mapsto at + (1 - a)$ leave $1$ where it is, so they leave $M(1, 1, 1)$ where it is, and therefore $M(1, 1, 1) = 1$. So $u = \frac13$. By changing the scale $M(x, 0, 0) = x\,M(1, 0, 0) = \frac x3$ for $x \neq 0$, and $M(0, 0, 0) = 0$. By adding, $M(x, y, z) = \frac{x + y + z}3$.
:::

## Still open

**Few gates.** Four wires need five gates, and we could prove it. For $11$ wires one needs $35$ and for $12$ wires $39$. That fewer do not suffice was shown by Jannis Harder in 2020, with a long calculation whose result was checked by a program that had itself been proved correct. For $13$ wires $45$ gates are enough, as Hugues Juillé found in 1995. A manuscript by Tejasvi Singh Tomar of November 2026 says that fewer do not suffice, again by a long calculation, and gives a proof that a computer has checked. When we wrote this, we knew of nobody else who had examined it. For $14$ wires $51$ gates are enough, and nobody knows whether one can do with fewer.

**Programs that cannot see names.** A net is given to a computer as a list, and in a list the points stand in some order, though the net has none. A good program gives the same answer for every order. But one cannot see this by looking at a program. Is there a language in which only programs can be written whose answer does not depend on the order, and in which every question about nets that some quick program can answer has a quick program too? Yuri Gurevich conjectured that there is none. Nobody has proved it, and nobody has found such a language. If one could show that there is none, it would follow that some problems whose solutions are quickly checked cannot be quickly solved, and that is the most famous open question about computers.

:::answer 3
**What must a rule give up, if it is to be the same everywhere?** Answer for the last time. Say what "the same" means, what one gains, and what is lost.
:::

:::ours
**Our answer.** To be the same everywhere means to fit together with maps: whether one applies the map first or the rule first, the result is the same. *Which* maps, one has to say, and everything depends on it.

The rule gives up its freedom. If every case comes from one case by such a map, then the rule is decided by what it does there: for lists of length $n$ by the list $1, 2, \dots, n$, for triangles by one with equal sides, for two thermometers by $0$ and $1$. That is also what one gains. Zeros and ones are enough to test a network, and a theorem about all triangles can be proved in the most convenient one.

If the one case has twins of itself, if it can be turned and looks the same, then the answer must not change under the turn. So a triangle has only one middle that survives slanting, and a ring of equal computers has no leader. Orders and rearrangements are equally many, and no rule matches them without looking at names. A basket cannot be made into a price list without choosing units.

The more maps one demands, the fewer rules are left, sometimes only a useless one, and with fewer maps there are more. If one needs a decision that no rule can make, one has to pay with something that is not the same everywhere: names, an order, a unit, or a coin. Such a choice does no harm if one only wants to count, or if one can show that nothing of it is left in the result.
:::
