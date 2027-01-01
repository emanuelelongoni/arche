title: What is left over
question: What can be made from a single shuffle?
design: alternating
needs: permutations and their cycles, even and odd permutations; in the fifth and sixth chapters groups, matrices and eigenvectors
colour: #7c3a1d
form: chapters

# Two rings
@ How does one move three beads and leave all the others alone?

Two rings of beads cross, and at the crossing they share a bead. Each ring can be turned in its groove. One step on, and every bead of the ring has moved to the next place, also the shared one.

:::piece beads
:::

*Mix the beads with a few turns, and then try to bring them home.* It is hard, and one sees why. Each turn moves a whole ring. Whoever puts one bead right with a turn moves all the other beads of this ring too.

So we should like a gentler move. Is there a row of turns that moves only two or three beads, and leaves every other one where it was? It would be built from turns that each move all beads of a ring.

:::try gentle
Search for it. Try short rows of turns, on and back, and watch the number of beads that are not at home.
+++ A hint
Doing something and undoing it at once is no use. What could come in between?
+++ Another hint
Turn the first ring on. Do something small. Turn the first ring back.
+++ Ours
Turn A on, turn B on, turn A back, turn B back. Three beads have changed places, in a ring of three. Start with *All home* to count them. From any other arrangement too, every other bead ends where it was before these four turns, however large the two rings are.
:::

The four moves look like nothing. All that was done has been undone. But it was undone in the wrong order, and *what is left over is the difference that the order makes*.

:::try why
Follow the beads through the four moves, and explain why there are exactly three. Which places do they come from?
+++ A hint
Which beads of A, apart from the one at the crossing and the one just before it, ever visit the crossing? What do they notice of B?
+++ Another hint
Three things can happen that are out of the ordinary. A bead lies at the crossing at the beginning. A bead is brought to the crossing by A. A bead is brought to the crossing by B.
+++ Ours
Take a bead that lies on A at the beginning, not at the crossing, and that A does not bring to the crossing. It takes a step with A. B does not touch it. A takes it back. In the last move B does not touch it either. So it is back where it began. A bead of B that is not at the crossing and is not brought there by B feels only the two moves of B, and is back as well.

Three beads remain.

- *The bead at the crossing.* A takes it one step on. B does not touch it there, and A brings it back to the crossing. Then B goes back and takes it along, to the place on B just before the crossing.
- *The bead on B just before the crossing.* A does not touch it. B brings it to the crossing. Then A goes back and takes it along, to the place on A just before the crossing. There it stays.
- *The bead on A just before the crossing.* A brings it to the crossing. B takes it along, one step on. A does not touch it there, and then B brings it back to the crossing.

So the three places are the crossing, the one before it on B and the one before it on A, and the beads go round in this order.
:::

The rings played no part in this. We used only that the two moves have a single place in common.

:::law One place in common
Let $a$ and $b$ be two shuffles of some things, and let there be exactly one place $p$ whose thing is moved by $a$ and also by $b$. Do $a$, then $b$, then $a$ backwards, then $b$ backwards. Then exactly three things have moved, in a ring.
:::

The proof is the one that you have found. Instead of "the place before the crossing on A" one says "the place from which $a$ brings something to $p$".

We shall need the *four moves* so often that they should have a sign. We write $ba$ for "first $a$, then $b$", and $a^{-1}$ for $a$ backwards. So the four moves of $a$ and $b$ are
$$b^{-1}a^{-1}ba ,$$
read from the right.

## How far does it carry?

One gentle move is good. Is it enough to reach *every* arrangement of the beads? Take the ring of three from the four moves. If A is first turned back by some steps, then the four moves are done, and then A is turned on again, another three beads have moved: two neighbours on A, and one on B. In this way one gets many rings of three, and they hang together.

:::try linked
Finitely many things are given, at least three, and some rings of three, each through three of the things. Draw a triangle for each ring. Suppose that the triangles hang together, so that one can come from each thing to each other thing through triangles, and from one triangle to the next at a common corner. Show that every *even* shuffle of the things can be made of these rings.
+++ A hint
Add one triangle after the other. At each moment, all even shuffles of the things reached so far should be possible. First let the new triangle bring in only one new thing.
+++ Another hint
If the new triangle brings in *two* new things, it has one thing in common with those reached so far. What did we do when two shuffles had one place in common?
+++ Ours
Let $U$ be the things reached so far, at least three, and suppose that all their even shuffles can be made. At the beginning $U$ is one triangle. There is one, because the triangles join at least three things. Its even shuffles are the ring on, the ring back, and nothing.

*The new triangle has two corners in $U$ and one new thing $w$.* Let $\sigma$ be an even shuffle of $U$ and $w$. We want to make $\sigma$. If $\sigma$ leaves $w$ alone, it is an even shuffle of $U$, and we have it. If not, let $z$ be the thing in $U$ that $\sigma$ carries to the place of $w$. We bring it there ourselves. The new triangle, turned in the right sense, carries some corner $u$ in $U$ to $w$. Some even shuffle of $U$ carries $z$ to $u$, because $U$ has at least three things. Do this first and then turn the triangle. Call the two together $\tau$. It is even, and it carries $z$ to $w$, as $\sigma$ does. So $\sigma\tau^{-1}$ leaves $w$ alone and is even. It is an even shuffle of $U$, and we have it. After $\tau$ it makes $\sigma$.

*The new triangle has one corner $u$ in $U$ and two new things.* Take a ring of three in $U$ that moves $u$. It has exactly the place $u$ in common with the new ring. So the four moves give a ring of three through $u$, one other thing of $U$ and one new thing. This is the first case, and it brings in one of the two. After that the triangle itself has two corners in the larger set, and brings in the other.
:::

A ring of $k$ things is made by $k - 1$ swaps. So a turn of a ring with an odd number of beads is even, and with an even number it is odd. A shuffle that is made of even ones [is always even](R:dev.grp.permutations.sign.twenty-five-exchanges).

:::law Two rings that cross once
Two rings with $m \ge 2$ and $n \ge 2$ beads share one bead. If $m$ and $n$ are odd, then exactly the even shuffles of the $m + n - 1$ beads can be reached by turning, which is half of all. If $m$ or $n$ is even, all can be reached.
:::

:::try tworings
Finish the proof.
+++ Ours
The triangles that one gets by turning A first join two neighbours on A, any two, with one place of B. So all places of A hang together, with one of B. In the same way all places of B hang together, with one of A. All of them belong together, because the triangle of the four moves itself belongs to both kinds. By the last task all even shuffles can be reached.

If both rings are odd, nothing else can be reached. If one turn $a$ is odd and $\sigma$ is any odd shuffle, then $a^{-1}\sigma$ is even, so it can be reached, and then $a$ makes $\sigma$ of it.
:::

So a puzzle with two rings of seven has $13$ beads and more than three thousand million arrangements that can be reached, and just as many that cannot. And everything that can be reached is made of copies of the one gentle move, each with suitable turns before it and the same turns back after it.

:::answer 0
Look once more at the four moves: A on, B on, A back, B back. The turn of A was used twice, once on and once back, but the second time B had come between. In this sense one shuffle was enough. **What can be made from a single shuffle?** A first answer, however rough.
:::

# One machine
@ What if the only move that one has spares nobody?

A machine takes cards into $n$ numbered slots. When one presses the button, it shuffles them, always in exactly the same way. It can also run backwards. There is a second thing that one may do: *take the numbers off the slots and put them on in another order*. Then the machine does the same to the numbers as before, and so it may do something else to the cards.

This is all. We cannot repair the machine, and there is no other. What can it be brought to do? (Until the part "Without end", our shuffles are always shuffles of finitely many things.)

Let $x$ be the shuffle of the machine, and let $h(i)$ be the new number on the slot that was number $i$. The card in this slot now lies under the number $h(i)$. The machine carries it to the number $x(h(i))$, and this stands on the old slot $h^{-1}(x(h(i)))$. So under the new numbers the machine does $h^{-1}xh$. In short, *the same shuffle under other names*. Whatever ring goes through the slots $1, 5, 2$ now goes through those three slots that have these numbers now. So [the lengths of the rings never change](R:dev.grp.permutations.conjugacy-is-cycle-type.other-names). If the machine moves all cards, it moves all cards under every numbering.

To be strict with ourselves, we allow only even renumberings. Each time the machine runs, on or back, under some even renumbering, we call it a *use*.

:::piece machine
:::

*Choose three slots. Their numbers are passed round. The machine runs once with the old numbers, and then backwards with the new ones.* How many cards are moved after these two uses? Take what is left as the new shuffle, and go on, until only three are moved.

Let us do one case by hand. The machine makes six swaps with twelve cards,
$$1 \leftrightarrow 2,\quad 3 \leftrightarrow 4,\quad 5 \leftrightarrow 6,\quad 7 \leftrightarrow 8,\quad 9 \leftrightarrow 10,\quad 11 \leftrightarrow 12 .$$
Now the numbers $1, 2, 3$ are passed round, so that the old $1$ stands where $3$ was, the old $2$ where $1$ was and the old $3$ where $2$ was. The machine swaps the cards under the labels $1$ and $2$, as always, and these now lie in the slots $3$ and $1$. So it makes the swaps
$$3 \leftrightarrow 1,\quad 2 \leftrightarrow 4,\quad 5 \leftrightarrow 6,\quad 7 \leftrightarrow 8,\quad 9 \leftrightarrow 10,\quad 11 \leftrightarrow 12 .$$
Backwards it is the same. The last four swaps are undone. The card in slot $1$ goes to $2$ and then to $4$. The card in $4$ goes to $3$ and then to $1$. The card in $2$ goes to $1$ and then to $3$, and the card in $3$ goes to $4$ and then to $2$. What is left is $1 \leftrightarrow 4$ and $2 \leftrightarrow 3$. Twelve cards were moved, and now it is four.

:::try few
Is this luck? Let any machine work on a million cards and move all of them. Three numbers are passed round. How many cards can be moved at most after the two uses?
+++ A hint
A card that is still moved has noticed that the numbers have changed. Which cards can notice it?
+++ Another hint
Let $h$ be the passing round, a ring of three. The two uses are $(h^{-1}x^{-1}h)\,x$. Put the brackets in another place.
+++ Ours
$$(h^{-1}x^{-1}h)\,x = h^{-1}\,(x^{-1}hx) .$$
On the left stand two uses of the machine. On the right stands $h$ backwards, a ring of three, and before it $x^{-1}hx$, which is the ring of three $h$ under other names. Two rings of three touch at most six cards. So at most six are moved, of the million.

Six can happen. Let the machine swap the cards in pairs, and pass round the numbers of three slots from three different pairs. Then the two rings of three have nothing in common, and all six cards are moved.
:::

And without any bracket it is $h^{-1}x^{-1}hx$, the four moves of $x$ and $h$. The brackets change nothing, and they let us see the same thing from two sides. From the one side it is made by the machine alone. From the other side it is small.

## With two who look on

The perfect riffle is the shuffle that magicians practise for years. The pack is cut into two equal halves, and the cards fall alternately from one and from the other. If the top card and the bottom card stay where they are, it is called the outer riffle. It moves $50$ of the $52$ cards.

:::try onlookers
The machine makes the outer riffle. Choose three slots so that after two uses exactly three cards have moved.
+++ A hint
Which condition on the common places have we already proved sufficient for exactly three to move?
+++ Ours
It is sufficient that $x$ and $h$ have a single place in common. So let $h$ pass round the numbers of the top slot, the bottom slot and any third slot $p$. Of these three only $p$ is moved by the riffle. By the law on one place in common, the two uses leave a ring of three.
:::

So two uses are enough whenever the machine moves something and leaves two slots in peace.

:::law Two who look on
Let a shuffle move something, and let there be two places that it does not move. Then two uses, one on and one back, make a ring of three.
:::

## When nobody looks on

There is another perfect riffle, the inner one, in which the top card goes to the second place. With $52$ cards it moves all of them, in one single ring. Nobody looks on.

:::try five
Let $x$ be a shuffle of at least four things, and let $x$ carry something from the place $a$ to the place $b$, with $b \ne a$. Take a third place $c$, and let $h$ be the ring from $a$ to $b$ to $c$. Show that the four moves $w = h^{-1}x^{-1}hx$ move at most *five* things. Find a way to choose $c$ for which $w$ is certainly not nothing.
+++ A hint
$x^{-1}hx$ is a ring of three. Through which places does it go?
+++ Another hint
If $w$ is nothing, then $xh = hx$. Where do the two sides send the thing at $a$?
+++ Ours
If $x$ carries $s$ to $t$, then $x^{-1}hx$ carries $s$ to $x^{-1}(h(t))$, the place that $x$ carries to $h(t)$. So it is a ring of three through the places that $x$ carries to $a$, $b$ and $c$. The one that is carried to $b$ is $a$ itself. So the two rings have at least the place $a$ in common, and together they touch at most five places.

If $w$ were nothing, then $xh = hx$. The left side takes the thing at $a$ to $b$, and from there to the place $x(b)$. The right side takes it to $b$, and from there to $c$. So choose $c$ different from $x(b)$, and also from $a$ and $b$. As there are at least four places, there is such a $c$.
:::

Now we are nearly there. Let there be seven things or more, and let $x$ move at least one of them. Two uses give a shuffle $w$ that moves something and moves at most five. So at least two look on, and two uses of $w$ make a ring of three. That is four uses of the machine. For five and six things one has to look more closely, because it can happen that nobody or only one looks on.

:::try small
Let there be five or six things, and let $w$ be the four moves from the last task. Which rings can $w$ have, if fewer than two look on? Find in each case a ring $h$ such that the four moves of $w$ and $h$ are a ring of three.
+++ A hint
$w$ is made of two rings of three, so it is even. It moves at most five things.
+++ Another hint
There are two cases, a ring of five and two swaps. For two swaps among five things use the fifth one.
+++ Ours
An even shuffle that moves four or five things is a ring of five, or consists of two swaps. (A ring of four is odd, and so is a ring of three with a swap.) Two swaps among six things have two who look on. So two cases are left.

*A ring of five*, $1 \to 2 \to 3 \to 4 \to 5 \to 1$. Take $h$: $1 \to 2 \to 3 \to 1$. Follow the five things through the four moves. $1$ and $4$ come home, and $2 \to 5 \to 3 \to 2$.

*Two swaps among five things*, $1 \leftrightarrow 2$ and $3 \leftrightarrow 4$. Take $h$: $1 \to 2 \to 5 \to 1$. The things $3$ and $4$ come home, because $h$ does not touch them. For the others the result is $1 \to 2 \to 5 \to 1$, that is, $h$ itself.

Both cases do occur. Let the machine make the two swaps $1 \leftrightarrow 2$ and $3 \leftrightarrow 4$ among five things, and pass round $1 \to 2 \to 3 \to 1$. Then the two swaps $1 \leftrightarrow 4$ and $2 \leftrightarrow 3$ are left. Let it make the ring $1 \to 2 \to 3 \to 4 \to 5 \to 1$, among five things or six, and pass round $1 \to 2 \to 4 \to 1$. Then the ring $1 \to 3 \to 5 \to 4 \to 2 \to 1$ is left.
:::

And with one ring of three one has all of them.

:::try renumber
Let there be at least five things. Show that every ring of three can be made from one ring of three by an *even* renumbering. Conclude that every even shuffle can be made.
+++ Ours
Let the machine make the ring $(a\,b\,c)$, and let $(u\,v\,w)$ be the ring that we want. Put the numbers $a, b, c$ on the slots $u, v, w$, in this order, and the other numbers on the other slots in any way. Under these numbers the machine makes the ring $(u\,v\,w)$. If the renumbering is odd, swap the numbers on two slots other than $u, v, w$. The ring does not notice this, and the renumbering is even now. (Here two who look on are needed once more, so five things in all.)

So all rings of three can be made. Their triangles hang together, so all even shuffles can be made of them, by the task on triangles.
:::

:::law One shuffle makes all the others
Let there be finitely many things, at least five, and let $x$ be a shuffle that moves at least one of them. Then every even shuffle can be made by uses of $x$. If $x$ is odd, every shuffle can.
:::

For the last sentence, let $\sigma$ be odd. Then $x^{-1}\sigma$ is even, so it can be made, and one more use of $x$ gives $\sigma$.

Any shuffle at all, however it was chosen! It may swap two cards, or push all of them on by one place, or be made by a child on the floor. If it is not nothing, then under changing names it makes every even shuffle. If it is even itself, it makes nothing else. If it is odd, it makes all.

Those who know groups will read the law like this. The even shuffles of $n$ things form a group $A_n$. A *normal subgroup* of $A_n$ is a part that contains "nothing", and is closed under composition, under going back, and under renaming by the members of $A_n$. So it contains with one $x$ all uses of $x$. *For $n \ge 5$ the group $A_n$ has no normal subgroup except itself and the one that contains nothing but "nothing".* One says that it is [simple](A:grp.permutations.an-simple). It is a strange word for something in which everything hangs together with everything.

:::read R:dev.grp.renaming.three-cycle.hundred-cards | What can be made of a single permutation?
The same theorem with a hundred cards on a table, and two other ways to prove it side by side.
:::

:::answer 1
The machine moved everything, and you have made it move three things, and then make every even shuffle. **What can be made from a single shuffle?** What would you say now? Where does the gentleness come from?
:::

# Two uses
@ How often must the machine run?

The proof makes a ring of three from four uses, and then every even shuffle from rings of three. For a pack of cards that is a long way. To move all $52$ cards one needs at least $18$ rings of three, since each moves only three. So one would need some seventy uses, or more. Is there a shorter way?

It depends on the machine. Suppose that it only passes round three cards. Then $u$ uses move at most $3u$ cards, and whoever wants to move all $52$ cannot do with fewer than $18$.

:::try slow
Suppose that a machine moves $k \ge 1$ cards of $n$. Show that some even shuffle needs at least $\frac nk$ uses, if $n \ge 5$. Is this bound of any use for the inner riffle, which moves all cards?
+++ Ours
There is an even shuffle that moves all $n$ things: the ring of all if $n$ is odd, and for even $n$ a ring of two and another ring of $n - 2$. After $u$ uses at most $uk$ things have been touched. So $uk \ge n$. For $k = n$ this says only that at least one use is needed.
:::

For the inner riffle nothing speaks against a very short way. And there is one.

:::law Two full rings
Let $n \ge 1$. Every even shuffle of $n$ things is made of two shuffles, one after the other, each of which is a single ring through all $n$ things.
:::

So every even order of the pack can be made by passing all cards round in a ring, and then passing them round in another ring. Try to find the rings yourself first.

:::piece full
:::

*Press the seven things one after the other, to lay a ring through all of them.* The shuffle is done first, and then your ring. The goal is that both together are again a single ring through all.

:::try goal
Suppose that you have found such a ring. Why does this prove the law for the shuffle that is shown?
+++ Ours
Let $\pi$ be the shuffle and $c$ the ring. If $c\pi$ is a full ring $d$, then $\pi = c^{-1}d$. And $c$ backwards is a full ring as well.
:::

So the question is: given an even $\pi$, find a full ring $c$ such that $c\pi$ is a full ring too. We build it step by step. For this we need a third sentence about shuffles that have one place in common.

:::try join
Two rings have exactly one place in common. Do one after the other, once each. Show that the result is *one* ring through all places of both. (Try it with the beads: A on, B on.) What if one of the two rings consists of a single thing?
+++ Ours
Let the first ring go from $p$ to $a_1, a_2, \dots, a_k$ and back to $p$, and the second from $p$ to $b_1, \dots, b_l$ and back to $p$. Do the first and then the second. A thing at $p$ goes to $a_1$ and is not touched by the second ring. From $a_1$ one goes to $a_2$, and so on to $a_k$. The thing at $a_k$ is brought to $p$ by the first ring, and taken on to $b_1$ by the second. From $b_1$ one goes to $b_2$, and so on, and the thing at $b_l$ goes to $p$. So it is the ring $p, a_1, \dots, a_k, b_1, \dots, b_l$.

A thing that stays is a ring of one. Then $k$ or $l$ is $0$, and what we said is still true.
:::

:::try attempt
Suppose that $\pi$ takes $p$ to $q$ and $q$ to $r$, three different things. Let $s$ be the ring $p \to q \to r \to p$. Take it away from $\pi$: let $\pi' = s^{-1}\pi$. What does $\pi'$ do with $p$ and $q$? Suppose now that for fewer things the law is known. What does it give, and why is this not yet what we want?
+++ Ours
$\pi$ takes $p$ to $q$, and $s^{-1}$ takes it back to $p$. In the same way $q$ goes to $r$ and back to $q$. So $\pi'$ leaves $p$ and $q$ alone. It is even, since $\pi$ and $s$ are. So it is an even shuffle of the $n - 2$ things other than $p$ and $q$, and by the law there is a full ring $c'$ of these things such that $c'\pi'$ is a full ring of them.

If one takes this $c'$ for $\pi$, two things are wrong. $c'$ does not go through $p$ and $q$. And since $c'\pi = c's\pi'$, the ring $s$ stands between $c'$ and $\pi'$.
:::

The first fault can be mended. The rings $c'$ and $s$ have only $r$ in common. So $c = c's$ is a full ring of all $n$ things. With it
$$c\pi = c's\,s\,\pi' .$$
The second fault is still there: $ss$ stands in the middle, and $c'$ and $\pi'$ do not come together.

:::try between
Give the things other names, so that $\pi'$ and $c'$ come to stand side by side. Show that $c\pi$ is a full ring.
+++ A hint
Renaming does not change the lengths of the rings. What is $\pi'(c's\,s\,\pi')\pi'^{-1}$?
+++ Ours
It is $(\pi'c')(ss)$. So $c\pi$ has rings of the same lengths as this.

What is $\pi'c'$? It is $\pi'(c'\pi')\pi'^{-1}$, that is $c'\pi'$ under other names. So it is a full ring of the $n - 2$ things. And $ss$ is $s$ backwards, a ring through $p$, $q$ and $r$. The two rings have only $r$ in common. So together they are one ring through all $n$ things.
:::

:::try swaps
What is left if $\pi$ never takes $p$ to $q$ and $q$ to a third thing? Finish the proof of the law.
+++ A hint
Then $\pi$ consists of swaps, an even number of them, or it is nothing. Take two swaps $a \leftrightarrow b$, $c \leftrightarrow d$ away together, as $s$.
+++ Another hint
Now $s$ is not a ring. In the formula for $c$ take a ring $t$ through the four things, such that $ts$ is a ring through the four things as well.
+++ Ours
If $\pi$ is nothing, any full ring will do. This also settles $n = 1$ and $n = 2$, where the law begins.

If not, there are at least two swaps, $a \leftrightarrow b$ and $c \leftrightarrow d$. Let $s$ consist of these two, and let $\pi = s\pi'$. Then $\pi'$ leaves all four alone. Take a full ring $c'$ of the $n - 3$ things other than $b$, $c$, $d$, such that $c'\pi'$ is a full ring of them. Let $t$ be the ring $a \to c \to b \to d \to a$. It has only $a$ in common with $c'$, so $c't$ is a full ring. As before, $c't\,s\,\pi'$ is under other names $(\pi'c')(ts)$. And $ts$ is the ring $a \to d \to b \to c \to a$, as one sees by following the four things. It has only $a$ in common with the full ring $\pi'c'$. So the result is a full ring.
:::

The proof is also a recipe. Whoever follows it finds the two rings for any even shuffle by hand.

## The magician's machine

The inner riffle of $52$ cards is a single ring. (Number the places from $1$ to $52$. Then the card at $i$ goes to $2i$, taken modulo $53$. One has to double $52$ times before $1$ comes back.) So it is a full ring, and every other full ring is the same shuffle under other names. Is the renumbering even? If it is odd, first let the numbers follow the riffle itself once. This changes nothing in the riffle, and a ring of $52$ is odd. So the renumbering has become even.

*Whatever even order of the pack one wishes, two uses of the inner riffle are enough.* One may even demand that the machine runs once on and once back. For a full ring backwards is a full ring.

:::law One difference
Let $\pi$ be an even shuffle of $n \ge 1$ things. Then there are two shuffles $g$ and $h$ with $\pi = h^{-1}g^{-1}hg$. For $g$ one can take a ring through all things. The proof chooses $h$ among all shuffles. It need not be even.
:::

:::try difference
Prove it from the law on two full rings.
+++ Ours
Let $\pi = cd$ with full rings $c$ and $d$: first $d$, then $c$. The ring $c^{-1}$ is full, too, so it is $d$ under other names. There is an $h$ with $c^{-1} = h^{-1}dh$, that is, $c = h^{-1}d^{-1}h$. So $\pi = h^{-1}d^{-1}hd$. Take $g = d$.
:::

So the four moves, which looked like nothing, are already everything that is even.

But all this needed new names. Without them the machine only repeats itself. *What if the numbers are painted on the slots?* Then, as soon as there are four slots, one machine is not enough for all even shuffles. For what comes from one machine always commutes, and the rings $1 \to 2 \to 3 \to 1$ and $1 \to 2 \to 4 \to 1$ do not. A second machine is needed, and everything depends on which two one has.

# Two at random
@ How likely is it that two shuffles make everything?

So far the numbers on the slots could be changed at will. Take this freedom away. There are two machines now, with two shuffles $x$ and $y$, and the slots keep their numbers for ever. One may only press the two buttons, on and back, in any order.

:::piece random
:::

*Let chance choose the two shuffles, many times, and look at what they make together.* For three or four things it is a matter of luck. When a pair makes less than everything even, one can look at it and ask why. For ten or twelve something becomes visible.

With ten or twelve things the two make *everything*, or everything that is even, in about nine cases of ten. Look at the pairs that make less. There is often the same reason.

:::try bothstay
What is the simplest way in which two shuffles of at least three things can fail to make all even shuffles? On average, how many places are left alone by *both* of two random shuffles of $n$ things? Show that the chance that there is such a place lies between $\frac1n - \frac1{2n(n-1)}$ and $\frac1n$, for $n \ge 2$.
+++ A hint
A given place is left alone by a random shuffle with the chance $\frac1n$. The two shuffles are chosen independently.
+++ Another hint
For the lower bound use the pairs of places. If $k \ge 1$ places are left alone by both, then $k - \binom k2 \le 1$.
+++ Ours
If a place is left alone by both, nothing that they make moves it. But for $n \ge 3$ there is a ring of three that does.

A random shuffle sends the thing at a given place to each of the $n$ places with the same chance. So it leaves the place alone with the chance $\frac1n$, and both shuffles do so with the chance $\frac1{n^2}$. There are $n$ places, so on average $\frac1n$ places are left alone by both. The chance that there is at least one is at most this average.

A given *pair* of places is left alone by a random shuffle with the chance $\frac1{n(n-1)}$, and by both with the square of it. So the average number of pairs is $\frac{n(n-1)}2 \cdot \frac1{n^2(n-1)^2} = \frac1{2n(n-1)}$. Now $k - \binom k2$ is $0$ for $k = 0$, $1$ for $k = 1$ and $k = 2$, and at most $0$ for larger $k$. So it is at most $1$, and it is $0$ if there is no such place. So the chance of at least one is at least the average of $k - \binom k2$, and this is $\frac1n - \frac1{2n(n-1)}$.
:::

John Dixon proved in 1969 that the chance that two random shuffles of $n$ things make all shuffles, or all even ones, tends to $1$. He supposed that it is $1 - \frac1n$ up to something much smaller. This would mean that a place left alone by both is, in the long run, nearly the only danger. László Babai confirmed it in 1989, [as one can read here](https://arxiv.org/abs/1611.02501).

The proofs are long. But we already know what would help: something small. Where could it come from?

## Repeating

Here nobody helps us with new names. How does one get a ring of three out of two shuffles that move everything? With some pairs one cannot get it at all. With others the four moves help. And sometimes there is a still simpler way: *press the same button again and again.*

:::try repeat
A shuffle of $19$ things has rings of the lengths $3$, $4$, $5$ and $7$. How often must it be done at least, so that only three things are moved?
+++ A hint
After how many times is a ring of four back? And one of five?
+++ Ours
A ring of length $l$ is back after $l$, $2l$, $3l, \dots$ times. The number $4 \cdot 5 \cdot 7 = 140$ belongs to all three of these rows. And $140$ leaves the remainder $2$ when it is divided by $3$. So after $140$ times the rings of $4$, $5$ and $7$ are at rest, and the ring of three has gone two steps, which is one step back.

It cannot be done sooner. Every repetition of a ring of $4$, $5$ or $7$ that is not nothing moves all things of this ring, and these are more than three. So if only three things are moved, these three rings are at rest. So the number of times is divisible by $4$, $5$ and $7$, that is, by $140$.
:::

So whenever a shuffle of finitely many things has *one* ring of three and no other length is divisible by three, it hides a gentle move. The two rings of beads cancelled in space. Here the large moves cancel in time.

:::try carry
Let some shuffles be given, and let $G$ be all that can be made of them. Suppose that a ring of three is in $G$, and that for any two pairs of things $\{a, b\}$ and $\{c, d\}$ something in $G$ carries the first pair to the second, in some order. Show that $G$ contains all even shuffles.
+++ A hint
Call two things *friends* if some ring of three in $G$ goes through both.
+++ Ours
If $g$ is in $G$ and $t$ is a ring of three in $G$, then $gtg^{-1}$ is in $G$, and it is the ring of three through the places to which $g$ carries those of $t$. So $g$ carries friends to friends. There is one pair of friends at least, because there is a ring of three. By the assumption this pair can be carried to every other pair. So any two things are friends. So the triangles of the rings of three hang together, and all even shuffles can be made of them.
:::

Much less is enough. Camille Jordan showed that two weaker things are enough beside the ring of three: each thing can be carried to each other thing, and [$G$ respects no division of the things into equal blocks](A:grp.permutation-groups.jordan), except the two that say nothing, into single things and into one block. For this one has to look at what it means to respect a division, and there the magicians wait for us.

## Two riffles that are not free

Take a machine for the outer riffle and one for the inner riffle, with $52$ cards. Both shuffles move nearly everything, and they look as different as two shuffles of a pack can. Do they make everything together?

:::piece riffles
:::

*Twelve cards are enough to see it.* Riffle in both ways, as often as you like, and look at the arcs.

:::try partners
Number the places from $0$ at the top to $51$ at the bottom. The outer riffle carries the card at $i$ to $2i$, taken modulo $51$, and leaves $51$ alone. The inner riffle carries $i$ to $2i + 1$, taken modulo $53$. Call the places $i$ and $51 - i$ *partners*, the top and the bottom, the second and the last but one, and so on. Show that both riffles carry partners to partners. What follows?
+++ Ours
*Outer.* For the partners $0$ and $51$ it is clear. For $1 \le i \le 50$, the card at $51 - i$ goes to $102 - 2i$, which is $-2i$ modulo $51$. The partner of the place of $2i$ is $51 - 2i$, which is the same modulo $51$, and neither is $0$ modulo $51$, because $51$ is odd and does not divide $2i$ for $1 \le i \le 50$.

*Inner.* The card at $51 - i$ goes to $2(51 - i) + 1 = 103 - 2i$ modulo $53$, and the card at $i$ to $2i + 1$ modulo $53$. The sum of the two new places leaves the same remainder as $104$ when it is divided by $53$, and this is $51$. The places lie between $0$ and $51$ and are different, so their sum lies between $1$ and $101$. So it is $51$, and they are partners.

So whatever one makes of the two riffles carries partners to partners. If one swaps the top card with the second one and nothing else, the top card gets a new partner. So this can never be made. And if a card is moved, its partner is moved, too. So an even number of cards is moved, and a ring of three can never be made either.
:::

One can bring $26$ pairs of partners into any order in $26!$ ways, and turn each pair over or not in $2^{26}$ ways. So there are $2^{26} \cdot 26!$ shuffles that respect the partners. For $52$ cards the two riffles do make all of them, as Persi Diaconis, Ronald Graham and William Kantor showed in 1983 ([told here](https://arxiv.org/abs/2304.01037)). This is a number with $35$ digits. All arrangements of the pack are a number with $68$ digits.

How strange this is, if one compares it with the machine whose numbers could be changed. There a single riffle made every even order, in two uses. Here two riffles are prisoners for ever. *Changing the names is not a small thing that one allows on the side.* Let there be at least five things and a shuffle that moves something. A pattern that this shuffle respects under all even new names is respected by every even shuffle.

# Sixty degrees
@ What if one measures how far things move, and not how many?

The four moves have nothing to do with cards. They can be done with any two things that can be done and undone. What is left over is small if the two have little in common. But on the surface of a ball that is turned no place stays in peace, except the two ends of the axis. Is there another way to be small?

:::piece ball
:::

*A ball is turned about one axis by $\alpha$ and about another by $\beta$.* We do the four moves. What is left is again a turn of the ball, with some angle. Then the second turn is replaced by what is left, and the four moves are done again, and again.

Two turns by $25°$ about axes at a right angle leave a turn by $10.7°$. The next one is by $4.5°$, then $2.0°$, and so on. But take two axes through corners of the icosahedron and turn by $72°$ about each. What is left is again a turn by $72°$, and so on for ever, as we shall see.

:::try border
Look for the border. Keep the first turn fixed and change the second one and the axes. For which first turns is what is left *always* smaller than the second turn, whatever the second turn is, if only it is not nothing?
+++ A hint
The second turn may be very small. Take $5°$, and axes at a right angle. When is what is left larger than $5°$?
+++ Ours
For all first turns up to $60°$. We shall prove it. Each time less is left then. If the first turn is nothing, nothing is left at once. If it is not, nothing is left after one step if the axes agree, and after two steps if the second turn is a half turn about an axis at a right angle to the first. Otherwise there is always something left. Above $60°$ the angle need not become smaller: a small enough second turn about an axis at a right angle to the first leaves more than itself.
:::

To prove it one has to know how large the turn is that is left.

:::try fourangle
Let $g$ be the turn by $\alpha$ and $h$ the turn by $\beta$, both at most $180°$, and let $\varphi$ be the angle between their axes. Show that the four moves leave a turn by $\omega$, where
$$\sin\frac\omega4 = \sin\frac\alpha2\,\sin\frac\beta2\,\sin\varphi .$$
Take $\omega$ from this formula between $0°$ and $360°$. (If it is more than $180°$, one may turn by $360° - \omega$ in the other sense.)
+++ A hint
As with the machine: $(h^{-1}g^{-1}h)\,g$ is a turn by $\alpha$ and then a turn by $-\alpha$ about another axis. How far is this axis from the first one?
+++ Another hint
A turn by $\alpha$ about the axis with the direction $u$ of length $1$ has the matrix $\cos\alpha\,1 + \sin\alpha\,[u] + (1 - \cos\alpha)\,uu^T$, where $[u]v = u \times v$. The sum of the entries on the diagonal of a turn by $\omega$ is $1 + 2\cos\omega$. Which products of two of the three parts have a diagonal with a sum that is not $0$?
+++ Ours
Let $u$ be the direction of the axis of $g$. Then $h^{-1}g^{-1}h$ is the turn by $-\alpha$ about $u' = h^{-1}u$. The point $u$ has the distance $\sin\varphi$ from the axis of $h$. So $|u' - u| = 2\sin\varphi\sin\frac\beta2$. If $\psi$ is the angle between $u$ and $u'$, then $|u' - u| = 2\sin\frac\psi2$, so $\sin\frac\psi2 = \sin\varphi\sin\frac\beta2$.

Now multiply the two matrices and add up the diagonal. With $c = \cos\alpha$ and $t = u \cdot u' = \cos\psi$ the products of the parts give $3c^2$, twice $c(1 - c)$, then $(1 - c)^2t^2$, and from the two middle parts $\sin^2\alpha \cdot 2t$. The others give $0$. So
$$1 + 2\cos\omega = 3c^2 + 2c(1 - c) + 2(1 - c^2)\,t + (1 - c)^2\,t^2 .$$
Put $A = \sin^2\frac\alpha2$ and $B = \sin^2\frac\psi2$, so $c = 1 - 2A$ and $t = 1 - 2B$. Then the right side becomes $3 - 16AB + 16A^2B^2$, and with $X = AB$
$$\cos\omega = 1 - 8X + 8X^2 .$$
But $1 - 8\sin^2\theta + 8\sin^4\theta = \cos4\theta$. So $\omega = 4\theta$ with $\sin^2\theta = AB$, and this is the formula.
:::

It says at once what the four moves need. If one of the turns is small, or if the axes are nearly the same, little is left. And now $60°$ comes in, because $\sin 30° = \frac12$.

:::try sixty
Let $0° < \alpha \le 60°$ and $0° < \beta \le 180°$. Show that $\omega < \beta$. Then let $g$ and $h$ belong to a *finite* group of turns of the ball. What must happen if one takes the four moves of $g$ with what is left, again and again?
+++ A hint
$\sin\frac\beta2 = 2\sin\frac\beta4\cos\frac\beta4$.
+++ Another hint
In a finite group there are only finitely many angles. So at some step nothing is left. Go back from there, step by step. If $k^{-1}g^{-1}kg$ is a turn about the axis of $g$, or nothing, what does $k$ do with this axis?
+++ Ours
We have
$$\sin\frac\omega4 \le \frac12\sin\frac\beta2 = \sin\frac\beta4\cos\frac\beta4 < \sin\frac\beta4 ,$$
and both quarters are at most $90°$. So $\omega < \beta$.

Let $h_0 = h$, and let $h_{i+1}$ be what the four moves of $g$ and $h_i$ leave. Everything stays in the group, and the angles become smaller at each step, as long as they are not $0$. There are only finitely many angles in the group. So some $h_m$ is nothing.

Now go back. Let $h_{i+1}$ be nothing or a turn about the axis of $g$. Then $h_i^{-1}g^{-1}h_i = h_{i+1}g^{-1}$ is also a turn about the axis of $g$, or nothing. It is not nothing, because $g$ is not. So $h_i^{-1}$ carries the axis of $g$ to itself, and so does $h_i$. If it does not turn the axis upside down, it is itself a turn about this axis, or nothing, and one can go on. If it does, it is a turn by $180°$. As the angles become smaller at each step, this can only be $h_0$, and there we are at the end. So $h$ carries the axis of $g$ to itself.

The way back did not use that the group is finite, only that some $h_m$ is nothing. So we also know when this happens at all: if $h$ is a turn about the axis of $g$, or a half turn about an axis at a right angle to it. In the second case $h_1 = g^2$, and $h_2$ is nothing.

And above $60°$? Let the axes be at a right angle. Then
$$\frac{\sin\frac\omega4}{\sin\frac\beta4} = 2\sin\frac\alpha2\cos\frac\beta4 .$$
If $\beta$ becomes small, this tends to $2\sin\frac\alpha2$, which is larger than $1$ for $60° < \alpha \le 180°$. So for small $\beta > 0$ it is larger than $1$, and $\omega$ is still below $180°$. Then what is left is a turn by $\omega > \beta$.
:::

A turn that is back for the first time after $m$ repetitions is a turn by a multiple of $\frac{360°}m$, and one of its powers is the turn by exactly $\frac{360°}m$. For $m \ge 6$ this is at most $60°$.

:::law Sixty degrees
Let a finite group of turns of a ball contain a turn that is back for the first time after $6$ or more repetitions. Then every turn of the group carries the axis of this turn to itself, perhaps upside down.
:::

So such a group is that of a pyramid or of a prism. For take the turns of the group that do not turn the axis upside down. They are turns about it, and the turn that we began with is one of them. So there is a smallest angle above $0°$ among them. Divide any other angle by it. The remainder is again the angle of such a turn and smaller than the smallest, so it is $0°$. So all of them are repetitions of the smallest one. These are the turns of a regular pyramid. If some turn $k$ of the group turns the axis upside down, it is a half turn about an axis at a right angle, and every other one that does so is $k$ after a turn about the axis. These are the turns of a regular prism. *Every other finite group of turns has only turns that are back after at most five repetitions.* And five does occur, in the icosahedron. Its turns by $72°$ are large enough that what is left over need not die away.

:::try never
Let $g$ and $h$ be turns by $72°$ about two different axes through corners of a regular icosahedron. The cosine of the acute angle between two such axes is always $\frac1{\sqrt5}$. (One can take the corners $(0, \pm1, \pm t)$, $(\pm1, \pm t, 0)$ and $(\pm t, 0, \pm1)$ with $t = \frac{1 + \sqrt5}2$. For two of them that are neither equal nor opposite the scalar product is $\pm t$, and each has the square of the length $1 + t^2 = \sqrt5\,t$.) Show that the four moves leave a turn by $72°$ about a third axis of this kind. Why does this go on for ever? You may use that $2\sin^2 36° = \sqrt5\,\sin 18°$.
+++ A hint
What is left belongs to the turns of the icosahedron. Which of these are turns by $72°$?
+++ Ours
The sine of the angle between the axes is $\sqrt{1 - \frac15} = \frac2{\sqrt5}$. So $\sin\frac\omega4 = \sin^2 36° \cdot \frac2{\sqrt5} = \sin 18°$, and $\omega = 72°$. (The other solution between $0°$ and $360°$ does not exist, since $\frac\omega4$ is at most $90°$.)

What is left is a turn that carries the icosahedron to itself. Among these the turns by $72°$ are those about axes through corners. For five such turns bring everything back, and five is prime. So each of the twelve corners either stays or belongs to a ring of five corners. The corners in the rings are $0$, $5$ or $10$ in number, so at least two corners stay, and they lie on the axis. If its axis were that of $g$, then $h$ would carry this axis to itself, as we saw in the last task. But a turn by $72°$ carries only its own axis to itself. If its axis were that of $h$, then in the same way $g$ would carry the axis of $h$ to itself, and this is not so either.

So we have again two turns by $72°$ about two different axes through corners, $g$ and what is left, and the same can be said of them.
:::

And beyond our space? There are turns of four, of five, of a hundred dimensions, and there one axis and one angle no longer say what a turn is.

# Room for the shuffles
@ What does a finite group of turns look like in many dimensions?

From now on let $d \ge 1$. In $\mathbb R^d$ one axis and one angle are in general not enough to describe a turn. But one can still say how large it is. Let $g$ be a linear map of $\mathbb R^d$ that does not change lengths. Its *size* $|g - 1|$ is the greatest distance $|gv - v|$ by which $g$ moves a vector $v$ of length $1$. For a turn of the ball by the angle $\theta \le 180°$ it is $2\sin\frac\theta2$.

:::law Small times small
Let $g$ and $h$ be linear maps of $\mathbb R^d$ that do not change lengths. Then
$$|h^{-1}g^{-1}hg - 1| \le 2\,|g - 1|\,|h - 1| .$$
:::

:::try twosmall
Prove it. How do $hg$ and $gh$ differ?
+++ A hint
$g$ and $h$ do not change lengths. So one may multiply by $gh$ from the left, and the size does not change.
+++ Another hint
Write $g = 1 + a$ and $h = 1 + b$, and multiply out $hg - gh$.
+++ Ours
For a linear map $T$ let $|T|$ be the greatest length of $Tv$ for vectors $v$ of length $1$. So the size of $g$ is $|T|$ for $T = g - 1$. The map $gh$ does not change lengths. So $h^{-1}g^{-1}hg - 1 = (gh)^{-1}(hg - gh)$ makes of each $v$ a vector that is exactly as long as $(hg - gh)v$. With $a = g - 1$ and $b = h - 1$ one gets
$$hg - gh = (1 + b)(1 + a) - (1 + a)(1 + b) = ba - ab .$$
For a vector $v$ of length $1$ we have $|bav| \le |b|\,|av| \le |b|\,|a|$, and in the same way $|abv| \le |a|\,|b|$. Together this is at most $2|a||b|$.
:::

With cards it was the same, if one looks at it in the right way. Small means there that few things are moved.

:::try overlap
Let $a$ and $b$ be shuffles, and let $M$ be the set of the places whose things are moved by $a$ and also by $b$. Show that the four moves of $a$ and $b$ move at most three times as many things as $M$ has.
+++ A hint
Show: a thing that lies neither in $M$, nor is brought to $M$ by $a$, nor is brought to $M$ by $b$, comes home.
+++ Ours
Let a thing lie at $p$, where $p$ is not in $M$, $a(p)$ is not in $M$ and $b(p)$ is not in $M$.

*If $a$ moves $p$*, then $b$ does not, because $p$ is not in $M$. The first move brings the thing to $a(p)$, and this place is moved by $a$ as well. As it is not in $M$, the second move leaves the thing alone. The third brings it back to $p$, and the fourth leaves it there.

*If $a$ does not move $p$*, the first move does nothing. If $b$ does not move $p$ either, the thing never moves. If $b$ moves $p$, the thing goes to $b(p)$. This is not in $M$ and is moved by $b$, so it is not moved by $a$. So the third move does nothing, and the fourth brings the thing home.

So all things that do not come home lie in $M$, or $a$ brings them to $M$, or $b$ brings them to $M$. These are three sets with as many elements as $M$. If $M$ has one element, this says at most three, and the law on one place in common says exactly three.
:::

Let $a$ move a small part of $n$ things and $b$ another small part. Leave $a$ as it is, and give $b$ new names by chance, all renumberings with the same chance. Then the part that both move is on average the *product* of the two parts. So here, too, small times small is left.

## Finitely many turns

Among the shuffles of three or more things the gentlest that are not nothing move two things, and the next three, and one is glad to have them. But a size can become smaller and smaller without end. *If a collection of turns is finite, it cannot allow this.* If two small members did not commute, the four moves would make smaller and smaller ones, all of them in the collection, if it is a group. This cannot go on. We shall see that for the small ones nothing at all may be left over.

:::law Small turns commute
Let $G$ be a finite group of linear maps of $\mathbb R^d$ that do not change lengths. If $g$ and $h$ are in $G$ and $|g - 1| < \frac12$ and $|h - 1| < \frac12$, then $gh = hg$.
:::

:::try commute
Prove it as far as this: if there are two such maps that do not commute, then there are two for which $g$ commutes with $w = h^{-1}g^{-1}hg$ although it does not commute with $h$.
+++ A hint
Keep $g$, and choose the $h$ that is as small as possible.
+++ Ours
Suppose that some $g$ and $h$ in $G$ with sizes below $\frac12$ do not commute. Keep $g$. Among the finitely many $h$ in $G$ of size below $\frac12$ that do not commute with $g$, take one of the smallest size. It is not $0$, because $1$ commutes with $g$. By the law on small times small,
$$|w - 1| \le 2\,|g - 1|\,|h - 1| < |h - 1| .$$
So $w$ is smaller than $h$, and it is in $G$. By the choice of $h$ it commutes with $g$.
:::

What is still missing is a contradiction. From $w = (h^{-1}g^{-1}h)\,g$ one sees that $g$ commutes also with $h^{-1}g^{-1}h$, and so with $g' = h^{-1}gh$. This is $g$ under other names. And $g' \ne g$, since $g$ and $h$ do not commute.

For the ball one can see what is wrong. Two small turns that commute have the same axis. So $h$ carries the axis of $g$ to itself, and as $g' \ne g$, it turns it upside down. A map that does this moves the end of the axis by $2$, and is not small. In more dimensions the part of the axis is played by the spaces of eigenvectors.

:::try eigen
Show that then $h$ must move some vector of length $1$ by $\sqrt2$, which is more than $\frac12$. Work with vectors that have complex coordinates. You may use that a map that does not change lengths has a basis of eigenvectors, and that eigenvectors for different eigenvalues are at right angles.
+++ A hint
Let $V_\lambda = \ker(g - \lambda I)$, the eigenspace of $g$ for $\lambda$. What is the eigenspace of $g'$ for $\lambda$?
+++ Another hint
As $g$ and $g'$ commute, $g'$ carries $V_\lambda$ to itself. So $V_\lambda$ has a basis of vectors that are eigenvectors of both. If $g' \ne g$, some vector of such a basis has two different eigenvalues for the two maps.
+++ Ours
Let $V_\lambda = \ker(g - \lambda I)$. We have $g'v = \lambda v$ exactly when $g(hv) = \lambda hv$. So the eigenspace of $g'$ for $\lambda$ is $h^{-1}V_\lambda$.

Since $g$ and $g'$ commute, $g'$ carries each $V_\lambda$ to itself, and $V_\lambda$ has a basis of eigenvectors of $g'$. All these bases together are a basis of the whole space. If each vector of this basis had the same eigenvalue for $g$ and for $g'$, the two maps would be equal. So there is a vector $v$ of length $1$ with $gv = \lambda v$ and $g'v = \mu v$ and $\mu \ne \lambda$. Then $v$ is in $h^{-1}V_\mu$, so $hv$ is in $V_\mu$. And $v$ is in $V_\lambda$. So $v$ and $hv$ are at right angles, both of length $1$, and $|hv - v| = \sqrt2$.

With complex coordinates the size of $h$ is the same as with real ones. For $v = x + iy$ with real $x$, $y$ we have $|hv - v|^2 = |hx - x|^2 + |hy - y|^2$, and this is at most $|h - 1|^2(|x|^2 + |y|^2)$. So $|h - 1| \ge \sqrt2$. This contradicts $|h - 1| < \frac12$.
:::

## Few classes

This is a law about *all* finite groups of real matrices that do not change lengths. (If a finite group of real matrices does change them, one can measure lengths in another way: replace $|v|^2$ by the sum of all $|gv|^2$ with $g$ in the group. This the group does not change.) Camille Jordan found in 1878, in another way, what follows from it. Take all products of members of $G$ of size below $\frac12$. They form a commutative group $A$. And $A$ is *normal*, which means closed under renaming by $G$, because $ghg^{-1}$ has the same size as $h$. For $g$ in $G$ let $gA$ be the *class* of all $ga$ with $a$ in $A$. Two members $g$ and $h$ are in the same class exactly if $g^{-1}h$ is in $A$. There are not many classes.

:::law Jordan's theorem
Let $G$ be a finite group of linear maps of $\mathbb R^d$ that do not change lengths. Then $G$ has a commutative normal subgroup $A$, such that $G$ consists of at most $(4d + 1)^{d^2}$ classes $gA$.
:::

:::try pieces
Show that there are at most so many classes.
+++ A hint
All entries of the matrices lie between $-1$ and $1$. Cut this interval into $4d + 1$ equal parts.
+++ Ours
Cut the interval from $-1$ to $1$ into $4d + 1$ equal parts. Their length is $\frac2{4d + 1} < \frac1{2d}$. Sort the matrices in $G$ by the parts in which their $d^2$ entries lie. There are at most $(4d + 1)^{d^2}$ sorts.

Let $g$ and $h$ be of the same sort. Then each entry of $h - g$ is less than $\frac1{2d}$. The sum of the squares of the $d^2$ entries is less than $\frac14$. So $|hv - gv| < \frac12$ for every $v$ of length $1$, by the inequality of Cauchy and Schwarz. And $|hv - gv| = |g^{-1}hv - v|$. The sum of the squares is the same for all $v$, so the size of $g^{-1}h$, the greatest of these lengths, is less than $\frac12$ too. So $g^{-1}h$ is in $A$, and $g$ and $h$ are in the same class.
:::

Now bring the two halves together. On the one side stands $A_n$. For $n \ge 5$ any one member of it that is not nothing makes all the others, if one may use it, on and back, under all even renumberings. On the other side stands a space of dimension $d$, in which every finite group is commutative up to a bounded number of classes.

:::try room
Let $n \ge 5$, and suppose that the even shuffles of $n$ things can be written faithfully as linear maps of $\mathbb R^d$ that do not change lengths. (Different shuffles belong to different maps, and composition to composition.) Show that $\frac{n!}2 \le (4d + 1)^{d^2}$. How many dimensions are certainly enough?
+++ A hint
The commutative part $A$ is normal. What do we know about a normal part of $A_n$?
+++ Ours
By the law on one shuffle, a normal subgroup of $A_n$ is everything or contains only the shuffle that does nothing. $A_n$ is not commutative, so $A$ is not everything. So $A$ has one element, and each class has one. So the $\frac{n!}2$ elements are at most $(4d + 1)^{d^2}$.

$n - 1$ dimensions are enough. Let the shuffles permute the coordinates of $\mathbb R^n$. Then the vectors whose coordinates have the sum $0$ are carried to such vectors. They form a space of dimension $n - 1$, and only the shuffle that does nothing leaves all of them alone, for $n \ge 3$.
:::

So *shuffles need room*. For every fixed dimension there is a last $n$. In our space of three dimensions the bound gives $n \le 13$. The truth is $n = 5$: the turns of the icosahedron are the even shuffles of five things, and there is no room for the even shuffles of six. For a ring of three is nothing after three times. So the determinant of its map has the third power $1$, and it is $1$. As the rings of three make all even shuffles, all these maps have the determinant $1$, and they are turns. But in [the list of all finite groups of turns](A:grp.linear.finite-subgroups-of-so3) the groups with more than $60$ members all have a commutative normal subgroup that contains more than "nothing". The bound is very crude, and it is not Jordan's, who gave no number. But it holds in every dimension, and at its heart stand the four moves, once with cards and once with distances.

:::answer 2
You have seen the four moves leave over something small in two ways, with few things and with small angles. In one case the small thing made every even shuffle. In the other there had to be a smallest one, and so the small turns had to commute. **What can be made from a single shuffle?** What would you say now, and what has to be present for it?
:::

# Nothing left
@ When does the difference say nothing?

The four moves are silent if $a$ and $b$ commute. Then $b^{-1}a^{-1}ba$ is nothing. So in a world in which the order never matters one shuffle makes only its repetitions. There $h^{-1}xh$ is $x$ for every $h$.

But also where the order does matter, all this can fail. *Give the machine only four slots, and let it make two swaps, $1 \leftrightarrow 2$ and $3 \leftrightarrow 4$.* Whichever three numbers one passes round, there are always two swaps left.

:::piece four
:::

:::try four
Explain this. Which shuffles of four things can be made by uses of $1 \leftrightarrow 2$, $3 \leftrightarrow 4$? At which places does our proof need a fifth thing?
+++ A hint
Four things can be divided into two pairs in three ways. What do two swaps do with these three divisions?
+++ Ours
There are three double swaps, one for each way to divide the four things into two pairs. Under other names a double swap is again one. Do two different ones one after the other: $1 \leftrightarrow 2$, $3 \leftrightarrow 4$ and then $1 \leftrightarrow 3$, $2 \leftrightarrow 4$ carries $1$ to $4$, $2$ to $3$, $3$ to $2$ and $4$ to $1$. This is the third. So one never gets anything except these three and nothing, four shuffles of the twelve even ones. All three do occur: if the numbers $1, 2, 3$ are passed round, one use of the machine makes another one of them. This is so for any three numbers. One of the four things keeps its number. If the double swap became the same one again, the partner of this thing would have to keep its number too, and it does not. So there are always two swaps left.

Another way to see it: each double swap leaves all three divisions into pairs as they are. Nothing that is made of them can ever change one of the divisions.

The proof goes well as far as $w$. The four moves give a $w$ that is not nothing. But this $w$ is again a double swap, and to make a ring of three from a double swap we needed a fifth thing for $h$. Here there is none. And later we needed two who look on, to make a renumbering even. For four things this is not possible either: no even renumbering makes the ring $1 \to 3 \to 2 \to 1$ of the ring $1 \to 2 \to 3 \to 1$.
:::

So a shuffle of four things can have a *pattern that it respects under all names*. Four things carry with them the three divisions into pairs, and whoever renames the things only renames the divisions. For five things this cannot happen: if a shuffle that moves something respects a pattern under all even new names, then every even shuffle respects it. That is the content of our theorem, seen from the other side.

:::try three
Let $a, b, c, d$ be four numbers. Take the three numbers $ab + cd$, $ac + bd$, $ad + bc$, one for each division into pairs. Calculate them for $1, 2, 3, 4$. What happens to the three when the four numbers change places? Which rearrangements leave all three as they are, as expressions in the four letters?
+++ Ours
For $1, 2, 3, 4$ one gets $2 + 12 = 14$, $3 + 8 = 11$ and $4 + 6 = 10$. If the four numbers change places, the three change places, or stay. For example $a \leftrightarrow b$ leaves $ab + cd$ alone and swaps the other two. As expressions all three are left alone by "nothing" and by the three double swaps. There are no others. For if a rearrangement keeps all three divisions, one only has to say where $a$ goes. In each division the partner of $a$ then goes to the partner of this place. So all is determined, and there are at most four.
:::

Suppose that $a, b, c, d$ are the unknown solutions of an equation of degree four. Whoever takes the three sums instead has to do with three things only, and they are the solutions of an equation of degree three. This is the first step on the old way to solve equations of degree four. With five solutions it is closed. For there *every* way to let the even shuffles of five things move three or four other things [moves nothing](A:grp.permutations.small-index-in-an): the shuffles that move nothing are closed under renaming, and if there is one of them besides the shuffle that does nothing, they are all. And if there is none, $60$ shuffles would act in $60$ different ways on four things, which have only $24$ shuffles.

:::read R:dev.grp.renaming.values.three-values | How many values can a formula take when its unknowns change places?
Lagrange counted such values when he looked for a way to solve equations of degree five. There one can see which numbers of values are possible.
:::

## Without end

What if there are infinitely many things? The first half of the proof does not mind. Let $x$ be a shuffle of infinitely many things that is not nothing. The task on five things works as before, so two uses give a $w$ that moves something and at most five things. Then infinitely many look on, and four uses make a ring of three. So one shuffle makes every even shuffle that moves only *finitely* many things.

It may make much more. And there is something new. With finitely many things every use of $x$, on or back, has the same sign as $x$. So two uses together are always even.

:::try hotel
A hotel has a room for every whole number, also for the negative ones. A shuffle lets the guests of the rooms $0$ and $1$ change places, those of $2$ and $3$, of $4$ and $5$, and so on without end. In the rooms before $0$ nothing happens. Now all renumberings are allowed. Find one such that two uses, one on and one back, leave a *single swap* over.
+++ Ours
Give each room the number of the room two places before it. So the numbers $0$ and $1$ now stand on the rooms $2$ and $3$. Under the new numbers the shuffle swaps $2 \leftrightarrow 3$, $4 \leftrightarrow 5$ and so on. Backwards it is the same. So after both uses all these swaps are undone, and $0 \leftrightarrow 1$ is left.
:::

One use on and one use back, and a swap is left. So the words even and odd have no meaning any more for all shuffles together. The swap is a gentle thing that no finite world would have given us in this way.

:::read R:dev.grp.renaming.no-sign.endless-hotel | What becomes of even and odd when there are infinitely many points?
The same hotel, and the question which part of the difference between even and odd can be saved.
:::

:::found
What is left over after the four moves is small if the two shuffles have little in common, or if both are small. Rings of three whose triangles hang together make every even shuffle. Two things can spoil it: moves that commute, and a pattern that the machine respects under all names, although some even shuffle does not respect it.
:::

# Your turn
@ What is left over here?

In each of the four problems the four moves do the work. What they need is a good choice of the two moves.

## Four problems

:::try grid
The numbers $1$ to $mn$ stand in a table with $m$ rows and $n$ columns, $m, n \ge 2$. One may push a whole row one place to the right, and what falls out on the right comes in on the left. One may push a whole column one place down in the same way. Which arrangements can be reached?
+++ A hint
How many places have a row and a column in common?
+++ Another hint
The four moves give a ring of three. Which three places? Do they hang together, over all rows and columns?
+++ Ours
A row and a column have exactly one place in common. So by the law on one place in common, the four moves of a row and a column give a ring of three. If the row comes first, the number at the place where they cross goes to its upper neighbour in the column, the one there goes to the left neighbour of the crossing in the row, and the one there goes to the crossing (going round at the edge). This is possible at every place. The triangle joins each place with its left neighbour and with its upper neighbour, so all triangles hang together. So all even shuffles can be reached.

A row is a ring of $n$ things, a column a ring of $m$. If $m$ and $n$ are both odd, all moves are even, and exactly half of all arrangements can be reached. If one of the two is even, there is an odd move, and all arrangements can be reached.
:::

:::try cube
Take a cube of the kind that Ernő Rubik invented, with $12$ small cubes at the edges and $8$ at the corners. Let R be a quarter turn of the right face and U a quarter turn of the top face. Do R, U, R back, U back. How many edge cubes are out of place, and how many corner cubes can be at most? Then do these four moves three times. What has happened to the edges?
+++ A hint
How many edge places belong to both faces? How many corner places?
+++ Ours
The right face and the top face have one edge place in common, and two corner places. So exactly three edge cubes have moved, in a ring. By the task on the overlap at most $3 \cdot 2 = 6$ corner cubes have moved. In fact there are four. Let R carry the corners round in the ring $p \to q \to r \to s$, where $p$ and $q$ are the two common places. Then U is the ring $p \to q \to t \to u$ or the ring $q \to p \to t \to u$. If one follows the corners through the four moves, one finds two swaps, $p \leftrightarrow q$ and $s \leftrightarrow u$ in the first case, $p \leftrightarrow s$ and $q \leftrightarrow u$ in the second.

If one does it three times, the ring of three has gone round once, and every edge cube is back at its place. They also lie as they lay before. To see this, mark one side of each edge place: the upper or lower side if it has one, and otherwise the front or back side. Both R and U carry marked sides to marked sides. So an edge cube that is back at its place is not flipped. So this row of twelve quarter turns moves *only corners*. The two swaps are done three times, so the same two swaps are left. It is a first gentle move, and there are gentler ones. The left face contains only one of the four places, a corner that U moves and R does not. So the four moves of this row and a turn of the left face move only three corner cubes, and no edge. So we can now cycle three corners without moving an edge. A full solution must also deal with the orientations and with the edges, and it needs an ordinary turn if the edges are permuted oddly.
:::

:::try slides
Let $p \ge 5$ be a prime. The places are the remainders $0, 1, \dots, p - 1$ of $p$. One is allowed all moves $i \mapsto ri + s$, taken modulo $p$, with $r \ne 0$. There are $p(p-1)$ of them. What is left over after the four moves of two such moves? What if one takes the four moves of two that are left over? Can one ever make a ring of three?
+++ A hint
Look only at the factor $r$. What happens to it if one does one move after another?
+++ Ours
If one does two of the moves one after the other, the factors are multiplied. So after the four moves the factor is $1$. In full, for $a(i) = ri + s$ and $b(i) = qi + t$ the four moves that start with $a$ leave $$i \mapsto i + \frac{(q-1)s + (1-r)t}{rq},$$ calculated modulo $p$. This is a push, possibly by $0$. Two pushes commute. So the four moves of two of them leave nothing.

Two steps, and all is silent. And there is no ring of three: a move that leaves two places $i \ne j$ alone has $ri + s = i$ and $rj + s = j$, so $r(i - j) = i - j$, so $r = 1$ and $s = 0$. So a move that is not nothing leaves at most one place alone. A ring of three would leave $p - 3 \ge 2$ places alone.
:::

:::try share
Let $G$ be a group of shuffles of $n$ things that can carry each thing to each other thing. Let $x$ be in $G$, and let it move $k$ things, where $k$ is the smallest number above $0$ that occurs in $G$. Suppose that $k < \frac n3$. Show that there is an $x'$ in $G$, namely $x$ under other names, that has less than $\frac k3$ things in common with $x$, and that every such $x'$ commutes with $x$. Find an example with the two riffles.
+++ A hint
Let $M$ be the set of the things that $x$ moves. For $g$ in $G$ the shuffle $gxg^{-1}$ moves the things in $gM$. How many things have $M$ and $gM$ in common on average, over all $g$ in $G$?
+++ Another hint
For two places $p$ and $q$, for how many $g$ in $G$ is $g(p) = q$?
+++ Ours
For given $p$ and $q$ the number of $g$ in $G$ with $g(p) = q$ is always the same. For if $h$ carries $q$ to $q'$, then $hg$ runs through those that carry $p$ to $q'$. So a given $p$ in $M$ is carried to a place in $M$ by the part $\frac kn$ of all $g$. So $M$ and $gM$ have on average $k \cdot \frac kn = \frac{k^2}n$ things in common. For some $g$ it is at most as many, and $\frac{k^2}n < \frac k3$. Take $x' = gxg^{-1}$.

If $x$ and $x'$ have fewer than $\frac k3$ things in common, then the four moves of $x$ and $x'$ move fewer than $k$ things, by the task on the set $M$ of the common places. They are in $G$. As $k$ is the smallest number, they move nothing. So $x$ and $x'$ commute.

As with the small turns, it is the smallest size that leaves no room for a difference. But here it is not enough that $x$ and $x'$ are small. They must also have few things in common: the swaps $1 \leftrightarrow 2$ and $2 \leftrightarrow 3$ among seven things move only two things each, and they do not commute. In the group of the two riffles with $52$ cards one can swap two partners and leave everything else alone. This moves $k = 2$ things, the fewest that a shuffle can move if it moves something at all, and $2 < \frac{52}3$. Two such swaps always commute.
:::

## Still open

**How long is the way?** Two machines with fixed numbers make, as a rule, all even shuffles. How often must one press the buttons at most? László Babai and Ákos Seress wrote down in 1992 what many had supposed: there is a fixed power $n^c$ which is always enough, whatever the shuffles are, if they make all even ones at all. Harald Helfgott and Seress showed in 2014 that a number is enough that [grows faster than every power of $n$, but only a little](https://annals.math.princeton.edu/wp-content/uploads/annals-v179-n2-p04-p.pdf). In December 2026 [a preprint](https://hexagonmath.org/2612.04299v2) by Matija Bucić, Fankang He and Filip Kučerák appeared that claims the full answer. The proof was found by a machine, and the authors say that they have not yet checked it in detail. We have not checked it either. If it is right, the question is answered.

**One sort of shuffle, twice.** Every even shuffle is a single difference. Øystein Ore asked in 1951 whether this is so in every finite group that is simple and not commutative, with both moves taken from the group. He showed it himself for the even shuffles of five or more things. In 2010 [Martin Liebeck, Eamonn O'Brien, Aner Shalev and Pham Huu Tiep](https://ems.press/journals/jems/articles/3979) finished the proof for all these groups. John Thompson supposed more, something like what the inner riffle does: in each of these groups there is one element $x$ such that every element is made of two factors, and each of them is $x$ itself under other names, given by members of the group. (Here $x$ backwards counts only if it is also $x$ under other names.) For the even shuffles of $n \ge 5$ things it was known for a long time. In August 2026 [Jun Liao, Lizhong Wang and Jiping Zhang](https://arxiv.org/abs/2608.17891) put a paper on the net that treats the last missing groups. It has $69$ pages and builds on the work of many people.

:::answer 3
**What can be made from a single shuffle?** Write down the answer that you would give now to somebody who has a machine and a handful of numbered labels.
:::

:::ours
Every even shuffle, and if it is odd itself, every shuffle.

This is so if it moves something at all, if there are at least five things but only finitely many, and if one may change the names. For then one can do the shuffle $x$ and undo it under slightly different names. If $h$ is the change of the names, then $h^{-1}(x^{-1}hx)$ is left over: the change $h$ under other names, and then $h$ taken back. If $h$ is a ring of three, this moves at most six things, however wild the shuffle was. And a ring of three can be carried to any three places.

It needs the new names, and it needs the fifth thing. Without new names two shuffles may respect a pattern together, as the two riffles do, and then they never leave it. With only four things a machine that makes two swaps at once respects the same pattern under all names. Where the order never matters, nothing is left over at all. And where things are not counted but measured, the difference of two small movements, if both are more than nothing, is smaller than both, and a finite world can only endure this if its small movements commute.
:::
