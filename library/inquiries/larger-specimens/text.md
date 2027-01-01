title: Two drums
question: When do two pictures of a group show the same?
design: larger-specimens
needs: groups, subgroups and their cosets; how a group moves things; tables of numbers (matrices); for the drums, derivatives in two directions
colour: #0b6e4f
form: chapters

# One cube, many pictures
@ What does one see of a turn?

Somebody turns a cube so that it stands in the same place as before. There are $24$ ways to do this, one of which is to do nothing. You do not see the cube. You only see certain things that belong to it, for example its six faces, with their numbers. How much do you learn about the turn?

:::piece cube
:::

*Choose what you want to see, and turn.* The turns are done one after the other. To try a single one, go back to the beginning first. Can it happen that all numbers are back in their places, although the cube has been turned?

We call such a set of things a *picture* of the group. Each turn rearranges the things, and to do one turn after the other is to do one rearrangement after the other. (The usual word is *action*.) The cube has many pictures: $3$ axes through the middles of the faces, $4$ long diagonals, $6$ faces, $8$ corners, $12$ edges.

:::try blind
What does a picture not show? (a) Show that the turns that leave everything in a picture in its place form a normal subgroup. (b) Find it for the axes, the long diagonals, the faces, the corners and the edges. An axis that is only turned round, end for end, counts as being in its place, and so does a diagonal.
+++ A hint
For (b), begin with the axes. Which turns keep the axis from left to right in its place, and what do these do to the other two?
+++ Ours
(a) If two turns leave everything in its place, so do their product and their inverses. If $k$ is such a turn and $g$ is any turn, then $gkg^{-1}$ first carries a thing $gx$ to $x$, leaves it there, and carries it back. So it leaves everything in its place too.

(b) For the axes these are four turns, to do nothing and the three half turns about the axes. For the other four pictures it is only to do nothing. For the faces, the corners and the edges this is easy to see. For the diagonals suppose that all four stay. If one of them, with the ends $P$ and $P'$, is turned round, look at a corner $Q$ that is joined to $P$ by an edge. It goes to $Q$ or $Q'$, and as $P$ goes to $P'$, it must go to a neighbour of $P'$. So it goes to $Q'$. So all diagonals are turned round. But then every point goes to the opposite one, and that is a mirror image and no turn. So no diagonal is turned round, and all corners stay.
:::

So the diagonals show everything, and they are only four things. As $4! = 24$, each of their rearrangements comes from a turn.

:::read R:dev.grp.zoo.s4-cube.painted-faces | What does one lose by watching only the axes?
There the four hidden turns and the thirty subgroups of the cube are found one by one.
:::

## Keepers

Let a picture have at least one thing, and let every thing be carried to every other one by some element of the group. Then we say that the picture is *in one piece*. For a thing $x$ the elements that leave $x$ where it is form a subgroup. We call it the *keeper* of $x$. (The usual word is *stabiliser*.)

For a face of the cube it consists of the four turns about its axis. For a corner it consists of three, for an edge of two.

:::law Keepers
A picture in one piece is known if one knows the keeper $H$ of a single thing $x$. The things are the sets $aH$, and there are as many things as different sets $aH$. If the group is finite, with $g$ elements, and $H$ has $h$, these are $\frac gh$.
:::

:::try keepers
Prove it. And show that the keeper of $ax$ is $aHa^{-1}$.
+++ A hint
When do $a$ and $b$ carry $x$ to the same thing?
+++ Ours
$ax = bx$ means that $a^{-1}b$ leaves $x$ alone, so $b$ lies in $aH$. So the things correspond to the sets $aH$. An element $c$ carries $ax$ to $cax$, and so $aH$ to $caH$. So one can write down the whole picture if one knows $H$. If the group is finite, each set $aH$ has $h$ elements, so there are $\frac gh$ of them.

$c$ leaves $ax$ alone exactly if $a^{-1}ca$ leaves $x$ alone. That is, $c$ lies in $aHa^{-1}$.
:::

:::try twelve
On each face of the cube draw both diagonals. That makes $12$ short diagonals. There are also $12$ edges. Do the two pictures show the same? In other words, can one pair each edge with a short diagonal, one to one, so that every turn carries partners to partners?
+++ A hint
If a turn keeps an edge where it is, what must it do to the partner of this edge? So compare the keeper of an edge with the keeper of a short diagonal.
+++ Ours
No. An edge is kept by the half turn about the axis through its middle, and by nothing else except to do nothing. A short diagonal is kept by the half turn about the axis of its face. If an edge $x$ and a short diagonal $y$ were partners, they would have the same keeper. For a turn that keeps $x$ carries the pair $x, y$ to a pair with $x$ in it, and that is the same pair, so it keeps $y$ too. In the same way it goes from $y$ to $x$. But a half turn about the axis of a face keeps no edge. So no edge can have a short diagonal as its partner.
:::

So the *number* of things does not decide. But here a simple count betrays the difference. The half turn about the axis of a face leaves $4$ short diagonals in their places and no edge. Let us remember this. For each element of the group one can count how many things it leaves alone. We call this list of numbers the *fingerprint* of the picture.

If two pictures show the same, they have the same fingerprint. *Is the reverse true?*

:::answer 0
Two pictures in one piece show the same exactly if a thing in the one has the same keeper as a thing in the other. The number of things does not decide. Perhaps the fingerprint does.
:::

# The smallest picture
@ How few things are enough?

The cube has $24$ turns, and four things are enough to show all of them. Fewer cannot be enough, since three things have only six rearrangements. How is it for other groups?

Take a clock with one hand and twelve hours. The group consists of the $12$ turns by whole hours. The twelve hours are a picture. *Is there a smaller one?*

:::piece wheels
:::

*Choose some wheels. With each tick every wheel goes on by one tooth. The wheels show the clock if they all stand at the beginning again for the first time when the clock does.* Find as few teeth as you can for $12$ hours, for $30$ and for $60$.

:::try clock
Let $m = p_1^{e_1}\cdots p_r^{e_r}$ with different prime numbers $p_i$ and $e_i \ge 1$. Show that the smallest picture that shows all turns of a clock with $m$ hours has $p_1^{e_1} + \dots + p_r^{e_r}$ things.
+++ A hint
Look at the rearrangement that belongs to one tick. Into which cycles does it fall? What must be true for the lengths of the cycles?
+++ Another hint
Can a cycle whose length is divisible by $4$ and by $3$ be shorter than two cycles with the lengths $4$ and $3$?
+++ Ours
One tick rearranges the things in cycles. After $k$ ticks all is back exactly if $k$ is a multiple of all lengths of cycles. So the smallest common multiple of the lengths must be $m$. The cycles with the lengths $p_i^{e_i}$ do it.

Now let any cycles with the smallest common multiple $m$ be given. For each $i$ the power $p_i^{e_i}$ divides the length of some cycle. Choose one. If one cycle has been chosen for several $i$, its length is at least the product of these powers. And for numbers $a, b \ge 2$ one has $ab \ge a + b$, because $(a-1)(b-1) \ge 1$. So its length is at least their sum. Together the cycles have at least $p_1^{e_1} + \dots + p_r^{e_r}$ things.
:::

So a clock with $60$ hours is shown by $3 + 4 + 5 = 12$ things. A picture need not be in one piece, and often the best one is not.

## Nothing to save

Every group $G$ has a picture with as many things as it has elements. The things are the elements themselves, and $g$ carries $x$ to $gx$. Sometimes one can do better, as with the cube and the clock with $60$ hours. The quaternions $\pm1, \pm i, \pm j, \pm k$, with $i^2 = j^2 = k^2 = ijk = -1$, are eight elements. Can one save something?

:::try quaternions
Show that every picture in which each of the eight quaternions can be seen, so that only $1$ leaves everything alone, has at least $8$ things.
+++ A hint
Which subgroups do not contain $-1$?
+++ Ours
Each element other than $1$ and $-1$ has the square $-1$. So every subgroup with more than one element contains $-1$. As $-1$ must not leave everything alone, some thing $x$ is moved by $-1$. So its keeper does not contain $-1$, and it consists of $1$ only. So $x$ is carried to $8$ different things.
:::

So [these eight elements cannot be described by fewer than eight things](A:grp.zoo.q8-minimal-permutation-degree). The $8$ motions of a square need only four, the corners.

What does it cost to forget something? Take a finite group and a normal subgroup $N$ with more than one element. If one no longer tells apart the elements of each set $aN$, one gets a smaller group. One would think that a smaller group needs fewer things. *That is false*, and you will meet an example.

:::try icosahedron
The $60$ turns of an icosahedron are the even rearrangements of five things. So five things are enough. Show that no smaller picture shows anything at all: if a picture has less than five things, every turn leaves everything alone. You may use that this group is simple.
+++ A hint
How many rearrangements do four things have?
+++ Ours
Four things have $24$ rearrangements, and three or fewer have less. There are $60$ turns. So two different turns $a$ and $b$ give the same rearrangement, and $a^{-1}b$ leaves everything alone. The turns that leave everything alone form a normal subgroup, and it is not only the trivial one. As the group is simple, it is the whole group.
:::

:::read R:dev.grp.zoo.a5-icosahedron.five-colours | Where are five things in an icosahedron?
They are triples of axes at right angles to each other, and each turn rearranges them evenly.
:::

:::answer 1
A picture consists of pieces, and in a finite group each piece has as many things as the keeper fits into the group. If $n$ things are to show every element, each keeper must fit at most $n$ times into the group, and no element except $1$ may lie in the keepers of all things.
:::

# Fingerprints
@ Is it enough to count what stays?

From here on, whenever we count or mix, our pictures have finitely many things. Two pictures of the same group are given. Somebody tells you for each element of the group how many things it leaves in their places, in the one picture and in the other. All numbers agree. Must the pictures show the same? They need not be in one piece now. To show the same means again: one can pair the things of the first with the things of the second, one to one and with none left over, so that partners are carried to partners.

Begin with a single rearrangement $\sigma$ and its powers.

:::try powers
You are told for each $k$ how many things $\sigma^k$ leaves in their places. For $\sigma, \sigma^2, \dots, \sigma^6$ these are $1, 1, 4, 1, 1, 10$. There are $10$ things. What does $\sigma$ look like?
+++ A hint
A cycle of length $d$ is left alone by $\sigma^k$ if $d$ divides $k$. Otherwise all its things move.
+++ Ours
One thing stays under $\sigma$, so there is one cycle of length $1$. $\sigma^2$ leaves no other thing alone, so there is none of length $2$. $\sigma^3$ leaves $4$ alone, so there is one cycle of length $3$. $\sigma^6$ leaves all $10$ alone, and the other $6$ things form one cycle of length $6$, since the lengths $1$, $2$ and $3$ are used up. So $\sigma$ has cycles of the lengths $1$, $3$ and $6$.
:::

:::try single
Show in general: if one knows for each $k$ how many things $\sigma^k$ leaves alone, one knows how many cycles of each length $\sigma$ has. So for a group that consists of the powers of a single element the fingerprint decides.
+++ Ours
Let $f(k)$ be the number for $\sigma^k$, and $c_d$ the number of cycles of length $d$. Then $f(k)$ is the sum of all $d\,c_d$ over the divisors $d$ of $k$. So $c_1 = f(1)$. If $c_d$ is known for all $d < k$, then $k\,c_k$ is $f(k)$ minus the known terms. So one finds all $c_k$ one after the other.

If the group consists of the powers of $g$, let $\sigma$ and $\tau$ be the rearrangements of $g$ in the two pictures. They have the same number of cycles of each length. Give each cycle of $\sigma$ a cycle of $\tau$ of the same length, and in it go round step by step. Then partners go to partners under $g$, and so under all powers of $g$.
:::

That is a good beginning. Now take a brick with three different edges. It can be turned by a half turn about each of its three axes. With "nothing" these are four turns.

:::piece brick
:::

*Two pictures of the same four turns.* On the left are the six faces. On the right are the four long diagonals and two more things that no turn moves, the brick itself and its middle point. Count what stays.

:::try brick
Do the two pictures show the same? Compare their fingerprints.
+++ Ours
A half turn leaves the two faces on its axis in their places and moves the other four. So it leaves $2$ of $6$ things alone. On the right it exchanges the diagonals in pairs, and it leaves the two additional things alone. So it leaves $2$ of $6$ alone too. The fingerprints are the same, $6, 2, 2, 2$.

But the pictures do not show the same. On the right there is a thing that all turns leave alone. On the left there is none.
:::

So the fingerprint is not enough. For a finite group it always says how many pieces there are, but it need not say which ones.

:::try pieces
Let the group be finite. Show that the number of pieces is the average of the numbers in the fingerprint.
+++ A hint
Count the pairs of an element $a$ and a thing $x$ with $ax = x$ in two ways.
+++ Ours
If a piece has $n$ things, the keeper of each of them has $\frac gn$ elements, where $g$ is the number of all elements. So the things of this piece add $n \cdot \frac gn = g$ pairs. So there are $g$ times as many pairs as pieces. On the other side the number of pairs is the sum of the fingerprint. Divide by $g$. (For the brick this is $\frac{6 + 2 + 2 + 2}4 = 3$, on both sides.)
:::

What would be enough? The brick was betrayed by a thing that *all* turns leave alone. One element at a time does not see this.

:::try subgroups
For each subgroup $K$ count the things that every element of $K$ leaves alone. Let two pictures of a finite group, with finitely many things each, have the same number for each $K$. Show that they show the same.
+++ A hint
Look at the keepers of all things in both pictures, and choose one with as many elements as possible.
+++ Another hint
Let $K$ be this keeper, of a thing $x$ in the first picture. What do you know about a thing in the second one that $K$ leaves alone? Then take a piece away from each picture.
+++ Ours
If there are no things at all, nothing is to be shown. Otherwise let $K$ be a keeper with as many elements as possible among all keepers in both pictures. Say it is the keeper of $x$ in the first one. So $K$ leaves something alone there, and by assumption also some thing $y$ in the second picture. The keeper of $y$ contains $K$ and does not have more elements, so it is $K$. So the piece of $x$ and the piece of $y$ show the same, by the law on keepers.

Take both pieces away. From each number the same is subtracted, so the numbers still agree. Go on in the same way. As the subgroup $\{1\}$ leaves everything alone, both pictures always have the same number of things left, and they are used up together.
:::

:::law One by one is less
Two finite pictures of a finite group show the same exactly if every *subgroup* leaves equally many things alone in both. The fingerprint counts this only for the subgroups that consist of the powers of a single element.
:::

The example of the brick is a little cheap, because its pictures fall into pieces. *And if both pictures are in one piece?* Then each is given by a keeper. For a commutative group nothing can happen, if both are in one piece: all things of a piece have the same keeper, because $aHa^{-1} = H$. So an element leaves all alone or none, and the fingerprint tells the keeper.

So we need a group that is not commutative, and one must look for quite a while. Here is an example with seven things in each picture.

:::answer 2
All this is for pictures with finitely many things. For a single rearrangement and its powers the fingerprint decides. For other groups it need not. If the group is finite, it tells the number of pieces, but it need not tell what they are. And if one counts for all subgroups of a finite group, one knows the whole picture.
:::

# Seven secrets
@ How can two pictures be mixed without being the same?

Seven people have formed seven committees with three members each:
$$246, \ 145, \ 347, \ 123, \ 257, \ 167, \ 356 .$$
Any two people sit together in exactly one committee, and any two committees have exactly one person in common.

Each person has a secret number. The numbers are not told. But each committee tells the *sum* of the numbers of its members, $s_1$ for the first committee $246$, $s_2$ for the second one $145$, and so on up to $s_7$ for $356$. Can one find the secrets?

:::piece secrets
:::

*Press a person to change the number, until all sums are right.* Is there only one solution?

:::try secrets
(a) How does one find the number of person $1$ from $s_1, \dots, s_7$? (b) Why does it follow that for all numbers $s_1, \dots, s_7$ there is exactly one solution, if fractions are allowed?
+++ A hint
Add the sums of the three committees in which person $1$ sits. How often does each person occur?
+++ Ours
(a) Person $1$ sits in three committees. Each other person shares exactly one committee with person $1$. So the sum $A$ of these three sums is $3x_1$ and all other numbers once, $A = 2x_1 + S$, where $S$ is the sum of all seven secrets. If one adds all seven sums, each person is counted three times, so this is $3S$. So
$$x_1 = \frac12\left(A - \frac{s_1 + \dots + s_7}3\right) .$$
(b) The formula shows that there is at most one solution. The matrix of these seven equations with seven unknowns therefore has an inverse, and so there is always a solution.
:::

Now comes the group. A *renaming* is a rearrangement of the seven people under which every committee becomes a committee. [There are $168$ of them](A:grp.linear.fano-plane). A renaming is known if one knows where it sends $1$, $2$ and $4$. For then the third members of the committees $123$, $145$ and $246$ are known, and the last person too. There are $7 \cdot 6 \cdot 4 = 168$ choices, since the place of $4$ must not lie in the committee of the places of $1$ and $2$. So each choice occurs. In particular one can send $1$ and $2$ to any two different people, and so any two different people to any two different people. The renamings move the seven people, and they also move the seven committees. So we have two pictures with seven things each.

:::try different
Show that the two pictures do not show the same.
+++ A hint
Suppose a person $x$ and a committee $C$ had the same keeper. Does $x$ belong to $C$?
+++ Ours
Suppose that the renamings that keep the person $x$ were the same as those that keep the committee $C$. If $x$ is in $C$, take a member $y \neq x$ of $C$ and a person $z$ outside $C$. Some renaming carries $x$ to $x$ and $y$ to $z$. It keeps $x$, but not $C$. If $x$ is not in $C$, take $y$ in $C$ and another person $z \ne x$ outside $C$. Again a renaming that keeps $x$ and carries $y$ to $z$ does not keep $C$. So no person and no committee have the same keeper.
:::

But the two pictures have something in common, and it is just the mixing of the secrets. Let the people have numbers $x_1, \dots, x_7$, and let $T$ be the rule that makes the seven sums out of them. *If one first renames the people and then forms the sums, one gets the same as if one first forms the sums and then renames the committees.* For the members of a committee go where the committee goes.

For example, let the renaming exchange $2$ and $3$, and also $6$ and $7$. The first committee $246$ goes to $347$, which is the third. So the new third sum is the old first one, whether one renames first or adds first.

Now write $T$ as a matrix. Each row belongs to a committee and each column to a person:
$$T = \begin{pmatrix} 0&1&0&1&0&1&0 \\ 1&0&0&1&1&0&0 \\ 0&0&1&1&0&0&1 \\ 1&1&1&0&0&0&0 \\ 0&1&0&0&1&0&1 \\ 1&0&0&0&0&1&1 \\ 0&0&1&0&1&1&0 \end{pmatrix}$$
For a renaming let $P$ be the matrix that carries the number of each person $j$ to the place $i$ to which $j$ goes. It has a $1$ in the row $i$ and the column $j$ if $j$ goes to $i$, and $0$ elsewhere. Let $Q$ be the same for the committees. Then our sentence says
$$TP = QT .$$

:::law Mixing
Let two pictures of a group with the same finite number of things be given, and a matrix $T$ that has an inverse. If $TP = QT$ for the rearrangements $P$ and $Q$ of each element, the two pictures have the same fingerprint.
:::

:::try mixing
Prove it.
+++ A hint
How does one read off from the matrix of a rearrangement how many things stay in their places?
+++ Another hint
$AB$ and $BA$ have the same sum of the numbers on the diagonal.
+++ Ours
$P$ has a $1$ on the diagonal exactly for the things that stay. So the number of things that stay is the sum of the numbers on the diagonal, the *trace* of $P$. From $TP = QT$ it follows that $Q = TPT^{-1}$. And the trace of $T(PT^{-1})$ is the trace of $(PT^{-1})T = P$.
:::

So each of the $168$ renamings keeps as many committees as people. We did not have to go through them one by one. And still no person can be a partner of a committee.

:::read R:dev.grp.linear.points-and-hyperplanes.seven-committees | Can a group tell points from lines?
There the $168$ renamings become tables of zeros and ones, and the count is found in another way.
:::

:::try undo
If the pictures *do* show the same, there is a very simple $T$. Which one? What is different about the $T$ of the seven sums?
+++ Ours
If each thing has a partner, let $T$ carry the number of each thing to its partner. In each row and column this matrix has a single $1$. The $T$ of the sums has three ones in each row and in each column. It does not say which committee belongs to a person. It gives each committee a mixture.
:::

One can also go back: if two pictures of a finite group, with finitely many things, have the same fingerprint, there is always such a $T$, perhaps with complex numbers in it. ([This is a theorem on characters.](A:grp.extensions.character-determines-representation)) So "same fingerprint" and "same up to mixing" mean the same thing, and the people and the committees are the same up to mixing without being the same.

# Two drums
@ Can one hear which picture it is?

A drum is a skin that is held fast at its rim. If one strikes it, it vibrates, and it has certain *tones* that belong to its shape. In $1966$ Mark Kac asked: *Can one hear the shape of a drum?* If two drums have exactly the same tones, must they have the same shape?

It took $26$ years until somebody found an answer. We have it already in our hands.

Take a triangle of paper with a right angle and two equal legs. Its three sides are called $a$, $b$ and $c$. Lay down seven copies of it, so that each two neighbours are mirror images of each other in their common side. Here are two ways to do it.

:::piece walk
:::

*Put a stone on a triangle and press a letter.* The stone goes through this side into the next triangle. If there is none, because the side lies on the rim, it stays. Press several letters one after the other, for all seven stones at once. How many stones are at their beginning again, on the left and on the right?

Give the triangles on the left the numbers of the people, and those on the right the numbers of the committees:
$$\begin{array}{ccccccc} 1&2&3&4&5&6&7 \\ 246&145&347&123&257&167&356 \end{array}$$

:::try letters
In the left drum the stones move like this:
$$a:\ 2 \leftrightarrow 3,\ 6 \leftrightarrow 7, \qquad b:\ 1 \leftrightarrow 3,\ 5 \leftrightarrow 7, \qquad c:\ 1 \leftrightarrow 4,\ 2 \leftrightarrow 7 .$$
Show that $a$, $b$ and $c$ are renamings of the seven people. How do they move the committees?
+++ A hint
Begin with $a$, which exchanges $2$ with $3$ and $6$ with $7$. Where does it carry $246$?
+++ Ours
$a$ carries $246$ to $347$, $145$ to $145$, $123$ to $123$, $257$ to $356$, and $167$ to $167$. So it exchanges the committees $1$ and $3$, and also $5$ and $7$, and it keeps the others.

$b$ carries $145$ to $347$ and $167$ to $356$, and it keeps $246$, $123$ and $257$. So it exchanges $2 \leftrightarrow 3$ and $6 \leftrightarrow 7$.

$c$ carries $246$ to $167$ and $347$ to $123$, and it keeps $145$, $257$ and $356$. So it exchanges $1 \leftrightarrow 6$ and $3 \leftrightarrow 4$.

And these are exactly the rules by which the stones move in the right drum.
:::

So the left drum really is the picture of the people, and the right one is the picture of the committees! Every word made of the letters $a$, $b$, $c$ is a renaming. So it brings as many stones back on the left as on the right.

Now let the left drum vibrate. At a certain moment each point of the skin has a certain height $u$, and at the rim $u = 0$. A *pure tone* is a height $u$ that is not $0$ everywhere, is $0$ on the rim, and for which
$$\frac{\partial^2 u}{\partial x^2} + \frac{\partial^2 u}{\partial y^2} = -\lambda u$$
with a number $\lambda$. Then the skin can swing so that each point goes up and down in the same rhythm, and $\sqrt\lambda$ tells the pitch. So the tones of the drum are the numbers $\lambda$ for which there is such a $u$. The pure tones to one $\lambda$, together with the height that is $0$ everywhere, form a space. In the list of the tones each $\lambda$ is written down as often as this space has dimensions. To hear a drum means to know this list.

Fold the drum together until all seven triangles lie on top of each other. Then the height $u$ becomes seven heights $u_1, \dots, u_7$ on a single triangle. *Seven secrets!* Let us mix them.

First we must know what the seven heights have to do with each other. The *slope of $u$ across a side* tells how fast $u$ grows if one walks straight across this side. We speak of it only at the inner points of a side, not at the corners.

:::piece folding
:::

*Two neighbours are folded together.* The two arrows show the directions of one way across the common side, before and after the crossing. They are drawn one above the other so that both can be seen after the folding. In the task compare the slopes at the *same* point of the common side.

:::try fold
The seven functions $u_1, \dots, u_7$ on the triangle come from a pure tone $u$ of the left drum. So on the drum the height goes on over each common side without a jump and without a kink. Take a side, for instance $a$, and measure all slopes *outwards*, out of the one triangle on which all lie now. What do $u_i$ and $u_j$ have to do with each other on this side, if $i$ and $j$ are neighbours there? And what holds if the side lies on the rim?
+++ A hint
Who walks out of the triangle $i$ walks into the triangle $j$.
+++ Ours
Inside the triangle each $u_i$ fulfils the equation with the same $\lambda$, because it does not notice turns and mirrors.

If $i$ and $j$ are neighbours at the side $a$, then $u_i = u_j$ on this side. And the slope with which $u_i$ goes across the side out of its triangle is the slope with which $u$ goes into the other one. So the slopes of $u_i$ and $u_j$ across the side, both taken outwards, are opposite.

If the side $a$ of the triangle $i$ lies on the rim, then $u_i = 0$ there, and nothing is said on the slope.
:::

So inside there are two rules, equal heights and opposite slopes, and on the rim there is another one. We would like to have the same rules for all sides, so that the stones can tell them. A trick helps. Colour the triangles of each drum black and white, so that neighbours have different colours. (In both drums this is possible.) On the black triangles change the sign: $w_i = u_i$ for white ones and $w_i = -u_i$ for black ones.

:::try signs
Show that the seven functions $w_i$ fulfil for each side $s$ a single rule. If the stone goes from $i$ to $j$ when one presses $s$, where $j = i$ is allowed, then on this side
$$w_i = -w_j, \qquad \text{slope of } w_i = \text{slope of } w_j .$$
+++ Ours
If $i \ne j$, the triangles are neighbours, and exactly one of them is black. So $w_i = \pm u_i$ and $w_j = \mp u_j$. From $u_i = u_j$ it follows that $w_i = -w_j$, and as the slopes of $u_i$ and $u_j$ are opposite, those of $w_i$ and $w_j$ are equal.

If $i = j$, the side lies on the rim. The first rule says $w_i = -w_i$, so $w_i = 0$, which is right. The second says nothing.
:::

So the stones say everything, the rim included. It also goes back: if seven functions $w_i$ fulfil these rules and the equation inside, change the signs on the black triangles again and unfold. Then there is no jump, no kink, and the height is $0$ on the rim. If not all seven functions are $0$ everywhere, they fit together to a pure tone of the drum, as far as one can see without the corners. We come back to these.

And now comes the whole secret. For each committee add the three functions of its members.

:::try mixdrums
Let $w_1, \dots, w_7$ come from a pure tone of the left drum. Let $v_1 = w_2 + w_4 + w_6$ be the sum for the first committee, and in the same way $v_2, \dots, v_7$. Show that $v_1, \dots, v_7$ fulfil the rules of the *right* drum, with the same $\lambda$.
+++ A hint
Press $s$. The members of a committee go to the members of a committee.
+++ Ours
A sum of functions that fulfil the equation with $\lambda$ fulfils it too.

Now let $s$ carry the committee $C$ to $C'$. If the people $i$ in $C$ go to $j$, these $j$ are just the people in $C'$. On the side $s$ each $w_i = -w_j$, so the sum over $C$ is minus the sum over $C'$, so $v_C = -v_{C'}$. For the slopes it is the same without the minus. And in the right drum the letter $s$ carries the stone from the triangle $C$ to $C'$. So these are the rules of the right drum.

In matrices this is one line. The heights obey $w = -Pw$ on the side $s$, where $P$ belongs to the letter $s$. So $Tw = -TPw = -Q\,(Tw)$.
:::

Now colour the right drum black and white as well, change the signs on its black triangles, and unfold. The seven functions $v_C$ become a height on the right drum.

:::law Two drums
The two drums have the same tones, and each tone equally often.
:::

:::try same
Finish the proof. Why does no tone get lost? And why do the two drums not have the same shape?
+++ A hint
The secrets can be found again from the sums.
+++ Ours
If all $v_C$ were $0$, all $w_i$ would be $0$, because one can find the secrets from the sums. So from a tone of the left drum one gets a tone of the right one. More exactly, the pure tones to one $\lambda$ form a space together with the height $0$. The mixing maps the left space into the right one, and only the height that is $0$ everywhere goes to $0$. The way back works in the same way. From $TP = QT$ it follows that $PT^{-1} = T^{-1}Q$. So if $v = -Qv$ on the side $s$, then $T^{-1}v = -T^{-1}Qv = -P\,(T^{-1}v)$. The formula for the secrets carries the rules of the right drum to those of the left one. So both spaces have the same dimension.

The shapes are different. If the legs have the length $1$, no two corners of the left drum have a distance larger than $\sqrt{10}$. In the right drum there are two with the distance $\sqrt{13}$.
:::

(One thing we have passed over, the corners. At a corner of the rim that points inwards the slopes of a pure tone may grow without bound. So a complete proof does not speak of slopes. It says what a pure tone is with integrals over the triangles: the squares of the height and of its slopes must have finite integrals, and the equation is tested with other heights. Then only the rule $w = -Pw$ for the heights is needed at the sides, and the mixing carries it over as above. [The library has this proof](A:geo.drums.transplant). It mixes the $u_i$ themselves. If $D_L$ and $D_R$ are the diagonal matrices with the signs of the colours, its matrix is $D_R T D_L$.)

:::piece tones
:::

*Both drums with the same tone.* The colour of a small triangle shows the mean of the heights at its three corners. Green is up, orange is down, grey is $0$. Go through the tones. The heights look quite different. The number $\lambda$ has been calculated for each drum from its own shape, on squared paper with six steps on each leg. So it is only an approximation of the tone of the skin. Higher tones usually need finer paper, but the error can go up and down from tone to tone. But on the paper too the numbers for both drums agree. The heights on the right have not been calculated from the shape. They are mixed from those on the left.

:::found
Carolyn Gordon, David Webb and Scott Wolpert found the first such pair in the plane in $1992$. Two drums with different shapes can sound exactly the same.
:::

# What one can hear
@ What do the tones betray after all?

:::try rectangle
A drum has the shape of a rectangle with the sides $A \ge B$. Then the heights $\sin\frac{m\pi x}A \sin\frac{n\pi y}B$ are pure tones, and there are no others except sums of multiples of those with the same $\lambda$. (This is a theorem on Fourier series.) So the tones are
$$\lambda = \pi^2\left(\frac{m^2}{A^2} + \frac{n^2}{B^2}\right) \qquad (m, n = 1, 2, 3, \dots) .$$
Show that one can hear $A$ and $B$, if one knows that the drum is a rectangle. Two tones are enough.
+++ A hint
Which pair $(m, n)$ gives the lowest tone, and which the next one?
+++ Ours
The lowest tone belongs to $m = n = 1$. The next one belongs to $m = 2$, $n = 1$, because $A \ge B$. (If $A = B$, it occurs twice.) So
$$\lambda_2 - \lambda_1 = \frac{3\pi^2}{A^2} .$$
This gives $A$, and then $\lambda_1$ gives $B$.
:::

So among the rectangles one can hear the shape. ([The library does it in another way](A:x.geo.drums.rectangles), with the area and the lowest tone.) For each drum that fits into some circle and whose rim is held fast [one can hear the area](A:geo.drums.weyl). It decides how fast the number of tones grows if one goes up. Both our drums have the area $\frac72$.

But two pictures that are the same up to mixing are hard to tell apart by ear. How far does this idea reach?

:::try hearpieces
Take any picture of the $168$ renamings with $n$ things, and glue $n$ triangles by the rules for $a$, $b$ and $c$, not on the table but as a surface that may cross itself. (Then the drums need not lie flat.) Let the rim swing *freely*. Then at the rim nothing is said on the height, but the slope across the rim is $0$. Show that pictures with the same fingerprint give surfaces with the same tones.
+++ A hint
Which rules do the heights $u_i$ fulfil now, without any change of signs?
+++ Another hint
You may use that for the same fingerprint there is a matrix $T$ with an inverse and with $TP = QT$. It can be chosen with real numbers.
+++ Ours
If $s$ carries $i$ to $j$, then on the side $s$ one has $u_i = u_j$, and the slopes outwards are opposite, $\text{slope of } u_i = -\text{slope of } u_j$. For $i = j$ the second rule says that the slope is $0$, and that is just the free rim. So the rules hold for all sides, without signs. In matrices they are $u = Pu$ for the heights and the same with a minus for the slopes. With $TP = QT$ the functions $Tu$ fulfil the rules of the other surface, and $T^{-1}$ leads back.

At the corners more care is needed than before, because here the angles round a point need not add up to a full turn. For example, let the things be the $168$ renamings themselves, and let $g$ carry $x$ to $gx$. The product $bc$ has the order $3$. So six triangles meet at each corner between a side $b$ and a side $c$, and each of them has its right angle there. The equation and the rules at the sides alone do not exclude a height that grows without bound there. So one says again with integrals what a pure tone is. Take lists $u$ of $n$ heights on the triangle that have, with their slopes, finite integrals of the squares, and with $u = Pu$ on the sides. Let $a(u, w)$ be the sum of the integrals over the products of the slopes, and $\langle u, w\rangle$ the sum of the integrals of $u_iw_i$. These integrals do not notice what a height does at a single point or on a set without area. So two heights that differ only on a set without area count as the same, the slopes are those that the integrals know (weak derivatives), and on a side one compares the boundary values that belong to such a height (its trace). Then $u$ is a pure tone if $\langle u, u\rangle > 0$ and $a(u, w) = \lambda\langle u, w\rangle$ for all such lists $w$. Let $T^t$ be $T$ with rows and columns exchanged. As $a$, $b$ and $c$ have the square $1$, the matrices $P$ and $Q$ do not change if rows and columns are exchanged. So $PT^t = T^tQ$, and $T^t$ carries lists for the second surface to lists for the first. So $a(Tu, w) = a(u, T^tw) = \lambda\langle u, T^tw\rangle = \lambda\langle Tu, w\rangle$, and $Tu$ is a pure tone of the second surface. (Here $\langle Tu, Tu\rangle > 0$. For if $Tu$ were $0$ except on a set without area, so would be $u$, because $T$ can be undone.)
:::

For a rim that is held fast we needed a colouring in black and white, so that neighbours always differ. Is that only a trick, and could one do without it?

:::try colouring
Here are four pictures of the $168$ renamings, all in one piece, with the numbers of things that stay. The elements are sorted by their order, that is, by the smallest $n \ge 1$ for which the $n$-th power is $1$. Other orders do not occur.
$$\begin{array}{r|rrrrr} & 1 & 2 & 3 & 4 & 7 \\ \hline A & 7 & 3 & 1 & 1 & 0 \\ B & 14 & 2 & 2 & 0 & 0 \\ C & 42 & 2 & 0 & 2 & 0 \\ D & 56 & 0 & 2 & 0 & 0 \end{array}$$
Let the first surface be made from $D$ and two copies of $A$, and the second one from $C$ and two copies of $B$. Compare the fingerprints. Then show that the two surfaces do *not* have the same tones if every rim is held fast.
+++ A hint
In $D$ the renamings $a$, $b$ and $c$ leave nothing alone. What does that mean for the rim?
+++ Ours
*The letters give all renamings.* The words $ab$, $ac$ and $abc$ have the orders $3$, $4$ and $7$, as one sees from the stones. So the number of renamings that are words is divisible by $84$, and it is $84$ or $168$. A subgroup with half of all elements would be normal, but [the group is simple](A:grp.zoo.psl2-f7-fano-model). So it is $168$. So each picture in one piece gives a surface in one piece.

The fingerprints are the same: $56 + 14 = 70 = 42 + 28$, then $0 + 6 = 2 + 4$, then $2 + 2 = 0 + 4$, then $0 + 2 = 2 + 0$, and $0 = 0$.

Each of $a$, $b$, $c$ is not $1$, but its square is. In $D$ such an element leaves nothing alone, so no side of a triangle lies on a rim, and the piece $D$ has no rim at all. Take the height $1$ on $D$ and $0$ on the two copies of $A$. This is a pure tone of the first surface with $\lambda = 0$. In $C$ and in $B$ each of $a$, $b$, $c$ leaves two things alone, so each piece has a rim. There a height with $\lambda = 0$ must be $0$. To see this, multiply the equation by $u$ and add up over the surface. As $u = 0$ on the rim, the sum of the squares of the slopes is $\lambda$ times the sum of $u^2$. For $\lambda = 0$ all slopes are $0$, so $u$ is constant on each piece, and it is $0$ because of the rim. So $0$ is a tone of the first surface and not of the second.

And $D$ itself cannot be coloured. The word $abc$ brings no person back to the beginning, so by the table it has the order $7$. So the $21$ letters of $abcabc\dots$ bring each stone back. But in $D$ each letter leads to a neighbour. The colour would change $21$ times, and that is an odd number. The trick was not only a trick.
:::

For a rim held fast the argument needs a mixing *and* a colouring of both drums. If one of them is missing, it says nothing. What else is known?

(From here on a drum is always bounded and in one piece.)

- *Copies of one piece.* In the pairs of drums in the plane that are drawn in the works that we have read, both drums are made from copies of one piece that are laid down in two ways.
- *Corners.* In the pairs that are drawn in the works that we have read, the drums have corners on the rim, and none of them is convex.
- *Seven.* With fewer than seven things in one piece no group has two pictures with the same fingerprint that do not show the same. We know this from a computer, which has gone through all groups of rearrangements of up to six things, where groups that differ only by the names of the things count once. It compares how many elements two keepers contain from each *class*. (The class of an element $g$ consists of all $aga^{-1}$ with $a$ in the group. Its usual name is conjugacy class.) This is enough: if a keeper $K$ of a thing contains $k$ of the $c$ elements of a class, each element of this class leaves $\frac{nk}{c}$ of the $n$ things alone.

The same coincidence occurs where nobody would look for a drum. Suppose that the $168$ renamings are the symmetries of a field of numbers, more exactly the group of a Galois extension of the rational numbers. The numbers that stay under the keeper of a person form a field of degree seven, and so do those that stay under the keeper of a committee. No isomorphism carries the one field to the other, since the two keepers are not $H$ and $aHa^{-1}$. But let $p$ be any prime number, except the finitely many that are ramified. Then $p$ falls apart into prime ideals of the same degrees in both fields. For these degrees are the lengths of the cycles of a certain renaming, the Frobenius element, once for the people and once for the committees, and as we saw for a single rearrangement, the fingerprint of its powers tells these lengths. (This uses the main theorem of Galois theory and Frobenius's theorem on cycles, which we do not prove.)

## What you have in your hand

- *Keepers.* A picture in one piece is known from a subgroup $H$, and $aHa^{-1}$ gives the same one.
- *A picture shows everything* if no element except $1$ lies in all keepers.
- *Fingerprints.* Count for each element what stays. For a finite group and finitely many things the average is the number of pieces, and if one counts for each subgroup, one knows the whole picture.
- *Mixing.* If a matrix $T$ with an inverse fulfils $TP = QT$ for all elements of the group, the fingerprints agree. Linear equations with $0$ on the right side that are made from the matrices $P$, and from the same operation on every triangle, are carried over to those with $Q$. (If something else stands on the right side, it must be multiplied by $T$ as well.) So even the vibrations of a drum are carried over, if the rim swings freely. For a rim held fast we had to change signs first.
- *What mixing does not see.* Who is the partner of whom. For this there must be equal keepers.

:::answer 3
Two finite pictures of a finite group can agree in the count for every single element and still not show the same. Then one can only be mixed out of the other. The tones of our two drums cannot tell them apart. But one can ask what several elements leave alone together: the $24$ renamings that keep one person have no committee that all of them leave alone.
:::

# Your turn
@ Do these two show the same?

:::try cubes
(a) The $24$ turns of the cube move the $8$ corners. They also move the $4$ long diagonals, and one can take each diagonal twice, as "red" and "blue". Compare the two pictures with $8$ things. (b) Is there a picture of the cube in one piece with $5$ things?
+++ Ours
(a) They have different fingerprints. The number of pieces is $1$ for the corners and $2$ for the coloured diagonals, and it is the average of the fingerprint. For example a half turn about an axis through the middles of two edges leaves no corner in its place, but two diagonals, so four coloured ones.

(b) No. The number of things in one piece is $\frac{24}h$ for a subgroup with $h$ elements, and $5$ does not divide $24$.
:::

:::try walks
Two networks of seven towns each. In the first there are roads with the names $a$, $b$, $c$ as in the left drum: a road $a$ joins $2$ and $3$, and so on, and where a letter does not lead to another town there is a road from the town to itself. The second network is made in the same way from the right drum. A *round trip* begins at a town, follows some roads and ends where it began. Show that for all $i, j, k$ both networks have equally many round trips that use $i$ roads $a$, $j$ roads $b$ and $k$ roads $c$. And are the two networks the same?
+++ A hint
A trip is a town and a word.
+++ Ours
A trip is given by the town where it begins and by a word made of the letters $a$, $b$, $c$. It is a round trip exactly if the word carries this town to itself. So the number of round trips is the sum of a number for each word with $i$ letters $a$, $j$ letters $b$ and $k$ letters $c$, namely the number of towns that the word leaves alone. Each word is a renaming, and the fingerprints agree. So the sums agree too.

Leave out the roads from a town to itself. Then in each network just one town has three neighbours. Two of these have no other neighbour, and the third is the beginning of a long arm with four towns. On the left this is the town $7$, and the long arm begins with the road $c$ to $2$. On the right it is the town $3$, and the long arm begins with the road $a$ to $1$. So with the names of the roads the networks are different. Without the names they are the same!
:::

:::try planes
Let $q$ be a whole number, $q \ge 2$. In a *plane of order $q$* there are $n = q^2 + q + 1$ points and as many lines. Each line has $q + 1$ points, through each point go $q + 1$ lines, and any two points lie on exactly one line. The seven people are the case $q = 2$. Show for every group that moves the points and carries lines to lines: each element leaves as many lines in their places as points.
+++ A hint
Find the secrets of the points from the sums on the lines.
+++ Ours
Let each point have a number, and let $S$ be the sum of all. Add the sums of the $q + 1$ lines through the point $x$. The number of $x$ is counted $q + 1$ times and each other number once. So the result is $q$ times the number of $x$, plus $S$. And all sums together are $(q+1)S$. So one can find the number of $x$, since $q \neq 0$. So the matrix $T$ that makes the sums on the lines out of the numbers has an inverse. It is square, because there are as many lines as points. A renaming carries the points of a line to the points of a line, so $TP = QT$. The law on mixing says the rest.
:::

:::try forget
*Forgetting can make a thing harder to show.* Take three squares, and let $G$ consist of all motions of the three squares, each one moved for itself. These are $8^3 = 512$ elements, and $12$ things show them all, the corners. Now call two elements of $G$ equal if they differ only by half turns of the squares, an even number of them. This gives a group $\bar G$ with $128$ elements. Show that every picture that shows all of $\bar G$ has at least $16$ things, and that $16$ are enough.
+++ A hint
Let $z$ be the element that is left of a half turn of a single square. Show that $ab = ba$ or $ab = zba$ for all $a, b$ in $\bar G$, and that each $a$ has the square $1$ or $z$. Which elements commute with all others?
+++ Another hint
Some thing is moved by $z$. Let $H$ be its keeper. Show that all elements of $H$ commute. Look at $\bar G$ up to $z$: these classes are lists of six signs. How many different classes can one have if elements chosen from them commute with each other in $\bar G$ itself?
+++ Ours
For a single square with the motions $D$ the half turn $h$ commutes with everything, and $D$ up to $h$ has four elements in which all squares are $1$. So in $D$ always $ab = ba$ or $ab = hba$, and $a^2 = 1$ or $h$. In $\bar G$ the half turns of the three squares are all equal to $z$, and a product of two of them is $1$. So the first part of the hint follows. Up to $z$ the group is a space $V$ with $2^6$ elements, six coordinates $0$ or $1$, two for each square.

Let $\beta(a, b) = 0$ if $ab = ba$, and $1$ if $ab = zba$. This depends only on the classes of $a$ and $b$ in $V$, and $\beta(aa', b) = \beta(a, b) + \beta(a', b)$, where one adds modulo $2$, because $z$ commutes with everything. If $a$ is not $1$ or $z$, its part in some square is neither $1$ nor $h$, and in $D$ some element does not commute with it. So for each class other than $0$ there is a $b$ with $\beta(a, b) = 1$.

*At least 16.* The element $z$ must move some thing. Let $H$ be its keeper, so $z$ is not in $H$. If $a, b$ are in $H$, then $aba^{-1}b^{-1}$ is in $H$ and is $1$ or $z$. So it is $1$. So $H$ is commutative, and its classes form a subspace $W$ of $V$ with $\beta = 0$ on $W$. Different elements of $H$ have different classes, since $z$ is not in $H$. If $W$ has the dimension $w$, the condition $\beta(a, b) = 0$ for all $a$ in $W$ consists of $w$ independent equations for $b$, so its solutions have the dimension $6 - w$. They contain $W$. So $w \le 6 - w$ and $w \le 3$. So $H$ has at most $8$ elements, and the thing is carried to at least $\frac{128}8 = 16$ things.

*16 are enough.* Choose a mirror in each square. These three mirrors generate a subgroup $H$ with $8$ elements, and $z$ is not in it. The things are the $16$ sets $aH$. The elements that leave all of them alone form a normal subgroup $K$ of $\bar G$, as we saw at the beginning. It lies in $H$, because it leaves the thing $H$ alone. If $a$ is in $K$ and $a \ne 1$, then $a \neq z$, so there is a $b$ with $ab = zba$. Then $b^{-1}ab = za$ is in $K$, and so is $z$. But $z$ is not in $H$. So $K = 1$.
:::

## Still open

[Can one hear the shape of a convex drum? Can one hear the shape of a drum with a smooth rim?](https://arxiv.org/abs/2406.18369) As before, a drum is bounded and in one piece. Nobody knows two convex drums, or two drums with a smooth rim, in the plane with different shapes and the same tones, and nobody knows whether there are any. The circle can be heard: among all drums with the same area whose rim is not too wild (bounded, with a Lipschitz rim) it has the lowest first tone, and no other shape has a first tone as low. This is the theorem of Faber and Krahn. So if such a drum has the tones of a circle, it is one, since one can hear the area too.

And there is a question on the smallest pictures. A group is given by a few rearrangements of many things. How can a computer find the smallest number of things that show it? A fast way is known [if the group has no commutative normal subgroup except the trivial one](https://arxiv.org/abs/2501.16039). For groups in general none is known. (For the clocks we have found one.)

:::ours
A group is not something that one can look at. One sees the things that it moves. If one sees too few, a part of the group stays in the dark. If one sees enough, one can still have different pictures of the same group, and a picture in one piece is nothing else than a family of subgroups $aHa^{-1}$. If one chooses a thing in it, one gets one of them, its keeper.

The simplest thing to do with a picture is to count what stays. If the group and the picture are finite, this says much. It gives the number of pieces, and for a single rearrangement it says everything. But for the seven people and the seven committees all numbers agree, and still there is no way to pair people with committees that every renaming respects.

What there is instead is a mixture. From the numbers of the people one gets the sums of the committees, and back again. Every renaming goes along with the sums, and so do the rules at the sides of the triangles, once the signs are right. This is why two drums can have the same tones and different shapes. The skin obeys these rules. The sums give back the number of each person, but they give no partner for each person that all renamings respect.
:::
