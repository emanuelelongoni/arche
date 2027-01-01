title: The same place again
question: Which worlds look the same from inside?
design: coverings
needs: a little counting with networks; that a closed line may be pulled about without being torn; shuffles of finitely many cards
colour: #1f6f78
form: chapters

# A hall with four doors
@ Whose back is that?

You stand in an empty hall. There is an open door in each of its four walls. You look through the door in front of you, and behind it you see a hall just like yours. Somebody stands in it, with their back to you. You raise your left hand. So do they.

You go through the door, and you come in again through the door at your back. There is only one hall. Whoever leaves it on one side enters it on the opposite side.

:::answer 0
Before you calculate anything, a first answer. **Which worlds look the same from inside?** Somebody wakes up in a world that they do not know. They can walk and look, but they cannot leave a mark. What can they find out about their world, and what will they never find out?
:::

:::piece hall
:::

*Walk about in the hall.* The strong frame is the hall as somebody sees it who knows better. All the other frames are what *you* see. Then choose the other rule for the doors.

Light also goes through the doors. So you see yourself again and again, and each picture stands where a walk without any trick would lead you. What you see looks like an endless field with a copy of the hall at every place. We call this field the *unfolded* hall.

:::try seen
For this task take the first rule for the doors again, without the mirror. The hall is $3$ metres wide and $4$ metres long, and the walls are of glass, so that they do not hide anything. Where do you see pictures of yourself? How many of them are at most $10$ metres away? And how many of these can you really see, if a nearer picture hides a farther one exactly behind it?
+++ A hint
Go $a$ times through the door on the right and $b$ times through the door in front. How far have you gone, as the crow flies?
+++ Another hint
When does the picture $(a, b)$ stand exactly behind another one?
+++ Ours
The picture $(a, b)$ stands $3a$ metres to the right and $4b$ metres ahead, for any whole numbers $a$ and $b$ that are not both $0$. We need $9a^2 + 16b^2 \le 100$.

For $b = 0$ this holds for $a = \pm1, \pm2, \pm3$. For $b = \pm1$ we need $9a^2 \le 84$, so $|a| \le 3$, and these are $7$ pictures each. For $b = \pm2$ we need $9a^2 \le 36$, so $|a| \le 2$, and these are $5$ each. For $|b| \ge 3$ there is none. Together there are $6 + 14 + 10 = 30$ pictures.

The picture $(a, b)$ is hidden if $a$ and $b$ have a common factor $d > 1$. Then $(\frac ad, \frac bd)$ stands nearer in the same direction. Otherwise it is not hidden: there are then integers $u$ and $v$ with $ua + vb = 1$, and if a picture stood at $(ta, tb)$ with $0 < t < 1$, then $t = u \cdot ta + v \cdot tb$ would be an integer. For $b = 0$ only $a = \pm1$ remains, for $b = \pm1$ all $14$ remain, and for $b = \pm2$ only the odd $a$, that is $\pm1$. So you see $2 + 14 + 4 = 20$ pictures.
:::

:::try size
Keep the first rule for the doors, without the mirror. You do not see any walls, and you do not know the size of the hall. But exactly one lamp hangs in it, and you can see all pictures of the lamp up to every distance that you like. How do you find out the area of the hall as exactly as you want?
+++ A hint
Give to each lamp one copy of the hall.
+++ Ours
Count the lamps up to the distance $R$, say there are $N(R)$. Put round each of these lamps the copy of the hall in which it hangs. The copies do not overlap. Let $d$ be the largest distance between two points of the hall, and let $R \ge d$. Then all these copies lie in the disc with the radius $R + d$, and they cover the disc with the radius $R - d$. So with the area $A$ of the hall
$$\pi(R - d)^2 \le A \cdot N(R) \le \pi(R + d)^2 .$$
So $\dfrac{\pi R^2}{N(R)}$ comes as near to $A$ as you like, if $R$ is large enough.

When may you stop? You do not know $d$, but you can find a number $D \ge d$. Take two arrows $u$ and $v$ from lamps to other lamps that do not point along the same line. At least one of them goes at least one width to the side, and at least one goes at least one length ahead or back. So $D = \sqrt{|u|^2 + |v|^2}$ is at least as large as the diagonal $d$. For $R \ge D$ the area lies between $\frac{\pi(R - D)^2}{N(R)}$ and $\frac{\pi(R + D)^2}{N(R)}$. Stop when these two numbers are as near to each other as you want.
:::

So one can learn the size of a world from the pictures of a lamp, if one knows that there is only one. And if there are no lamps, and no light? This is the question from now on. In the unfolded hall somebody who only looks at near things would live just as in the hall itself. The two worlds are different, and from inside they look the same.

:::try mirror
Now the rule is another one. The doors on the left and on the right are as before. But whoever leaves in front comes in again from behind *mirrored*: what was at the left wall is now at the right wall. Which of your pictures raise the left hand? Show that there is a hall of the first kind, with twice the length, in which one sees just the same. For this each lamp and each person of the short hall must stand in it twice, once as before and once mirrored, and both must always move together.
+++ A hint
Go through the front door twice.
+++ Ours
Let the hall be $3$ wide and $4$ long, and measure from the middle line, so that you stand at the place $(x, y)$. The picture $(a, b)$ stands at $(x + 3a,\, y + 4b)$ if $b$ is even, and at $(-x + 3a,\, y + 4b)$ if $b$ is odd. For each passage through the front door mirrors once. So the pictures with even $b$ raise the same hand as you, and those with odd $b$ the other one.

Take a hall that is $3$ wide and $8$ long, with the first rule. Its rear half is the old hall, and its front half is the old hall in the mirror. Whoever walks through both halves has been mirrored twice, and that is not at all. So all pictures come out the same, if the lamps and the persons in the front half are the mirrored ones of the rear half and move with them. Over each place of the short hall lie two places of the long one.
:::

Could our own universe be such a hall? One would see the same region of the sky in different directions. In 2003 Jean-Pierre Luminet and others [proposed a world](https://en.wikipedia.org/wiki/Homology_sphere) in the form of a dodecahedron, in which whoever leaves through one of the twelve faces comes in again through the opposite one, a little turned. Others searched the oldest light in the sky for pairs of equal circles. [They found none](https://www.quantamagazine.org/cosmologists-try-a-new-way-to-measure-the-shape-of-the-universe-20250127/). This does not exclude every such world. A search finds only circles of the sizes and at the places for which it looks, and only if they are clear enough. In the world with the dodecahedron the shortest way round is equally long from every place. For one gets this world from the quaternions of length $1$, if one counts two of them as one place when a certain group of $120$ such quaternions carries one to the other by multiplication from the left. Multiplication from the right respects this and keeps all distances, and it carries each place to each other one. In some other worlds the shortest way round depends on the place. Take the hall with the mirror, but $10$ metres wide and $1$ metre long. On its middle line your nearest picture is $1$ metre away, and one metre beside the middle line it is $2$ metres away.

# Evenly above
@ How does a walk below become a walk above?

Take away everything that is not needed. A *net* consists of at least one room, and of corridors. Each corridor has two ends, and each end is a door in a room. A corridor may lead back into the room where it begins, and two rooms may be joined by several corridors. Each room has finitely many doors. If we say that each room of some group is joined to each other one, we mean by exactly one corridor, and that there are no further corridors. If we say that each room of one group is joined to each room of another group, we also mean by exactly one corridor for each such pair, and that there are no further corridors, not even within a group.

A net $M$ lies *evenly over* a net $N$ if each room and each corridor of $M$ belongs to one of $N$ in the following way. The two ends of a corridor above belong one to one to the two ends of the corridor below, even if these are two doors of the same room. A door above is in a room that lies over the room of the door below. And **the doors of each room above belong one to one to the doors of the room below.** So somebody above, who opens a door, finds just what somebody below finds who opens the corresponding door.

:::piece walk
:::

*Send the walker below into another room.* The walker above goes with them. Below there are four rooms, and each is joined to each other one by one corridor. Above there are eight, and those with the same colour lie over the same room. Go below once round a triangle. Where is the walker above?

:::law Walks go up in one way
Let $M$ lie evenly over $N$. Choose a room above the room in which a walk begins. Then there is exactly one walk above that begins in the chosen room and lies over the walk below.
:::

There is nothing to do but to go door by door. In the room above in which the walker stands there is exactly one door over the door that is chosen below. For coverings of surfaces and other spaces, that is, maps that lie evenly in the same sense, it is true as well. There one cuts the path below into finitely many pieces, each so short that over the place where it runs there are only separate copies of this place.

:::read R:dev.top.coverings.homotopy-lifting.ant-and-shadow | What can be lifted?
How a path below is followed by an ant above, and how the ant may fall off if the wire has an end.
:::

:::try number
The net below is in one piece: from each room one can walk to each other one. Show that there are equally many rooms over each room below. This number is the number of *sheets*.
+++ A hint
Take a walk below from $x$ to $y$, and let everybody above $x$ set out at the same time.
+++ Ours
Take a walk below from $x$ to $y$. Each person in a room over $x$ follows it above, and arrives in a room over $y$. If they then follow the same walk backwards, they return to their old room, since there is only one walk above with a given beginning. So "follow the walk" and "follow it backwards" undo each other. They pair the rooms over $x$ with the rooms over $y$.
:::

:::try return
A closed walk below begins and ends in the room $x$. The walkers above $x$ all follow it. Show that they only change places. Let the number $n$ of sheets be finite. Find a number of repetitions after which everybody is back at the old place for certain.
+++ A hint
Follow one walker, and write down their room only at the end of each repetition. When does the old room appear again?
+++ Ours
By the pairing of the last task, now with $y = x$, no two walkers arrive in the same room, and each room over $x$ is reached. So the walk shuffles the $n$ rooms over $x$.

Look at one walker only at the end of each repetition. They are in different rooms over $x$, until they are for the first time in one where they have been before. This must be the first one, for otherwise two walkers would have come into the same room from two different ones. So each walker is back after $k$ repetitions with some $k \le n$, and also after each multiple of $k$. The number $1 \cdot 2 \cdots n$ is a multiple of all these $k$. After so many repetitions everybody is back.
:::

:::read R:dev.top.coverings.criterion.two-impossible-roots | What does a loop do to the points above it?
What these shuffles say about roots of functions, and when a whole map can be lifted.
:::

## A flat world over one that is not flat

The corners and edges of a dodecahedron form a net with $20$ rooms and $30$ corridors. Now let opposite corners count as the same room, and opposite edges as the same corridor. There remain $10$ rooms and $15$ corridors, with three doors in each room. This is the *Petersen graph*. [Alfred Kempe described it in 1886, and Julius Petersen in 1898](https://en.wikipedia.org/wiki/Petersen_graph).

:::piece solid
:::

*Turn the solid.* Corners with the same number are opposite. Choose a number, and look at the rooms next to it. At the opposite corner you find the same numbers, three on the dodecahedron and five on the icosahedron.

:::try flat
The net of the dodecahedron can be drawn on a sheet of paper without crossings: put it on a ball and prick the ball in one face. Show that the net with $10$ rooms below it cannot. You may use Euler's rule. If a finite net in one piece is drawn on a sheet without crossings, then $V - E + F = 2$, for $V$ rooms, $E$ corridors and $F$ regions, the outer one included.
+++ A hint
How long is a closed walk below at least, if it has at least one corridor and never turns back on the spot?
+++ Another hint
On the dodecahedron a corner and its opposite one are $5$ edges apart.
+++ Ours
Take a closed walk below with at least one corridor that never turns back on the spot. Above it a walk leads from a corner to the same corner or to the opposite one, and it does not turn back either.

From a corner one comes with one step to $3$ corners and with two steps to $6$ others, all different, as one can see on the solid. A way round with at most $4$ edges would lead in two ways to a corner at most two steps away. So there is none. These $1 + 3 + 6 = 10$ corners carry ten different numbers on the solid. So no two of them are opposite, and the corners opposite to them are the other ten. These are the corners at most two steps away from the opposite corner. So the opposite corner is at least $2 + 1 + 2 = 5$ steps away. In both cases the walk above has at least $5$ edges. So below, too, each way round has at least $5$ corridors.

If the net below were drawn without crossings, there would be $F = 2 - 10 + 15 = 7$ regions. If one walks along the border of a region, one never turns back on the spot, since each room has three doors, and the next corridor of the border belongs to another door than the last one. So each region would have at least $5$ corridors at its border, and each corridor has two sides. So $2 \cdot 15 \ge 5 \cdot 7$, that is $30 \ge 35$. This is wrong.
:::

So somebody can live in a flat world and see nothing else, at each step, than somebody in a world that cannot be drawn flat.

# What must multiply
@ Over which worlds can a ball lie?

A net is large and hard to survey. But some numbers can be carried from below to above without any drawing. If there are $n$ sheets, there are $n$ rooms over each room and $n$ corridors over each corridor.

:::try loops
In a finite net in one piece one may close corridors as long as the net stays in one piece. How many corridors can be closed? Call this number $L$, the number of independent ways round. Show: if a net in one piece with the number $L'$ lies evenly over it with a finite number $n$ of sheets, then
$$L' - 1 = n\,(L - 1) .$$
+++ A hint
When no further corridor can be closed, how many are left?
+++ Ours
Close corridors until each further one would tear the net. Then there is no way round any more, and what remains is a tree. A tree with $V$ rooms has $V - 1$ corridors, for if one builds it up room by room, each new room comes with one corridor. So $L = E - (V - 1)$ in every order of closing, and $L - 1 = E - V$. Above there are $nE$ corridors and $nV$ rooms. So $L' - 1 = nE - nV = n(L - 1)$.
:::

So let $L \ge 2$. If the world above is in one piece and has finitely many sheets, but at least two, it always has *more* ways round than the one below. This seems strange, for unfolding was meant to undo ways round. It undoes some of them: a closed walk below is no longer closed above if it leads from the chosen sheet into another one. Others remain closed, and out of several sheets new ones are made. If one takes out every turning back on the spot, the closed walks of a net from a given room [are words in $L$ letters](R:dev.top.coverings.graph-free.spider-on-a-cube). Only nets with $L = 1$, such as a ring, have as many above as below when there are two or more sheets. For $L = 0$, that is for a tree, only one sheet is possible, since the number above cannot be negative.

Surfaces can be counted in the same way. From here on a surface is in one piece, it has no rim, and it is closed, that is, it can be put together from finitely many triangles. Divide a surface into finitely many countries, borders and corners. Each border leads from a corner to a corner, and each country could be spread out as a disc, with borders and corners round it. Over a country lie $n$ copies of it. For every closed walk in a disc can be pulled together to a point, so nothing in it can shuffle the sheets.

:::law What multiplies
If a surface lies evenly over another one with a finite number $n$ of sheets, then the number
$$\chi = \text{corners} - \text{borders} + \text{countries}$$
above is $n$ times as large as below.
:::

This number does not depend on how the surface was divided. For the surface of a ball $\chi = 2$. For the surface of a ring, a *torus*, $\chi = 0$. For a ring with $g$ holes $\chi = 2 - 2g$. We take these facts from the study of surfaces.

:::try ball
The surface of a ball lies evenly over another surface. How many sheets can there be? A finite group of rotations and reflections moves the surface of a ball so that no motion except rest leaves any point in its place. How many motions are there at most?
+++ A hint
All points that are moved into each other form one point of a new surface.
+++ Ours
There are only finitely many sheets. For infinitely many points over one place would crowd together somewhere on the ball, and near that point the map would not be even. The surface below is the image of the ball, so it is closed too. So $2 = n\chi$ with an integer $\chi$. So $n$ divides $2$, and there are at most two sheets.

For the second question count all points as the same that are moved into each other. If there are $m$ motions, each point below comes from $m$ different points of the ball. As the motions are finitely many, and none of them except rest leaves the point in its place, a small enough disc round the point is moved off itself by all of them except rest. So the ball lies evenly over the new surface with $m$ sheets, and $m \le 2$. Two motions are possible: rest, and the map that sends each point to the opposite one. There is no other choice. If there are two motions, the second one done twice is rest. So it exchanges a point $v$ with its image $v'$. If $v'$ were not opposite to $v$, the point of the ball in the middle between them would stay in its place.
:::

So the opposite points of the dodecahedron were no accident. A ball can hardly be folded in any other way.

:::try holes
For which $g$ can a ring with $g$ holes lie evenly over a ring with two holes, and with how many sheets? Show also that all that the numbers allow really occur.
+++ A hint
What does $2 - 2g = n \cdot (2 - 2 \cdot 2)$ say?
+++ Another hint
Arrange the holes so that one of them stays in its place when the surface is turned.
+++ Ours
From $2 - 2g = -2n$ we get $g = n + 1$. So a surface with $g$ holes can only lie over it if $g \ge 2$, and it then has $g - 1$ sheets.

It does occur. Take a ring, and put $n$ further handles evenly round its outside. This surface has $n + 1$ holes. Turn it about the axis of the ring by the $n$th part of a full turn, and repeat this. No motion except rest leaves a point in its place, for the axis goes through the hole in the middle. If one counts points as the same that are moved into each other, one gets one sector of the ring, whose two ends are joined, with one handle. That is a ring with two holes. (See also [the theorem on surfaces over surfaces](A:top.surfaces.coverings).)
:::

:::read R:dev.top.sheets.rotations.belt | Where do coverings come from?
Groups that move a space and leave no point near itself, up to a belt that remembers one full turn and forgets two.
:::

:::answer 1
Walks can be carried up, and numbers multiply. **Which worlds look the same from inside?** What would you now ask somebody who claims that they live in a small world?
:::

# The world that forgets nothing
@ What does somebody know who never recognises a room?

An explorer wakes up in a net. In each room they can count the doors, and they always know the door through which they came. But all rooms look alike, and nothing can be marked. What can they learn?

Let them put everything that they could learn into one large picture. They begin in a room $x$. The new rooms are *all walks from $x$ that never turn back on the spot*. The walk that does not go anywhere is the first room. Two walks are joined by a corridor if one of them goes just one corridor further than the other. This is the *unfolded net*. The walk $w$ lies over the room in which it ends.

:::piece unfold
:::

*Unfold a net step by step.* Rooms with the same colour lie over the same room.

:::try tree
Show that the unfolded net lies evenly over the old one, and that in it there is no way round.
+++ A hint
Which doors has the new room $w$? If $w$ is not the empty walk, one of them leads back.
+++ Another hint
Suppose that there is a way round. Take one that is as short as possible, and look at the longest walk among its rooms.
+++ Ours
*Evenly.* Let the walk $w$ end in the room $y$, and let it be not the empty walk. Through each door of $y$ except the one through which it came it can be made one corridor longer. The last door belongs to the shorter walk from which $w$ was made. So the doors of $w$ belong one to one to the doors of $y$. For the empty walk all doors of $x$ lead to longer walks.

*No way round.* Suppose that there is a closed walk with at least one corridor that never turns back on the spot. Take one that is as short as possible. Then its last corridor is not its first one, walked backwards, for otherwise one could leave out both. So it does not turn back at its beginning either. Among its finitely many rooms let $w$ be a longest walk. On the way round one comes to $w$ and leaves it through another corridor. Both of them lead to shorter walks, as no room on the way is longer, and two joined walks never have the same length. But from $w$ only one corridor leads to a shorter walk. This is a contradiction.
:::

:::try above
Let $M$ and $N$ be nets in one piece, and let $M$ lie evenly over $N$. Show that the unfolded net of $N$ also lies evenly over $M$, and that $M$ and $N$ have the same unfolded net.
+++ A hint
Walks go up in one way.
+++ Ours
Choose a room $\tilde x$ of $M$ over $x$. Each walk from $x$ belongs to exactly one walk from $\tilde x$ above it, and one of them turns back on the spot exactly if the other one does. So the two unfolded nets are the same: their rooms are the same walks, and "one corridor further" means the same. The unfolded net of $M$ lies evenly over $M$ by the last task.
:::

The choice of the first room does not matter, if one forgets which room was the first. Unfold $N$ from $x$, and unfold the result once more, from a room over another room $x'$. By the last task this is the unfolded net of $N$ from $x'$. But a net in one piece without a way round is its own unfolded net, since exactly one walk that never turns back leads from its first room to each room. So nothing has changed.

So the unfolded net is the largest of all worlds in one piece that lie evenly over $N$, and it lies over all of them. The explorer cannot know more than it. What they see within $r$ steps is a piece of the unfolded net. To compare two of its rooms, one has to begin afresh in each of them and look equally far. If the two views differ, the rooms lie over different rooms below. But nothing in the unfolded net alone ever proves that two of its rooms lie over the same one, for it is itself a possible world.

:::read R:dev.top.coverings.universal.map-of-walks | Can one unfold a space until no loop is left?
The same construction for a space without corridors, and a space for which it fails.
:::

:::try same
Three worlds: four rooms, each joined to each other one. Then the net of the dodecahedron. And two groups of three rooms, in which each room of the one group is joined to each room of the other one. Can an explorer find out in which of these they are?
+++ A hint
How many doors has each room?
+++ Ours
No. In each of the three worlds each room has three doors. The unfolded net is always the same, the tree in which every room has three doors.
:::

## How long must one look?

If the rooms do not all have the same number of doors, the explorer learns something. We now count how far they look, and not how many corridors they walk. With each step one sees through every door what was seen from the room behind it one step before, and one sees all doors at once. An explorer who walks alone may have to go through many more corridors for this, for example if a room has very many doors. After no step all rooms are alike. After one step they know the number of doors of their room. After two steps they know how many doors the rooms behind these doors have. In general the *kind* of a room after $r + 1$ steps is the list of the kinds after $r$ steps of the rooms behind its doors, without any order.

:::piece kinds
:::

*Look one step further each time.* Rooms with the same colour cannot yet be told apart. Which rooms will never be told apart?

:::try stop
Let there be $n$ rooms in all, in one net or in two. Show: if two rooms are of the same kind after $n - 1$ steps, they are of the same kind after every number of steps.
+++ A hint
How many kinds are there after $r$ steps? What if there are not more after $r + 1$ steps?
+++ Ours
Rooms of different kinds after $r$ steps are also of different kinds after $r + 1$ steps. For $r = 0$ there is nothing to show, and if it holds up to some step, it also holds for the next one, since the lists are then made of finer kinds. So kinds are only divided further, and never united.

If in one step no kind is divided, the next lists are made from the same division as before, and so they, too, divide nothing. From then on it stays as it is. In the beginning there is one kind, and there can never be more than $n$. So at most $n - 1$ steps divide anything, and they come one after the other at the beginning.
:::

:::try kinds
Two rooms of finite nets, in one net or in two, are of the same kind after every number of steps. Unfold each net from its room. Show that the unfolded nets are the same, with the first room of the one over the first room of the other. Why is the reverse also true?
+++ A hint
Build the correspondence from the inside outwards. Which rooms can stand behind the doors?
+++ Another hint
After finitely many steps no kind is divided any more. Work with these last kinds.
+++ Ours
Let us call these last kinds simply the kinds. If two rooms are of the same kind, the lists of the kinds behind their doors are the same, since no further step divides anything.

Now begin with the two rooms $x$ and $u$. Pair the doors of $x$ with those of $u$, so that rooms of the same kind stand behind paired doors. This gives a correspondence up to one step. Suppose that it has been built up to some walk that ends in $y$, and that the corresponding walk ends in a room $v$ of the same kind. The rooms from which one came are also of the same kind. Take the door back away from both lists. The lists are still the same, and the other doors can be paired again. In this way the correspondence grows, as long as there are doors that have not been paired. So in the end each walk from $x$ that never turns back has its partner.

For the reverse note that a net and a net that lies evenly over it have the same kinds, room by room, after every number of steps. This is clear after no step, and each further step only looks through the doors. So a room has the same kind as the first room of its unfolded net. If the unfolded nets are the same, with first room over first room, so are the kinds.
:::

When may the explorer stop? Suppose that somebody has told them that the world has at most $m$ rooms. Then they know after $2m - 1$ steps all that they will ever know. For their world and any other possible one have at most $2m$ rooms together. Without such a bound there is no number of steps that is enough for every world. In a ring of three rooms one sees after $r$ steps just what somebody sees in the middle of a row of $2r + 1$ rooms. Only the next step tells the two apart.

:::try chalk
For this task let the doors of each room have a fixed order round the room, and let the explorer count them from the door through which they came. Give them a single piece of chalk and a sponge, so that at each time one room can be marked. The net is finite and in one piece. Show that they can now draw it, with all its corridors. The drawing has to show which rooms are joined and by how many corridors, also those that lead from a room back into it. It need not show the order of the doors.
+++ A hint
How do they find out whether a walk has led them back into a room that is already on their map?
+++ Ours
For each walk they write down in every room how many doors they went on from the one through which they came. So they can walk it again, and also backwards. They keep a map of the rooms that they know, with a walk to each of them. When they go through a new door, they have to decide whether the room $y$ behind it is one of the known rooms $z$. They mark $y$, walk back to the known part, and follow the known walk to $z$. If they find the mark there, $y$ is the room $z$. If not, they try the next known room. In the end they go back to $y$ and wipe the mark away. So they can say of each door into which room it leads. As the net is finite and in one piece, at some time no door of a known room is left to be tried, and then all rooms are known. Now the net can be drawn, apart from the order of the doors. Between two different rooms there are as many corridors as doors of the one that lead to the other. And the doors of a room that lead back into it belong to corridors with two such doors each.
:::

# One world above both
@ Can two finite worlds hide in a third one?

Two worlds in one piece with the same unfolded net cannot be told apart. More exactly: to each room of the one belongs a room of the other from which everything looks the same. (Within one world the rooms may well look different, such as the middle and the end of a row.) This is a strange statement, for the unfolded net is nearly always endless. Is there also a reason within finite worlds? If a finite net lies evenly over both, the two look the same. For each of its pieces lies evenly over both too, since walks go up, and so both have the unfolded net of this piece. Is this always the reason?

Take four rooms that are all joined to each other, $K_4$, and the two groups of three, $K_{3,3}$. Somewhere above them there would have to be a finite net that lies evenly over both. We build it in three steps, and more generally for any two finite nets in one piece in which each room has $k$ doors, for a number $k \ge 1$.

:::try day
**Day and night.** Take each room twice, once by day and once by night, and let every corridor lead from day to night and from night to day. Show that the new net lies evenly over the old one with two sheets. What becomes of $K_4$?
+++ A hint
A corridor between $x$ and $y$ gives two corridors. What about a corridor from $x$ back to $x$?
+++ Ours
A corridor between $x$ and $y$ gives one from "$x$ by day" to "$y$ by night" and one from "$x$ by night" to "$y$ by day". A corridor from $x$ to $x$ has two doors in $x$. It gives two corridors between "$x$ by day" and "$x$ by night", one for each direction. In every case each door of $x$ belongs to one door of "$x$ by day" and to one of "$x$ by night". So the new net lies evenly over the old one.

From $K_4$ one gets eight rooms with three doors each. "By day" $x$ is joined to the three *other* rooms by night. This is the net of a cube, with "day" and "night" at alternating corners. It is the net on which you have walked before.
:::

:::try paint
**Painted corridors.** In a finite net each room has $k \ge 1$ doors, and each corridor leads from day to night. Show that the corridors can be painted with $k$ colours so that each room has a door of each colour. You may use the marriage theorem: *if for every set $S$ of day rooms there are at least as many night rooms that are joined to $S$, then one can choose for each day room a corridor such that no two of them end in the same night room.*
+++ A hint
Count the corridors that begin in $S$. Where do they end?
+++ Ours
From $S$ there lead $k|S|$ corridors. They end in the set $T$ of all night rooms joined to $S$. In these there are only $k|T|$ doors. So $k|S| \le k|T|$, and $|S| \le |T|$. By the marriage theorem one can choose for each day room a corridor, with different ends. There are as many night rooms as day rooms, since each corridor has one door by day and one by night, and each room has $k$ doors. So each night room, too, has exactly one chosen corridor.

Paint the chosen corridors with the first colour, and take them away. Now each room has $k - 1$ doors, and one goes on.
:::

:::try pairs
**Walk together.** Let $M$ and $N$ be two finite nets with corridors from day to night, both painted with the same $k$ colours in this way. Find a finite net that lies evenly over both.
+++ A hint
Send one walker into $M$ and one into $N$, and let both always go through a door of the same colour.
+++ Ours
The rooms of the new net are the pairs $(x, u)$ of a room $x$ of $M$ and a room $u$ of $N$, both by day or both by night. For each colour one corridor leads from $(x, u)$ to $(x', u')$, where $x'$ stands behind the door of this colour in $x$, and $u'$ behind the door of this colour in $u$. If one goes through a door of the same colour again, one is back. So these are really corridors, and each pair has exactly one door for each colour.

Now forget the second walker. Then the doors of $(x, u)$ belong one to one to the doors of $x$, colour by colour. So the new net lies evenly over $M$, and in the same way over $N$. It need not be in one piece. If $M$ and $N$ were made by day and night from two nets in one piece, go on down to these. Every piece of the new net lies evenly over both of them, since every walk below goes up.
:::

:::piece both
:::

*Two walkers, one in each world.* White rooms are by day, black ones by night. Choose a colour, and both go through a door of this colour. The counter tells how many different pairs of rooms you have met.

Dana Angluin and A. Gardiner proved this for nets with $k$ doors in each room. In 1982 Frank Thomson Leighton [proved it for all](https://arxiv.org/abs/0906.2496).

:::law Two worlds that look the same
Two finite nets in one piece have the same unfolded net exactly if there is a finite net that lies evenly over both.
:::

So whenever an explorer cannot tell two finite worlds apart, there is a finite reason.

:::try least
Show that a finite net that lies evenly over $K_4$ and over $K_{3,3}$ has at least $24$ rooms.
+++ A hint
The rooms fall into two groups $A$ and $B$, as in $K_{3,3}$, and at the same time each room has one of four colours, the room of $K_4$ below it. Count the rooms of one colour in each group.
+++ Another hint
Let $a$ be the number of the red rooms in $A$ and $b$ that of the red rooms in $B$. How many red neighbours has a room that is not red?
+++ Ours
Let there be $n$ sheets over $K_{3,3}$. Then $A$ and $B$ have $3n$ rooms each, and every corridor leads from $A$ to $B$. Paint each room with the colour of the room of $K_4$ below it. Then the three neighbours of a room have the three other colours.

Let $a$ be the number of red rooms in $A$ and $b$ the number of red rooms in $B$. Each room in $A$ that is not red has exactly one red neighbour, and it lies in $B$. Each red room in $B$ has three neighbours in $A$, and none of them is red. So
$$3n - a = 3b, \qquad \text{and in the same way} \qquad 3n - b = 3a .$$
The difference of the two equations is $b - a = 3(b - a)$. So $a = b$, and $3n = 4a$. So $3n$ is divisible by $4$ and by $3$, and thus by $12$. So $A$ and $B$ have at least $12$ rooms each.

With the pairs one gets just $24$ rooms: $4$ rooms by day with $3$ rooms by day, and the same by night.
:::

# Is a finite world enough?
@ Can every caught walk be seen in a finite world?

A closed walk is *caught* if it cannot be pulled together to a point, and otherwise it is *loose*. In a net it can only be pulled together where it turns back on the spot. Take out every such place, one after the other. The walk is caught if something is left.

A closed walk with at least one corridor that never turns back on the spot is not closed in the unfolded net. There it leads from one room to another one. But the unfolded net is endless. Is it enough to go up into a finite world?

:::try finite
A finite net in one piece is given, and in it a closed walk with at least one corridor that never turns back on the spot. Construct a finite net evenly above it in which a walk over this one is not closed. You may use the following. *Take a word made of letters and reversed letters in which no letter stands beside its own reverse, and which is not empty. Then there are finitely many cards and a shuffle for each letter, such that a card is moved if one does the shuffles one after the other in the order of the word, from left to right.* (This is proved by [prescribing the way of one card](A:grp.letters.row-of-points). There the last letter acts first. So take there the word with its letters in the reverse order.)
+++ A hint
Close corridors until a tree remains. Give a letter to each corridor that was closed.
+++ Another hint
Take one copy of the tree for each card. Where must the corridor of the letter $a$ lead from the copy number $i$?
+++ Ours
Close corridors until a tree remains that reaches every room. Give to each closed corridor a direction and a letter. Then the walk becomes a word: write the letter if one goes through a closed corridor in its direction, and the reversed letter if one goes against it.

In this word no letter stands beside its own reverse. For between the two passages one would walk only in the tree, from a room back to the same room, without turning back on the spot. In a tree this is only possible by staying there. But then one would turn back on the spot after all. For the same reason the word is not empty.

Now take the cards and the shuffles. Take one copy of the tree for each card $i$. If the closed corridor with the letter $a$ leads below from $y$ to $z$, then above let it lead from $y$ in the copy $i$ to $z$ in the copy into which the shuffle $a$ carries the card $i$. As a shuffle carries each card to one place and each place gets one card, each room above has just the doors that it needs. So the new net lies evenly over the old one. A walk above the given one ends in the same room of the tree, but in the copy that the word gives. For the card that is moved it is not closed. If the new net is not in one piece, take the piece in which this walk runs.
:::

So for finite nets finite worlds are enough: for each closed walk that is caught there is a finite world above and a room in it from which the walk above ends in another room.

For more general spaces this may fail completely. Here is one that is made of rings and discs. Bend a wire into four rings $a$, $b$, $c$, $d$ that begin at the same point. Sew in four discs, one for each of the following rules. Its rim runs along the left side and then backwards along the right side. So these closed lines become loose, and
$$a\,b\,a^{-1} = b\,b, \quad b\,c\,b^{-1} = c\,c, \quad c\,d\,c^{-1} = d\,d, \quad d\,a\,d^{-1} = a\,a$$
holds for closed lines that begin and end at the common point and may be moved with their ends held. By a theorem of van Kampen every such closed line can be moved into a word in the four rings and their reverses. Two words give lines that can be moved into each other exactly if finitely many steps of two kinds lead from one word to the other. One may replace one side of a rule by its other side anywhere in the word. And one may put in or take out a letter together with its reverse beside it. Graham Higman proved [two things about these rules](A:grp.trees.higman). There are infinitely many closed lines from the common point of which no two can be moved into each other with the ends held. And four shuffles of finitely many cards that obey the rules must all do nothing.

:::try hide
A space with at least one point is in one piece, and it lies evenly over this space with finitely many sheets. Show that it has exactly one sheet.
+++ A hint
What do the four rings do to the points over their common point?
+++ Ours
Let $n \ge 1$ points lie over the common point $p$. Each closed line from $p$ shuffles them, as walks did with rooms. A line along the rim of a disc does nothing to them. For it can be pulled together over the disc, with its ends held at $p$. While it is pulled, the line above it from a given point moves without a jump, and its end is always one of the $n$ separate points. So the end stays where it is, and at last it is the beginning. So the shuffles that belong to $a$, $b$, $c$ and $d$ obey the four rules, if one does shuffles in the order in which one walks. With this way of putting them together the shuffles of $n$ points are a finite group too. By Higman's theorem they do nothing.

So whoever sets out above from one of the $n$ points and follows any closed line below comes back to the same point. As the world above is in one piece, one can walk from each of the $n$ points to each other one. Below this is a closed line, which can be moved into the four rings. So $n = 1$.
:::

Many spaces can be unfolded like nets, and this one is among them. For it is in one piece, and round each point there are neighbourhoods as small as one likes that can be pulled together to this point: a small disc inside one of the four discs, some half discs that meet along a piece of wire, or some sectors that meet at the common point. A place above is a way from the common point to a place below, and two ways count as one if one can be moved into the other with its ends held. Over this space the unfolded world has infinitely many sheets, and a world in one piece that lies evenly over it, and that has at least one point, has either infinitely many sheets or just one. Here an explorer who only knows worlds with finitely many sheets would never find out by a change of sheet that something is caught.

Take a world that can be unfolded. Between it and its unfolded world there are usually many others in one piece. Choose a room below, and in such a world in between a room above it. The closed walks from the room below that are closed above, too, if one begins in the chosen room, tell which of the worlds in one piece it is.

:::read R:dev.top.coverings.classification.twelve-ways | How do coverings match subgroups?
Which worlds lie between. Over the hall with four doors, with the first rule and without a mirror, there are twelve in one piece with six sheets.
:::

:::read R:dev.top.coverings.deck.no-rule-for-the-roots | Are the sheets of a covering alike?
Sometimes the world above can be moved so that each sheet comes to each other one, and sometimes nothing can be moved at all. The three roots of an equation show the second case.
:::

:::answer 2
Unfolded worlds, kinds, a finite world above two others. **Which worlds look the same from inside?** What can be found out by walking, and what only with a piece of chalk?
:::

# Where the sheets meet
@ What if a few points have too few above them?

Many maps are nearly even. Let $n \ge 2$ be an integer, and send each complex number $z$ to $w = z^n$. Over each $w \ne 0$ lie $n$ numbers. But over $0$ there is only one. The sheets grow together there. If one adds one point $\infty$ to the plane of the complex numbers, one gets the surface of a ball, and over $\infty$ there is also only one point.

In such cases the law of multiplying can be repaired. Divide the surface below into countries, borders and corners, and let all exceptional points be corners. Over each country and each border there are $n$ copies, just as before. Only corners are missing. If a corner has only $m$ points above it, write down $n - m$ missing ones.

:::law What is missing
Let a closed surface lie over another one with a finite number $n \ge 1$ of sheets, evenly except over finitely many points. Near *every* point above one of these, let the map look in suitable coordinates like $z \mapsto z^e$ near $0$, with an integer $e \ge 1$. So $e$ sheets grow together there, and $e = 1$ means that nothing special happens. Then only finitely many points lie above each point, and
$$\chi_{\text{above}} = n \cdot \chi_{\text{below}} - (\text{number of missing points}) .$$
:::

:::piece skewer
:::

*Turn the ring by half a turn about the skewer.* The skewer goes into the ring and out again, twice, so it meets the surface in four points. The half turn exchanges the points with the same number.

:::try skewer
Count each two points of the ring as one that the half turn exchanges. What surface does one get, if it is in one piece, without a rim, and a ring with $g$ holes for some $g \ge 0$? (For $g = 0$ this is a ball.)
+++ A hint
How many points are missing?
+++ Ours
The ring lies over the new surface with two sheets. Over each of the four points on the skewer there is only one point, so four points are missing. So $0 = 2\chi - 4$, and $\chi = 2$. From $2 - 2g = 2$ we get $g = 0$. *It is the surface of a ball.*

The question supposed that the new surface is a ring with $g$ holes. This can be seen as follows. Near one of the four points the half turn is a half turn of a small disc, and $z \mapsto z^2$ makes a disc again out of it. Every other point has a small disc that is moved off itself. So the new surface has no rim, and it is closed and in one piece, as the image of the ring. The half turn does not mirror small pieces of the ring. So on the new surface, too, left and right can be told apart everywhere. By the classification of surfaces it is a ring with $g$ holes for some $g \ge 0$.
:::

:::try poly
Let $p$ be a polynomial with complex coefficients of the degree $n \ge 1$. It sends the ball to the ball, with $n$ sheets, and $\infty$ is the only point over $\infty$. At most how many numbers $w$ are there for which $p(z) = w$ has fewer than $n$ solutions? Is this number reached?
+++ A hint
How many points are missing in all?
+++ Ours
Above and below $\chi = 2$. So $2 = 2n - (\text{missing})$, and $2n - 2$ points are missing. Over $\infty$ there are $n - 1$ missing ones. So over all other points together $n - 1$ are missing. For each exceptional $w$ at least one is missing. So there are at most $n - 1$ such numbers $w$.

The number $n - 1$ is reached for each $n \ge 2$, for example by $z^n - nz$. Its derivative is $0$ at the $n - 1$ numbers $\zeta$ with $\zeta^{n-1} = 1$. There its values are $(1 - n)\zeta$, and they are all different. For $n = 1$ there is no such $w$.

One can also see it like this. If a root of $p(z) - w$ has the multiplicity $e$, then $e - 1$ points are missing there. If $e > 1$, the derivative of $p$ has at the same place a root of the multiplicity $e - 1$. And the derivative has $n - 1$ roots in all, counted with multiplicity.
:::

:::try fermat
**A theorem of Fermat for polynomials.** Let $x$, $y$ and $z$ be polynomials with complex coefficients in one variable, none of them $0$ and not all three constant multiples of one polynomial. Show that
$$x^n + y^n = z^n$$
is impossible for $n \ge 3$.
+++ A hint
Look at $f = \left(\frac xz\right)^n$ as a map from ball to ball. How many points lie over $0$, over $\infty$ and over $1$?
+++ Another hint
Let $\frac xz$ have $D$ sheets. Then $f$ has $nD$ sheets. But over $0$, over $\infty$ and over $1$ there are at most $D$ points each.
+++ Ours
Suppose that the equation holds. The quotient $\frac xz$ is not constant. For if $x = cz$ with a number $c$, then $y^n = (1 - c^n)z^n$, and $y$ would also be a constant multiple of $z$. Cancel all common factors of $x$ and $z$. Then $\frac xz$ has a value at each number, and it is $\infty$ where the denominator is $0$. At $\infty$ it has a limit, a number or $\infty$. So it is a map from the ball to the ball. Near every point it is given by a quotient of polynomials whose denominator is not $0$ there, if one looks at $\frac zx$ where the value is $\infty$, and near $\infty$ puts $\frac1s$ for the variable, with $s$ near $0$, and cancels the powers of $s$. We use here [a theorem on such maps](A:geo.riemann-surfaces.degree): if it is not constant, it looks near each point like $z \mapsto z^e$, and it has a certain number $D \ge 1$ of sheets. If one does two such maps one after the other, the numbers of sheets multiply, as one sees over a point where nothing is missing. The map $w \mapsto w^n$ has $n$ sheets, so $f = \left(\frac xz\right)^n$ has $nD$ sheets.

Over $0$ lie the points at which $\frac xz = 0$. These are at most $D$. Over $\infty$ lie the points at which $\frac xz = \infty$, again at most $D$. Over $1$ lie the points at which $\left(\frac yz\right)^n = 1 - f = 0$, that is, at which $\frac yz = 0$. How many sheets has $\frac yz$? The map $1 - f$ has as many sheets as $f$, that is $nD$, and it is the $n$th power of $\frac yz$. So $\frac yz$ has $D$ sheets, and there are at most $D$ such points.

So over these three points at least $3(nD - D)$ points are missing. On the other hand $2 = 2nD - (\text{missing})$, so exactly $2nD - 2$ are missing in all. So
$$3nD - 3D \le 2nD - 2, \qquad \text{that is} \qquad (n - 3)D \le -2 .$$
So $n < 3$.
:::

For $n = 2$ there are solutions, for example $x = t^2 - 1$, $y = 2t$, $z = t^2 + 1$. Fermat's last theorem says that $x^n + y^n = z^n$ has no solution in integers different from $0$ for $n \ge 3$. Its proof took more than three hundred years. For polynomials the reason is that over three places at once too many points are missing.

# Your turn
@ What would you ask an inhabitant?

## Four problems

:::try train
**The train.** A train has been joined into a ring, so that one can walk through all carriages for ever. All carriages look the same. In each one there is a lamp with a switch, and some lamps are on, just as a stranger has left them. You may walk and switch as you like. How do you find out how many carriages there are? You do not know any bound for their number.
+++ A hint
Without the lamps you could not do it. Why? How can one lamp serve as a mark, although others look the same?
+++ Another hint
Switch the lamp of your carriage on. Walk until you see a lamp that is on. It may be yours.
+++ Ours
Without the lamps a ring of $n$ carriages has the same unfolded net for every $n$, an endless row.

Switch the lamp in your carriage on. Go forward and count, until you come to a carriage whose lamp is on, after $n$ steps say. Switch it off, and go back $n$ steps. If the lamp there is off, it was the same carriage. Then there are exactly $n$ carriages, for on the way you have met no other lamp that was on, and so you have not met your own one before. If it is still on, it was another carriage. Now all lamps on the first $n$ steps are off. Go forward again, farther this time, and do the same with the next lamp that is on. Each time one more lamp is switched off, and there are only finitely many. So at some time you come to your own one.
:::

:::try six
**Six rooms.** Each of six rooms is joined to each other one by exactly one corridor, and there are no other corridors. Show that this net cannot be drawn on a sheet without crossings. Show nevertheless that an explorer in it cannot tell it from a net that is drawn on a sheet without crossings and has only twelve rooms.
+++ A hint
There is a solid with twelve corners at each of which five triangles meet.
+++ Another hint
In an icosahedron each corner is joined either to a given corner or to the opposite one, unless it is one of these two.
+++ Ours
There are $6$ rooms and $15$ corridors. Drawn without crossings they would give $F = 2 - 6 + 15 = 11$ regions. Each region has at least $3$ corridors at its border, as no two rooms are joined twice and no corridor leads back into its room. So $30 \ge 33$, and this is wrong.

Take the net of the icosahedron. It has $12$ rooms, and it can be drawn on a sheet, like that of every such solid. Let opposite corners lie over the same room. Let $v$ be a corner and $-v$ its opposite one. The five neighbours of $v$ and the five neighbours of $-v$ are different corners, and together they are all ten others. The neighbours of $-v$ are opposite to those of $v$. So among the five neighbours of $v$ there is exactly one from each of the five other pairs. So the doors of $v$ belong one to one to the five corridors that lead below to the five other rooms. So the net of the icosahedron lies evenly over the net with six rooms, and the unfolded nets are the same.
:::

:::try lengths
**Two ring roads.** One ring road is $1$ kilometre long, the other one $\sqrt2$ kilometres. A road above lies evenly over another one, and now it must also be as long as the piece below over which it lies. Show that no finite road lies in this way over both, though both have the same unfolded road. For which lengths $a$ and $b$ is there one?
+++ A hint
How long is a ring road that lies over the first one with $n$ sheets?
+++ Ours
Both unfolded roads are an endless straight road. A finite road in one piece over a ring is again a ring, and with $n$ sheets it has $n$ times the length. So one needs $n \cdot 1 = m \cdot \sqrt2$ with whole numbers $n, m \ge 1$. This is impossible, since $\sqrt2$ is not a fraction. For the lengths $a$ and $b$ one needs $na = mb$. And if $na = mb$, the ring road of the length $na$ lies over both. So there is a common road exactly if $\frac ab$ is a fraction of whole numbers.

So for roads with lengths, on which no place is marked as a room, there is no theorem like that of Leighton. The unfolded roads are the same, and there need not be a finite road above both.
:::

:::try fourdoors
**Four doors.** In a finite net in one piece each room has four doors. Show that it lies evenly over the net that has a single room and two corridors, each leading from this room back to it.
+++ A hint
One can walk through all corridors, each exactly once, and come back to the beginning. Use this to give each corridor a direction.
+++ Another hint
Now each room has two ways out and two ways in. Split each room into a room for leaving and one for arriving.
+++ Ours
In every finite net in one piece in which each room has an even number of doors there is a closed walk that uses each corridor exactly once. This is Euler's theorem on round walks. Give each corridor the direction in which it is used. As often as the walk comes into a room it also leaves it. So each room has two doors that lead out and two that lead in.

Now take each room twice, once for leaving and once for arriving, and let each corridor lead from "leaving $x$" to "arriving at $y$" if it leads from $x$ to $y$. In this net each room has two doors, and each corridor leads from the one group to the other. So, as with day and night, the corridors can be painted with two colours $a$ and $b$ such that each room has a door of each colour. In the old net this says: from each room exactly one corridor of the colour $a$ leads out and exactly one leads in, and the same holds for $b$.

Below let the two corridors be $a$ and $b$, each with a direction. The single room has four doors: out along $a$, in along $a$, out along $b$, in along $b$. To each of them belongs exactly one door of each room above.
:::

## New, and still open

*Is a flat world above enough?* If a finite net can be drawn without crossings on the surface that one gets from a ball by counting opposite points as one, then a finite flat net lies evenly over it, with two sheets: take on the ball all points over the drawing. (It may be in two pieces.) The dodecahedron and the icosahedron were examples. In 1988 Seiya Negami supposed the reverse for finite nets: [if any finite flat net lies evenly over a net in one piece](https://en.wikipedia.org/wiki/Planar_cover), it can be drawn on this surface. By the work of several people only one net with seven rooms was left to be examined. In December 2026 Rishikesh Gajjala [reported a proof](https://mathworld.wolfram.com/NegamisPlanarCoverConjecture.html) for this last case that was found and checked with much help from computers. At the end of December it had been checked by people only in part. Until others have done so, the question counts as open.

*Our own world.* Take a space of three dimensions in one piece, in which the geometry of school holds near each point, and which has no edge and no gap: every straight way can be continued without end. There are [18 forms](https://arxiv.org/abs/2606.24886) of such spaces, if one does not count different lengths and angles as different forms. Most of them contain ways round. Whether our universe has one of them, or another form with ways round, is not known. If the nearest picture of ourselves is farther away than the places from which the oldest light reaches us, we cannot see it. If space is flat, equal circles exist in the sky as long as it is nearer than twice this distance. For let the oldest light come from the distance $R$, and let the picture be at the distance $d$ with $0 < d < 2R$. In the unfolded space let $g$ be the motion that carries us to this picture and each place to one of its own pictures. It keeps all distances, and it leaves no point where it is. The surfaces of the two balls with the radius $R$ round us and round the picture meet in a circle with the radius $\sqrt{R^2 - \frac{d^2}4}$. We see this circle in the direction of the picture. Now undo $g$. It carries the picture back to us and the circle to a second one of the same size on the surface round us, and this one consists of the same places of our world. We see it in the direction of the point that $g$ carries to us. That is another direction. For this point, too, is at the distance $d$. If the direction were the same, it would be the picture itself. Then $g$ would exchange us and the picture, and the point halfway between would stay where it is. But a search finds them only if it is made for their size and place, and if they are clear enough.

:::found
- From a room above and from the room below it one sees the same, however far one looks. If the net below is in one piece and the net above has at least one room, each room below has such a partner
- A walk below has exactly one walk above it, if the first room is chosen
- With the number of sheets the numbers of rooms and corridors multiply, and so does $\chi$
- A ball lies evenly over another surface with at most two sheets
- The unfolded net is all that an explorer without a mark can know. If they know a bound for the number of rooms, finitely many steps of looking are enough
- Two finite nets in one piece look the same exactly if a finite net lies evenly over both
- For finite nets each caught walk is seen in a finite world, and there are spaces with caught walks for which worlds with finitely many sheets show nothing
- Where sheets grow together, points are missing, and their number is fixed. So for $n \ge 3$ the equation $x^n + y^n = z^n$ holds for polynomials with complex coefficients only if one of them is $0$ or all three are constant multiples of one polynomial
:::

:::answer 3
**Which worlds look the same from inside?** Read your earlier answers. What do you say now, and which single question would you ask somebody in another world to find out whether it could be yours?
:::

:::ours
From inside one sees what is near, and one sees it again after every step. Whoever cannot mark anything finds out nothing else than the unfolded world, in which each closed walk that is caught ends at another place than the one where it began. So two finite nets in one piece look the same exactly if they have the same unfolded net. Then to each room of the one belongs a room of the other with the same view. Other spaces, too, look the same to somebody who only sees near things, if they have the same unfolded world. Suppose that two spaces can be unfolded, that they are in one piece, also near each of their points, and that they are not empty. Then they have the same unfolded world whenever one of them lies evenly over the other, or a third one, not empty, over both. The reason for the third one is as for nets. Take one piece of it. Ways go up, so this piece lies evenly over both spaces. The map from the unfolded world of each space can be lifted to the piece. The lift lies evenly over the piece, too. For round each place below there is a small neighbourhood in one piece over which the unfolded world and the third world both consist of separate copies of it. A copy in the third world that meets the piece lies wholly in it. The lift carries each copy in the unfolded world into a single copy in the piece, and one to one onto it, for both belong one to one to the neighbourhood below. So over each copy in the piece lie separate copies again. As every closed way in them can be pulled together, each can be lifted to the other one, with chosen points over the same point. The two lifts undo each other, because two lifts that agree at one point are equal.

For finite nets a third one can always be found that is finite too. If one knows a bound for the number of rooms, one can decide after finitely many steps of looking whether two of them look the same. For ring roads with lengths a finite world above both need not exist. And there is a space, made of four rings and four discs, that has an infinite unfolded world, though every world in one piece that lies evenly over it with finitely many sheets, and that has at least one point, has exactly one sheet.

What cannot be found out by looking can often be calculated. Sheets multiply the numbers of rooms and corridors, and this forbids most worlds above and below. And let a finite net be in one piece, and let the explorer count the doors of each room in a fixed order round the room, from the one through which they came. Then a single mark that one can set and wipe away again is enough to say *here I have been before*, and to draw the whole net, apart from the order of the doors.
:::
