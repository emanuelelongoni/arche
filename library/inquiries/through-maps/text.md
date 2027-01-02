title: The names fell off
question: What can be seen of a thing through its maps?
design: through-maps
needs: sets and functions, permutations, ordered sets, networks of points and lines, how to follow a proof
colour: #2c5282
form: chapters

# The names fell off
@ Can one find a thing if one only knows how its changes follow one another?

In a drawer there is a thing. Nobody tells you what it is. On the table lies a sheet with letters. Each letter stands for a map from the thing to itself: each point of the thing is sent to some point of it. Once there stood beside each letter what it does. But these notes have fallen off. All that is left is a table that says for any two letters which letter does the same as both, one after the other.

:::piece table
:::

*Press a field.* It says what comes out if one does first the letter above and then the letter on the left. Row and column of a letter are marked.

The first thing has two points, and there are four maps. Begin with it. You do not know the points. You do not even know that there are two. But the table is a witness, and it can be questioned.

:::try four
Find out from the first table which letter does nothing, which one exchanges the two points, and which two send everything to one point. Which of these two is which?
+++ A hint
If one does nothing before a letter, the letter remains. What happens if one does anything at all before a map that sends everything to one point?
+++ Ours
The letter that does nothing leaves every other letter as it is, in its row and in its column. A map that sends everything to one point gives the same whatever was done before: in its row stands only its own letter. There are two such rows. The remaining letter is the exchange, and done twice it gives the one that does nothing.

Which of the two goes to which point, the table does not say. If one exchanges the two points everywhere, the table remains as it is. But this is no loss. It only says that the points have no names.
:::

We write $fg$ for "first $g$, then $f$", so $fg(x) = f(g(x))$. This is the order of the table, the left letter comes second. A map that sends everything to one and the same point is called *constant*.

:::try constant
Let $X$ be a set with at least one point, and let $M$ be a collection of maps from $X$ to $X$ that contains all constant maps and with any two maps $f, g$ also $fg$. Show that $c$ in $M$ is constant exactly if $cg = c$ for all $g$ in $M$. What is $fc$, if $c$ is the constant map to the point $x$?
+++ A hint
In $cg = c$ take a constant map for $g$.
+++ Ours
If $c$ is constant, then $c(g(y))$ is always the same point, so $cg = c$. Conversely let $cg = c$ for all $g$ in $M$. For two points $x$ and $y$ let $g$ be the constant map to $y$. Then $c(x) = c(g(x)) = c(y)$. So $c$ is constant.

$fc$ sends everything to $f(x)$. So it is the constant map to $f(x)$.
:::

With this the points have come back. They were in the table all the time, disguised as maps. And the second part says more: one can read off what each letter $f$ does with them. So nothing is missing any more.

:::law The points are in the table
Let $X$ and $X'$ be sets with at least one point, and let $M$ and $M'$ be collections of maps from $X$ to itself and from $X'$ to itself, each of them with all constant maps and closed under composition. Let $T : M \to M'$ be a bijection with $T(fg) = T(f)\, T(g)$ for all $f$ and $g$. Then there is exactly one bijection $h : X \to X'$ with
$$T(f) = h f h^{-1} \qquad \text{for all } f \text{ in } M .$$
:::

:::try names
Prove it.
+++ A hint
$T$ sends constant maps to constant maps. Why?
+++ Another hint
Write $c_x$ for the constant map to $x$. Apply $T$ to $f c_x = c_{f(x)}$.
+++ Ours
Being constant is a property that can be read off the table, by the last task. So $T$ sends constant maps to constant maps, and as $T^{-1}$ does the same, it is a bijection between them. Let $h(x)$ be the point with $T(c_x) = c_{h(x)}$. Then $h$ is a bijection from $X$ to $X'$.

From $f c_x = c_{f(x)}$ we get $T(f)\, c_{h(x)} = c_{h(f(x))}$. This says $T(f)(h(x)) = h(f(x))$ for all $x$, so $T(f) = h f h^{-1}$.

If $h$ satisfies $T(f) = h f h^{-1}$, then for $f = c_x$ we get $T(c_x) = c_{h(x)}$. So $h$ is determined.
:::

All this depends on the constant maps. What if they are missing?

:::try missing
Somebody writes down only those maps that can be undone. Find two things with a different number of points and collections of such maps, closed under composition, with the same table.
+++ A hint
Two letters are enough.
+++ Ours
Take two points and the two maps "do nothing" and "exchange". Then take three points and the two maps "do nothing" and "exchange the first two". In both cases there are two letters $e$ and $s$ with $ee = ss = e$ and $es = se = s$. Whether a third point stands by and is never moved, the table does not say.
:::

# Which way is up?
@ Can one see an order in a table?

In the drawer there may be more than a heap of points. Let the thing be an *ordered set*: of some pairs of points one is below the other, written $x \le y$. Then not all maps are allowed but only those that *keep the order*: from $x \le y$ follows $f(x) \le f(y)$. The constant maps are among them.

The second table in the piece belongs to three points one above the other. There are ten letters.

:::try ten
Find all ten. Which three are constant? Then pretend that you have only the table, and find the middle point.
+++ A hint
A map is known if one knows where the three points go, and they may not go down.
+++ Another hint
Look for a letter that is not constant, and ask which constants it can turn into which.
+++ Ours
Call the points $1, 2, 3$ and write $f(1) f(2) f(3)$. The maps are $111, 112, 113, 122, 123, 133, 222, 223, 233, 333$. Constant are $111$, $222$ and $333$.

For three different points $x, y, z$ ask: is there a map that sends $x$ and $y$ to one point and $z$ to another? For $z = 1$ there is one, $122$ for instance, and for $z = 3$ there is $112$. For $z = 2$ there is none, since $f(1) = f(3)$ forces $f(2)$ to be the same. So the middle point is the only one that cannot be separated from the two others. This can be seen in the table, as the table contains the constants and what the letters do with them.
:::

So the table knows what is in the middle. Does it also know what is above? It cannot. Turn the whole thing upside down. Then $x \le y$ becomes $y \le x$. Which maps keep the order? The same ones as before. So the table is the same, letter for letter.

:::law The order, except for up and down
Let $P$ and $P'$ be ordered sets with at least one point, and let the tables of all maps that keep the order be the same: there is a bijection $T$ between the two collections of maps with $T(fg) = T(f)\, T(g)$. Then there is a bijection $h : P \to P'$ which keeps the order in both directions, or one which reverses it in both directions.
:::

This is more than one might expect. Nobody has asked for the order. We know only which changes follow one another.

:::try pairs
Let $a < b$ in $P$, and let $z \le w$. Find a map of $P$ that keeps the order and sends $a$ to $z$ and $b$ to $w$. Then let $a$ and $b$ be such that neither is below the other, and let $z < w$. Find a map that sends $a$ to $z$ and $b$ to $w$.
+++ A hint
Two values are enough. Where should the one begin and the other end?
+++ Ours
Let $f(x) = w$ for all $x \ge b$, and $f(x) = z$ for all others. It keeps the order: if $x \le y$ and $f(x) = w$, then $b \le x \le y$, and $f(y) = w$. If $f(x) = z$, then $f(y)$ is $z$ or $w$, and both are $\ge z$.

We have $f(b) = w$. And $f(a) = z$ if $a$ is not $\ge b$. This holds in both cases.
:::

:::try reversal
Now prove the law.
+++ A hint
You have $h$ from the law on points. Choose $a < b$ in $P$ and look at all pairs $(f(a), f(b))$.
+++ Another hint
The same pairs, seen in $P'$, are the pairs $(f'(h(a)), f'(h(b)))$. What are they, if $h(a) < h(b)$? If $h(a) > h(b)$? If neither holds?
+++ Ours
By the law on points there is a bijection $h$ with $T(f) = h f h^{-1}$.

*If there are $a < b$ in $P$.* The pairs $(f(a), f(b))$, for all $f$ that keep the order, are exactly the pairs $(z, w)$ with $z \le w$: they are such pairs, and by the last task each of them occurs. Under $h$ they become the pairs $(f'(h(a)), f'(h(b)))$, for all $f'$ of $P'$.

If $h(a) < h(b)$, these are exactly the pairs $z' \le w'$ in $P'$. So $z \le w$ says the same as $h(z) \le h(w)$. If $h(a) > h(b)$, they are exactly the pairs with $z' \ge w'$, and $h$ reverses the order in both directions.

If neither holds, suppose first that there are $z' < w'$ in $P'$. By the last task both $(z', w')$ and $(w', z')$ would occur, the second with the roles of $h(a)$ and $h(b)$ exchanged. But among the pairs $z \le w$ there are never both $(z, w)$ and $(w, z)$ with $z \ne w$. So in $P'$ no point is below another one, and every map of $P'$ is allowed. Then every map of $P$ would be allowed, also the one that sends $a$ to $b$ and all others to $a$. It does not keep the order, since it exchanges $a$ and $b$. So this case does not occur.

*If there are none in $P$*, then there are none in $P'$ either, otherwise exchange the roles. Then every bijection keeps the order.
:::

Look at the third table, with eleven letters. It belongs to three points, one of which is below the other two. Or it belongs to three points, one of which is above the other two. Nobody will ever find out from the table.

:::read R:dev.cat.maps.known-by-maps.ask-the-identity | What if one knows the maps from everywhere?
Here we know only the maps of a thing to itself. There one knows the maps from all things, and then even up and down can be told apart.
:::

:::answer 0
A first answer. **What can be seen of a thing through its maps?** You have got back points, and an order except for its direction. What made this possible?
:::

# What stays when it is folded
@ How does one see a part of a thing in the table?

Some letters have a peculiarity: if one does them twice, it is the same as doing them once, $ee = e$. Such a map is a *fold*. It lays the thing onto a part of itself, and there it lies still.

:::try lying
Show that $ee = e$ holds exactly if $e(y) = y$ for each point $y$ that occurs as a value of $e$. How many of the ten maps of the three points one above the other are folds, and which parts belong to them?
+++ Ours
$ee = e$ says $e(e(x)) = e(x)$ for all $x$. This is $e(y) = y$ for all $y$ of the form $e(x)$.

In the list only $112$ and $233$ are no folds: $112$ sends $3$ to $2$ and $2$ to $1$, and $233$ sends $1$ to $2$ and $2$ to $3$. So there are eight. To $111, 222, 333$ belong the parts with one point. To $113$ and $133$ belongs $\{1, 3\}$, to $122$ belongs $\{1, 2\}$, to $223$ belongs $\{2, 3\}$, and to $123$ the whole.
:::

Different folds may lead to the same part, like $113$ and $133$, or to parts that look alike, like $122$ and $223$. Does the table know that two parts look alike, without knowing what they look like?

:::law Parts that look alike
Let $P$ be an ordered set, and let $e$ and $e'$ be folds of $P$ that keep the order. There is a bijection between the parts $e(P)$ and $e'(P)$ that keeps the order in both directions, exactly if there are maps $a$ and $b$ of $P$ that keep the order, with
$$b a = e \quad \text{and} \quad a b = e' .$$
:::

:::try alike
Prove it.
+++ A hint
Given a bijection $k : e(P) \to e'(P)$, what is the simplest map of the whole of $P$ that one can make of it?
+++ Another hint
For the other direction calculate $ae$ and $e'a$.
+++ Ours
Let $k : e(P) \to e'(P)$ be such a bijection. Put $a(x) = k(e(x))$ and $b(x) = k^{-1}(e'(x))$. Both keep the order. Since $k(e(x))$ is in $e'(P)$, where $e'$ does nothing, $b(a(x)) = k^{-1}(k(e(x))) = e(x)$. In the same way $ab = e'$.

Conversely let $ba = e$ and $ab = e'$. Then $a e = a b a = e' a$. So $a$ sends the points of $e(P)$ into $e'(P)$: for $x = e(x)$ we have $a(x) = e'(a(x))$. In the same way $b$ sends $e'(P)$ into $e(P)$. On $e(P)$ the map $ba = e$ does nothing, and on $e'(P)$ the map $ab = e'$ does nothing. So $a$ and $b$ are inverse to each other there, and both keep the order.
:::

In the proof the order hardly occurs. It would be the same for networks, for spaces, for groups. Parts that can be folded onto are seen in the table, and one sees even more of them.

:::try own-table
Let $e$ be a fold of $P$ onto the part $Q = e(P)$. Show that the letters of the form $e f e$, with $f$ any letter, have among themselves just the table of the part $Q$.
+++ A hint
What does $efe$ do with the points of $Q$? And which letter belongs to a map $q : Q \to Q$?
+++ Ours
$efe$ sends $Q$ into $Q$. Call this map of the part $q_f$. Since $(efe)(ege) = e\,(f e g)\, e$, and on $Q$ this is first $q_g$ and then $q_f$, the composition fits.

Each map $q : Q \to Q$ that keeps the order occurs: $f = qe$ is a letter, and $e q e e = q e$ acts on $Q$ like $q$. And two letters of the form $efe$ that do the same on $Q$ are equal, because $efe(x) = efe(e(x))$, and $e(x)$ lies in $Q$.
:::

But not every part can be folded onto.

:::try crown
Let $C$ be a finite part of an ordered set $P$ in which of any two points one is below the other, with at least one point. Show that there is a fold of $P$ onto $C$. Then let $P$ have five points: $u$ and $v$ below $m$, and $m$ below $s$ and $t$. Show that there is no fold onto $\{u, v, s, t\}$.
+++ A hint
Send $x$ to the greatest point of $C$ that is not above $x$.
+++ Another hint
Where could $m$ go?
+++ Ours
For $x$ in $P$ let $e(x)$ be the greatest $c$ in $C$ with $c \le x$, and the smallest point of $C$ if there is none. If $x \le y$, each $c \le x$ is also $\le y$, so $e(x) \le e(y)$. For $x$ in $C$ we have $e(x) = x$.

In the second case a fold $e$ leaves $u, v, s, t$ where they are. So $u, v \le e(m) \le s, t$. But none of the four points $u, v, s, t$ is above $u$ and above $v$ and below $s$ and below $t$.
:::

The point $m$ in the middle holds something together, and there is no replacement for it in the rest. Folding shows what in a thing can be spared.

# One cop
@ What does folding have to do with a chase?

A network of points and lines. A cop chooses a point, then a robber chooses one. Now they move in turn, the cop first. Whoever is to move goes along a line to a neighbouring point, or stays. The cop wins if they stand on the same point.

:::piece chase
:::

*Press a point to put the cop there, then a neighbour to move.* The robber always sees where you are, and plays as well as possible.

Two of the four networks are good for the cop, two for the robber. What makes the difference? Let us say that a point is *near* $v$ if it is $v$ itself or joined to it by a line.

:::try corner
Let the network have at least two points, and let the cop be able to win, however the robber plays. Show that there are two different points $v$ and $w$ such that everything that is near $v$ is also near $w$.
+++ A hint
Look at the robber just before the last move that they make.
+++ Ours
Let the cop follow a plan that always wins, and let the robber play so that the chase lasts as long as possible. If the cop can catch them with the first move, wherever they begin, then everything is near the first point $w$ of the cop, and each other point will do as $v$.

Otherwise the robber has a last move. Before it they stand at $v$ and the cop at $w \neq v$. Whatever they do, they are caught by the next move of the cop. They can go to each point that is near $v$. So all these points are near $w$.
:::

We say that $v$ is *covered* by $w$. In particular $v$ is near itself, so it is near $w$, and they are neighbours. Now comes the fold: send $v$ to $w$ and leave all other points where they are. What was near one another stays near one another. For a neighbour $x$ of $v$ is also near $w$.

:::law Folded to a point
On a finite network the cop can win exactly if one can take away covered points, one after another, until only a single point is left.
:::

:::try shadow
Prove it. Let $v$ be covered by $w$, and let $N'$ be the network without $v$. Show that the cop can win on $N$ exactly if the cop can win on $N'$.
+++ A hint
Let $r$ be the fold. If the robber stands at $x$, look at $r(x)$. This is the robber's shadow.
+++ Another hint
If the cop can win on $N$ and has to play on $N'$: let them imagine a cop on $N$, and go where the shadow of this cop goes.
+++ Ours
*From $N'$ to $N$.* The cop plays on $N'$ against the shadow $r(x)$ of the robber. The shadow moves by the rules, since $r$ leaves near points near one another. So some day the cop stands on the shadow. If the robber is not at $v$, they are caught. If the robber is at $v$, the cop is at $w$, and the robber has to move. They reach only points near $v$. These are also near $w$, and the cop catches them.

*From $N$ to $N'$.* The robber plays on $N'$, which is part of $N$. The cop imagines how they would play on $N$, and puts the real cop on the shadow of the imagined one. This is allowed. When the imagined cop catches the robber at $x$, then $x \neq v$, since the robber never goes to $v$. So the shadow is at $x$ too.

*The law.* If the cop can win and there are at least two points, there is a covered point by the last task. Take it away. On the rest the cop can win again. Go on until one point is left. Conversely, on one point the cop has won, and with each point that one puts back they can still win.
:::

The chase is an endless tree of possibilities, and the answer is a few folds. It does not matter either in which order one folds. For as long as the cop can win, there is always a next covered point. Alain Quilliot in 1978 and [Richard Nowakowski and Peter Winkler in 1983](https://en.wikipedia.org/wiki/Cop-win_graph) found this.

:::try round
Show that on a ring of $n \ge 4$ points the robber is never caught. Show that on a *tree*, a connected finite network without rings, the cop always wins.
+++ A hint
Who covers whom?
+++ Ours
In a ring with $n \ge 4$ points near $v$ there are $v$ and its two neighbours $a$ and $b$. If $w$ covers $v$, then $w$ is $a$ or $b$, say $a$. Then $b$ would be near $a$. But $a$ and $b$ are different and not joined, since $n \geq 4$. So no point is covered, and there is more than one.

In a tree with at least two points there is a point with only one neighbour. This neighbour covers it. Without it the rest is again a tree.
:::

:::try two
Show that two cops always win on a ring. Both may move in each turn.
+++ A hint
Where should the second one stand?
+++ Ours
Let them stand side by side at the beginning, and let one go round in the one direction and the other in the other direction, without stopping. The robber is always on the arc between them on which neither has been. They cannot get past a cop, since the cop would catch them when they come near. In each turn the arc loses two points. So in the end the robber is caught.
:::

:::answer 1
**What can be seen of a thing through its maps?** A fold is a map of a thing to itself. What has it told you about the thing?
:::

# Rings in rings
@ When does one thing leave a picture in another?

Now we ask for more. From here on a map of networks has to send joined points to *joined* points. They must not fall together. We write $G \to H$ if there is such a map from $G$ to $H$.

If $H$ consists of two joined points, a map to $H$ is a colouring with two colours in which neighbours have different colours. If $H$ is a triangle, it is one with three colours. So a map into a thing may be a plan, and that there is none may be a proof that something is impossible.

Let $R_n$ be the ring with $n$ points, $n \ge 3$. Is there a map from $R_7$ to $R_5$? One has to walk on the ring with five points, in each step to a neighbour, and be back after exactly seven steps.

:::piece ring
:::

*Choose the two rings and walk.* A full walk is a map from the one ring into the other.

:::law Odd rings
Let $m, n \ge 3$ be odd. There is a map $R_m \to R_n$ exactly if $m \ge n$.
:::

:::try turns
Prove it. What changes if $m$ is even? And if $n$ is even and $m$ is odd?
+++ A hint
Count the steps forward and the steps back. What does it mean that one is back at the beginning?
+++ Another hint
The difference of the two numbers is a multiple of $n$. Can it be $0$?
+++ Ours
Let there be $p$ steps forward and $q$ back, $p + q = m$. One is back exactly if $p - q$ is a multiple of $n$. As $m$ is odd, $p - q$ is odd and so not $0$. So $n \le |p - q| \le m$.

Conversely let $m \ge n$. Go round once with $n$ steps, and then $\frac{m - n}2$ times one step forward and one back.

If $m$ is even, one goes forward and back $\frac m2$ times. So there is always a map. If $m$ is odd and $n$ even, $p - q$ would be odd and a multiple of an even number. So there is none.
:::

So the odd rings form a staircase: $\dots \to R_9 \to R_7 \to R_5 \to R_3$, and no arrow leads back. A big ring can be wound round a small one, a small one cannot be stretched over a big one. All even rings, on the other hand, go into a single line and the line goes into them.

Two networks with $G \to H$ and $H \to G$ need not be the same. A square goes to a line, and the line goes to the square. But they have something in common.

:::law The core of a network
Let $G$ be a finite network with at least one point. Among the parts of $G$ onto which $G$ can be folded, let $C$ be one with as few points as possible. Then each map $C \to C$ is a bijection that keeps lines in both directions. If $G \to H$ and $H \to G$ for a finite network $H$, and $D$ is such a smallest part of $H$, then $C$ and $D$ are the same up to the names of the points.
:::

Here a fold is again a map $e : G \to G$ with $ee = e$, and its part consists of the points $e(x)$ with all lines of $G$ between them.

:::try smallest
Prove the first statement. You may use that for each map $g$ of a finite set to itself there is a $k \ge 1$ such that $g^k$ done twice is $g^k$.
+++ A hint
Suppose that $f : C \to C$ is not a bijection. Make a map of the whole of $G$ out of it.
+++ Ours
Let $e$ be the fold onto $C$ and $f : C \to C$ a map. Then $g = fe$ is a map $G \to G$ with values in $f(C)$. Some $g^k$ is a fold, and its part is contained in $f(C)$. By the choice of $C$ this part has at least as many points as $C$. So $f(C) = C$, and $f$ is a bijection.

A bijection $f : C \to C$ sends different lines to different lines. There are finitely many, so each line is hit. So $f^{-1}$ also sends joined points to joined points.

(Why there is such a $k$: among the powers of $g$ two are equal, $g^s = g^{s + t}$ with $s, t \geq 1$. Then $g^{i + t} = g^i$ for all $i \ge s$. Take for $k$ a multiple of $t$ with $k \ge s$. Then $g^{2k} = g^k$.)
:::

:::try same-core
Prove the second statement.
+++ A hint
There are maps $C \to D$ and $D \to C$. Put them together.
+++ Ours
$C$ is part of $G$, so $C \to G \to H \to D$, where the last arrow is the fold. Call this map $a : C \to D$, and in the same way get $b : D \to C$. By the first statement $ba$ and $ab$ are bijections. So $a$ and $b$ are bijections. Thus $a$ sends the lines of $C$ to different lines of $D$, and $b$ sends the lines of $D$ to different lines of $C$. So both have the same number of lines, and $a$ hits each line of $D$. So $a$ keeps lines in both directions.
:::

:::try wheel
A wheel is a ring with $n \ge 3$ points and one more point that is joined to all of them. What is its core?
+++ A hint
How many colours does a wheel need?
+++ Another hint
For odd $n$ suppose that a fold leaves out a point.
+++ Ours
If $n$ is even, colour the ring with two colours and the hub with a third. The wheel contains a triangle. So there are maps in both directions, and the core is the triangle, which has no smaller one: three points joined to each other must go to three different points.

If $n$ is odd, the wheel is its own core. The ring needs three colours, and the hub a fourth. If a fold left out a point, it would go into the wheel without this point. Without the hub there remains the ring, and it can be coloured with three colours. Without a point of the ring there remains a path and the hub, and three colours are enough as well. So the wheel would have a colouring with three colours, which it has not.
:::

So if one only asks "is there a map from here to there?", and forgets how many and which ones, one still sees something of a finite network: its core, and nothing else. All networks that can be coloured with two colours and have at least one line have the same core, a single line.

# Things that weigh less than one
@ How many things are there, if things may look like themselves in several ways?

Draw four points and toss a coin for each of the six possible lines. Then forget the names of the points. Eleven different networks can appear. Do all of them appear equally often?

:::piece draw
:::

*Toss.* Under each of the eleven networks stands how often it has come.

The network without lines is rare, and so is the one with all six. A path through the four points is frequent. This has to do with maps of a thing to itself that can be undone. Let us call these the *symmetries* of a thing $A$, and let $s(A)$ be their number. Doing nothing counts as one.

:::try ways
Let a network $A$ with $n$ points be given. In how many different ways can one write the names $1, \dots, n$ at its points, if two ways count as the same when the same names are joined? Calculate this for the path through four points and for the square.
+++ A hint
There are $n!$ ways to write the names. When do two of them give the same?
+++ Ours
Two ways of writing give the same network on the names if going from the point with the name $i$ in the one way to the point with the name $i$ in the other way is a symmetry. So to each way belong $s(A)$ ways that give the same. So there are $\frac{n!}{s(A)}$ different ones.

The path has two symmetries, so $12$ ways. The square has eight, so $3$.
:::

So the chance of a network is proportional to $\frac1{s(A)}$. It is as if each thing had a weight, and a thing that looks like itself in many ways weighs less. With these weights one can calculate beautifully.

:::law The weight of a kind
Let a kind of structure on finite sets be given, such that there are finitely many structures of this kind on the set $\{1, \dots, n\}$, say $N$, and that they can be carried over by bijections. Let $A_1, \dots, A_k$ be the different things of this kind with $n$ points, where two things count as the same if a bijection carries one structure into the other. Then
$$\frac1{s(A_1)} + \dots + \frac1{s(A_k)} = \frac N{n!} .$$
:::

*Proof.* The task has shown it: each $A_i$ gives $\frac{n!}{s(A_i)}$ of the $N$ structures, and each structure comes from exactly one $A_i$. We have used nothing about lines. $\square$

The number of networks with $n$ points, up to the names, has only a complicated formula. Their weight is simple. It is $\frac{2^{n(n-1)/2}}{n!}$.

:::try eleven
List the eleven networks with four points, with their numbers of symmetries, and check the law.
+++ A hint
Pair each network with the one that has just the other lines. Both have the same symmetries.
+++ Ours
No line: $24$. One line: $4$. Two lines with a common point: $2$. Two lines without one: $8$. Three lines: the path with $2$, the triangle with $6$, the star with $6$. The other lines give: four lines, $2$ (a triangle with a tail) and $8$ (the square), five lines $4$, six lines $24$.

Here the path goes with itself, and the triangle with the star. The sum is
$$2 \cdot \Big(\frac1{24} + \frac14 + \frac12 + \frac18\Big) + \frac12 + \frac16 + \frac16 = \frac{11}6 + \frac56 = \frac83 ,$$
and $\frac{2^6}{4!} = \frac{64}{24} = \frac83$.
:::

:::try e
What do all finite sets weigh together, each size once? What does a pair $(A, B)$ weigh, if $A$ and $B$ are things of two kinds and a symmetry of the pair is a symmetry of each?
+++ Ours
A set with $n$ points has $n!$ symmetries. So all together weigh $1 + 1 + \frac12 + \frac16 + \dots = e$.

A symmetry of the pair is a pair of symmetries. So $s(A, B) = s(A)\, s(B)$, and the weights are multiplied.
:::

:::try average
Toss the coins for a network with $n$ points. Show that on the average it has $\frac{k \cdot n!}{2^{n(n-1)/2}}$ symmetries, if there are $k$ different networks with $n$ points up to the names. What is this for $n = 4$?
+++ A hint
What is the chance of a network $A$? Multiply by $s(A)$.
+++ Ours
The chance of $A$ is $\frac{n!}{s(A)}$ divided by the number $N = 2^{n(n-1)/2}$ of all possible results. Multiplied by $s(A)$ this is $\frac{n!}N$, the same for each network. The sum over the $k$ networks is $\frac{k\, n!}N$.

For $n = 4$ it is $\frac{11 \cdot 24}{64} = 4\tfrac18$.
:::

Counting in this way one does not count things but matchings. Between two things of the same kind there are either no bijections that carry the structure over, or exactly as many as the one has symmetries.

:::read R:dev.cat.maps.isomorphisms-torsor.which-does-nothing | Which one does nothing?
Three cups on three saucers, and why the ways to match two things are as many as the symmetries of one.
:::

:::answer 2
**What can be seen of a thing through its maps?** Now you have also met maps between different things, and maps that can be undone. What does it tell you that there is none? What does it tell you how many there are?
:::

# A thing that stands still
@ What does the table say if there is only one letter?

Our first table contained the points, because constant maps were allowed. In a network, where joined points must go to joined points, a constant map is allowed only if there are no lines. So the disguise is gone. How bad can it become?

:::piece stubborn
:::

*Press a point to give it the next of three colours.* Red lines join points of the same colour. You may also take a point away.

This network has eight points and fourteen lines. It has a curious property.

:::law Only one map
Each map of this network to itself that sends joined points to joined points leaves every point where it is.
:::

It is proved in three steps, and the first is about colours. The neighbours are these. The point $0$ is joined to $5, 6, 7$, the point $1$ to $2, 4, 6$, the point $2$ to $1, 3, 4, 7$, the point $3$ to $2, 4, 5$, the point $4$ to $1, 2, 3, 5$, the point $5$ to $0, 3, 4, 6$, the point $6$ to $0, 1, 5, 7$, and the point $7$ to $0, 2, 6$.

:::try no-colours
Take the point $1$ away. Show that the other seven points cannot be coloured with three colours so that joined points have different colours. Show that it becomes possible if one takes away one of these seven instead, even with the point $1$ still there.
+++ A hint
Begin with the triangle $2, 3, 4$. Then the colour of $5$ is forced.
+++ Another hint
$5$, $6$ and $0$ form a triangle, and so do $6$, $0$ and $7$.
+++ Ours
Let $2, 3, 4$ have the colours $a, b, c$. The point $5$ is joined to $3$ and $4$, so it has $a$. The points $6$ and $0$ are joined to $5$ and to each other, so they have $b$ and $c$ in some order. The point $7$ is joined to both, so it has $a$. But $7$ is joined to $2$, which has $a$ as well.

If one of the seven is missing, the following colours do it, written for the points $0, 1, \dots, 7$ in this order, with a dot for the missing one:
$$\cdot abacbca, \quad aa \cdot abcbc, \quad aba \cdot cbcb, \quad aaba \cdot cbc, \quad aabac \cdot bc, \quad aabacb \cdot c, \quad aabacbc \cdot .$$
:::

:::try everywhere
Let $f$ be a map of the network to itself. Show that $f$ hits each of the seven points other than $1$. Then show that it hits $1$ as well.
+++ A hint
Suppose that a point is not hit, and colour the rest. This colours the whole network.
+++ Another hint
If $1$ is not hit, look at what $f$ does with the seven others alone. Where could $1$ go?
+++ Ours
Suppose that $f$ does not hit the point $v$, and $v \neq 1$. Colour the network without $v$ with three colours, and give each point $x$ the colour of $f(x)$. If $x$ and $y$ are joined, $f(x)$ and $f(y)$ are joined, so they have different colours. So the whole network would be coloured with three colours. This is impossible.

Suppose that $f$ does not hit $1$. Then $f$ sends the seven other points to each other, and by the same argument it hits all of them: otherwise the seven could be coloured. So on them it is a bijection. It sends their eleven lines to different lines, so it hits each of these lines. So for points $x$ and $z$ of the seven, $f(x)$ and $f(z)$ are joined only if $x$ and $z$ are.

Now $f(1) = f(z)$ for one $z$ among the seven. As $1$ is joined to $2$, $4$ and $6$, the point $f(z)$ is joined to $f(2)$, $f(4)$ and $f(6)$. So $z$ is joined to $2$, $4$ and $6$. But among the seven only $3$ is joined to $2$ and $4$, and $3$ is not joined to $6$.
:::

:::try still
So $f$ is a bijection. Show that it leaves every point where it is.
+++ A hint
A bijection of a finite network that sends lines to lines hits each line. So it keeps the number of neighbours. Which points have four?
+++ Ours
A bijection $f$ sends the $14$ lines to different lines, so each line is hit. So each point has as many neighbours as its image.

Four neighbours have $2, 4, 5, 6$, and the others have three. Between these four there are the lines $24$, $45$, $56$ and no others. This is a path. So $f$ leaves the four points where they are, or it turns the path round: $2$ goes to $6$, $4$ to $5$, $5$ to $4$ and $6$ to $2$.

The point $1$ is joined to $2$, $4$, $6$. If the path were turned round, the image of $1$ would be joined to $6$, $5$, $2$. But $1$ is joined to $2,4,6$, $3$ to $2,4,5$, $0$ to $5,6,7$ and $7$ to $0,2,6$. None of them fits.

So $2, 4, 5, 6$ stay. The point $1$ is the only other one that is joined to $2$, $4$ and $6$, and $3$ the only one that is joined to $2, 4, 5$. Of $0$ and $7$ only $0$ is joined to $5$. So everything stays.
:::

So its table has a single letter. A single point without lines has the same table. From the table nobody can tell eight points and fourteen lines from one point and none. *The maps of a thing to itself may show everything, or nothing at all.*

Nor can one conclude from a table that it must come from something simple. There is no table that does not occur.

:::try any
Let $M$ be a set with an operation for which $(ab)c = a(bc)$ holds and which has an element $1$ with $1a = a1 = a$. Find a thing whose maps to itself have just the table of $M$.
+++ A hint
The points shall be the elements of $M$. Give them a structure that multiplying from the left respects.
+++ Another hint
The structure: for each $c$ in $M$ an arrow with the colour $c$ leads from $a$ to $ac$, for all $a$.
+++ Ours
The points are the elements of $M$, and for all $a$ and $c$ in $M$ an arrow with the colour $c$ leads from $a$ to $ac$. A map $f : M \to M$ keeps these arrows if $f(ac) = f(a)c$ for all $a$ and $c$.

Let $f$ be such a map and $m = f(1)$. Then $f(c) = f(1c) = f(1)c = mc$. So $f$ is multiplying by $m$ from the left. Conversely, multiplying from the left by any $m$ keeps the arrows, as $m(ac) = (ma)c$. Different $m$ give different maps, since $m = m1$. And multiplying first by $n$ and then by $m$ is multiplying by $mn$. So the table is that of $M$.
:::

With more work the colours and the directions of the arrows can be replaced by little networks. For groups Robert Frucht did this in 1939: [each finite group consists of the symmetries of a finite network](https://en.wikipedia.org/wiki/Frucht%27s_theorem).

What is missing if a thing stands still can be had from outside. Our network with eight points is no longer silent if one may ask for the maps from *other* networks to it. Whoever knows [the maps from all things, and how they are composed](A:cat.maps.known-by-maps), knows the thing.

:::found
- Where constant maps are allowed, the points are in the table. For an order everything can be found again except up and down.
- A map that does nothing new when repeated shows a part of the thing.
- A thing may have only one map to itself and still be complicated. Then one has to look at it from elsewhere.
:::

# Your turn
@ What can be seen of a thing through its maps?

Four problems. In each one a thing is given only by what one can do with it.

:::try line
*The line in the table.* Let $C$ be the collection of all continuous maps from the real numbers to the real numbers. Let $T : C \to C$ be a bijection with $T(fg) = T(f)\, T(g)$ for all $f$ and $g$, where $fg$ means first $g$, then $f$. Show that there is a bijection $h$ of the real numbers, continuous in both directions, with $T(f) = h f h^{-1}$ for all $f$.
+++ A hint
The bijection you have already. Which sets are of the form "all $x$ with $f(x) = x$"?
+++ Another hint
For a closed set $A$ with at least one point let $f(x) = x + d(x)$, where $d(x)$ is the distance of $x$ from $A$.
+++ Ours
The constant maps are continuous. So by the law on points there is a bijection $h$ with $T(f) = h f h^{-1}$.

For a continuous $f$ the set of all $x$ with $f(x) = x$ is closed. Conversely let $A$ be closed. If $A$ is empty, $f(x) = x + 1$ has no such $x$. Otherwise $f(x) = x + d(x)$ is continuous, and $f(x) = x$ holds exactly for $d(x) = 0$, that is, for $x$ in $A$.

If $f(x) = x$, then $T(f)(h(x)) = h(f(x)) = h(x)$, and conversely. So $h(A)$ is the set of all $y$ with $T(f)(y) = y$, and it is closed. So $h$ sends closed sets to closed sets. This says that $h^{-1}$ is continuous. The same with $T^{-1}$ says that $h$ is continuous.
:::

:::try king
*On the chessboard.* The fields of a board with $m$ rows and $n$ columns, $m, n \ge 2$, are the points. First let two fields be joined if a king can go from one to the other, also diagonally. Then let them be joined only if they have a side in common. On which boards does the cop win?
+++ A hint
In the first case look at the corner.
+++ Ours
*With the king's moves always.* A field in the first column is near only to fields of the first two columns, in its own row and in the rows directly above and below. All these are near its right neighbour too. So it is covered, whether the others in its column are still there or not. So the first column can be taken away, then the second, until a single column is left. It is a path, and there one takes away the ends.

*With sides only never.* No two neighbours have a common neighbour, since the fields can be coloured like a chessboard. Each field has at least two neighbours $a$ and $b$. If $w$ covered $v$, then $w$ would be a neighbour of $v$, and each other neighbour of $v$ would be a neighbour of $v$ and of $w$. So no field is covered, and there is more than one.
:::

:::try itself
*Maps as things.* A thing shall now be a set with $n$ points together with a map $f$ of this set to itself. Draw it with an arrow from each $x$ to $f(x)$. A symmetry is a bijection $b$ with $bf = fb$. What is the weight of all these things together? What is it if only those $f$ are allowed that can be undone? Check both for $n = 2$.
+++ A hint
How many such structures are there on $\{1, \dots, n\}$?
+++ Ours
By the law the weight is $\frac{n^n}{n!}$. For the maps that can be undone it is $\frac{n!}{n!} = 1$, for each $n$.

For $n = 2$ there are three things: both points stay, $2$ symmetries. Both are exchanged, $2$ symmetries. Both go to one of them, $1$ symmetry. The sum is $\frac12 + \frac12 + 1 = 2 = \frac{2^2}{2!}$. The first two can be undone, and weigh $1$.
:::

:::try inside
*Each inside the other.* Let $G$ and $H$ be networks. Suppose that there is a map $G \to H$ that sends joined points to joined points and different points to different points, and also such a map $H \to G$. Show that $G$ and $H$ are the same up to the names, if they are finite. Find two infinite networks for which this is false.
+++ A hint
Count points, then lines.
+++ Another hint
For the infinite ones take many separate paths.
+++ Ours
Let $G$ and $H$ be finite. Each has at most as many points as the other, so they have equally many, and both maps are bijections on the points. They send different lines to different lines, so there are equally many lines too. So the map $G \to H$ hits each line and keeps lines in both directions.

Let $G$ consist of separate paths with $1, 3, 5, \dots$ points, one of each kind, and $H$ of separate paths with $2, 4, 6, \dots$ points. The path with $k$ points fits into the one with $k + 1$ points. This gives a map from $G$ to $H$, and one from $H$ to $G$. But only $G$ has a point without a line.
:::

## Still open

*How many cops?* If one cop is not enough, one takes several, all of whom may move in each turn. How many are needed on a connected network with $n$ points, in the worst case? Henri Meyniel [guessed in 1985](https://en.wikipedia.org/wiki/Cop_number) that there is a fixed number $K$ such that $K \sqrt n$ cops are always enough. This is open. It is not even known whether there is a power of $n$ with an exponent below $1$ that is always enough.

*Everything into the pentagon.* In a network let each point have exactly three neighbours, and let there be no short rings. Then there is always a map into the triangle. Is there one into the ring with five points, as soon as all rings are longer than a certain number? [Jaroslav Nešetřil asked this](https://www.openproblemgarden.org/op/pentagon_problem). For the ring with seven points the answer is [no](https://arxiv.org/abs/math/0701013).

:::answer 3
**What can be seen of a thing through its maps?** Write it for somebody who has found a sheet with letters in a drawer.
:::

:::ours
If one knows the maps of a thing to itself and how they follow one another, one may know a great deal. If the constant maps are among them, the points can be found as rows of the table, and then one sees what each map does. An order can be read off up to its direction, and even which sets of the line are closed.

Maps show parts of a thing, where something can be folded away, and how far it is from a point. They show, by being impossible, what does not fit into what. And the maps that can be undone say how often a thing has to be counted.

But what is seen depends on which maps are allowed. Without constant maps the points may be lost, and there are things with many points and lines of which only a single map to itself remains. Then it helps to look from other things. A thing may be silent about itself, and yet be known by what comes to it from outside.
:::
