---
id: dev.prob.chains.share.knight-in-the-corner
title: Where is the walker in the long run?
status: draft
commission: the reading "how-often-is-it-there" of the inquiry "chains" in docs/proposals/levels (issue 3234)
mathematics: dev.prob.chains.share.knight-in-the-corner/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.prob.chains.forget.six-starts]
---

A knight begins in a corner of an empty chessboard. In each move it chooses one of its possible moves, each with the same chance. It jumps about, and sooner or later it is back in the corner.

The board has $64$ squares.

*How many moves does this take on average?*

:::write guess line | Write your guess
How many moves on average until the knight is back in its corner? And if it begins on a square in the middle of the board, does the way back take longer or shorter?
:::

## Waiting and being there

Let the knight jump for a very long time, and write down each square. Then mark the corner wherever it occurs in the list, and cut the list there. Each piece is one round trip from the corner to the corner. (The last piece is perhaps not finished. Leave it out.)

:::pause
Suppose that the round trips in this list take $m$ moves on average. Which share of the entries is the corner?
+++
Each piece contains the corner once, at its beginning, and has $m$ entries on average. So with $k$ pieces there are $km$ entries, and $k$ of them are the corner. *The share is $\frac1m$.*
:::

So we have two questions, and the answer to one is the reciprocal of the answer to the other. How long does one wait for the way back? And how often is the knight there? In a single list both numbers depend on chance. We expect the same connection between the mean time of the way back and the *mean* share in the long run, the average over all walks, and we shall prove it. *The second one is easier*, because it can be answered for all squares at once.

## What does not change

Imagine very many knights on the board, and let $\pi_x$ be the part of them that stands on the square $x$. All jump at the same time, and from each square each move is taken by just the part that its chance says. If the parts are then the same after the move as before it, we call $\pi$ *stationary*. In numbers this means $\sum_x \pi_xp_{xy} = \pi_y$ for every square $y$, or in short $\pi P = \pi$. (For a single walker it means that the chances to be at each place are the same after the step. Real knights who choose by chance keep these parts only on average.)

A knight in the corner has $2$ moves. In the middle it has $8$.

:::pause
Put on each square as many knights as there are moves from it. So $2$ stand in a corner and $8$ on a square in the middle. Now send them off such that every possible move is made by exactly one of them. What happens?
+++
From a square with $d$ moves $d$ knights go away, one along each line. Along each line another one arrives. So $d$ knights come in. *After the move there are as many on each square as before.*
:::

:::figure degrees
The number of moves from each square. Their sum is 336.
:::

This works on every connected network with finitely many streets, at least one, if each street joins two different places and no two streets join the same two.

:::atom lin.positive.graph-walk | A walk on a graph
Let a finite connected graph have no loops and no double edges. A walker goes in each step to one of the $d(x)$ neighbours of the place $x$, each with the same chance. If the graph has $e \ge 1$ edges, then $\pi_x = \frac{d(x)}{2e}$ is stationary, and no other distribution is.
:::

The sum of all the numbers of moves on the chessboard is $336$. So the share of a corner is $\frac2{336} = \frac1{168}$, and the share of a square in the middle is $\frac8{336} = \frac1{42}$. If our thought about the long list is right, then *the way back takes $168$ moves on average for the corner, and $42$ in the middle*.

"Each move is chosen fairly, so all squares are equally frequent." This was tempting, but one must count the arrivals. Into a corner lead two lines, and into a square in the middle eight.

::live prob-chains/own-knight

::drills streets

## Cut at every return

We have taken some things for granted. Is there an average time for the way back? And why may one learn from a whole crowd of knights what a single one does? The answer is a proof that begins with the round trips.

Let any irreducible chain with finitely many states be given: one can get from every state to every state. Fix a state $a$, begin there, and let $T$ be the time of the first return.

The average of $T$ is finite. For there are $n$ and $\varepsilon > 0$ such that from everywhere the walker comes to $a$ within $n$ steps with a chance of at least $\varepsilon$. So [the chance that they are still away after $jn$ steps falls at least like $(1 - \varepsilon)^j$](/atom/prob.chains.hitting-finite).

Now let $\nu_y$ be the average number of visits to $y$ during one round trip. The beginning at $a$ counts and the end at $a$ does not. So $\nu_a = 1$, and the sum of all $\nu_y$ is the average length of the round trip, $E_a(T)$.

:::pause
Follow a walker on a round trip, and look at where they are *one step later* each time. Which list of places do you get, compared with the first list?
+++
The first list is $a, x_1, x_2, \ldots, x_{T-1}$. One step later it is $x_1, x_2, \ldots, x_{T-1}, a$. The first $a$ is gone and the last one is new. *The visits are the same, only in another order.*
:::

:::figure loops
One round trip, and the same round trip one step later. Each place occurs in both lists equally often.
:::

Now take averages over all round trips. Whether a time still belongs to the round trip is known before the next step, so one step later the average numbers of visits are $\nu P$. The two lists always have the same visits. So $\nu P = \nu$. If we divide $\nu$ by its sum $E_a(T)$, we get a distribution that is stationary, and its value at $a$ is $\frac1{E_a(T)}$.

:::atom prob.chains.kac | Kac's formula
An irreducible chain on finitely many states has exactly one stationary distribution $\pi$. If $T$ is the time of the first return to $x$, then $\pi_x = \dfrac1{E_x(T)}$ for every state $x$.
:::

It is named after Mark Kac. The formula follows for all states as soon as we know that there is *only one* stationary distribution. For then the one that was found with the round trips from $a$ is the same as the one that was found with the round trips from any other state.

:::pause
Let $f$ be a function on the states whose value at each $x$ is the average of the values one step later, $f(x) = \sum_y p_{xy}f(y)$. Why is $f$ constant?
+++
Look at a state where $f$ is largest. The value there is an average of values that are not larger. So all of these are equally large. The same holds for the next states, and so on. As every state can be reached, *$f$ is the same everywhere*.
:::

So the equation $(P - I)f = 0$ has only a line of solutions. A square matrix [has the same rank as its transpose](/read/dev.lin.rank.rows.thousand-rows), so the equation $\mu(P - I) = 0$ for rows also has only a line of solutions. On this line lies only one row with the sum $1$. This is what was missing.

If one cannot get from everywhere to everywhere, [there can be many stationary distributions](/atom/prob.chains.false-unique). On a chain in which nobody ever moves every distribution is stationary.

::drills cut

## The knight never settles

One thing is strange. We know that [the knight's walk never forgets its start](/read/dev.prob.chains.forget.six-starts): after an even number of moves it is on its old colour. So the chance to be in the corner after $t$ moves does not tend to $\frac1{168}$. For odd $t$ it is $0$.

:::pause
What does it tend to for even $t$? Guess a number that fits together with $\frac1{168}$.
+++
To $\frac2{168} = \frac1{84}$. *The walk does not settle, but its averages do.*

The average over even and odd times is then $\frac1{168}$, as it should be. But this alone does not prove that there is a limit for even $t$. For this look at the knight only after every second move. Then it is always on one of the $32$ squares of its first colour. From any two of these squares two knights can be on one square at the same time: one goes to the other's square, which takes an even number of moves, and the other one goes to and fro as long. So [this walk forgets its start](/read/dev.prob.chains.forget.six-starts), and its chances tend to the only distribution on the $32$ squares that two moves do not change. This is $2\pi$, because $\pi$ gives the $32$ squares the weight $\frac12$: each move leads from one colour to the other.
:::

:::atom prob.chains.share | The share of time spent in a state
Let $\pi$ be the stationary distribution of an irreducible chain on finitely many states. Then there is a number $C$ such that for every start the *mean* share of the times $0, 1, \ldots, n - 1$ that a walker spends in $y$ differs from $\pi_y$ by at most $\frac Cn$. (The mean is taken over all walks from this start. It is the sum of the chances to be in $y$ at these times, divided by $n$.)
:::

This says nothing yet about the share in one single walk, which can by chance be far away. The proof is a sum in which nearly everything cancels. Let $\delta$ be the row with $1$ at the start and $0$ elsewhere.

:::pause
Suppose that we have a row $v$ with $\delta - \pi = v - vP$. Add up $(\delta - \pi)P^k$ for $k = 0, \ldots, n - 1$. What remains?
+++
$(v - vP) + (vP - vP^2) + \cdots + (vP^{n-1} - vP^n) = v - vP^n$. The entries of $P^n$ are not negative and each of its rows has the sum $1$. So the sum of the absolute values of $vP^n$ is at most that of $v$, and for $v - vP^n$ it is at most twice as large, *however large $n$ is*. On the other side stands the sum of the chances after $0, \ldots, n - 1$ steps minus $n\pi$. Divide by $n$. For each start there are such rows $v$, and we choose one of them. As there are finitely many starts, the largest of the bounds for the chosen rows serves as $C$ for all.
:::

And there is such a row $v$. The rows $v - vP$ all have the sum $0$. They form a space whose dimension is smaller by one than the number of states, because $P - I$ has this rank. The rows with the sum $0$ form a space of the same dimension. So the two spaces are equal, and $\delta - \pi$ lies in them.

::drills average

:::write whole-proof proof | One divided by the way back
Let $a$ be a state of an irreducible chain on finitely many states, and let $T$ be the time of the first return to $a$. You may use that $E_a(T)$ is finite and that there is only one stationary distribution $\pi$. Prove that $\pi_a = \frac1{E_a(T)}$.
+++ hint
Count the visits to each state during a round trip. Then shift the time by one.
+++
Let $\nu_y$ be the average number of times $t$ with $0 \le t < T$ at which the walker is at $y$. Then $\nu_a = 1$ and $\sum_y\nu_y = E_a(T)$. The number $\nu_y$ is the sum over $t \ge 0$ of the chances that the walker is at $y$ at the time $t$ and $T > t$.

Whether $T > t$ holds can be seen at the time $t$, and the next step depends only on the present place. So $\sum_y\nu_yp_{yz}$ is the sum over $t \ge 0$ of the chances that $T > t$ and the walker is at $z$ at the time $t + 1$. This is the average number of times $s$ with $1 \le s \le T$ at which the walker is at $z$.

For $z \ne a$ the times $0$ and $T$ do not matter, since the walker is at $a$ then. So the number is $\nu_z$. For $z = a$ only the time $T$ counts, and the number is $1 = \nu_a$. So $\nu P = \nu$. The row $\frac1{E_a(T)}\nu$ has the sum $1$ and is stationary, so it is $\pi$, and its value at $a$ is $\frac1{E_a(T)}$.
:::

:::recall guess
From the corner it takes $168$ moves on average, and in the middle $42$. The guess $64$ is not foolish. If all squares were equally frequent, it would be right for each of them. And it does come back: the average of the shares over all squares is $\frac1{64}$. But two lines lead into the corner, and on average $\frac{336}{64} = 5\frac14$ lead into a square. This was your guess:
:::

The shares stay as they are. Does this mean that nothing flows any more? This is the question of [the film that runs backwards](/read/dev.prob.chains.backwards.two-dogs).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If one can get from everywhere to everywhere in a finite chain, the mean share in the long run and the mean time until one is back are one number and its reciprocal.
- On a finite connected network, if each street at a place is taken with the same chance, the mean share of a place in the long run is proportional to the number of its streets. Nothing else counts, not even whether it lies in the middle or at the edge.
- To see that something stays, shift the time by one and look at what comes in and what goes out.
- The chances at the time $t$ need not settle, and the mean shares of the time settle all the same.
:::

## Problems

:::write between proof | Between two visits
Let $x$ and $y$ be two states of an irreducible chain on finitely many states. Count the visits to $y$ from one visit to $x$ until just before the *next* visit to $x$, with the first moment included. Show that their average number is $\frac{\pi_y}{\pi_x}$. How often does the knight come to a given square in the middle between one visit to a given corner and the next one?
+++ hint
In the proof of the formula this number has a name.
+++
It is the number $\nu_y$ for $a = x$. We have $\nu = E_x(T)\,\pi$, so $\nu_y = E_x(T)\,\pi_y = \frac{\pi_y}{\pi_x}$ by the formula of Kac. For the knight this is $\frac82 = 4$. *The number does not depend on how far the two squares are apart.*
:::

:::write closed proof | A street far away
In a connected city with finitely many streets a walker chooses in each step one of the streets of the square where they are, each with the same chance. One street that does not touch the square $x$ is closed for good, and the city stays connected. By how much does the average time of the way back to $x$ change? Does it matter where the street was?
+++ hint
Write the time with the number of streets.
+++
Before, the time was $\frac{2e}{d(x)}$, and now it is $\frac{2(e - 1)}{d(x)}$, because $d(x)$ has not changed. So it becomes smaller by exactly $\frac2{d(x)}$, *wherever the street was*, next door or at the other end of the city. For the knight in the corner each closed line that does not touch the corner saves one move, from $168$ to $167$. (The board stays connected. Let the line lead from $u$ to $v$, two files and one rank away, say. Move both squares by the same knight move $w$, one file and two ranks away. The two files that $u$ and $v$ lie on have a distance of $2$, and their ranks a distance of $1$, so in both directions there is room for this on one side. Then $u \to u + w \to v + w \to v$ is a detour.)
:::

:::write die proof | The die that is read
A walker chooses one of the first six places, before the dice are thrown. Then they go along an endless row of independent fair dice as in the reading on the six starts: they read a die and go on by as many dice as it shows. Let $n$ be a place far away. What is [the chance that the die at $n$ is read](/atom/x.prob.mixing.die-is-read), nearly? Find it with a chain whose state at the place $n$ is the distance to the next die that is read, $0$ if it is the die at $n$ itself.
+++ hint
From the state $r \ge 1$ one goes to $r - 1$. Where does one go from $0$?
+++
From $r \ge 1$ the state is $r - 1$ at the next place. From $0$ the die at $n$ is read and shows $1, \ldots, 6$. The states up to the place $n$ depend only on the start and on the dice before $n$. So whatever they were, the die at $n$ still shows each number with the chance $\frac16$, and the next state is one of $0, \ldots, 5$, each with the chance $\frac16$. A stationary distribution satisfies $\pi_5 = \frac16\pi_0$ and $\pi_r = \pi_{r+1} + \frac16\pi_0$ for $r < 5$. So $\pi_r = \frac{6 - r}6\pi_0$. The sum is $\frac{21}6\pi_0 = 1$, and $\pi_0 = \frac27$.

From every state one can be at $0$ after five steps, because one can stay at $0$. So the chain forgets its start, and the chance tends to $\frac27$. With the formula of Kac one sees it at once: the way from one die that is read to the next one takes $\frac{1 + 2 + \cdots + 6}6 = \frac72$ places on average.
:::
