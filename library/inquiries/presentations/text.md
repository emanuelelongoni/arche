title: Once round
question: What does a rim know of what it encloses?
design: presentations
needs: a little counting with remainders; what it means to carry out two shuffles one after the other and to undo them
colour: #5c3d7a
form: chapters

# Threes on a tray
@ Can it be filled?

A tray has eight rows of six-sided cells: one cell in the first row, two in the second, and so on down to eight. Beside it stands a box of bars. Each bar covers three cells that lie in one straight line. In a honeycomb there are three such directions, and a bar may lie in any of them.

There are $36$ cells, so twelve bars should do.

:::piece tray
:::

*Press a cell to lay a bar with its middle there.* Press the same cell again to turn it, and after the last direction it is taken away. Any other cell of a bar takes it away at once. Try the other trays too.

:::answer 0
Whoever lays the bars looks at the inside. One could also walk once round the tray, along its rim, and never look in. **What does a rim know of what it encloses?** Does it know how many cells there are? Does it know whether they can be filled? Write down a first answer.
:::

:::try thirds
A tray with $N$ rows has $1 + 2 + \dots + N$ cells. For which $N$ is this number divisible by $3$?
+++ A hint
The sum is $\frac{N(N+1)}2$.
+++ Ours
Since $2$ and $3$ have no common factor, $3$ divides $\frac{N(N+1)}{2}$ exactly if it divides $N(N+1)$, and so exactly if it divides $N$ or $N + 1$. So the trays with $1, 4, 7, 10, \dots$ rows cannot be filled. For the others, with $2, 3, 5, 6, 8, 9, \dots$ rows, the number of cells is no obstacle.
:::

A finer argument is known from chessboards. One paints the cells so that every bar covers the same number of cells of each colour, and then counts the colours.

:::try paint
Let the honeycomb go on without end. Paint its cells with three colours so that every bar, wherever it lies, covers one cell of each colour. How many ways are there? Cut a tray out of the painted honeycomb. Does the painting show for any of the trays that are left that it cannot be filled?
+++ A hint
Choose one cell as $(0, 0)$, and give every cell of the endless honeycomb two whole numbers $(i, j)$, which may also be negative. One step to the right leads to $(i, j+1)$, and the two steps downwards lead to $(i+1, j)$ and $(i+1, j+1)$. The tray consists of the cells with $0 \le j \le i < N$: $i$ counts its rows from the top, and $j$ the cells of a row from the left.
+++ Another hint
Take the remainder of $i + j$ on division by $3$ as the colour.
+++ Ours
Give the cell $(i, j)$ the remainder of $i + j$ on division by $3$ as its colour. Along a bar the sum $i + j$ grows with each step by $1$, by $1$ or by $2$. In each case three neighbours in the line get three different colours.

Except for the names of the colours there is no other way. Three cells that touch one another have three different colours, for any two of them lie side by side in some bar. And if two neighbours are painted, the next cell in their line must have the third colour. So everything follows from the three cells, and there are six ways, which differ only in the names of the colours.

If the tray can be filled, each colour occurs equally often. Does it? Three cells that follow one another in a row have the three colours. So in row $i$, which has $i + 1$ cells, one only has to look at the last one or two. In the row $i = 3m$ one cell is left over, $j = 3m$, with the colour $0$. In the row $i = 3m + 1$ two are left over, $j = 3m$ and $j = 3m + 1$, with the colours $1$ and $2$. In the row $i = 3m + 2$ none is left over. So the colours are balanced after $3m + 2$ rows and after $3m + 3$ rows, and these are just the trays that are left. This painting shows nothing.
:::

Instead of colours one can write numbers into the cells. Any numbers will do for which every bar covers a sum that is divisible by $3$. If the sum over the whole tray is not divisible by $3$, the tray cannot be filled.

:::try rows
Write into each cell the number of its row, $0, 1, 2, \dots$ from the top. Show that every bar covers a sum divisible by $3$. Which trays does this exclude?
+++ A hint
A bar lies in one row or in three rows that follow one another.
+++ Another hint
The sum over the tray is $0 \cdot 1 + 1 \cdot 2 + 2 \cdot 3 + \dots + (N-1)N$. There is a formula for it with three factors.
+++ Ours
A bar in the row $i$ covers the sum $3i$. A bar through the rows $i$, $i+1$, $i+2$ covers $3i + 3$. Both are divisible by $3$.

The row $i$ has $i + 1$ cells, so the sum over the tray is
$$\sum_{i=0}^{N-1} i(i+1) = \frac{(N-1)N(N+1)}{3} .$$
(For $N = 1$ both sides are $0$, and from $N$ to $N+1$ both sides grow by $N(N+1)$.) This is divisible by $3$ exactly if $9$ divides $(N-1)N(N+1)$. Of three numbers that follow one another only one is divisible by $3$, so that one must be divisible by $9$. We already know that it is $N$ or $N + 1$. So the only trays left are those with $8, 9, 17, 18, 26, 27, \dots$ rows.
:::

So the trays with $2, 3, 5$ and $6$ rows cannot be filled, nor can most others. Eight rows are still possible. Which numbers show it for the tray with eight?

:::piece thirteen
:::

*Here lie thirteen bars. Lift one by pressing it, and press again to put it back.* They cover all $36$ cells. Three cells are covered twice.

:::try never
Look at the three cells that are covered twice. Conclude that no numbers whatever, written into the cells in this way, can show that the tray with eight rows cannot be filled.
+++ A hint
The three cells lie in one line.
+++ Ours
Suppose that numbers have been written into the cells so that every bar covers a sum divisible by $3$, or by $m$, or a sum equal to $0$. Add up the sums under the thirteen bars. The result is divisible by $m$, or is $0$. It is the sum over the whole tray, plus the numbers in the three cells that are covered twice. These three lie in a line, just where a fourteenth bar could lie. So their sum is also divisible by $m$, or is $0$. Then the sum over the whole tray is too, and the numbers show nothing.

Painting is a special case. If each bar must cover, say, one red cell, write $\frac23$ into the red cells and $-\frac13$ into the others. Then every bar covers the sum $0$, and the sum over the tray is $0$ exactly if a third of all cells is red.
:::

Thirteen bars laid and one taken away: with *borrowed* bars the tray with eight rows can be filled. All numbers and all colours are deceived by this. Can the tray be filled honestly? A computer that tries all ways finds that at most eleven bars have room at once. But for a tray with $80$ rows it could not try all ways, and it would not tell us why.

# Once round
@ What does one say while walking?

Now forget the inside. Walk once round a patch of cells along its rim, so that the patch is always on your left, and say a letter for each edge.

An edge of a honeycomb is upright, or it leans to one side. Say $a$ when you go up to the right, and $b$ when you go up to the left. When you go along the same edges downwards, say $a^{-1}$ and $b^{-1}$. On an upright edge say nothing. What you have said after one round is the *word* of the patch.

For a single cell, from its lowest corner, the word is $a\,b\,a^{-1}b^{-1}$. For a bar it depends on the direction, again from the lowest corner of its lowest cell, or of its left cell if it lies:

- rising to the right: $a^3\, b\, a^{-3}\, b^{-1}$
- rising to the left: $a\, b^3\, a^{-1}\, b^{-3}$
- lying: $(ab^{-1})^2 ab\,(a^{-1}b)^2 a^{-1}b^{-1}$

Here $a^3$ means $aaa$.

:::try read
Check the three words by walking. Then read the word of the whole tray with $N$ rows, beginning at the lowest corner of the leftmost cell of the last row.
+++ A hint
The bottom of the tray is a zigzag. The two other sides are zigzags too, but there every second edge is upright.
+++ Ours
Along the bottom one goes up to the right and down to the right by turns: $a\,b^{-1}a\,b^{-1}\cdots a$, with $N$ times $a$ and $N - 1$ times $b^{-1}$. On the right side one goes up to the left $N$ times, with upright edges between, and says $b^N$. On the left side one goes down to the left $N$ times and says $a^{-N}$. At last one goes down to the right once more, to the beginning, and says $b^{-1}$. Together:
$$(ab^{-1})^{N-1}a\; b^N\; a^{-N}\; b^{-1} .$$
If one begins one edge earlier, this is $(b^{-1}a)^N\, b^N\, a^{-N}$. Each side of the tray gives one power.
:::

Words can be put to work. Let $a$ and $b$ stand for two things that one can do and also undo, for example two shuffles of a few cards. Then every word is a list of things to do, read from the left. Some lists have no effect at all: after $a\,a^{-1}$ everything is as before.

:::law What goes round
A patch without holes is covered exactly by finitely many tiles without holes, whose rims come to no corner twice. Let each letter stand for something that can be done and undone, so that the word of every tile has no effect. Then the word of the patch has no effect either.
:::

It does not matter at which corner one begins to read a word. If $uv$ has no effect, then $v$ undoes $u$, and so $vu$ has no effect either.

:::try cut
Prove the law. Show more: every closed walk along the rims of the tiles has no effect.
+++ A hint
Suppose first that the walk comes to no corner twice. How many tiles does it enclose? What if it is one?
+++ Another hint
If it is more than one, take an enclosed tile that shares an edge with the walk. Follow the rim of this tile until it leaves the walk, and further until it meets the walk again.
+++ Ours
If a closed walk comes to some corner twice, it is made of two shorter closed walks. If neither has an effect, the whole has none. The shortest ones go along one edge and back, and they have no effect. So let the walk come to no corner twice, except that it ends where it began, and let it not just go along one edge and back. Then it encloses a part of the patch. As the patch has no holes, this part consists of whole tiles.

If it is a single tile, the walk goes once round this tile, in one direction or the other, and has no effect.

If it is more than one, take a tile $T$ inside that shares an edge with the walk. The rim of $T$ is not the whole walk. Begin on the common edge, follow the rim of $T$ until it leaves the walk at some corner $p$, and go on until it meets the walk again, at $q$. The way $P$ from $p$ to $q$ leads through the inside and cuts it into two parts with fewer tiles each. Let the walk be $W_1$ from $q$ to $p$ and then $W_2$ from $p$ to $q$. Then $W_1P$ and $P^{-1}W_2$ are closed walks round the two parts. If we have already seen that closed walks round fewer tiles have no effect, neither has $W_1P\,P^{-1}W_2$, and this has the same effect as $W_1W_2$.
:::

This gives the rim something to say. *Look for two shuffles for which every tile has no effect and the rim has one.* If you find them, the patch cannot be covered.

First on a board of squares. There one says $a$ for a step to the right and $b$ for a step up.

:::try rings
A board has $p \ge 1$ columns and $q \ge 1$ rows. Strips of $n \ge 2$ squares may lie or stand on it. Show that the board can be covered with them only if $n$ divides $p$ or $n$ divides $q$.
+++ A hint
A lying strip has the word $a^n b\, a^{-n} b^{-1}$. It has no effect if $a^n$ has none. What would be good for the standing ones?
+++ Another hint
Lay $n$ cards in a ring, and $n$ cards in another ring, so that the two rings share exactly one card. Let $a$ move the first ring on by one place, and $b$ the second.
+++ Ours
Take the two rings that share one card, with $2n - 1$ cards in all. Then $a^n$ and $b^n$ have no effect. So neither have the words of the strips, $a^nb\,a^{-n}b^{-1}$ and $a\,b^n a^{-1}b^{-n}$.

If the board is covered, the word $a^p b^q a^{-p} b^{-q}$ of its rim has no effect. That is, $a^p b^q$ and $b^q a^p$ do the same. Suppose that $n$ divides neither $p$ nor $q$. Follow the common card. If $a^p$ comes first, it moves the card to another place in the first ring, and this place is not in the second ring, so $b^q$ leaves it there. If $b^q$ comes first, the card ends in the second ring, at another place than the common one. The two results are different, a contradiction.

If $n$ divides $p$ or $q$, rows of lying strips or columns of standing ones cover the board.
:::

Here painting would have done as well. But the rings can do something else. Nothing forces them to turn in whole steps.

:::piece wheels
:::

*Two wheels touch at one place, and a mark sits there.* Each has the circumference $1$. Walk round a rectangle: along the lower side the first wheel turns by its width, then the second one by its height, then both turn back in the same order. Whichever wheel carries the mark takes it along. For which rectangles is the mark back at the end?

:::try wheels
A rectangle has been cut into finitely many smaller ones, with sides parallel to its own. Each of the small ones has at least one side whose length is a whole number. Show that the large one has such a side too.
+++ A hint
Let $a_s$ be the turn of the first wheel by the length $s$, and $b_t$ the turn of the second one by $t$. What does a small rectangle with the width $s$ and the height $t$ do?
+++ Ours
Going to the right by the length $s$ turns the first wheel by $s$, and going up by $t$ turns the second one by $t$. The way there in two pieces has the same effect as in one, so the law can be used here.

A small rectangle has the word $a_s\, b_t\, a_s^{-1}\, b_t^{-1}$. If $s$ is a whole number, $a_s$ has no effect, and what remains is $b_t b_t^{-1}$. If $t$ is a whole number, it is just the same. So no small rectangle has an effect, and so neither has the large one, with the sides $w$ and $h$. So $a_w b_h$ and $b_h a_w$ do the same. If neither $w$ nor $h$ were a whole number, the mark would end on the second wheel only or on the first wheel only, away from the place where they touch, according to which wheel turns first. So $w$ or $h$ is a whole number.
:::

There are [quite different proofs](A:comb.games.integer-side) of this, with an integral, with a chessboard and by counting corners. This one never looks at the inside.

# A second floor
@ Which walk betrays the bars?

For the tray we look for two things $a$ and $b$ so that no bar has an effect and the rim of the tray has one. If $a^3$ and $b^3$ have no effect, the leaning bars have none. The lying bar has none either if also $(ab^{-1})^3$ has none. Is there anything that obeys these three rules and still notices the tray?

There is a floor for it. It is laid with triangles and hexagons. At each corner one grey triangle, one gold one and two hexagons meet. The step $a$ leads along an edge of the grey triangle, turning right round it. The step $b$ leads along an edge of the gold triangle, turning left round it. So from each corner exactly one step $a$ and exactly one step $b$ lead away, and one of each arrives.

:::piece floors
:::

*Walk round a shape, and the same letters lead you across the second floor.* On an upright edge you stand still there. After one round the next step takes both walkers back to their beginning.

:::try close
Show that every bar leads back to its beginning on the second floor. How is it with a single cell?
+++ A hint
Three steps $a$ lead once round a grey triangle. Where do $a, b^{-1}, a, b^{-1}, a, b^{-1}$ lead?
+++ Ours
Three steps $a$ lead round a grey triangle and back, and three steps $b$ round a gold one. So $a^3b\,a^{-3}b^{-1}$ leads back, and so does $a\,b^3a^{-1}b^{-3}$. With $a, b^{-1}$ by turns one has always the same hexagon at one's side. It has six edges, so $(ab^{-1})^3$ leads back, and so do $(b^{-1}a)^3$ and $(a^{-1}b)^3$. Therefore $(ab^{-1})^2a$ leads to the same place as $b$, and $(a^{-1}b)^2a^{-1}$ to the same place as $b^{-1}$. So the lying bar leads to the same place as $b\,b\,b^{-1}b^{-1}$, and that is the beginning.

A single cell has the word $a\,b\,a^{-1}b^{-1}$. It does not lead back, but to another corner.
:::

So the bars leave no trace. And the tray? If $3$ divides $N$, then $(b^{-1}a)^N\,b^N\,a^{-N}$ leads back as well. This is a disappointment, for the law says nothing now.

But the walk that comes back has gone somewhere. *How often did it go round a gold triangle?* Count each gold triangle as often as the walk goes round it to the left, count a round to the right as $-1$, and add over all gold triangles. Call the result the *gold number* of the walk.

:::law What adds up
A patch without holes is covered exactly by finitely many tiles without holes, whose rims come to no corner twice, and the word of each tile leads back to its beginning on the second floor. Then the word of the patch does too, and its gold number is the sum of the gold numbers of the tiles.
:::

It does not matter at which corner of the second floor a walk begins. The floor can be shifted and turned by a third of a full turn so that any corner comes to lie on any other, and the grey, the gold and the arrows on the grey and the gold again. It does not matter either at which corner of the rim one begins to read, for a closed walk goes round the same places wherever it begins.

:::try add
Prove the law, with the same cut as before.
+++ A hint
What does the way $P$ contribute, if one goes there and back?
+++ Ours
The first law says that the word of the patch leads back, and so does every closed walk along the rims of the tiles. For a walk round a single tile, to the left, the gold number is that of the tile. Now let a walk $W_1W_2$ be cut by the way $P$ into $W_1P$ and $P^{-1}W_2$. On the second floor $P$ and $P^{-1}$ lead along the same edges, there and back. So $W_1P\,P^{-1}W_2$ goes round every triangle just as often as $W_1W_2$ does. So the gold number of the whole walk is the sum of those of the two parts. If the law holds for patches with fewer tiles, it therefore holds for this one.
:::

:::piece gold
:::

*The same two floors.* After a full round each gold triangle that the walk has gone round shows how often.

:::try gold
Find the gold numbers of the three bars. Then find that of the tray with $N$ rows for $N = 3k$. What follows?
+++ A hint
Going round a grey triangle or a hexagon does not mean going round a gold triangle.
+++ Another hint
Take the rim as $(b^{-1}a)^{3k}\, b^{3k}\, a^{-3k}$. Each of the three parts leads back by itself.
+++ Ours
*The bars.* In $a^3b\,a^{-3}b^{-1}$ one goes round one grey triangle to the right and, after the step $b$, round another one to the left. No gold triangle is gone round. In $a\,b^3a^{-1}b^{-3}$ one goes round one gold triangle to the left and round another one to the right, together $0$. The lying bar has the word $(ab^{-1})^2ab\,(a^{-1}b)^2a^{-1}b^{-1}$. Put in $b^{-1}b$ after the third $a$, and $bb^{-1}$ after the last $a^{-1}$. That changes no round. Now it reads $(ab^{-1})^3\,b\,b\,(a^{-1}b)^3\,b^{-1}b^{-1}$. One goes round one hexagon, takes two steps, goes round another hexagon, and takes the two steps back. Again the gold number is $0$.

*The tray.* The part $(b^{-1}a)^{3k}$ goes $k$ times round a hexagon, $a^{-3k}$ goes $k$ times round a grey triangle, and $b^{3k}$ goes $k$ times to the left round a gold triangle. So the tray has the gold number $k$.

If the tray were covered with bars, its gold number would be a sum of zeros. So a tray with $3k$ rows, $k \ge 1$, cannot be filled. For nine rows no numbers and no colours could have shown this, for one can cover each of its cells once with sixteen bars laid and one taken away.
:::

Eight rows are still missing. For $N = 3k + 2$ the rim is $(b^{-1}a)^{3k+2}\,b^{3k+2}\,a^{-3k-2}$. Leave out what leads round and back: $3k$ of the pairs $b^{-1}a$ in the first part, $3k$ letters $b$ in the second, and $3k$ letters $a^{-1}$ in the third. The gold number falls by $k$, as before, and what remains is the rim of the tray with two rows, which has only three cells. Walk it on the second floor: it leads once round a gold triangle, to the left. So the gold number of the tray is $k + 1$.

:::law No tray of threes
A tray with $N$ rows, $N \ge 1$, can never be filled with bars of three.
:::

John Conway and Jeffrey Lagarias [proved this in 1990](https://doi.org/10.1016/0097-3165%2890%2990057-4), with this second floor. They also showed that for $8, 9, 17, 18, \dots$ rows no argument with colours or numbers can do it.

## Up and down

The tray with two rows is itself a possible tile: three cells that touch one another. We call it a *clover*. It can stand *upright*, with one cell above two, or on its *head*, with two above one.

:::try head
What is the gold number of a clover on its head? What follows for a tray that is filled with bars and clovers of both kinds?
+++ A hint
Its word is $a^2b\,a^{-1}b\,a^{-1}b^{-2}$. Use the rules of the second floor to make it shorter, and keep count of the rounds.
+++ Another hint
A clover upright and one on its head can lie side by side as two rows of three. How can the same six cells be covered otherwise?
+++ Ours
Two rows of three cells can be covered by two lying bars, so the gold number of this patch is $0$. They can also be covered by an upright clover and one on its head. The first has the gold number $1$. The law asks first whether the other one leads back at all: its word is $a^2b\,a^{-1}b\,a^{-1}b^{-2}$. Instead of $a^2$ one can take $a^{-1}$, and instead of $b^{-2}$ one can take $b$. So it leads to the same place as $a^{-1}b\,a^{-1}b\,a^{-1}b$, and that is the beginning. So its gold number is $-1$.

If a tray is filled with bars and clovers, its gold number is the number of upright clovers minus the number of those on their heads. For $N = 3k$ this is $k$, and for $N = 3k + 2$ it is $k + 1$.
:::

:::law Up minus down
Whenever a tray with $3k$ or $3k - 1$ rows, $k \ge 1$, is filled with bars and clovers, there are exactly $k$ more clovers upright than on their heads.
:::

This is something that the rim knows. In general it does not say how the tiles lie: the tray with five rows can be filled with bars and clovers in $30$ ways. But it knows this difference, before the first tile is laid.

:::piece clovers
:::

*Fill the tray with as few clovers as you can.* Choose what you lay, and press a cell. A bar gets its middle there. An upright clover gets its upper cell there, and one on its head its lower cell. For some trays a button shows a filling with clovers alone.

:::try twelve
Now only clovers are allowed. Show that the tray with $N$ rows can be filled at most if $N$ leaves the remainder $0$, $2$, $9$ or $11$ on division by $12$.
+++ A hint
You know the number of all clovers, and you know the difference between the two kinds.
+++ Another hint
The sum and the difference of two whole numbers are both even or both odd.
+++ Ours
There must be $\frac{N(N+1)}6$ clovers, so $N = 3k$ or $N = 3k - 1$ with $k \ge 1$. The sum of the two numbers is $\frac{N(N+1)}6$ and their difference is $k$. So $\frac{N(N+1)}6 - k$ is even.

For $N = 3k$ this is $\frac{k(3k+1)}2 - k = \frac{k(3k-1)}2$. It is even exactly if $4$ divides $k(3k-1)$. For even $k$ the factor $3k - 1$ is odd, so $4$ must divide $k$. For odd $k$ it must divide $3k - 1$, and this happens exactly if $k$ leaves the remainder $3$ on division by $4$. So $N = 3k$ leaves the remainder $0$ or $9$ on division by $12$.

For $N = 3k - 1$ we get $\frac{(3k-1)k}2 - k = \frac{3k(k-1)}2$. It is even exactly if $4$ divides $k$ or $k - 1$. So $N$ leaves the remainder $11$ or $2$.
:::

That is only half of the answer: so far nothing says that a filling exists. But in all these cases there is one, as the same paper states.

:::try strips
Show that for every $N \ge 1$ that leaves the remainder $0$, $2$, $9$ or $11$ on division by $12$ the tray can be filled with clovers alone. For $N = 2, 9, 11, 12$ you may use the piece above.
+++ A hint
Two clovers, one upright and one on its head, fill two rows of three cells. They also fill three rows of two.
+++ Another hint
Cut the tray with $N + 12$ rows below its twelfth row. Which part of the rest is a tray with $N$ rows?
+++ Ours
For $N = 2$ the tray is one upright clover. For $N = 9, 11, 12$ the button above shows a filling, with $9$ clovers upright and $6$ on their heads, with $13$ and $9$, and with $15$ and $11$.

Now suppose that the tray with $N$ rows can be filled. The first twelve rows of the tray with $N + 12$ rows are a tray with twelve rows. Below it stand $N$ rows with $13, 14, \dots, N + 12$ cells. Take the first twelve cells of each. The others form a tray with $N$ rows. What was taken is a slanting block with $N$ rows of twelve cells.

This block can be filled for each $N \ge 2$, for $N = 2x + 3y$ with whole numbers $x, y \ge 0$. Two rows of twelve are four times two rows of three, and three rows of twelve are six times three rows of two. So all three parts can be filled, and one gets from $N$ to $N + 12$.
:::

:::answer 1
**What does a rim know of what it encloses?** Look at your first answer. What do you know now that no count of cells can tell? What have you seen that the rim cannot tell?
:::

# Every rule is a tile
@ Can one draw a proof?

Turn everything round. Until now there was a tray, and we looked for something that obeys the rules of the tiles. Now somebody hands us only letters and a list of rules, such as
$$ab = ba .$$
Bring everything to one side, $a\,b\,a^{-1}b^{-1}$. A *rule* is a word that shall have no effect. Which other words then have no effect either, whatever the letters may stand for, as long as they obey the rules?

Two things are certainly allowed. *One may put in or strike out a letter next to its reverse*, like $a\,a^{-1}$ or $a^{-1}a$. And *one may put in a rule*, at any place, read from any of its letters on, and also backwards. To read a word *backwards* always means two things here: the letters come in the opposite order, and each is replaced by its reverse. So $a\,b\,c^{-1}$ read backwards is $c\,b^{-1}a^{-1}$, and this is just what undoes it. If these steps lead from the empty word to a word $w$, we say that $w$ *follows* from the list. The least number of rules that one must put in on the way is the *cost* of $w$. One may also go from $w$ to the empty word, at the same cost. For a rule that has been put in can be taken out by putting it in once more beside it, backwards, and striking out.

Nothing else follows. For take the words as things to do, and count two of them as the same if such steps lead from one to the other. Then the letters obey the rules, and only those words have no effect that follow from the list. This is [the largest world](R:dev.grp.free.von-dyck.two-short-rules) in which the rules hold, and its name is the *group* with these letters and rules. A list may also be endless, and [some groups cannot do without](R:dev.grp.obey.lamps.million-rules) such a list.

:::try sixes
Show that $a^3b^2a^{-3}b^{-2}$ follows from $ab = ba$. What does it cost at most?
+++ A hint
Lay it out. What does a rule look like on the board of squares?
+++ Ours
Exchange neighbours. Each time that one replaces $ab$ by $ba$ one has put in one rule, for $ab = (a\,b\,a^{-1}b^{-1})\,b\,a$. To carry both $b$ to the left past three $a$ takes $6$ exchanges, and then $b^2a^3a^{-3}b^{-2}$ can be struck out. So the cost is at most $6$. On the board of squares this is the rim of three times two squares, and each exchange lays one of them.
:::

:::piece swap
:::

*Press between two letters to exchange them.* What stands next to its reverse disappears by itself. Each exchange lays a square, and the squares are counted. The picture shows the walk of the word. A square is shaded if the walk now goes round it a different number of times from the first walk. So if you exchange two letters and exchange them back, two squares have been laid and nothing is shaded. Get rid of the whole word with as few squares as you can.

So a rule can be drawn as a *tile*. Draw a polygon whose edges carry letters and arrows so that one reads the rule round it. Lay such tiles together so that edges only meet if they carry the same letter and the same arrow. Bend and stretch the tiles as you like. A tile may also be turned over. Then its rule is read backwards. Single edges may stick out like threads. Two edges of the same tile may also lie on one another, corners of a tile may fall together, and an edge may end at the corner where it begins. A rule of one letter needs this. Rules without letters are left out. If the drawing is in one piece and has no holes, one can walk round it on the outside, go along a thread there and back, and read a word. We call such a drawing, with finitely many edges, a *floor* for this word. A single corner is a floor for the empty word.

:::law A floor for every consequence
A word follows from a list of rules exactly if there is a floor for it whose tiles are rules of the list. Its cost is the least number of tiles in such a floor.
:::

Egbert van Kampen [drew such floors in 1933](https://en.wikipedia.org/wiki/Van_Kampen_diagram). For about thirty years they were hardly used.

:::try unroll
First direction. There is a floor with $m$ tiles for the word $w$. Show that $w$ follows from the list, at a cost of at most $m$.
+++ A hint
Take an edge at which a tile touches the outside, and remove this edge.
+++ Ours
If there are no tiles, there are only threads, and they form a tree. The walk round it turns back at the end of some thread, and there a letter stands next to its reverse. Strike both out, and remove the thread. In the end nothing is left.

If there are tiles, then on some edge a tile has the outside on its other side. Let $x$ be the letter there and $r = x\,y$ the word of this tile, read from this edge on. The word of the floor is $w = u\,x\,v$. Remove the edge, and with it the tile. Now one goes round the other side of the tile, and the new floor has $m - 1$ tiles and the word $u\,y^{-1}v$. If this word can be reached with at most $m - 1$ rules, put in $x\,y$ after $u$. This gives $u\,x\,y\,y^{-1}v$, and after striking out it is $u\,x\,v$.
:::

:::try sew
Second direction. Show that every word that follows from the list at the cost $m$ has a floor with at most $m$ tiles.
+++ A hint
Follow the steps by which the word arises, and change the floor with each step. Three kinds of steps have to be drawn.
+++ Another hint
The difficult one is striking out $x\,x^{-1}$. Two edges follow one another on the rim. Sew them together. What if they already begin and end at the same corners?
+++ Ours
The empty word has a floor that consists of one corner. Suppose that a floor for a word is drawn, and do the next step.

*Putting in $x\,x^{-1}$.* Draw a thread with the letter $x$ to the outside, at the corner where the walk is at this moment.

*Putting in a rule.* Draw a tile for it on the outside that touches the floor only at this corner. The number of tiles grows by one.

*Striking out $x\,x^{-1}$.* On the walk round the floor two edges follow one another, $e$ from $p$ to $q$ and $f$ from $q$ to $p'$, and $f$ carries the same letter as $e$ and is used against its arrow if $e$ is used along it, or the other way round. If $e$ and $f$ are the same edge, there and back, it is a thread that ends at $q$. Remove it. If $p$ and $p'$ are different corners, turn $f$ round $q$ through the outside until it lies on $e$, and sew the two together. If $p$ and $p'$ are the same corner and $e$ and $f$ are two edges, then they form a closed line, and a part of the floor lies inside it. This part hangs on the rest only at $p$, for on the walk round the floor nothing comes between $e$ and $f$ at $q$. Cut it off and throw it away. If $q$ is the same corner too, $e$ and $f$ are two closed lines side by side. Cut off both of them, with all that lies inside. What is left has just the right word.

So with each step we get a floor for the next word, and the number of tiles grows only when a rule is put in.
:::

Take a patch without holes that is filled with bars, for example two rows of three cells. The upright edges on the rims of the bars carry no letter, and no two of them touch, for at each corner of a honeycomb only one upright edge ends. So one can shrink each of them to a point. Then the patch is a floor for the word of its rim, with the three words of the bars as rules. So the rim must follow from these three rules. But the reverse need not hold. A floor may be bent, and tiles may be turned over. On the honeycomb they may not.

:::try fold
On a board of squares there are lying strips of two and of three squares. Show that the word $a\,b\,a^{-1}b^{-1}$ of a single square follows from the rules of the two strips, though no strip has room in a single square. What does it cost?
+++ A hint
$3 - 2 = 1$.
+++ Ours
The rules say $a^2b = b\,a^2$ and $a^3b = b\,a^3$. So
$$a\,b = a^{-2}a^3b = a^{-2}b\,a^3 = b\,a^{-2}a^3 = b\,a .$$
The third step holds since $a^{-2}b = b\,a^{-2}$ says the same as $b\,a^2 = a^2b$. So two rules are enough: a strip of three, and a strip of two turned over. One alone is not enough. If one follows only the first rule, the letters $a$ and $b$ may stand for shuffles for which $a^2$ has no effect and $ab$ is not $ba$. In the same way for the second rule.
:::

So this is what the rim knows: whether there is a floor of rules inside it. A borrowed bar is a tile that has been turned over. For numbers and colours it was enough that the borrowed bars cancel cell by cell. For words they have to fit together edge by edge, and this is a stronger demand. Therefore the second floor saw what no colour sees.

# Streets of tiles
@ How large must a floor be?

A short rim on a sheet of paper cannot enclose much. Of all fields with a fence of the length $L$ the round one is the largest, and its area is only $\frac{L^2}{4\pi}$. Is there such a limit for the floors of a list too?

:::try square
Show that $a^nb^na^{-n}b^{-n}$ costs exactly $n^2$ with the rule $ab = ba$.
+++ A hint
One direction is a square full of squares. For the other one, look at the walk of a word on the board, and count how often it goes round the squares.
+++ Ours
The square with the side $n$ is a floor with $n^2$ tiles, so the cost is at most $n^2$.

Every word that follows from $ab = ba$ gives a closed walk on the board of squares. Add up how often it goes round each square, to the left as $+1$ and to the right as $-1$. Putting in a letter beside its reverse does not change this sum. Putting in the rule, forwards or backwards, adds one round about a single square, and changes the sum by $1$ or $-1$. The empty word has the sum $0$, and our word has the sum $n^2$. So at least $n^2$ rules must be put in.
:::

So a rim with $4n$ letters can cost $n^2$. Now take another single rule. The letter $a$ says *add $1$*, and the letter $t$ says *halve*. If one halves a number, adds $1$ and doubles it again, one has added $2$:
$$t\,a\,t^{-1} = a^2 .$$

:::try double
Show that the word $w_n = t^n a\,t^{-n}\;a\;t^n a^{-1}t^{-n}\;a^{-1}$ follows from this rule, at a cost of at most $2(2^n - 1)$.
+++ A hint
What becomes of $t^n a\,t^{-n}$?
+++ Ours
One rule turns $t\,a\,t^{-1}$ into $a^2$. Then $t\,a^2t^{-1} = t\,a\,t^{-1}\,t\,a\,t^{-1}$ becomes $a^4$ with two rules, and so on. So $t^na\,t^{-n}$ becomes $a^{2^n}$ with $1 + 2 + 4 + \dots + 2^{n-1} = 2^n - 1$ rules. In the same way $t^na^{-1}t^{-n}$ becomes $a^{-2^n}$. What remains is $a^{2^n}a\,a^{-2^n}a^{-1}$, and this can be struck out.
:::

:::piece streets
:::

*Choose $n$.* The floor has a lower half and an upper half that is shifted by one unit. All tiles are equal: one edge $a$ on one side, two on the other, and an edge $t$ at each end. They are drawn smaller and smaller only because there is no room for them on flat paper.

Is there no better way? Each tile has exactly two edges with the letter $t$. Enter a tile through one of them and leave it through the other. On the far side of this edge there is the next tile, or the outside. So the tiles of any floor for this rule form *streets*. A street that begins at a $t$ on the rim ends at another $t$ on the rim, and two streets never cross. Other streets may close into rings inside, and we do not need them. If a thread carries the letter $t$, it is a street with no tile.

:::try pairs
There are $4n$ letters $t$ and $t^{-1}$ on the rim of a floor for $w_n$. Which of them are joined by streets? Show that in the first half, $t^n a\,t^{-n}$, the streets join the $j$th $t$ with the $j$th $t^{-1}$ counted from the end.
+++ A hint
Walk along the rim from one end of a street to the other, and back along the side of the street. This is a closed walk. The side of the street carries only letters $a$ and $a^{-1}$.
+++ Another hint
Let $a$ add $1$ and let $t$ halve. Then the piece of the rim between the two ends must add a whole number.
+++ Ours
All edges $t$ of a street point to the same side of it. So the walk round the rim goes along one end with the arrow and along the other against it. A street joins a $t$ with a $t^{-1}$.

Let $s$ be the piece of the rim between the two ends. Together with one side of the street it forms a closed walk in the floor. Such a walk has no effect. If it comes to some corner twice, it is made of shorter closed walks. If it goes along one edge and back, this is clear. And if it comes to no corner twice, what lies inside it is a floor for its word, so its word follows from the rule. So $s$ has the same effect as a word in $a$ and $a^{-1}$ alone. (If the street is a thread, $s$ itself is the closed walk.) So $s$ adds a whole number. In particular $s$ contains as many $t$ as $t^{-1}$, since otherwise it would stretch or shrink distances.

Take the $j$th $t$ of the first block. With as many $t$ as $t^{-1}$ in between, its partner is the $j$th from the end in the second block or in the fourth. If it lies in the second block, the piece between them is $t^{n-j}a\,t^{-(n-j)}$, which adds $2^{n-j}$. If it lies in the fourth block, the piece is
$$s = t^{n-j}a\,t^{-n}\;a\;t^na^{-1}\,t^{-(n-j)} .$$
Try it on a number $x$: the result is $x + 2^{-j}$. This is not a whole number more, for $j \ge 1$. So the partner does not lie in the fourth block, but in the second.
:::

:::try exact
Conclude that $w_n$ costs exactly $2(2^n - 1)$.
+++ A hint
How long is a street whose inner side adds up to $2^{n-j}$?
+++ Another hint
What can the letters $t$ of the third block be joined with?
+++ Ours
A street with $m$ tiles has $m$ letters on one side and $2m$ on the other. Take the street that begins at the $j$th $t$ of the first block. The rule read round a tile is $t\,a\,t^{-1}a^{-2}$. So in the direction from $t$ to $t^{-1}$ the single letters lie on the side of the piece $s$. They add up to $2^{n-j}$, so there are at least $2^{n-j}$ of them. So this street has at least $2^{n-j}$ tiles.

Now the third block. Its letters $t$ cannot be joined with the $t^{-1}$ of the second block. The piece between would be $t^{-k}a\,t^{k}$, which adds $2^{-k}$, so $k = 0$, and it would be the single letter $a$. But on this side of the street there are two letters for each tile, so what they add up to is even. And the partners in the second block are already taken. So the $j$th $t$ of the third block is joined with the $j$th from the end in the fourth. The piece between them is $t^{n-j}a^{-1}t^{-(n-j)}$, which adds $-2^{n-j}$, and as before this street has at least $2^{n-j}$ tiles.

So there are at least $2(2^{n-1} + \dots + 2 + 1) = 2(2^n - 1)$ tiles.
:::

:::law Halving is dear
With the single rule $t\,a\,t^{-1} = a^2$ the word $w_n$ has only $4n + 4$ letters, and it costs exactly $2(2^n - 1)$.
:::

For $n = 20$ this is a rim of $84$ letters and a floor with $2\,097\,150$ tiles. The rim does know that a floor exists. But it does not say how large it will be.

# Shorter with every tile
@ Can one see at the rim what to do next?

There are lists for which the opposite holds, and one of them is the most famous. Take four letters and one rule of eight:
$$a\,b\,a^{-1}b^{-1}\,c\,d\,c^{-1}d^{-1} .$$
It belongs to the surface of a pretzel with two holes. Cut this surface open along four closed lines through one point, and it becomes an octagon whose rim reads this rule.

:::piece shorten
:::

*Press a letter.* If at least five letters of the rule, read forwards or backwards in the ring, stand in a row from there on, they are replaced by the remaining ones, read backwards, and the word becomes shorter. Letters that then stand next to their reverses are struck out. Which of the words can be made to disappear?

Each replacement makes the word shorter, so one is soon at the end. But one could be stuck: no long piece of the rule stands anywhere, and the word is not empty. Does it then perhaps follow all the same, in a cleverer way?

With $ab = ba$ this happens. The word $a^2b^2a^{-2}b^{-2}$ follows, and nowhere in it do three letters of the rule stand in a row. With the rule of eight it does not happen.

:::law Six in a row
Let $w$ be a word that is not empty, in which no letter stands next to its reverse, and that follows from the rule of eight. Then somewhere in $w$ at least six letters stand in a row that also follow one another in the rule, read round in a ring, forwards or backwards.
:::

The proof looks at a floor for $w$ with as few tiles as possible, and counts its corners. First let the floor be a single disc whose rim comes to no corner twice.

:::try eight
Show that at each corner inside the floor at least eight corners of tiles meet.
+++ A hint
At one corner of a tile a letter arrives and the next one leaves. Which ends of letters are neighbours in this way? There are eight ends, the beginning and the end of $a$, $b$, $c$ and $d$.
+++ Another hint
If one turns round a corner and comes back to an end that one has just left, two tiles lie side by side like mirror images.
+++ Ours
At each corner of a tile two ends of letters meet. In the rule $a\,b\,a^{-1}b^{-1}c\,d\,c^{-1}d^{-1}$ these are, one after another, the end of $a$ with the beginning of $b$, the end of $b$ with the end of $a$, the beginning of $a$ with the end of $b$, the beginning of $b$ with the beginning of $c$, the end of $c$ with the beginning of $d$, the end of $d$ with the end of $c$, the beginning of $c$ with the end of $d$, and the beginning of $d$ with the beginning of $a$. Each of the eight ends occurs exactly twice. If one joins neighbours, one gets a single ring:
$$\begin{aligned} & a_{\text{end}},\ b_{\text{beg}},\ c_{\text{beg}},\ d_{\text{end}}, \\ & c_{\text{end}},\ d_{\text{beg}},\ a_{\text{beg}},\ b_{\text{end}}, \end{aligned}$$
and then again $a_{\text{end}}$.

Go round a corner inside the floor, from edge to edge. With each corner of a tile that one passes one takes a step in this ring. If one never turns back, one must take at least eight steps to return.

Suppose that one turns back. Then one has crossed an edge between two tiles, and the corner before the edge joins the same two ends as the corner behind it. In the rule each such corner occurs only once. So the two tiles are different ones, and they are mirror images of one another: read from this edge on, one says the rule and the other says it backwards. Remove the common edge. Then the two become one tile, with a word $u\,u^{-1}$. So we have a floor with $F - 1$ tiles, if $F$ was their number, and one of them reads $u\,u^{-1}$. As in the proof of "A floor for every consequence" the word $w$ arises from it by putting in $F - 1$ words, one for each tile. But $u\,u^{-1}$ costs nothing, for it arises by putting in letters next to their reverses. So $w$ costs at most $F - 2$, and it has a floor with at most $F - 2$ tiles. This is impossible, since ours had as few as possible.
:::

:::piece octagons
:::

*Press a tile to read round it.* In the first picture eight tiles meet at one corner. They are drawn as petals, for eight real octagons have no room there on flat paper. The second picture shows two tiles that are mirror images.

:::try count
The floor has $F \ge 2$ tiles and its rim has $L$ edges. For a corner $v$ on the rim let $c(v)$ be the number of corners of tiles that meet there. Show that the sum of the numbers $4 - c(v)$ over all corners of the rim is at least $16F + 8$.
+++ A hint
For a disc, corners minus edges plus tiles is $1$. Count the corners of the tiles, and count the edges, in two ways.
+++ Ours
The rim has $L$ corners. Let there be $V$ corners inside and $E$ edges. Each tile has eight edges. An edge inside belongs to two tiles, or twice to one, and an edge of the rim to one. So $8F + L = 2E$. Together with $(V + L) - E + F = 1$ this gives
$$V = 1 + 3F - \tfrac L2 .$$
The tiles have $8F$ corners together. At each inner corner of the floor at least eight of these corners meet. So
$$8F \ge 8V + \sum c(v) = 8 + 24F - 4L + \sum c(v),$$
and therefore $\sum \bigl(4 - c(v)\bigr) = 4L - \sum c(v) \ge 16F + 8$.

For the eight petals $F = 8$ and $L = 48$. At $40$ corners of the rim one tile lies, and at $8$ there are two. So the sum is $40 \cdot 3 + 8 \cdot 2 = 136$, and this is exactly $16 \cdot 8 + 8$.
:::

Now distribute this sum among the tiles. If at a corner of the rim only one corner of a tile lies, this tile gets $3$. If $c \ge 2$ corners of tiles meet there, each of them brings its tile $\frac{4 - c}{c}$, and this is at most $1$.

:::try six
Show that for $F \ge 2$ at least two tiles have six edges in a row on the rim.
+++ A hint
On average a tile gets more than $16$. How many of its eight corners must then belong to it alone?
+++ Another hint
If the edges of a tile that lie on the rim form several separate runs, few corners belong to it alone.
+++ Ours
Let $p$ of the eight corners of a tile belong to it alone. Then it gets at most $3p + (8 - p) = 8 + 2p$. This is more than $16$ only if $p \ge 5$.

A corner belongs to a tile alone if it lies on the rim between two edges of this tile. Let the edges of the tile on the rim form $m$ separate runs. Since $F \ge 2$, between two runs, or between the end and the beginning of the only one, there is at least one other edge. So there are at most $8 - m$ edges in the runs, and in a run with $k$ edges there are $k - 1$ corners between them. So $p \le 8 - 2m$. For $m \ge 2$ this is at most $4$. So a tile that gets more than $16$ has only one run, with $p + 1 \ge 6$ edges.

It has at most seven edges on the rim, so $p \le 6$, and it gets at most $20$. If at most one tile got more than $16$, all of them together would get at most $20 + 16(F - 1) = 16F + 4$. But they get at least $16F + 8$. So there are at least two such tiles.
:::

:::try whole
Complete the proof of the law, for any floor of $w$.
+++ A hint
A floor may consist of several discs and threads that hang together at single corners. Look at a part at its end.
+++ Another hint
The word begins somewhere on the rim. This beginning may lie in the middle of a run of six. Why are two such tiles a help?
+++ Ours
A floor with as few tiles as possible consists of discs, whose rims come to no corner twice, and of threads. They hang together at single corners, like the branches of a tree. Each disc is itself a floor with as few tiles as possible for its own rim, since otherwise one could exchange it for a smaller one. So what we have shown about discs holds for it. Mark also the corner at which $w$ begins to be read.

If there are several parts, at least two of them hang on the rest by one corner only. The marked corner lies in at most one of these two, if one does not count the corners at which they hang. Take the other part. If it is a thread, a letter stands next to its reverse in $w$. This was excluded. So it is a disc, and $w$ contains its rim as one piece, read from the corner at which it hangs. If there is only one part, it is a disc too, since a single thread would again bring a letter next to its reverse. It is read from the marked corner on.

So in $w$ stands the whole rim of a disc, read from some corner $o$ on. If the disc is a single tile, these are eight letters of the rule in a row. If it has more tiles, two of them have six edges in a row on the rim. The corners between these edges belong to one tile alone, so $o$ can lie between the edges of at most one of the two runs. The other run stands in $w$ without a break.
:::

So strike out letters next to their reverses, and shorten the word with the rule, as long as either is possible. If the word disappears, it follows. If one is stuck before that, it does not follow. Max Dehn found [this procedure for such surfaces](https://en.wikipedia.org/wiki/Word_problem_for_groups) and published it in 1912.

:::try price
Show that a word with $L$ letters that follows from the rule of eight costs at most $\frac L4$.
+++ A hint
What becomes of six letters of the rule that stand in a row, and how much shorter is the word then?
+++ Ours
Strike out letters next to their reverses, as long as there are any. This costs nothing. If the word is not empty, it contains six letters of the rule in a row. Replace them by the other two, read backwards. For this one puts in one rule, and the word becomes shorter by at least $4$. So this can happen at most $\frac L4$ times.
:::

What a contrast. With $ab = ba$ the cost can grow like the square of the length, with $t\,a\,t^{-1} = a^2$ like a power of $2$, and here it cannot grow faster than the length itself. Every word with $L$ letters that follows has some floor with at most $\frac L4$ octagons. Take a group that is given by finitely many letters and finitely many rules, and suppose that there is a number $C$ such that each word with $L$ letters that follows costs at most $C \cdot L$. The groups for which this is so are exactly the *hyperbolic* ones. Usually they are defined by [distances in the group](A:grp.hyperbolic.space). That each of them has [such a list of replacements](A:grp.hyperbolic.dehn), and so a cost of this kind, is proved there. That the cost in turn forces the distances is a theorem of Mikhail Gromov, which we only report. Finitely many rules are essential: whoever takes *all* words that shall have no effect as rules pays at most $1$ for each of them, in any group.

:::answer 2
**What does a rim know of what it encloses?** You have seen floors that grow like the rim, like its square, and like a power of $2$. What does the rim always know, and what does it know only for some lists? Write down what you would say now.
:::

# Where the rim is silent
@ What if there is something it cannot see?

All of this needed a patch without holes. For the tray with four rows ten cells have to be covered. Three bars cover nine of them. One cell stays free.

:::piece middle
:::

*Leave exactly one cell free.*

:::try hole
Show that for each $N = 3k + 1$ one can lay bars on the tray so that only the middle cell stays free. For the tray with four rows show that it can be no other cell.
+++ A hint
For $N \ge 4$ the outermost ring of cells has $3(N-1)$ cells.
+++ Another hint
The rows' numbers show which rows may contain the free cell. The tray looks the same from all three sides.
+++ Ours
For $N = 1$ the only cell is the middle one, and nothing has to be laid. For $N = 3k + 1 \ge 4$ the outermost ring has $3(N-1) = 9k$ cells. Begin at one tip and go along the side, but stop before the next tip. These are $N - 1 = 3k$ cells in a line, so $k$ bars cover them. Do the same from each tip, always in the same sense. Then the ring is covered. What remains is a tray with $N - 3$ rows and the same middle.

Now let $N = 4$. Number the rows $0, 1, 2, 3$. The sum of these numbers over all cells is $0 + 2 + 6 + 12 = 20$. Every bar covers a sum divisible by $3$. So the number of the row with the free cell leaves the remainder $2$, and the free cell lies in the third row. By symmetry it also lies in the third row counted from each of the other two tips. The only cell of which this is true is the middle one.
:::

The rim of the tray with four rows does not lead back on the second floor. Without the hole this would be a proof that nothing can be done. With the hole it only says that *something* is inside. Every hole has a rim of its own, and its word can carry away what is left over. So a word that does not lead back forbids only a covering without holes. Whether there is room for a hole, and whether one is there, has to be seen inside.

And yet the second floor knows where the hole must be.

:::law Only the middle
Bars are laid on a tray with $3k + 1$ rows, $k \ge 0$, so that exactly one cell stays free. Then it is the middle cell.
:::

William Thurston raised the question, and J. C. Lagarias and D. S. Romano [proved it in 1993](https://doi.org/10.1016/0097-3165%2893%2990065-G). Numbers in the cells are not enough for it. For ten rows one can leave the cell at a tip free with borrowed bars. But one can see it on the second floor, and the next three tasks show how. Let each edge of that floor have the length $1$.

Let $o$ be the lowest corner of the leftmost cell in the last row, and $h$ the lowest corner of the free cell. Let $W$ be the word of the tray, read from $o$, and $H = a\,b\,a^{-1}b^{-1}$ that of the free cell, read from $h$. Choose a way $P$ from $o$ to $h$ along the rims of the bars and of the free cell that comes to no corner twice.

:::try cutopen
Show that $W P H^{-1}P^{-1}$ leads back on the second floor, and that it has the gold number $0$. Show the same for the rounds about the grey triangles and about the hexagons.
+++ A hint
Cut the tray open along $P$.
+++ Ours
After the cut there is no hole any more. One can walk once round the whole rim: round the tray from $o$ to $o$, along one side of the cut to $h$, round the free cell with the cell on the right, so backwards, and along the other side of the cut back to $o$. This is the word $W P H^{-1}P^{-1}$. If a part of $P$ lies on the rim of the tray or of the free cell, or if these two rims have an edge in common, this part becomes a thread. So we have a floor for this word, and its tiles are the bars. Therefore the word follows from the words of the bars.

Putting in a letter next to its reverse changes neither where a walk ends nor any number of rounds. Putting in the word of a bar does not change the end either. We have already seen the rounds of a bar, when we looked for its gold number. A bar that rises to the right goes round one grey triangle in each direction, a bar that rises to the left round one gold one in each direction, and a lying bar round one hexagon in each direction. So each bar has the sum $0$ for each of the three kinds.
:::

:::try shift
Begin $P$ on the second floor at a corner $s$ from which $H$ leads straight down. Show that $P$ ends exactly $k$ further to the left than it began, however far up or down it leads.
+++ A hint
Leave out of $W$ what leads round and back. What remains?
+++ Another hint
Add up the areas of all fields, each as often as the closed walk $W P H^{-1}P^{-1}$ goes round it to the left. The sum is $0$. Which part comes from $W$ and $H$, and which one lies between $P$ and the shifted $P$?
+++ Ours
*Where the walks lead.* The corners of the floor are of three kinds, according to their place in the grey triangle. From corners of the same kind a word leads in the same way, only shifted. From the three kinds $H$ leads in three different directions, a third of a full turn apart, each time by $2\sqrt3$, and for one kind straight down. Let $s$ be of this kind.

The word of the tray is $W = (ab^{-1})^{3k}a\,b^{3k+1}a^{-3k-1}b^{-1}$. Without the rounds $(ab^{-1})^{3k}$, $b^{3k}$ and $a^{-3k}$ it becomes $a\,b\,a^{-1}b^{-1} = H$. So $W$ also leads from $s$ straight down by $2\sqrt3$. As $WP$ and $PH$ lead to the same corner, $H$ leads straight down from the end of $P$ too. So the end of $P$ is of the same kind as $s$, and in $WP$ the way $P$ is the same as from $s$, only shifted down by $2\sqrt3$.

*The areas.* By the last task the closed walk $W P H^{-1}P^{-1}$ encloses the area $0$, if each field counts as often as the walk goes round it to the left. Now exchange $W$ for $H$. This takes away $k$ rounds about a hexagon, $k$ about a gold triangle and $k$ about a grey one, all to the left. A hexagon is as large as six triangles, and a triangle has the area $\frac{\sqrt3}4$. Together this is $8k \cdot \frac{\sqrt3}4 = 2\sqrt3\,k$. So the rest must have the area $-2\sqrt3\,k$.

The rest goes from $s$ along $H$ down, then along the shifted $P$, along $H$ back up, and along $P$ back to $s$. One may put a straight line in the place of $H$, both times, for what this changes at one place it changes back at the other. In the same way one may put a straight line in the place of $P$. What remains is a parallelogram with an upright side of the length $2\sqrt3$. If $P$ ends by $x$ further to the right than it began, the round goes to the left and the area is $2\sqrt3\,x$. So $x = -k$.
:::

:::try descend
Let $r$ rows lie below the free cell. Choose $P$ cleverly, and show that $r \ge k$. Conclude the law.
+++ A hint
Go from $h$ down to the last row, along the rims of the bars, and then to the left along the bottom. How far to the right can one come on the second floor with each row?
+++ Another hint
Below $h$ there is an upright edge. It is not free only if the two cells beside it belong to the same lying bar.
+++ Ours
A single step $a$ or $b$ leads on the second floor by $\frac12$ to the right or by $1$ to the left. So a step $a^{-1}$ or $b^{-1}$ leads by at most $1$ to the right, and so do two steps $ab$ or $ba$.

*One row down.* Let us stand at the lowest corner of a cell that is not in the last row. An upright edge leads down from here, between two cells of the next row.

- If the two do not belong to the same bar, go down this edge. From its lower end two edges lead down, $a^{-1}$ to the left and $b^{-1}$ to the right, to the lowest corners of the two cells. Each of them lies between one of the two cells and the cell or the outside below. They cannot both be blocked, for then three cells that touch one another would lie in one bar. Take a free one.
- If the two belong to the same bar, it lies, and its third cell lies to the right or to the left of them. Go over the two cells on that side and down at the end of the bar, to the lowest corner of its last cell. To the right this is $a\,b^{-1}a\,b^{-1}a^{-1}$, to the left $b\,a^{-1}b\,a^{-1}b^{-1}$. Since $(ab^{-1})^3$ and $(ba^{-1})^3$ lead back, the first leads to the same place as $b\,a^{-1}a^{-1}$, and so as $b\,a$, and the second to the same place as $a\,b$.

So with each row one comes on the second floor by at most $1$ further to the right.

*The way $P$.* Go from $o$ along the bottom to the corner at which this descent ends, and then climb up along the descent to $h$. Leave out what goes there and back. Then $P$ comes to no corner twice. For on the zigzag between two rows it only goes in one direction, and then it goes on to the next row. The part along the bottom is $(ab^{-1})^j$. It runs along the rim of one hexagon. As it consists of whole pairs $ab^{-1}$, it can end only at three of its corners. From $s$ these lie by $0$, $\frac32$ and $\frac32$ to the right. Climbing $r$ rows leads by at most $r$ to the left. So $P$ ends by at most $r$ to the left of its beginning. We know that it is exactly $k$. So $r \ge k$.

*The middle.* Turn the tray by a third of a full turn. It looks the same, and bars stay bars. So in each of the three directions at least $k$ rows lie between the free cell and the side. But in every tray the three numbers add up to $N - 1$, for the cell $(i, j)$ they are $N - 1 - i$, $j$ and $i - j$. Here this is $3k$. So each of them is $k$, and there is only one such cell, the middle one.
:::

Lagarias and Romano also found in how many ways the bars can lie: in exactly $2^k$. For $1$, $4$, $7$, $10$ and $13$ rows a computer that tries all ways finds $1$, $2$, $4$, $8$ and $16$.

## No bound

The second kind of silence is deeper. Suppose that somebody gives you finitely many letters, a finite list of rules and a word, and you want to know whether the word follows. You can try all floors for the word: first those without tiles, then those with one tile, then those with two, and so on. For each number of tiles there are only finitely many, as we shall see. If the word follows, you will find it out one day. If it does not, you search for ever. When may you stop? (With an endless list not even this search is always possible, for it may be that no program can write down the rules.)

:::try bound
Finitely many letters and a finite list of rules are given. Show that the following two are the same. *First,* there is a program that decides for every word whether it follows. *Second,* there is a program that calculates for each $L$ a number $B(L)$ such that every word with at most $L$ letters that follows costs at most $B(L)$.
+++ A hint
There are only finitely many words with at most $L$ letters.
+++ Another hint
For the other direction: a word that costs at most $B$ has a floor with at most $B$ tiles. How many edges can this floor have?
+++ Ours
*Floors can be tried one after another.* Let $w$ have $L$ letters, and let no rule have more than $q$ letters. Each edge of a floor for $w$ belongs to a tile or occurs on the walk round the floor. So a floor with at most $m$ tiles has at most $qm + L$ edges. It does not matter how the edges are bent. All that counts is which corners each edge joins, its letter and its arrow, in which order the ends of the edges follow one another round each corner, and with which edge, in which direction, the walk on the outside begins. Here the two ends of an edge are told apart, for both may lie at the same corner. With at most $qm + L$ edges there are only finitely many such descriptions, and a single corner without an edge is one of them. For each a program can check whether it is a floor for $w$. Is it in one piece? Can it be drawn on paper? From the order round the corners one can read off the walks round all fields, the outside among them, and a drawing in one piece fits on paper exactly if corners minus edges plus fields is $2$. (A single corner without edges has one field, the outside.) For draw first a tree of edges that reaches all corners, and thicken it to a disc. Each other edge is a strip that is glued to the rim. It either cuts one piece of the rim into two or joins two pieces into one. The pieces of the rim at the end are the walks round the fields. So the number is $2$ exactly if every strip has cut a piece, and then each strip can be drawn beside the others on the paper. Then one reads the words of these walks: that of the outside must be $w$, and each other one a rule, read from any of its letters on and perhaps backwards.

*From the first to the second.* For a given $L$ go through all words with at most $L$ letters. As there are finitely many letters, there are only finitely many. Ask the program which of them follow. For each of these try the floors with $0, 1, 2, \dots$ tiles until one is found. This comes to an end, because a floor exists. Let $B(L)$ be the largest number of tiles that was needed.

*From the second to the first.* Let a word $w$ with $L$ letters be given. Calculate $B(L)$. If $w$ follows, it has a floor with at most $B(L)$ tiles. There are only finitely many of these. Try them all. If none is a floor for $w$, then $w$ does not follow.
:::

So a rim would have to say how many tiles are enough for its smallest floor. In 1955 Pyotr Novikov showed that there is [a finite list of rules](A:grp.undecidable.novikov-boone) for which no program decides which words follow, and William Boone found another proof in 1958. For such a list no function that a program can calculate is a bound for the cost of the words that follow. Whatever program somebody writes to say how many tiles are enough for $L$ letters, for some $L$ it says too little.

:::try witness
Again there are finitely many letters and finitely many rules. There is a second way to search. While one person tries all floors, another one takes $1, 2, 3, \dots$ cards, tries all ways to give each letter a shuffle of them so that the rules are obeyed, and looks whether the word has an effect. When do the two together come to an end with every word?
+++ A hint
What does each of them find, and when does neither find anything?
+++ Ours
If the word follows, the first one finds a floor, and the second one never finds anything. If the word does not follow, the first one never finds anything. The second one finds something exactly if there are shuffles of finitely many cards that obey the rules and for which the word has an effect. So the two come to an end with every word exactly if each word that does not follow is betrayed by shuffles of finitely many cards. For such lists there is [a program that decides](A:grp.geometric.word-problem) everything.

For Novikov's list there must therefore be a word that does not follow and has no effect in any shuffles of finitely many cards that obey the rules.
:::

A floor, or things that obey the rules and betray the word: this was the choice for the tray too. For a finite list a floor is a proof that everybody can check, and so are shuffles of finitely many cards. If a word does not follow, there is always something that betrays it, namely the largest world in which the rules hold. But it may be endless, like the second floor, on which we also counted the rounds. That one has a pattern, so we could see that the rules hold and what the walk does. In general there need not be such a pattern. Whatever one agrees to accept as a proof that a word does *not* follow, if a program can check such proofs and never accepts a false one, then for Novikov's list some word that does not follow has no such proof. For otherwise one could search for a floor and for such a proof side by side, and one of the two would always be found.

So for some lists there are words with neither a floor nor shuffles of finitely many cards that betray them. There are even [four rules](R:dev.grp.free.higman-relations-no-finite-quotients.four-in-a-circle) for which *no* word at all has an effect in finite shuffles, although the group is infinite.

# Your turn
@ What would you walk round?

## Four problems

:::try twothree
**Two by three.** For which $p, q \ge 1$ can a board with $p$ columns and $q$ rows be covered with rectangles of two by three squares, which may lie or stand?
+++ A hint
Treat the $2$ and the $3$ separately, each time with two rings of cards that share one card.
+++ Another hint
Take rings of two cards. What do $a^2b^3a^{-2}b^{-3}$ and $a^3b^2a^{-3}b^{-2}$ do?
+++ Ours
Let the first ring and the second ring have two cards each and share one. Then $a^2$ and $b^2$ have no effect. So neither have the words $a^2b^3a^{-2}b^{-3}$ and $a^3b^2a^{-3}b^{-2}$ of the tiles. So $a^p$ and $b^q$ can be exchanged, and as before $2$ divides $p$ or $q$. With rings of three cards one sees in the same way that $3$ divides $p$ or $q$. Neither side may be $1$, since the tiles would not have room.

This is enough. If $2$ divides one side and $3$ the other, all tiles can lie in the same direction. If $6$ divides one side, let the other one be $q \ge 2$. Then $q = 2x + 3y$ with whole numbers $x, y \ge 0$. Strips of the height $2$ or $3$ and a length divisible by $6$ can be covered, and with $x$ of the first and $y$ of the second kind one covers the board.

So it works exactly if $2$ divides one of the sides, $3$ divides one of the sides, and neither side is $1$.
:::

:::try sorting
**Half of all pairs.** Let $w$ be a word with $L$ letters that follows from $ab = ba$. Show that it costs at most $\frac{L^2}8$.
+++ A hint
Bring all letters $a$ and $a^{-1}$ to the left. Or to the right. What do the two ways cost together?
+++ Ours
Let $p$ of the letters be $a$ or $a^{-1}$ and $q$ of them $b$ or $b^{-1}$, so $p + q = L$. To exchange two neighbours of different kinds costs one rule, also if one of them or both are reverses: for example $a^{-1}b = b\,a^{-1}$ is the rule read from another letter on.

There are $pq$ pairs of a letter of the first kind and one of the second. Let $s$ of them stand in the order "second kind first". Bringing the first kind to the left takes $s$ exchanges, and bringing it to the right takes $pq - s$. One of the two is at most $\frac{pq}2$. Afterwards all letters of one kind stand together. Since the walk of $w$ is closed, there are as many $a$ as $a^{-1}$, and as many $b$ as $b^{-1}$, and all can be struck out.

As $pq \le \left(\frac L2\right)^2$, the cost is at most $\frac{L^2}8$.
:::

:::try quick
**A quick answer to a dear question.** With the rule $t\,a\,t^{-1} = a^2$ a word with $L$ letters can need a floor whose size grows like a power of $2$. Find nevertheless a quick way to decide whether a given word follows.
+++ A hint
Let $a$ add $1$ and let $t$ halve. It is clear that a word that follows has no effect on numbers. Show the reverse.
+++ Another hint
Every word can be brought into the form $t^{-i}a^mt^{j}$ with $i, j \ge 0$.
+++ Ours
From the rule one gets $t\,a^m = a^{2m}t$ and $a^mt^{-1} = t^{-1}a^{2m}$ for all whole $m$. So each $t$ can be moved to the right past letters $a$, and each $t^{-1}$ to the left. Where a $t$ meets a $t^{-1}$, both are struck out. In the end the word is $t^{-i}a^mt^{j}$ with $i, j \ge 0$.

What does this do to a number $x$? It is first doubled $i$ times, then $m$ is added, and then it is halved $j$ times. The result is $2^{i-j}x + 2^{-j}m$. If this is always $x$, then $i = j$ and $m = 0$, and the word $t^{-i}t^i$ can be struck out. So a word follows *exactly* if it has no effect on numbers.

So one takes the number $0$ and the number $1$ and lets the word act on them. A map $x \mapsto cx + d$ that leaves both where they are has no effect. The numbers are fractions whose numerators and denominators have at most about $L$ binary digits, and there are $L$ steps. So a word with $84$ letters is decided in a moment, though its floor may need two million tiles.
:::

:::try lid
**The sixth side.** Each edge of a cube carries a letter and an arrow, and the letters stand for shuffles. Going round five of the sides has no effect. Show that this is also true of the sixth. Is the same true of every surface that is covered with tiles, if all tiles but one have no effect?
+++ A hint
Press the open box flat.
+++ Another hint
For the second question take a very small covering of a surface that is not a ball.
+++ Ours
The five sides together are a disc. One can press the box flat so that the bottom lies in the middle and the four walls round it, and nothing overlaps. It is a patch without holes, and its rim is the rim of the sixth side. By the first law it has no effect.

In the same way for every covering of a ball with tiles whose rims come to no corner twice: all tiles but one form a disc. On other surfaces it can fail. Take a sheet of three times three squares, and glue its right side to the left one and its upper side to the lower one. The result is the surface of a ring with nine tiles, and the rim of each comes to four different corners. Let $a$ stand on the three edges that lead to the right through the last column, in all three heights, and $b$ on the three edges that lead upwards through the last row. All other edges change nothing. The square in the last column and the last row has the word $a\,b\,a^{-1}b^{-1}$. The two others in the last column have $a\,a^{-1}$, the two others in the last row $b\,b^{-1}$, and the remaining four say nothing. So all tiles but one have no effect. But if $a$ exchanges the first two of three cards and $b$ the last two, the last tile has one.
:::

## New, and still open

*One rule and two.* If the list has only one rule, there is always a program that decides which words follow. Wilhelm Magnus [proved this in 1932](https://en.wikipedia.org/wiki/Word_problem_for_groups). In 1969 V. V. Borisov had a list with twelve rules for which there is none, and at the beginning of 2025 this was still [the smallest number known](https://arxiv.org/abs/2501.18306). In December 2026 Joseph MacManus and Vladimir Vankov [announced a list with two rules](https://arxiv.org/abs/2612.23192). In the same month Olga Kharlampovich and Alexei Miasnikov [announced a program](https://arxiv.org/abs/2612.38287) that decides for two lists with one rule each whether they give the same group. Both papers are preprints and still have to be checked by others.

*The dearest single rule.* The rule $t\,a\,t^{-1} = a^2$ is not the worst. Put $t\,a\,t^{-1}$ in the place of $t$, so that the rule reads
$$(t\,a\,t^{-1})\,a\,(t\,a\,t^{-1})^{-1} = a^2 .$$
Then the largest cost of a word grows like a tower $2^{2^{2^{\cdots}}}$ whose height itself grows with the length of the word, roughly like its logarithm to the base $2$. This was found by Alexander Platonov, after work by Steve Gersten. Is there a single rule that is dearer? In [a survey of January 2025](https://arxiv.org/abs/2501.18306) this was not known. Nor was it known whether for each single rule a program can decide in a time that is bounded by some power of the length.

:::found
- Counting and painting see only how often cells are covered, and borrowed tiles deceive them
- If no tile has an effect, neither has the rim of a patch without holes. So two shuffles can prove that a patch cannot be covered
- A tray of threes can never be filled with bars, and the rim knows how many more clovers stand upright than on their heads
- If the bars leave exactly one cell of a tray free, it is the middle one
- A word follows from a list of rules exactly if there is a floor of rules for it, and the cost is the least number of tiles
- With $ab = ba$ the cost can grow like the square of the length, with $t\,a\,t^{-1} = a^2$ like a power of $2$, and with the rule of eight it is at most a quarter of the length
- For some finite lists no program decides which words follow, and then no calculable bound for the size of the smallest floors exists
:::

:::answer 3
**What does a rim know of what it encloses?** Read your three answers. What does it know for certain, what does it know only if one asks it the right question, and what will it never tell?
:::

:::ours
Write a number at each edge, and count it with the opposite sign if one goes along the edge the other way. If the patch has no holes and all tiles are walked round in the same sense as the patch, the sum along the rim is the sum of the sums round the tiles. The number of cells can be found in this way. Write at each upright edge, for the way up, how far to the right it stands, measured in widths of a cell, and $0$ at the others. Walking round a cell to the left, one goes up on its right side and down on its left side, and the sum is $1$. But there is more. Letters that stand for shuffles cannot simply be added, for their order matters. But if no tile has an effect, the rim has none. On the second floor, if every tile leads back, even the number of rounds adds up. So the rim of a tray knows how many more clovers stand upright than on their heads, although in general it does not say where they lie.

What it can say in this way is exactly whether there is a floor of rules inside it, with tiles that may be bent and turned over. This is not the same as whether the tray can be filled. If the rim says no, it is impossible. If it says yes, one still has to look inside.

It does not say how large the smallest floor is. For some lists one sees at the rim a tile that one can take away, and then the next one, until nothing is left. For others a rim of $84$ letters encloses two million tiles. And there are finite lists for which no program can calculate a bound for the smallest floors. Then no program can tell for every rim when to stop looking.

To say yes one needs a floor, and for a finite list a floor can be laid on the table and checked. To say no it is enough to have something that obeys the rules and betrays the word, such as two shuffles, or a second floor on which one counts the rounds. It always exists, but it may be endless. And for some finite lists every kind of proof that a program can check leaves out some words to which the answer is no. Where both kinds of proof can be found, the art is to know which of the two to look for.
:::
