title: Two at once
question: How can one tell that two things have nothing to do with each other?
design: direct
needs: groups, normal subgroups, homomorphisms; rearrangements of a few things, even and odd; turns in space and the determinant in one chapter; complex numbers in one chapter
colour: #8a2f5e
form: chapters

# Two plates
@ Can one move the one and spare the other?

On a table stand two round plates. Each has five slots, and in the slots lie five discs with the numbers $1$ to $5$. There are two buttons, $X$ and $Y$. Each button moves the discs of *both* plates at once. What it does on the left plate is not what it does on the right one. One can also press a button backwards.

:::piece plates
:::

*Mix the two plates. Then bring the left plate back into order, and only the left one.* One cannot touch a single plate. Whatever one does to the one, something happens to the other. And still it may be that the two have nothing to do with each other.

Three ways of connecting the buttons are built in. Begin with the first.

:::try onlyright
In the first wiring $X$ passes three discs round on the left plate and all five on the right. $Y$ passes round all five on the left and three on the right. Find presses after which the left plate is as before and the right one is not. Then find presses that spare the right plate.
+++ A hint
How often must one press $X$ until the left plate looks as it did?
+++ Ours
Press $X$ three times. On the left the three discs have gone once round, and nothing has happened. On the right the ring of five has made three steps, and it needs five to come home. So every disc on the right lies elsewhere.

In the same way $YYY$ moves the left plate alone.
:::

That was easy, and perhaps too easy. One has found *one* thing that can be done to the right plate alone. What else can be done to it?

:::try carry
Let $W$ be a row of presses that leaves the left plate as it is and does something to the right one. Let $V$ be any row of presses. Press $V$, then $W$, then $V$ backwards, that is, its presses undone in the opposite order. What happens to the two plates?
+++ A hint
Look at the left plate first. What has $W$ done there, in the middle of it all?
+++ Ours
On the left $W$ does nothing, so $V$ is undone at once. The left plate rests.

On the right $V$ brings each disc to another slot, then $W$ works, and then $V$ is taken back. The result is what $W$ does, but in other slots. If $W$ passes the discs in the slots $1, 2, 3$ round, and $V$ brings the discs from the slots $a, b, c$ into these slots, then the whole passes round the discs in $a, b, c$.
:::

So one success brings many. Let $N$ be the set of everything that can be done to the right plate while the left one rests. If two things belong to $N$, so does the one followed by the other, and each can be undone. So $N$ is a group. And by the last task it is closed under a change of slots, by everything that the buttons can do on the right. In the usual words, $N$ is a *normal subgroup* of the group of the right plate.

:::try everything
On either plate alone the two buttons can make each of the $60$ even rearrangements of five things, in all three wirings. Use this, and [the theorem that this group has no normal subgroups except itself and the one with a single element](A:grp.permutations.a5-simple). How many states of the two plates can one reach with the first wiring?
+++ A hint
How large is $N$?
+++ Ours
$N$ is a normal subgroup, and it has more than one element, since $XXX$ does something. So it is the whole group of $60$. Everything that can be done on the right at all can be done there while the left plate rests.

Now choose any even order for the left and any for the right. First bring the left plate into its order, no matter what happens on the right. Then repair the right one, with the left at rest. So all $60 \cdot 60 = 3600$ pairs can be reached.
:::

Now take the second wiring. On the left $X$ passes round the slots $1, 2, 3$ and $Y$ the slots $3, 4, 5$. On the right $X$ does the same and $Y$ passes round $1, 4, 5$. Try to spare the left plate.

:::try second
Show that it cannot be done. Whenever the left plate is in order, so is the right one.
+++ A hint
Give the slots of the right plate other names, so that it does what the left one does.
+++ Another hint
The slot that takes part in both rings has to be called $3$.
+++ Ours
On the left the slot $3$ lies in both rings, on the right the slot $1$. Call the slots $2, 3, 1$ of the right plate by the new names $1, 2, 3$, in this order, and leave $4$ and $5$ their names. The ring $1 \to 2 \to 3 \to 1$ is also the ring $2 \to 3 \to 1 \to 2$, and so it reads $1 \to 2 \to 3 \to 1$ in the new names. The ring $1 \to 4 \to 5 \to 1$ becomes $3 \to 4 \to 5 \to 3$.

So with the new names the right plate does exactly what the left one does, at each press. They only *looked* like two plates. They are one plate, written down twice.
:::

And the third wiring? There both plates have a ring of three for $X$ and a ring of five for $Y$, so the trick from the beginning fails: what brings the left home after three or five steps does the same on the right.

:::try third
In the third wiring $X$ passes round $1, 2, 3$ on the left and $1, 2, 4$ on the right, and $Y$ passes round all five on both. Is this one plate or two? Decide it by pressing.
+++ A hint
Look for a short row of presses that comes home sooner on one plate than on the other. Try $X$ followed by $Y$ backwards.
+++ Ours
$X$ and then $Y$ backwards has to be repeated three times on the left until everything is at home, and twice on the right. So two rounds, that is four presses, bring the right plate home and not the left. Three rounds do it the other way round.

So $N$ has more than one element, and again all $3600$ pairs can be reached. Two plates.
:::

Two plates, or one plate written twice. We have seen nothing between them. Is there nothing?

:::answer 0
A first answer, however rough. **How can one tell that two things have nothing to do with each other?**
:::

# All or nothing
@ What lies between free and bound?

Let $S$ be the group of everything that can be done on the left, and $T$ the group for the right. What the buttons do together is a set $H$ of pairs $(s, t)$. It is a group too, a subgroup of the group $S \times T$ of all pairs, in which one calculates on each side separately. Each $s$ occurs in some pair, and so does each $t$. That is all one knows.

A group is called *simple* if it has more than one element and no normal subgroup except itself and the one with a single element.

:::law All or nothing
Let $S$ and $T$ be simple groups, and let $H$ be a subgroup of $S \times T$ in which each element of $S$ and each element of $T$ occurs. Then either $H$ consists of *all* pairs, or $H$ consists of the pairs $(s, \varphi(s))$, where $\varphi$ is an isomorphism from $S$ to $T$.
:::

*Proof.* Let $N$ be the set of all $t$ for which $(1, t)$ belongs to $H$. It is a normal subgroup of $T$. For if $v$ is in $T$, some pair $(u, v)$ belongs to $H$, and with $(1, t)$ also $(u, v)(1, t)(u, v)^{-1} = (1, vtv^{-1})$. This is the trick with the plates.

Let $N = T$, and let $s$ and $t$ be given. Some pair $(s, t')$ belongs to $H$, and $(1, t't^{-1})$ does too. So $(s, t)$ belongs to $H$, and $H$ is everything.

Otherwise $N$ has only one element. Then two pairs of $H$ with the same left side are equal, since their quotient is of the form $(1, t)$. So the left side determines the right one: $H$ consists of the pairs $(s, \varphi(s))$, and as $H$ is a group, $\varphi$ is a homomorphism. Each $t$ occurs, so $\varphi$ leads onto $T$. What it sends to $1$ is a normal subgroup of $S$. It is not all of $S$, because $T$ has more than one element. So it is only $1$, and $\varphi$ is an isomorphism. ∎

One sees how strange this is. Somebody connects wires as they like. It may be very hard to see what comes out. But there is no "a little bit dependent". Either the right plate is nothing but the left one under other names, or it is as free as if it stood in another house.

:::try different
On the left stands the plate with five discs and its $60$ orders. On the right stands any machine with a group $T$, as large as you like. Show: if no normal subgroup $K$ of $T$ has a quotient $T/K$ isomorphic to the group $S$ of the plate, then the two are free, *however the buttons are connected*. Apply it to a dial with $n$ positions, and to a machine with fewer than $60$ states.
+++ A hint
This time look at what can be done to the *left* plate while the right one rests.
+++ Ours
Let $M$ be the set of all $s$ for which $(s, 1)$ belongs to $H$. It is a normal subgroup of $S$, and $S$ is simple. If $M = S$, all pairs belong to $H$, as in the proof.

If $M$ has only one element, the right side determines the left one, and we get a homomorphism from $T$ onto $S$. If $K$ is what it sends to $1$, then $T/K$ is isomorphic to $S$. This was excluded.

The group of a dial is commutative, and so are all its quotients, but $S$ is not. And a group with fewer than $60$ elements has no quotient with $60$. In both cases nobody can connect the two so that they depend on each other.
:::

## Between all and nothing

Most groups are not simple. Let now all $120$ rearrangements of the five discs be possible, the even and the odd ones.

:::try odd
Each of two plates with five discs can be brought into all $120$ orders. Use that [the only normal subgroups](A:grp.permutations.normal-subgroups-of-sn) of this group are the group itself, the even rearrangements, and the group with one element. How many states can the two plates have together? Find all possible numbers, and say what they mean.
+++ A hint
How many elements has $H$, if $N$ has $n$ elements?
+++ Another hint
For each $s$ there are as many $t$ as $N$ has elements. Now count from the other side.
+++ Ours
For each of the $120$ possible $s$ the pairs $(s, t)$ in $H$ differ by the elements of $N$. So $H$ has $120\,|N|$ elements. In the same way it has $120\,|M|$ elements, if $M$ is what can be done to the left alone. So $M$ and $N$ have the same size.

If $N$ has $120$ elements, there are $14400$ states, and the plates are free. If $N$ has one element, there are $120$, and the plates are one.

If $N$ has $60$ elements, there are $7200$. Then $M$ and $N$ both consist of the even rearrangements. Let $(s, t)$ be in $H$. If $s$ is even, $(s, 1)$ belongs to $H$, so $(1, t)$ does, and $t$ is even. Likewise the other way round. So the two plates share exactly one thing: they are always both even or both odd. Everything else is free, for with $(s, t)$ all the pairs $(ms, nt)$ with even $m$ and $n$ belong to $H$.
:::

So between free and bound there can be a *common part*, one bit here. In the general case it is the same. What two machines share is a common quotient of their groups: both show the same thing, and apart from that they are free. Édouard Goursat described this in 1889.

:::read R:dev.grp.products.goursat.matching-quotients | Which subgroups does a product have besides the obvious ones?
All subgroups of a product, described in this way, and how one counts them.
:::

One can make this visible. Take two plates with four discs each. Each has $24$ orders. Draw a table with a row for each order of the left plate and a column for each order of the right one. A cell is filled if the buttons can reach this pair.

:::piece table
:::

*Choose a wiring and let the buttons be pressed at random until nothing new comes.* Then sort the rows and the columns. What looked like noise is a few blocks, or a line, or everything.

:::try fourdiscs
The [normal subgroups](A:grp.permutations.normal-subgroups-of-s4) of the group of four discs have $1$, $4$, $12$ and $24$ elements. What numbers of filled cells are possible? What do the plates share in the case of the six blocks?
+++ A hint
There are three ways to split four discs into two pairs. What does a rearrangement do to these three?
+++ Ours
With $n$ elements in $N$ there are $24n$ filled cells: $24$, $96$, $288$ or $576$.

Six blocks belong to $n = 4$. The quotient has six elements. It is the group of all rearrangements of three things, and one can say which: the three ways to split the four discs into pairs. The normal subgroup with four elements leaves each of the three ways alone. So the plates agree, up to names, about what happens to these three. Everything beyond that is free.
:::

:::try missing
The case $288$ does not occur in the piece. Show that with only two buttons it never does.
+++ A hint
In this case the plates share being even or odd, and not more. What do the buttons do to the three splittings?
+++ Ours
Suppose that $X$ is even on both plates or odd on both, and the same for $Y$. On either plate, look at what $X$ and $Y$ do to the three splittings. Together they make all six rearrangements of them.

If both are odd, they are two different exchanges. If one is odd and one is even, they are an exchange and a ring of three. Both even is impossible. Now any two different exchanges of three things go over into any other two, if one gives other names to the three things, and the same is true for an exchange and a ring of three. So the names of the splittings on the right can be chosen so that $X$ and $Y$ do there what they do on the left. But then the plates share all that happens to the splittings, and there are at most $96$ pairs.

With three buttons one could share the one bit and no more: for example $X$ and $Y$ do the same on both plates, and $Z$ passes round three discs on the left and does nothing on the right.
:::

# Two questions
@ What does the one tell about the other?

Leave the buttons for a while. Throw a die, and ask two questions about the result. *Is the number even? Is it at most $2$?* Half of the numbers are even. Among $1$ and $2$ it is again one half. So whoever hears the answer to the second question has learned nothing about the first. Such questions are called *independent*: the chance that both answers are yes is the product of the two chances,
$$\tfrac12 \cdot \tfrac13 = \tfrac16 .$$

But there is only *one* die. Nobody has thrown twice.

:::piece die
:::

*Choose the number of sides. Press a side to let it belong to $A$, to $B$, to both or to neither.* Look for two independent questions. With six sides there are some, and with twelve there are many. Then try seven.

:::try seven
A die has $n$ equally likely sides. Call a question *real* if it has sides for which the answer is yes and sides for which it is no. Show that for a prime number $n$ there are no two real questions that are independent. Show that for every other $n \ge 4$ there are.
+++ A hint
Let $a$ sides belong to the first question, $b$ to the second and $c$ to both. What does independence say about these whole numbers?
+++ Ours
Independence says $\frac cn = \frac an \cdot \frac bn$, so $cn = ab$. If $n$ is prime, it divides $a$ or $b$. But both lie between $1$ and $n - 1$. So a prime number of sides is one single thing, and no question splits it.

If $n = uv$ with $u, v \geq 2$, write the sides into a rectangle with $u$ rows and $v$ columns. "Is it in the first row?" and "Is it in the first column?" have the chances $\frac1u$ and $\frac1v$, and the chance for both is $\frac1{uv}$.
:::

Independence can come from a machine with two separate parts. But it can also come from numbers that fit by luck.

:::try sumseven
Throw two dice. Show that "the sum is $7$" and "the first die shows $3$" are independent. What about "the sum is $6$" and "the first die shows $3$"? Explain the difference to someone who says that the first die always has an influence on the sum.
+++ Ours
The sum $7$ has the chance $\frac6{36} = \frac16$. That the first die shows $3$ has the chance $\frac16$. Both together mean that the throw is $3$ and $4$, with the chance $\frac1{36}$. So they are independent. For the sum $6$ there are five throws, and $\frac5{36} \cdot \frac16$ is not $\frac1{36}$.

The first die does influence the sum. But "independent" speaks of something else. It asks whether the *chance* of the sum $7$ is changed when one knows the first die. It is not, since whatever the first die shows, exactly one number of the second leads to $7$. For the sum $6$ the chance changes: if the first die shows a $6$, it is zero.
:::

So two questions may be independent, and still one may not be able to say that the one thing has two parts. For groups it is different. If the two questions respect the calculation, luck plays no role.

:::law Two questions to a group
Let $G$ be a finite group, and let $f$ and $g$ be homomorphisms from $G$ onto groups $A$ and $B$. Choose $x$ in $G$ at random, each element with the same chance. Then $f(x)$ and $g(x)$ are independent if and only if each pair $(a, b)$ occurs as $(f(x), g(x))$.
:::

*Proof.* The map $x \mapsto (f(x), g(x))$ is a homomorphism to $A \times B$. Each pair that occurs at all occurs for the same number of elements $x$, since these form a coset of the kernel. So if all $|A|\,|B|$ pairs occur, each has the chance $\frac1{|A|} \cdot \frac1{|B|}$, which is the product of the chances of $a$ and of $b$. Conversely this product is never zero. So if $f(x)$ and $g(x)$ are independent, every pair occurs. ∎

*What is possible at all is possible equally often.* So for groups "the one tells nothing about the other" and "everything can happen together" are the same. With the die they are not: there are questions for which all four pairs of answers occur, and which are not independent. ("Even?" and "at least $4$?", for example.)

:::try mixed
Mix $n \ge 3$ cards, so that each order is equally likely. Is the question whether the order is even or odd independent of the question which card lies on top? And for $n = 2$? (The second question is not a homomorphism.)
+++ A hint
Exchange two cards that are not on top.
+++ Ours
For $n \geq 3$ they are independent. Take all orders with a given card on top. Exchanging the last two cards matches the even ones among them with the odd ones. So whichever card lies on top, even and odd have the chance $\frac12$ each.

For $n = 2$ there are only two orders, and the card on top tells which one it is.
:::

:::try splits
Mix four cards. Is the question whether the order is even independent of what has happened to the three splittings into pairs? Use the law and the table with $24$ rows.
+++ Ours
No. A rearrangement of the four cards is even exactly if it rearranges the three splittings evenly. (Exchanging two cards, say $1$ and $2$, leaves the splitting $12 \mid 34$ alone and exchanges the other two. So an exchange of two cards gives an exchange of two splittings, and every rearrangement is made of exchanges.) So the pair "even order, odd rearrangement of the splittings" never occurs. By the law the two are not independent, and here one sees more: the second answer determines the first.
:::

:::answer 1
Once more, and perhaps in other words. **How can one tell that two things have nothing to do with each other?**
:::

# Two by two
@ Is it enough if no one is tied to any other?

Three lamps hang in a row, and each is on or off. Somebody has connected them in secret. Each toss changes them by chance. You may uncover two lamps at a time, whichever you like.

:::piece friends
:::

*Toss many times and count.* The two lamps that you see have nothing to do with each other. Cover another lamp. Again nothing. Then uncover all three.

:::try coins
Toss two coins. The third lamp is on if both coins show the same. Show that any two of the three are independent, and that all three together are not.
+++ Ours
There are four equally likely results. The first and second lamp are the two coins. Given the first coin, the third lamp is on for exactly one result of the second coin. So the first and the third lamp take each pair of values with the chance $\frac14$. For the second and the third it is the same.

But from two of them one knows the third one. Of the eight patterns only four occur: the number of lamps that are on is always odd.
:::

So two by two is not enough. Nobody who looks only at pairs can notice that there is a connection. Is this always to be feared?

:::try dials
Let $k \ge 2$ dials with $m \geq 2$ positions each, numbered from $0$ to $m - 1$, be connected so that the sum of their numbers is always divisible by $m$, and let everything else be possible. Show that any $k - 1$ of them are free of each other, and all $k$ are not.
+++ Ours
Set any $k - 1$ dials as you like. There is exactly one position of the last one that makes the sum divisible by $m$. So all positions of the $k - 1$ occur, each exactly once. All $k$ are not free, because $m - 1$ of $m$ patterns never occur.

This is used to share a secret among $k$ people. All together can find it, and any $k - 1$ of them know nothing.
:::

Now go back to the plates with five discs. Put twenty of them on the table, all moved by the same few buttons. Any two of them are free: each pair of orders can be reached. Could there be a hidden connection between three, or between all twenty?

:::piece commutator
:::

*There are three plates, and the row of presses $U$ spares the first, while $V$ spares the second.* Press $U$, then $V$, then $U$ backwards, then $V$ backwards. Look at the three plates.

:::try spare
What happens on the first plate, and what on the second? What can one say about the third?
+++ Ours
On the first plate $U$ does nothing, so there is $V$ and then $V$ backwards. It rests. On the second $V$ does nothing, so there is $U$ and $U$ backwards. It rests too. On the third plate there are $u$, $v$, $u$ backwards, $v$ backwards. This is $1$ only if $u$ and $v$ commute there. So as a rule the third plate moves, and both others rest.
:::

This is the decisive trick. From two rows that spare *one* plate each comes a row that spares *both*. It works because rearrangements do not commute, and the lamps show that it must fail when everything commutes.

For elements $u, v$ of a group the element $uvu^{-1}v^{-1}$ is called their *commutator*. Call a group *perfect* if each of its elements is a product of commutators. The group of the $60$ even orders is perfect: the products of commutators form a normal subgroup, and it is not only $1$, as the group is not commutative.

:::law Two by two is enough
Let $S_1, \dots, S_k$ be perfect groups, $k \ge 2$, and let $H$ be a subgroup of $S_1 \times \dots \times S_k$ so that for any two places each pair of elements occurs at these places in some element of $H$. Then $H$ contains all lists.
:::

:::try twobytwo
Prove it. Fix a place, say the last, and look at the set $N_i$ of all $z$ that occur at the last place in an element of $H$ that has $1$ at the places $1, \dots, i$.
+++ A hint
What do you know about the elements of $H$ that have $1$ at the place $i + 1$, and nothing else is known of them?
+++ Another hint
Take an element of $H$ with $1$ at the places $1, \dots, i$ and one with $1$ at the place $i + 1$. Form their commutator.
+++ Ours
We show by induction that $N_i = S_k$ for all $i$ up to $k - 1$. For $i = 1$ this is the assumption on the places $1$ and $k$.

Let $N_i = S_k$ with $i + 1 \leq k - 1$, and let $x, y$ be any elements of $S_k$. There is an $h$ in $H$ with $1$ at the places $1, \dots, i$ and $x$ at the last. There is an $h'$ in $H$ with $1$ at the place $i + 1$ and $y$ at the last, by the assumption on these two places. The commutator of $h$ and $h'$ has $1$ at all the places $1, \dots, i + 1$, and $xyx^{-1}y^{-1}$ at the last. So $N_{i+1}$ contains all commutators. It is a group, and $S_k$ is perfect, so it is all of $S_k$.

So $H$ contains each list that has only one entry different from $1$, if it stands at the last place. The last place was not special, so the same holds for every place, and every list is a product of such lists.
:::

So twenty plates, or a million, are free as soon as no two of them are the same plate written twice. To be sure of a million plates one has to compare only pairs.

:::try notperfect
Let $S$ be a group that is not perfect. Show that there is a subgroup of $S \times S \times S$ in which every pair occurs at any two places, and which does not contain all lists.
+++ A hint
The products of commutators form a normal subgroup $S'$. What can you say about the quotient $S/S'$?
+++ Ours
In $A = S/S'$ all commutators are $1$, so $A$ is commutative, and it has more than one element. Write $\bar x$ for the class of $x$. Let $H$ be the set of all $(x, y, z)$ with $\bar x\,\bar y\,\bar z = 1$. As $A$ is commutative, $H$ is a subgroup. If $x$ and $y$ are given, choose $z$ in the class of $(\bar x\bar y)^{-1}$. So all pairs occur at the first two places, and for the other places it is the same. But $(x, 1, 1)$ is not in $H$ if $\bar x \neq 1$.

So the law is exactly as far as one can go. Two by two is enough for perfect groups, and for no others.
:::

# The mirror
@ Is being mirrored something by itself?

Hold your right hand in front of a mirror. Behind the glass is a left hand. No turning about makes a right hand out of it. So a body has a position, and besides that it is of one kind or the other. Are these two things that have nothing to do with each other?

Take a sign with three arms at right angles: one red, one blue, one gold. Beside it stands its mirror image.

:::piece mirror
:::

*Turn the left sign until it looks like the right one.* It never does. But there is a button "Through the centre": every point goes to the opposite one, as far on the other side. After this has been pressed once, turning is enough, whatever mirror was used.

Let $O$ be the centre. A *symmetry* here is a linear map of space that changes no length, and a *turn* is one with the determinant $1$. ([Each of these is a turn about some axis](A:grp.linear.euler-rotation-theorem).) Let $-1$ stand for the map that sends $x$ to $-x$.

:::try halfturn
Show that a mirror is the same as a half turn followed by $-1$. Which axis has the half turn? Show that each symmetry of space is a turn, or a turn followed by $-1$, and never both.
+++ A hint
Write the mirror in coordinates, with the mirror as the plane $z = 0$.
+++ Ours
The mirror sends $(x, y, z)$ to $(x, y, -z)$. Followed by $-1$ this is $(-x, -y, z)$, the half turn about the line at a right angle to the mirror. So the mirror is this half turn followed by $-1$.

A linear map that changes no length has the determinant $1$ or $-1$. In three dimensions $-1$ has the determinant $(-1)^3 = -1$. If $f$ has the determinant $-1$, then $-f$ has the determinant $1$ and is a turn, and $f$ is this turn followed by $-1$. The determinant also shows that it cannot be both.
:::

Moreover $-1$ commutes with everything. So in space a symmetry *is* a pair: a turn, and a yes or no. Pairs are calculated in each place separately. The question "which turn?" and the question "was it passed through the centre?" have nothing to do with each other. *Being mirrored is something by itself.*

But one must ask it in the right way. If one chooses a fixed mirror in place of $-1$, each symmetry is again a turn followed by this mirror or not. But now the two do not go past each other without a change.

:::try solids
Let a body have its centre at $O$. Show: if the body is the same seen from opposite sides, that is, if $-1$ is one of its symmetries, it has twice as many symmetries as turns, and they form the product of its group of turns with a group of two. Count them for the cube, which has $24$ turns. Then show that for the regular tetrahedron, with its $12$ turns and $24$ symmetries, the group is *not* the product of the turns with a group of two.
+++ A hint
In a product the element of the second factor commutes with everything. Look at a corner that it moves.
+++ Ours
If $-1$ is a symmetry, then with $f$ also $-f$ is one, and exactly one of the two is a turn. So the symmetries are the pairs of a turn and a sign. For the cube there are $48$.

Suppose the symmetries of the tetrahedron were a product of the turns with a group of two, $\{1, g\}$. Then $g$ commutes with every turn. As $g \ne 1$, it moves some corner $P$ to another corner $Q$. Let $t$ be a turn by a third about the axis through $P$. Then $g(t(P)) = g(P) = Q$. But $t(g(P)) = t(Q)$, and this is not $Q$. So they do not commute, a contradiction.

With a tetrahedron one cannot say what "mirrored" means apart from the turns. It has mirrors, but no centre of symmetry.
:::

## On paper

Now lay the hand on paper, as an outline. In the plane $-1$ is nothing but a half turn. It does not mirror anything.

:::try paper
Show that in the plane the symmetries that fix $O$ are not the product of the turns with a group of two. So there is no mark "turned over" that has nothing to do with the turns.
+++ A hint
What becomes of a turn by $30$ degrees if one looks at it from behind?
+++ Ours
In such a product the second factor would be $\{1, g\}$ with $g$ not a turn, so $g$ is a mirror, and $g$ would commute with each turn. But a mirror makes a turn to the left into a turn to the right: $gtg^{-1} = t^{-1}$. For a turn by $30$ degrees this is not $t$.
:::

In space a mirror image and a turn can be told apart without a remark about the one in the other. In the plane they are entangled for ever. And how does it go on?

:::law Odd and even
For $n \ge 1$ the symmetries of the $n$-dimensional space that fix $O$ are the product of the turns with a group of two elements if and only if $n$ is odd.
:::

For odd $n$ the proof is the one that we had, since $(-1)^n = -1$. For even $n$ an element $g$ of the second factor would commute with everything, and it would not be a turn. Only $1$ and $-1$ commute with everything, and for even $n$ both of them are turns. [Here is the whole proof](A:grp.linear.odd-orthogonal-groups-split).

:::try polygon
A regular polygon with $n \geq 3$ corners has $2n$ symmetries, $n$ turns and $n$ mirrors. For which $n$ is this group a product of two smaller groups?
+++ A hint
The elements of the two factors commute with each other. What commutes with a mirror?
+++ Another hint
Exactly one of the factors contains mirrors. What is left for the other? If $n$ is divisible by $4$, the half turn is the square of something.
+++ Ours
*Exactly if $n$ is even and $\frac n2$ is odd.*

Let the group be the product of two subgroups $A$ and $B$, both with more than one element. Their elements commute with each other, both are normal, and they have only $1$ in common. If neither contained a mirror, all products would be turns. So let $A$ contain the mirror $s$. What commutes with $s$? Only $1$, $s$, and for even $n$ the half turn $h$ and the mirror $hs$.

Could $B$ contain the mirror $hs$? With it $B$ would contain $r(hs)r^{-1} = r^2hs$, where $r$ is the smallest turn. This must also be one of $1, s, h, hs$. As $n \geq 3$, it is not $hs$, so it is $s$. But $s$ lies in $A$. So $B$ contains no mirror, and $B = \{1, h\}$. So $n$ is even.

Let $n$ be divisible by $4$. Then $h = q^2$ for a quarter turn $q$. Write $q = ab$ with $a$ in $A$ and $b$ in $B$. Then $h = a^2b^2 = a^2$, as $b^2 = 1$. So $h$ would lie in $A$ as well, and it does not.

If $\frac n2 = m$ is odd, take every second corner. The symmetries of this polygon with $m$ corners do not contain $h$, and together with $h$ they make everything: $2m \cdot 2 = 2n$ elements. (For $m = 1$ there is no polygon, but $n = 2$ is excluded.)
:::

:::answer 2
You have seen plates, lamps and mirrors. **How can one tell that two things have nothing to do with each other?**
:::

# Four directions
@ Can a single turn be two?

In the plane there is one way to turn. In space there are many, and they cannot be divided into two kinds that go past each other. Now take four directions. We cannot see it, but we can write it down, and something happens that does not happen in space.

Let a point be a pair $(z, w)$ of complex numbers. Draw it as two hands on two dials. Each dial can turn by itself. But take two other knobs: the *left* knob turns both hands by the same angle in the same direction. The *right* knob turns them by the same angle in opposite directions.

:::piece four
:::

*Turn the knobs so that the first hand goes round once and the second one is at rest at the end.* Each of the knobs moves both hands. And yet both hands can be set at will.

:::try speeds
Which settings $\alpha$ and $\beta$ of the two knobs turn the first hand by $\varphi$ and the second by $\psi$? How many are there?
+++ Ours
The first hand turns by $\alpha + \beta$ and the second by $\alpha - \beta$. So $\alpha = \frac{\varphi + \psi}2$ and $\beta = \frac{\varphi - \psi}2$.

But angles count only up to full turns. If one adds a half turn to $\alpha$ *and* to $\beta$, the first hand gets a full turn more and the second nothing. So each position belongs to two settings of the knobs, if the knobs themselves are read up to full turns.
:::

With two dials this is only a change of coordinates. But the knobs are the beginning of something larger. There is a multiplication in four dimensions. Take a further number $j$ with
$$j^2 = -1 \qquad\text{and}\qquad jz = \bar z\,j$$
for complex $z$, and read the point $(z, w)$ as $z + wj$. One can calculate with these as with numbers, only the order of the factors matters. They are the [quaternions](A:geo.quaternions.algebra) of Hamilton. Lengths are multiplied: $|pq| = |p|\,|q|$.

:::try knobs
Let $a = \cos\alpha + i\sin\alpha$ and $b = \cos\beta + i\sin\beta$. What does $x \mapsto ax$ do to the two hands, and what does $x \mapsto xb$ do?
+++ A hint
$jb = \bar b\,j$.
+++ Ours
$a(z + wj) = az + (aw)j$. Both hands turn by $\alpha$. This is the left knob.

$(z + wj)b = zb + w\,jb = zb + (w\bar b)j$. The first hand turns by $\beta$ and the second by $-\beta$. This is the right knob.
:::

So "left" and "right" were the sides from which one multiplies. And now it costs nothing to take *all* quaternions $a$ of length $1$ on the left, and all $b$ on the right. For
$$a(xb) = (ax)b .$$
*What is done from the left and what is done from the right have nothing to do with each other.* They commute, always, though two things from the left need not commute, and neither need two from the right.

Call a *turn* of the four-dimensional space a linear map that changes no length and has the determinant $1$.

:::law A turn in four dimensions is two
The turns of the four-dimensional space are exactly the maps $x \mapsto axb$, where $a$ and $b$ are quaternions of length $1$. The pair $(a, b)$ is determined by the turn, except that $(-a, -b)$ gives the same one.
:::

:::try fourproof
Prove the law. Use that in the space of the quaternions $xi + yj + zk$ [each turn is of the form $v \mapsto qvq^{-1}$](A:geo.quaternions.rotation) with a quaternion $q$ of length $1$.
+++ A hint
Given a turn $f$, let $a = f(1)$. What does $x \mapsto a^{-1}f(x)$ do to $1$?
+++ Ours
The map $x \mapsto axb$ is linear, and $|axb| = |x|$. Its determinant is $1$ or $-1$. On the sphere of all quaternions of length $1$ one can go from $a$ to $1$ and from $b$ to $1$ along a path. The determinant changes continuously on the way and is $1$ at the end, so it is $1$ all the time.

Conversely let $f$ be a turn and $a = f(1)$. It has the length $1$. Then $g(x) = a^{-1}f(x)$ is a turn with $g(1) = 1$. So it carries the quaternions at a right angle to $1$ to themselves. These are the $xi + yj + zk$, a space with three dimensions, and $g$ has the determinant $1$ there too. So $g(v) = qvq^{-1}$ for these, and for $v = 1$ it is right as well. So $f(x) = (aq)\,x\,q^{-1}$.

If $axb = a'xb'$ for all $x$, then $cx = xd$ for all $x$, with $c = a'^{-1}a$ and $d = b'b^{-1}$. With $x = 1$ we get $c = d$. So $c$ commutes with $i$ and with $j$. From $ci = ic$ it follows that $c$ is a complex number, and from $cj = jc$ that it is real. It has the length $1$, so $c = 1$ or $c = -1$.
:::

So nearly every question about turns in four dimensions falls into two questions, one for the left and one for the right. Only a sign hangs between them, and it belongs to both. In space this cannot be. There the pair is $(q, q^{-1})$: left and right are the same thing written twice, like the plates in the second wiring.

:::try sameangle
A turn in space leaves an axis at rest. Let $a \ne 1$ have the length $1$. Show that $x \mapsto ax$ leaves no point except $0$ at rest, and that it moves all points with $|x| = 1$ equally far.
+++ Ours
$|ax - x| = |(a - 1)x| = |a - 1|\,|x|$, as lengths are multiplied. For $|x| = 1$ this is $|a - 1|$, whatever $x$ is, and it is not zero. So there is no point that could be a pole. On the ordinary sphere this is impossible, for each turn has an axis.
:::

The number four is alone in this. [It is known](https://en.wikipedia.org/wiki/Rotations_in_4-dimensional_Euclidean_space) that in three dimensions, and in five and more, the turns (taken up to sign, if the dimension is even) form a simple group. There is no left and right in them.

# Thicker
@ If one takes the same away from both, is the same left?

Suppose that a thing is made of two parts that have nothing to do with each other, and one takes one of them away. What is left? It seems a foolish question. If $A$ beside $C$ is the same as $B$ beside $C$, then surely $A$ and $B$ are the same.

For finite groups this is true, and it is a theorem that somebody had to find. Here is a case where it is wrong, and one can hold it in the hands.

Take a disc of cloth and sew two straps to its rim, without twisting them. One can sew them on side by side, or so that the feet of the one stand between the feet of the other.

:::piece bands
:::

*Exchange neighbouring feet and count the rims.* Each rim has its own colour. An insect that runs along a rim never changes the colour.

:::try rims
Show that the two cloths, with the straps side by side and with the straps across each other, are different, in whatever way one bends and stretches them.
+++ Ours
Follow the rims. With the straps side by side there are three: one inside each strap, and one that goes round everything. With the straps across each other there is a single one.

Bending and stretching does not change the number of rims. So they are different. The first one is a pair of trousers: the three rims are the waist and the two legs. The second is the skin of a ring with a hole cut in it.
:::

Now make both cloths *thick*. Each point of the cloth becomes a short segment. In the language of products this is the cloth times an interval.

:::try thick
Show that the two thick cloths are the same body, if one may bend and stretch. So let $A$ and $B$ be the two cloths and $I$ an interval: $A \times I$ and $B \times I$ are the same, and $A$ and $B$ are not.
+++ A hint
The disc becomes a flat box, and the straps become handles. Where on the box may a foot of a handle stand?
+++ Another hint
On the cloth a foot can move along the rim, but it cannot pass another foot. The rim is a line.
+++ Ours
The thick disc is a ball, a little flat. The thick straps are handles, and each stands with two feet on the surface of the ball. One can push a foot along the surface, and the handle follows. The result is the same body, bent.

On the cloth the feet stand on the rim, which is a line closed to a ring. A foot cannot get past another one. But the surface of the ball is a surface, and there is room. So push one foot round the other one until they have changed places. Side by side becomes across.

There is one thing to look after: how the handle is twisted. When the foot arrives at its new place, turn it in its place so that its flat side lies as it should. If this costs a full turn of the handle, no matter. A handle with a round cross-section can be twisted by a full turn and looks the same.
:::

Where has the difference gone? The cloth has lost the possibility to pass. In the thick body the line between inside and outside is no longer a line.

:::try straps
Sew $k$ straps without a twist to the rim of a disc, in any order of the feet. How many rims can the cloth have? How many different cloths become the same body?
+++ A hint
What does one more strap do to the number of rims? There are two cases.
+++ Ours
A new strap has both feet on the same rim, or on two different ones. In the first case the strap cuts this rim into two, and there is one more. In the second case it joins the two, and there is one less. We begin with one rim. So after $k$ straps the number is at most $k + 1$, and it differs from $k + 1$ by an even number.

All these occur: $k + 1, k - 1, \dots$ down to $1$ or $2$. Sew on $p$ pairs of straps across each other, one pair after the other. Each pair leaves the number of rims as it was. Let the other $k - 2p$ straps stand by themselves. Each adds one rim. So there are $k + 1 - 2p$.

So there are at least $\lfloor \frac k2 \rfloor + 1$ different cloths. (Two with the same number of rims are the same. That belongs to the theorem on surfaces, and we do not need it.) Thick they are all the same: a ball with $k$ handles. Thickness remembers how many straps there are and forgets how they are sewn.
:::

One has to be careful with the word "thick".

:::try realpaper
Cut a strip of thick paper, give it a half twist and glue the ends: a Möbius band. It has a thickness. Show that this real body is the same as a ring without a twist, if one may bend and stretch. Then explain why it is *not* the product of the Möbius band with an interval.
+++ A hint
Think of a bar with a round cross-section that is bent to a ring. What is different if one twists it before gluing?
+++ Another hint
In the product each point carries its segment with it. Carry the segment, with its two ends called "up" and "down", once round the band.
+++ Ours
Make the strip thicker until its cross-section is a disc. It is a bar, bent to a ring, and glued after a half turn. One can turn the cross-section back little by little on the way round. So the body is an ordinary ring, and the twist has disappeared.

On the real strip, go once round the band, always holding your thumb up, away from the paper. You come back to the same place with the thumb pointing down. So there "up" and "down" are exchanged on the way round.

In the product this cannot happen, for the place on the segment has nothing to do with the place on the band. "Up" remains "up". But something else happens: the cross-section $[-1, 1] \times I$ is glued by exchanging left and right and leaving up and down alone. That is a mirror and not a turn. Carry a right-handed glove round in this body, and it comes back as a left-handed one. In the ordinary ring this is impossible. So the two are different, and the product does not exist in our space as a body.
:::

So in the real strip being up or down and the place on the band are *entangled*. A product is not what one gets by making something thick, but by making it thick without a connection.

In the year 1935 J. H. C. Whitehead found a space $W$ with three dimensions and without a rim. The whole of it can be drawn together to a point, little by little, and still it is not the usual space $\mathbb R^3$. But $W \times \mathbb R$ [is the usual space $\mathbb R^4$](https://en.wikipedia.org/wiki/Whitehead_manifold). One more direction, and nobody can tell it from the usual one.

For groups the same happens, though one has to go to infinite ones.

:::read R:dev.grp.products.cancellation.count-the-maps | May a common factor be cancelled?
For finite groups, yes, and the proof only counts. For infinite ones an example in which already the group of the whole numbers must not be cancelled.
:::

:::answer 3
One last time. **How can one tell that two things have nothing to do with each other?**
:::

# Your turn
@ What is joined here, and what is not?

Each of these needs something from what has been said, and a little more.

## Four problems

:::try twoplates
Let $S$ be a simple group that is not commutative. Show that the only normal subgroups of $S \times S$ are the two factors, the whole group and $\{1\}$. So if somebody gives you the group $S \times S$ as a table without names, you can find the two plates again. Why is this wrong for a group $S$ with a prime number of elements?
+++ A hint
Let $(s, t)$ with $s \neq 1$ belong to the normal subgroup $K$. Form the commutator with $(u, 1)$.
+++ Ours
Let $K$ be normal and let it contain a pair $(s, t)$ with $s \ne 1$. The elements of $S$ that commute with everything form a normal subgroup. It is not $S$, so it is $\{1\}$. So there is a $u$ with $sus^{-1}u^{-1} \neq 1$. The commutator of $(s, t)$ with $(u, 1)$ is $(sus^{-1}u^{-1}, 1)$. It lies in $K$, since $K$ is normal. So the elements $x$ for which $(x, 1)$ is in $K$ form a normal subgroup of $S$ with more than one element, and it is $S$. So $K$ contains the first factor. In the same way: if some pair in $K$ has $t \neq 1$, then $K$ contains the second factor. So $K$ is $\{1\}$, one factor, or all.

If $S$ has a prime number $p$ of elements, it is commutative, and every subgroup of $S \times S$ is normal. There are $p + 1$ subgroups with $p$ elements, and nothing distinguishes two of them as "the" factors.
:::

:::try manylamps
In the secret with the lamps four states are possible, and three lamps are free two by two. Let a finite group $G$ with $p^2$ elements be given, $p$ a prime, and homomorphisms $f_1, \dots, f_k$ from $G$ onto a group with $p$ elements, such that for any two of them all pairs of values occur. Show that $k \le p + 1$. Show that $k = p + 1$ is possible.
+++ A hint
How many elements does $f_i$ send to $1$? What have the sets for two different $i$ in common?
+++ Ours
Let $K_i$ be the set of elements that $f_i$ sends to $1$. It has $p$ elements. For $i \neq j$ the map $x \mapsto (f_i(x), f_j(x))$ leads onto all $p^2$ pairs, so it is one-to-one, and $K_i \cap K_j = \{1\}$. So the sets $K_i$ without $1$ have no common elements, and $k(p - 1) \leq p^2 - 1$. So $k \leq p + 1$.

For $G$ take the pairs $(x, y)$ of remainders modulo $p$ with addition. Take the maps $(x, y) \mapsto y + cx$ for $c = 0, \dots, p - 1$, and $(x, y) \mapsto x$. From two different ones one can calculate $x$ and $y$. So all pairs of values occur. For $p = 2$ these are the three lamps.
:::

:::try twoplanes
Show that for each turn of the four-dimensional space there are two planes through $0$ at right angles that it carries to themselves. So each turn looks, in suitable coordinates, like the two dials.
+++ A hint
Each quaternion of length $1$ is of the form $p(\cos\alpha + i\sin\alpha)p^{-1}$. Why?
+++ Another hint
Write $a$ and $b$ in this way and look at $x = pyq$ with a suitable $q$.
+++ Ours
A quaternion $a$ of length $1$ is $\cos\alpha + n\sin\alpha$, where $n$ is of the form $xi + yj + zk$ and has the length $1$. Some turn of space carries $i$ to $n$, so $n = pip^{-1}$ for some $p$ of length $1$, and $a = p(\cos\alpha + i\sin\alpha)p^{-1}$. In the same way $b = q^{-1}(\cos\beta + i\sin\beta)q$.

Set $x = pyq$. Then $axb = p\,(\cos\alpha + i\sin\alpha)\,y\,(\cos\beta + i\sin\beta)\,q$. So in the coordinates $y = z + wj$ the turn is the one of the two knobs. It turns $z$ by $\alpha + \beta$ and $w$ by $\alpha - \beta$. The map $y \mapsto pyq$ changes no lengths, so the two planes $w = 0$ and $z = 0$ become two planes at right angles.
:::

:::try hotel
Let $A$ be any group and let $E$ be the group of all endless lists $(a_1, a_2, \dots)$ of elements of $A$, multiplied place by place. Show that $A \times E$ and $E$ are isomorphic. So endless products cannot be cancelled. Which step of the law "All or nothing" is *not* in danger when groups are infinite?
+++ Ours
Send the pair of $a$ and $(a_1, a_2, \dots)$ to $(a, a_1, a_2, \dots)$. This respects the multiplication, and it can be undone. So $A \times E \cong E \cong \{1\} \times E$, although $A$ and $\{1\}$ are different, if $A$ has more than one element.

No step of the law is in danger. We have nowhere counted elements in its proof. It speaks of normal subgroups and of quotients, and it holds for infinite simple groups as well.
:::

## Still open

**Take away a line.** Let $X$ be a figure that is given by polynomial equations with complex coefficients, and let $X \times \mathbb C$ be the same as $\mathbb C^{n+1}$, where "the same" means that polynomials lead there and back. Is $X$ the same as $\mathbb C^n$? This is called the cancellation problem, after Oscar Zariski. For $n = 1$ and $n = 2$ the answer is yes, and it was found in the seventies and around 1980. In September 2026 [OpenAI published](https://github.com/openai/math/blob/main/CONTENTS.md) an explicit $X$ for which it is wrong, for $n = 4$. For $n = 3$ we have found no answer. A dimension less, and nobody knows whether a factor $\mathbb C$ can be taken away from $\mathbb C^4$ in more than one way.

**Three buttons.** Take a finite simple group $S$ that is not commutative, a plate with its group, and $k \geq 3$ buttons that together make all of $S$. One may rebuild the machine: let one button do what it did and then what another one does, or the opposite, as often as one likes. Can one turn any machine into any other in this way, up to a renaming of the group by an isomorphism? James Wiegold supposed so. For two buttons it is wrong as a rule. For three and more it has been proved for some families, for example [for the small Ree groups with at least five buttons](https://arxiv.org/abs/2510.06479). In general it is open.

:::ours
Look for what can be done to the one while the other rests. If everything can be done, the two are free of each other, however closely the buttons are tied together. If nothing can be done, the one determines the other, and if it also goes the other way round, there is only one thing, written down twice.

Between them lies what both share. For two groups it is a quotient of both, and apart from it they are free. A simple group has no proper part that it could share, and so there is only all or nothing. Whoever asks a group at random may replace "can happen together" by "tells nothing about the other". For a die this is not allowed.

It is not enough to look at pairs. Three lamps may be connected while no two of them are. But if the parts do not commute, if they are even perfect, then pairs are enough, because a commutator spares everything that one of its two halves spares.

That something consists of two is not always visible. In space being mirrored can be separated from the turns, and in the plane it cannot. A turn in four dimensions is a left one and a right one. And after one part has been taken away, one need not know what the other was. Side by side is a property of how the two are put together, and not of the two.
:::

:::found
- Two machines on the same two buttons, and how to move only one of them
- For simple groups: all pairs, or one thing written twice, and nothing between
- Questions to a finite group that are independent as soon as every pair of answers occurs
- Three that are free two by two and not together, and why this cannot happen to perfect groups
- Mirrors that can be separated from the turns in odd dimensions, and not in even ones
- Turns in four dimensions that are a left one and a right one
- Two different cloths that become the same body when they are thick
:::
