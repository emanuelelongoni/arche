title: Carried along
question: When does something consist of two parts, one of which carries the other along?
design: complements
needs: groups, subgroups, homomorphisms; normal subgroups and quotients in a few places; rearrangements; remainders; the theorem on coprime moduli in one chapter
colour: #8f3d1f
form: chapters

# Throws
@ Which rows of numbers can be juggled?

Somebody juggles. There is a steady beat: one, two, three, four. On each beat at most one ball is caught, and it is thrown again at once. So one can write down a trick as a row of numbers. A ball that is thrown with a $3$ comes down three beats later. A $5$ is a high throw, a $1$ goes straight into the other hand. And $0$ means that on this beat there is no ball.

The simplest trick with three balls is $3, 3, 3, \dots$. Another one is $4, 4, 1, 4, 4, 1, \dots$, over and over. What about $5, 4, 3$?

:::piece throws
:::

*Change the numbers. Where two balls come down on the same beat, the picture turns red.* Some rows can be juggled and some cannot, and one does not see at once why.

:::try fivefourthree
The row $5, 4, 3$ cannot be juggled. Why? And $5, 3, 4$, with the same numbers?
+++ A hint
On which beats do the balls come down that are thrown on the beats $0$, $1$ and $2$?
+++ Ours
The $5$ from beat $0$ comes down on beat $5$. The $4$ from beat $1$ comes down on beat $5$ as well. And the $3$ from beat $2$ does too. Three balls in one hand.

With $5, 3, 4$ they come down on the beats $5$, $4$ and $6$. The next three come down on $8$, $7$ and $9$, and so on. No beat occurs twice.
:::

Let a row $a_0, a_1, \dots, a_{n-1}$ of whole numbers that are not negative be repeated for ever, so that $a_{t+n} = a_t$ for all whole numbers $t$.

:::try rule
Show that the row can be juggled exactly if the numbers $0 + a_0,\ 1 + a_1,\ \dots,\ (n-1) + a_{n-1}$ leave $n$ different remainders on division by $n$. Show that then there is a ball on *every* beat, if one also counts a $0$ as a ball that comes down on the spot.
+++ A hint
When do the throws from the beats $s$ and $t$ come down together? Write $s = i + nx$ and $t = j + ny$.
+++ Ours
The throw from beat $i + nx$ comes down on beat $i + a_i + nx$. If two of the $n$ numbers $i + a_i$ and $j + a_j$ with $i \neq j$ leave the same remainder, they differ by a multiple of $n$. Then one can choose $x$ and $y$ so that the beats are the same. If all remainders are different, two throws that come down together have $i = j$, and then $x = y$.

In this case each of the $n$ remainders occurs exactly once. So for each beat $s$ there is an $i$ with $i + a_i \equiv s$, and the right $x$. So some throw comes down on it.
:::

One can try to guess which tricks exist by looking at the numbers alone, without their order.

:::try average
Show that the number of balls is the average of the numbers $a_0, \dots, a_{n-1}$.
+++ A hint
Each ball is in the air all the time, from one throw to the next. Add up the lengths of all throws in a long stretch of time.
+++ Ours
Let there be $b$ balls that are thrown again and again. Look at the throws on the $N = nm$ beats from $0$ to $N - 1$. Their lengths add up to $m(a_0 + \dots + a_{n-1})$. On the other hand each ball fills the time without a gap: the lengths of its throws fill the stretch from its first throw to the landing after its last one. This differs from $N$ by at most twice the largest number in the row. So for some fixed number $c$
$$|\,m(a_0 + \dots + a_{n-1}) - bnm\,| \le c$$
for every $m$. This is possible only if $a_0 + \dots + a_{n-1} = bn$.

(This also shows that there are only finitely many balls: $b$ balls with $b$ larger than the average would contradict the same inequality.)
:::

So the average must be a whole number. This is necessary, but it is not enough: $5, 4, 3$ has the average $4$.

:::try three
Let three numbers be given whose sum is divisible by $3$. Show that they can always be put into an order that can be juggled.
+++ A hint
Only the remainders modulo $3$ matter. What can they be, if the sum is divisible by $3$?
+++ Ours
Three remainders with a sum divisible by $3$ are either all equal or all different.

If they are equal, the three numbers $i + a_i$ leave different remainders, in every order. If they are $0, 1, 2$, put the numbers in this order. Then $0 + 0,\ 1 + 1,\ 2 + 2$ leave the remainders $0, 2, 1$. For $3, 4, 5$ this order is $3, 4, 5$, and $5, 3, 4$ is the same trick, begun on another beat.
:::

For a row of any length this is true as well. Marshall Hall proved it in 1952, and it is harder. One more thing one can see already here. A throw tells two things: *where* it comes down within the rhythm, and *how many rounds* it takes. The remainder tells the first, and the rest tells the second.

:::answer 0
A first answer, however rough. **When does something consist of two parts, one of which carries the other along?**
:::

# Where, and how often
@ What happens if one does two tricks one after the other?

Forget the balls for a moment and keep the beats. A trick with the period $n$ is a map $f$ from the whole numbers to themselves, $f(t) = t + a_t$. It sends each beat of a throw to the beat of the landing. It is one-to-one and onto, and it keeps the rhythm:
$$f(t + n) = f(t) + n .$$
Now allow negative numbers as well. A ball that is thrown with $-2$ comes down two beats ago. Nobody can do this. But now every trick can be undone, and two tricks can be done one after the other. So the maps with these properties form a group. Call it $T_n$.

To know $f$ it is enough to know where it sends the beats $0, \dots, n-1$. Write
$$f(i) = p(i) + n\,k_i , \qquad 0 \leq p(i) < n .$$
As we have seen, $p$ is a rearrangement of the $n$ beats. The list $k = (k_0, \dots, k_{n-1})$ of whole numbers may be anything. So $f$ is a pair $(k, p)$: how often, and where.

:::try compose
Let $f$ be given by $(k, p)$ and $g$ by $(l, q)$. Which pair belongs to "first $g$, then $f$"?
+++ A hint
Where is $g(i)$? It is $q(i)$, and some rounds further. What does $f$ do there?
+++ Ours
$$f(g(i)) = f(q(i) + n\,l_i) = f(q(i)) + n\,l_i = p(q(i)) + n\,(k_{q(i)} + l_i) .$$
So the rearrangements are simply done one after the other. The rounds are added, but not place by place: to $l_i$ one adds not $k_i$ but $k_{q(i)}$.
:::

This is the point on which everything else turns. If "where" and "how often" had nothing to do with each other, one would add $k_i$ and $l_i$. In fact the numbers of rounds *belong to the beats*. If the beats are rearranged, the numbers go with them. The one part carries the other along.

The other way round there is no influence. The rearrangement $p(q(i))$ does not ask for the rounds at all.

:::law Carried along
Let $G$ be a group with a normal subgroup $N$ and a subgroup $Q$ such that each element of $G$ can be written in exactly one way as $xq$ with $x$ in $N$ and $q$ in $Q$. Then
$$(xq)(yr) = \bigl(x \cdot qyq^{-1}\bigr)\,(qr)$$
for $x, y$ in $N$ and $q, r$ in $Q$, and $xq \mapsto q$ is a homomorphism from $G$ onto $Q$.
:::

*Proof.* $xqyr = x\,(qyq^{-1})\,qr$, and $qyq^{-1}$ lies in $N$ because $N$ is normal. So the first factor lies in $N$ and the second in $Q$, and the second one is the product of the two parts from $Q$. ∎

:::try undo
Which pair undoes $(k, p)$? Undo the trick $4, 4, 1$ as an example, and test it.
+++ A hint
The rearrangement must be undone. Which number of rounds must then stand on the beat $p(i)$?
+++ Ours
Let $(l, q)$ undo it, first $(k, p)$ and then $(l, q)$. Then $q$ is the rearrangement $p$ backwards, and the rule gives $l_{p(i)} + k_i = 0$. So the beat $p(i)$ gets the number $-k_i$. The numbers change their sign *and* their places.

With $4, 4, 1$ the landings are $f(0) = 4$, $f(1) = 5$ and $f(2) = 3$. So $p$ sends $0, 1, 2$ to $1, 2, 0$, and $k = (1, 1, 1)$. Backwards, the beats $0, 1, 2$ go to $2 - 3$, $0 - 3$ and $1 - 3$, that is, to $-1, -3, -2$. As throws these are $-1, -4, -4$. Test: beat $0$ goes to $4$, and $4 = 1 + 3$ goes to $-3 + 3 = 0$.
:::

One says that $G$ is the *semidirect product* of $N$ and $Q$, and $Q$ is a *complement* of $N$. Whoever knows $N$ and $Q$ and how $q$ moves the elements of $N$, by $y \mapsto qyq^{-1}$, knows everything.

:::try tricks
Find $N$ and $Q$ in the group $T_n$. What does $Q$ do with the elements of $N$?
+++ Ours
$N$ consists of the tricks that bring each beat to the same place in the rhythm, only some rounds later: $f(i) = i + n\,k_i$. They are added place by place, so $N$ is the group $\mathbb Z^n$. It is normal, as it consists of all tricks that are sent to the identity by $f \mapsto p$.

$Q$ consists of the tricks that rearrange the beats $0, \dots, n - 1$ among themselves, and do the same in every other round. This is the group of all $n!$ rearrangements. Each $f$ is first a $q$ and then an $x$ from $N$, in exactly one way.

An element $q$ of $Q$ moves the list $k$: $qxq^{-1}$ has the number $k_i$ on the beat $q(i)$.
:::

:::read R:dev.grp.products.complement.transversal-subgroup | What is a complement?
The notion itself, and what one has to check.
:::

The number of balls is a third thing that one may ask for.

:::try ballsadd
Let $B(f)$ be the average of the numbers $a_0, \dots, a_{n-1}$ of a trick $f$. Show that $B(f)$ is a whole number for each $f$ in $T_n$, and that the balls of "first $g$, then $f$" are $B(f) + B(g)$.
+++ A hint
Write $B$ with the numbers $k_i$.
+++ Ours
$\sum a_i = \sum (f(i) - i) = \sum p(i) - \sum i + n\sum k_i$. Since $p$ only rearranges the numbers $0, \dots, n-1$, the first two sums are equal. So $B(f) = \sum k_i$.

By the rule for two tricks the new sum is $\sum (k_{q(i)} + l_i) = \sum k_i + \sum l_i$. In a sum it does not matter that the numbers have been carried to other places.
:::

## Exchanging two landings

A juggler has a simple way to make new tricks out of old ones. Two balls are thrown on the beats $i$ and $j$. Let each of them come down where the other one would have come down.

:::piece swap
:::

*Press a beat: it exchanges its landing with the next one.* Try to make all numbers equal.

:::try sorted
Let a trick with $b$ balls be given, with no negative numbers. Show that by exchanging landings of neighbouring beats one always reaches $b, b, \dots, b$, and that no negative number has to occur on the way. So every trick with $b$ balls can be made out of the simplest one.
+++ A hint
Exchange only if the ball from the earlier beat comes down later. What happens to the sum of the squares of the numbers?
+++ Another hint
When is no such exchange possible any more?
+++ Ours
If the beats $i$ and $i + 1$ exchange their landings, $a_i$ and $a_{i+1}$ become $a_{i+1} + 1$ and $a_i - 1$. Do this only if the earlier ball comes down later, $i + a_i > i + 1 + a_{i+1}$. Two landings are never equal, so $a_i \geq a_{i+1} + 2$. Both new numbers are at least $1$.

With $x = a_i$ and $y = a_{i+1}$ the sum of squares changes by $(y + 1)^2 + (x - 1)^2 - x^2 - y^2 = 2(y - x + 1) < 0$. So it becomes smaller each time, and the process ends. (The last beat of a round and the first of the next are neighbours too.)

At the end the landings are in the order of the throws: $f(0) < f(1) < f(2) < \dots$. As $f$ reaches every whole number, it goes on by exactly $1$ each time. So $f(t) = t + b'$, and since an exchange does not change the sum of the numbers, $b' = b$. All steps can be undone, and so the way back leads from $b, \dots, b$ to the trick.
:::

Jugglers call the way of writing that we have used *siteswap*, after this exchange. It was [found in 1981](https://en.wikipedia.org/wiki/Siteswap) by Paul Klimek, and by others after him.

# Cards
@ How many tricks are there?

How many tricks with the period $3$ and with three balls are there? One could write down all rows with the sum $9$ and test them. But there is a much better way, and it needs no test.

Look at the balls in the air at some moment, in the order in which they will come down. The next one to come down is in the first place, the one after it in the second, and so on. What happens on a beat? Either no ball comes down. Or the ball in the first place comes down and is thrown again, and it lands in the order somewhere: it is again the first, or the second, or the last. So for each beat one needs one card.

:::piece cards
:::

*Choose a card for each beat.* On the card $j$ the ball from the first place is thrown to the place $j$, and the balls that were in the places $2$ to $j$ each move up by one. On the card $0$ nothing happens. Below you read the trick.

:::try fromcards
Show that every row of $n$ cards with numbers from $0$ to $b$, repeated for ever, gives a trick, and that the number of its balls is the largest number on the cards.
+++ A hint
Let $m$ be the largest number. A ball in a place beyond $m$ will never come down. What about the ball in the place $m$?
+++ Ours
Let $m$ be the largest number on the cards. (If $m = 0$, no ball is ever thrown, and the trick is $0, 0, \dots, 0$.) Take $m$ balls in the places $1$ to $m$. No card moves a ball beyond the place $m$. Once in each round the card $m$ comes, and it brings each ball in the places $2$ to $m$ one place forward. No card brings such a ball back. So every ball comes to the first place after some time, and with the next card that is not $0$ it comes down. So each throw has a landing, and on each beat there is at most one. This is a trick. All the $m$ balls are thrown again and again, and there are no others.
:::

:::try countcards
Show that different rows of cards give different tricks, and that every trick with at most $b$ balls comes from a row of cards with numbers from $0$ to $b$. How many tricks with the period $n$ have exactly $b$ balls? How many are there for three balls and the period $3$?
+++ A hint
Given a trick, how can one see which card lay on a beat?
+++ Ours
Let a trick be given. On a beat with the number $0$ the card was $0$. On another beat a ball is thrown. Count the balls that are in the air just after this beat and come down before the one that was thrown. If there are $j - 1$ of them, the card was $j$. So the trick determines the cards. The same rule gives the cards for any trick, and since at most $b$ balls are in the air, they have numbers up to $b$. The cards then give back this trick.

So there are $(b + 1)^n$ tricks with at most $b$ balls, and
$$(b + 1)^n - b^n$$
with exactly $b$. For $b = n = 3$ these are $64 - 27 = 37$.
:::

:::law The number of tricks
There are exactly $(b+1)^n$ tricks with the period $n$ and at most $b$ balls, if one counts rows that begin on different beats as different.
:::

That the answer is so simple was a surprise. Joe Buhler, David Eisenbud, Ron Graham and Colin Wright found it in the nineties in another way, and the cards are due to Richard Ehrenborg and Margaret Readdy.

Compare the two descriptions. The pair $(k, p)$ says for each throw where it lands and after how many rounds. It is good for doing tricks one after the other, and bad for counting, because the condition "no negative number" ties the two parts together. The cards are good for counting, since any cards may follow each other. But nobody would like to say what the cards of "first $g$, then $f$" are.

:::try nozeros
In a trick without the number $0$ a ball comes down on every beat. How many such tricks with exactly $b \geq 1$ balls and the period $n$ are there? Compare with the number of all tricks with $b - 1$ balls. Find a direct reason.
+++ Ours
One uses only the cards $1$ to $b$, and $b$ must occur. So there are $b^n - (b - 1)^n$. This is the number of all tricks with $b - 1$ balls.

The reason: make each throw lower by one. If $a_0, \dots, a_{n-1}$ can be juggled, so can $a_0 - 1, \dots, a_{n-1} - 1$, since all landings move by one beat. No number is $0$ in the first row, so none is negative in the second. The average is one less.
:::

# Cut and turn over
@ How can one keep order without anyone seeing it?

Here is a trick with cards, and it works by itself. Take eight cards, all face down. Let anybody *cut* the packet, that is, move some cards from the top to the bottom. Or let them take the two top cards together, turn them over as one, and put them back on top. Let them do this as often as they like, in any order. At the end there is a wild mixture of cards face up and face down. Nobody knows which is which, and you have not looked either.

Now turn over every second card.

:::piece deck
:::

*The cards were red and blue by turns at the beginning.* Mix for as long as you like. Then press the last button. All cards that show their faces have the same colour.

The idea is attributed to the magician Bob Hummer, who published it [in 1946](https://arxiv.org/abs/2308.02684).

:::try pairs
Number the places from the top with $1, 2, 3, \dots$. Give each card two marks: is its place even or odd? Does it lie face up or face down? What does turning the two top cards do to the two marks of a card? What does a cut do? Find something that does not change, or only for all cards at once. Explain the trick.
+++ A hint
If the two top cards are turned over as one, which place has the first card afterwards?
+++ Another hint
Count the two marks as $0$ or $1$ and add them, modulo $2$. Why is it important that the number of cards is even?
+++ Ours
Let $e = 0$ if the place is even and the card face down, or the place odd and the card face up. Otherwise let $e = 1$.

If the two top cards are turned over as one, they change their places, and both are turned. So for these two both marks change, and $e$ does not. For the other cards nothing changes.

If one card is moved from the top to the bottom, every card moves up by one place, and the top card goes to the last place. The last place is even, as the number of cards is even. So every card changes between even and odd, and no card is turned. So $e$ changes for *all* cards at once. A larger cut is several cuts of this kind.

At the beginning the cards on the odd places are red, and all cards are face down. So $e = 1$ for the red ones and $e = 0$ for the blue ones, and after all the mixing still all red cards have one value and all blue cards the other. Now turn over every second card, that is, those on the even places. Then the cards with $e = 1$ lie one way: on an odd place face down, and on an even place they were face up and are now face down as well. The cards with $e = 0$ lie the other way.
:::

Let us see what kind of thing this is. A state of the packet is again a pair: an order of the cards, and for each card whether it lies face up. The turned cards are carried along when the packet is rearranged. So the group of all states, for $m$ cards, is a semidirect product as before, with yes and no in place of the numbers of rounds. It has $2^m\,m!$ elements. In it there is the plain copy of the rearrangements: those where no card is ever turned over.

But there is another copy.

:::try secondcopy
Let $m$ be the number of cards. For a rearrangement $p$ of the places let $\tilde p$ be the following: bring the cards to their new places by $p$, and turn over exactly those cards that go from an even place to an odd one or from an odd to an even one. Show that "first $\tilde q$, then $\tilde p$" is the same as $\widetilde{pq}$ (first $q$, then $p$). So these form a group too. Show that the two copies are related by "turn over every second card".
+++ A hint
Call this last operation $d$, and do $d$, then a plain rearrangement, then $d$ again.
+++ Ours
Follow one card. Under $\tilde q$ it is turned if the kind of its place changes, and under $\tilde p$ likewise. If it changes twice, it is turned twice, and lies as before, and its place is of the same kind as at the beginning. If it changes once, it is turned once. So altogether it is turned exactly if the kind of the place has changed from the beginning to the end.

Now do $d$, then $p$ without turning, then $d$ again. A card that begins on an even place is turned by the first $d$. It is turned by the second one if it ends on an even place. So it is turned exactly once if the kind has changed, and not at all or twice otherwise. So $d\,p\,d = \tilde p$.
:::

So whoever turns over every second card first sees no cards being turned at all. In their eyes the cards are only moved, and the trick is no trick. Two complements are two points of view, and here one goes over into the other by $d$.

:::try howmany
How many states can one reach with $m = 2r$ cards by cutting and by turning over the two top cards?
+++ A hint
Look at the packet through the eyes of someone who has turned over every second card. What is a cut for them, and what is the turning of the two top cards?
+++ Another hint
Exchanging two neighbours and moving everything round gives all orders. What about turning over the whole packet card by card, without changing any place?
+++ Ours
By the last but one task the reachable states have this property: the sum $e$ has changed for all cards or for none. So an order of the cards leaves two possibilities, and there are at most $2 \cdot (2r)!$ states.

All of these can be reached. Turning the two top cards exchanges two neighbours in the order, and cutting moves the order round. Together these give all $(2r)!$ orders. It remains to reach the state $z$ in which the order is as at the beginning and every card is turned over in its place.

Suppose that it cannot be reached. Then the order of the cards determines the state, and so it determines whether $e$ has changed. So there is a homomorphism from the group of all orders to a group of two elements that sends the cut by one card to "changed" and the exchange of two neighbours to "not changed". But each exchange of two cards is conjugate to each other one, so all exchanges would go to "not changed", and as everything is made of exchanges, the cut would too. This is a contradiction.

For $8$ cards these are $80640$ states out of $2^8 \cdot 8! = 10321920$.
:::

:::read R:dev.grp.products.complements.count-and-conjugacy | How many complements are there?
How one counts all complements, and when they are all related in this way.
:::

:::answer 1
Once more, and perhaps in other words. **When does something consist of two parts, one of which carries the other along?**
:::

# Footprints
@ What if the second part is nowhere to be found?

Somebody has walked over the sand, left, right, left, right. Imagine the track endless in both directions. Which motions of the plane carry it to itself? Another person has hopped along with both feet together.

:::piece tracks
:::

*Shift the track, mirrored or not, until it fits.* On each track ask one question only about a motion: does it bring left feet to left feet, or left feet to right feet? This question has two answers, and they behave like a group of two elements. Is there a group of two elements *among the motions* that answers it?

:::try feet
The distance from a left foot to the next left foot is $1$. Describe all motions that carry the first track to itself and keep the direction of walking. Show that none of those which exchange left and right is undone by doing it twice. What is different for the second track?
+++ A hint
To exchange left and right one must mirror the track in its middle line. What else does one have to do?
+++ Ours
On the first track the mirrored track fits only if one also shifts it, by $\frac12$, or $\frac32$, or $-\frac12$, and so on. So the motions are $g^k$ for whole numbers $k$, where $g$ mirrors the track and shifts it by $\frac12$. The odd $k$ exchange left and right. Doing $g^k$ twice shifts by $k$, and for odd $k$ this is not $0$. So there is no motion that exchanges left and right and is undone by itself.

On the second track one may mirror without any shift. This motion $s$ exchanges left and right, and $ss = 1$. So $\{1, s\}$ is a group that answers the question, and every motion is a shift followed by $1$ or $s$.
:::

On the first track, the shifts $N$ that keep the feet apart form a normal subgroup, and the quotient has two elements, "same foot" and "other foot". It is all there. But there is no complement. One can *ask* whether left and right have been exchanged, but there is no standard way to exchange them. Each way costs half a step, and the half steps add up.

:::law Remember by a rule
Let $G$ be a group and $N$ a normal subgroup. Then $N$ has a complement if and only if one can choose an element $s(c)$ in each coset $c$ of $N$ so that $s(c)\,s(c') = s(cc')$ for all $c$ and $c'$.
:::

*Proof.* If $Q$ is a complement, each coset $Ng$ with $g = xq$ contains exactly one element of $Q$, namely $q$. Choose this one. Then $s(c)s(c')$ lies in $Q$ and in the coset $cc'$, so it is $s(cc')$.

If there is such a choice, the elements $s(c)$ form a subgroup $Q$: it contains products, and with $c' = c^{-1}$ also inverses, since $s(N)s(N) = s(N)$ shows that $s(N) = 1$. Each $g$ is $x\,s(Ng)$ with $x = g\,s(Ng)^{-1}$ in $N$, and in no other way, because $xq$ lies in the coset of $q$. ∎

So the question is whether something that has been forgotten can be filled in by a rule that fits together. For the order of the beats there is such a rule: choose the landing in the same round. For the feet there is none.

:::try clock
A clock has $m$ hours, numbered $0, \dots, m-1$, and its hand can be moved on by any number of hours. Somebody only tells you the hour modulo $d$, where $d$ divides $m$. When can one choose for each of the $d$ remainders a movement of the hand, so that the choices fit together? Which $d$ are possible for $m = 12$?
+++ A hint
The chosen movements form a group with $d$ elements. How many such groups are there on the clock?
+++ Ours
The movements form the group $\mathbb Z/m$. It has exactly one subgroup with $d$ elements, the multiples of $\frac md$. The question is whether these $d$ elements are all different modulo $d$. A multiple $x \cdot \frac md$ is $0$ modulo $d$ only for $x$ divisible by $d$ exactly if $\frac md$ and $d$ have no common divisor.

So this is the condition. For $m = 12$ the divisors $1, 3, 4, 12$ are possible, and $2$ and $6$ are not. To know whether the hour is even, one has no movement that "changes only this".
:::

:::try evenodd
For rearrangements of $n \geq 2$ things "even or odd" is a question with two answers. Show that it has a complement, and that there are several. How many for $n = 4$?
+++ Ours
An exchange $s$ of two things is odd, and $ss = 1$. So $\{1, s\}$ is a complement of the even rearrangements. More generally it may be any odd rearrangement that is undone by doing it twice.

For $n = 4$ two exchanges at once are even, so the odd ones with $ss = 1$ are exactly the exchanges of two things. There are six of them, so there are six complements.
:::

:::read R:dev.grp.products.complements.no-copy-inside | How does one show that a normal subgroup has no complement?
More such cases, and the ways to see it.
:::

# Where is zero?
@ How does one make numbers that look like chance?

A computer needs many numbers that look as if they had been thrown with dice. An old way costs almost nothing. It goes back to Derrick Henry Lehmer, who described it in 1949 without the summand $c$. Choose a number $m$, a factor $a$ and a summand $c$. Begin with some number $x$ between $0$ and $m - 1$ and repeat the step
$$x \mapsto ax + c ,$$
where one always keeps only the remainder on division by $m$.

:::piece random
:::

*Each number has an arrow to the next one. Change $a$ and $c$.* Sometimes the arrows make one large ring, and sometimes many small ones. For a good supply of numbers one wants a single ring through all of them.

Such a step has two parts, a factor and a summand. What happens if one does two steps?

:::try twosteps
Let $f(x) = ax + c$ and $g(x) = bx + d$. What is "first $g$, then $f$"? What is carried along by what? When can such a step be undone?
+++ Ours
$f(g(x)) = a(bx + d) + c = ab\,x + (ad + c)$. The factors are multiplied, without asking for the summands. The summand $d$ of the first step has been multiplied by the factor of the second. So the factor carries the summand along.

The step can be undone if $a$ has a number $a'$ with $aa' \equiv 1$ modulo $m$, that is, if $a$ and $m$ have no common divisor. So these steps form a group. The steps $x \mapsto x + c$ are the normal subgroup $N$, and the steps $x \mapsto ax$ are a complement.
:::

But why should $0$ be the centre? The steps $x \mapsto ax$ leave the number $0$ alone. One may take any other number $z$ as the centre.

:::try centre
Suppose that some number $z$ is not moved by the step $f(x) = ax + c$. Show that for someone who counts from $z$, the step is only a multiplication by $a$. When is there such a $z$ modulo $m$? Show that a step that has a centre never makes a single ring, if $m > 1$.
+++ A hint
Write $x = z + y$.
+++ Ours
If $az + c = z$, then $f(z + y) = az + ay + c = z + ay$. So the distance $y$ from $z$ is multiplied by $a$.

The equation $az + c \equiv z$ means $(a - 1)z \equiv -c$ modulo $m$. It has a solution exactly if the greatest common divisor of $a - 1$ and $m$ divides $c$. For example always if $a - 1$ and $m$ have no common divisor.

A number that is its own successor is a ring by itself. So for $m > 1$ there are at least two rings.
:::

:::try primering
Let $m = p$ be a prime, and let $a$ be neither $0$ nor $1$ modulo $p$. Show that, apart from the centre, all numbers lie in rings of the same length. Which lengths are possible, and what has the summand $c$ to do with it?
+++ A hint
Count from the centre. When does $y$ come back?
+++ Ours
As $p$ does not divide $a - 1$, there is exactly one centre. Counted from it the step is $y \mapsto ay$. After $n$ steps $y$ has become $a^ny$. For $y \neq 0$ this is $y$ exactly if $a^n \equiv 1$. So every ring except the centre has the length $n$, where $n$ is the smallest number with $a^n \equiv 1$. These rings share the other $p - 1$ numbers, so $n$ divides $p - 1$.

The summand has nothing to do with it. It only says where the centre is. So with a prime one may as well leave the summand away and begin with a number that is not $0$. One can get at most $p - 1$ numbers in one ring, and never all $p$.
:::

So for a good step there must be no centre, not for $m$ and not for any divisor of $m$ greater than $1$. The steps that one wants are exactly those that are *not* a multiplication seen from another place. This is a hint, but not yet the whole answer.

:::law A single ring
Let $m \geq 1$, and let $a$ and $c$ be whole numbers. The step $x \mapsto ax + c$ modulo $m$ runs through all $m$ numbers in a single ring if and only if

- $c$ and $m$ have no common divisor greater than $1$,
- $a - 1$ is divisible by each prime number that divides $m$,
- and $a - 1$ is divisible by $4$ if $m$ is.
:::

T. E. Hull and A. R. Dobell published this in 1962. Let us prove it in three steps. Begin with $x = 0$. After $n$ steps one is at $c\,S_n$, where
$$S_n = 1 + a + a^2 + \dots + a^{n-1} .$$

:::try necessary
Show that the three conditions are necessary.
+++ A hint
If the step makes a single ring modulo $m$, what does it do modulo a divisor of $m$?
+++ Another hint
For the last one look at the step modulo $4$, with $a \equiv 3$.
+++ Ours
Suppose that the step runs through all numbers modulo $m$, and let $d$ divide $m$. Then it also runs through all numbers modulo $d$, in a single ring.

If a prime $p$ divides $c$ and $m$, then the step modulo $p$ is $x \mapsto ax$ and leaves $0$ alone. That is not a single ring. If $p$ divides $m$ and not $a - 1$, the step modulo $p$ has a centre, by the last task, and that is not a single ring either.

Let $4$ divide $m$. By what we have seen $a$ is odd. If $a - 1$ were not divisible by $4$, then $a \equiv 3$ modulo $4$. After two steps one is at $c(1 + a) \equiv 4c \equiv 0$. So modulo $4$ the ring of $0$ has at most two numbers.
:::

:::try primepower
Let $m = p^e$ be a power of a prime with $e \geq 1$, and let the three conditions hold. Show that $S_n$ is divisible by $p^e$ only if $n$ is. Why does this prove the law for $m = p^e$?
+++ A hint
How often does $p$ divide $S_n$, if $p$ does not divide $n$? And $S_p$?
+++ Another hint
$S_{pn}(a) = S_p(a) \cdot S_n(a^p)$: group the terms in blocks of $p$.
+++ Ours
As $a \equiv 1$ modulo $p$, we have $S_n \equiv n$ modulo $p$. So if $p$ does not divide $n$, it does not divide $S_n$.

Now $S_p$. Let $a = 1 + pu$. If $p$ is odd, then modulo $p^2$ we have $a^i \equiv 1 + ipu$, and so $S_p \equiv p + pu\,\frac{p(p-1)}2 \equiv p$. If $p = 2$ and $e \ge 2$, then $S_2 = 1 + a$, and since $a \equiv 1$ modulo $4$, it is $2$ modulo $4$. In both cases $p$ divides $S_p$ exactly once.

The powers of $a$ satisfy the same conditions as $a$. So by $S_{pn}(a) = S_p(a)\,S_n(a^p)$ each factor $p$ in $n$ gives exactly one factor $p$ in $S_n$. So $S_n$ is divisible by $p$ exactly as often as $n$ is. (For $p^e = 2$ it is enough that $S_1 = 1$ is odd and $S_2$ is even.)

Now $c$ is not divisible by $p$. So $cS_n \equiv 0$ modulo $p^e$ happens for the first time when $n = p^e$. So the ring that begins at $0$ has $p^e$ numbers, and that is all.
:::

:::try together
Finish the proof for any $m$.
+++ A hint
Write $m$ as a product of powers of different primes, and look at all of them at once.
+++ Ours
Let $m = q_1 \cdots q_r$ with powers $q_i$ of different primes. The conditions for $m$ contain those for each $q_i$. One is back at $0$ modulo $m$ exactly if one is back modulo each $q_i$, and that is the case when $n$ is divisible by each $q_i$. The smallest such $n \geq 1$ is $m$. So the ring of $0$ has $m$ numbers. (For $m = 1$ there is nothing to show.)
:::

Computers like $m = 2^e$. Then the law is very simple: $c$ must be odd, and $a$ must leave the remainder $1$ on division by $4$. But look at what one gets.

:::try lastdigits
Let $m = 2^e$ and let the step make a single ring. Show that the numbers are even and odd by turns. What can one say about the last three binary digits?
+++ Ours
$a$ and $c$ are odd, so $ax + c$ is even if $x$ is odd, and odd if $x$ is even.

For the last three digits one calculates modulo $8$, and there the step makes a single ring too. So the last three digits repeat after every $8$ numbers, always in the same order, however large $m$ is. So one must not use the last digits of such numbers for throwing a coin.
:::

So the ring is complete, and the numbers are still not like chance. Chance has more than one enemy.

:::answer 2
You have seen balls, cards, feet and numbers. **When does something consist of two parts, one of which carries the other along?**
:::

# The lamplighter
@ Can one get lost where there are no walls?

An endless street has a lamp at each whole number. All are dark. A lamplighter stands at $0$. There are three things to do: go one lamp to the right, go one to the left, or switch the lamp at which one stands. In the evening some lamps are lit, finitely many, and the lamplighter stands somewhere. That is a state.

:::piece lamps
:::

*The number tells how many moves it takes at least to get home: all lamps dark, and back at $0$.* Walk about and switch lamps. Usually you can get further away from home, if you want to. Find a state from which *each* of the three moves brings you nearer.

Such states form [a group](A:grp.wreath.eg-lamplighter), and it is once more of the same kind. Let $x$ be the set of lit lamps and $n$ the place of the lamplighter. To do the work $(x, n)$ and then the work $(y, m)$ means: the second work begins where the first one has ended. So the lamps of $y$ are switched in places that are shifted by $n$. The place carries the lamps along.

:::try wayhome
Let all lit lamps lie between $-l$ and $r$, where $l, r \geq 0$, and let $l$ and $r$ be as small as possible. Let $k$ lamps be lit, and let the lamplighter stand at $n$ with $-l \le n \leq r$. How many moves does the shortest way home take?
+++ A hint
One must pass $-l$ and $r$. Which of the two first?
+++ Ours
Each lit lamp has to be switched off at some time, so $k$ moves are needed for that. The rest is walking from $n$ to $0$ so that one visits both $-l$ and $r$. If one goes to $-l$ first, then to $r$, then home, the way has the length $(n + l) + (l + r) + r$. In the other order it is $(r - n) + (r + l) + l$. Each way that visits both must visit one of them first, so none is shorter than the smaller of these. So the exact number is
$$k + \min(n + 2l + 2r,\ 2r + 2l - n) = k + 2(l + r) - |n| .$$
:::

So among the places between $-l$ and $r$ the way home is *longest* from $0$. Who stands at home has the longest way home.

:::try deadend
Let all lamps from $-r$ to $r$ be lit, $r \ge 1$, and let the lamplighter stand at $0$. Show that each move brings them nearer to home.
+++ Ours
Here $l = r$ and $k = 2r + 1$, and the number is $2r + 1 + 4r = 6r + 1$. One step to the right or to the left changes $|n|$ from $0$ to $1$, so the number becomes $6r$. Switching the lamp at $0$ makes $k$ smaller by one and does not change $r$, so again it becomes $6r$.
:::

A dead end without walls! If one wants to go further away from home, one must first go *back*. And how far?

:::law As deep as you like
For each $r \geq 1$ there is a state of the lamplighter from which one cannot get further away from home with $r$ moves, whatever one does.
:::

:::try deep
Prove it, with the state of the last task.
+++ A hint
Where can the lamplighter be after at most $r$ moves? Which lamps can have been changed?
+++ Ours
After at most $r$ moves the lamplighter stands at some $n$ between $-r$ and $r$, and only lamps between $-r$ and $r$ have been changed. So at most $2r + 1$ lamps are lit, and all of them lie between $-r$ and $r$. Walk from $n$ to the nearer end, then to the other one, and home. This takes $(r - |n|) + 2r + r = 4r - |n|$ steps, and on the way one can switch off every lamp. So the way home takes at most $2r + 1 + 4r = 6r + 1$ moves, which is the number at the beginning.
:::

Sean Cleary and Jennifer Taback described such dead ends [in groups of this kind](https://arxiv.org/abs/math/0309344). In the plane of squared paper, where one can go in four directions, there are none at all. Here they come from the twist. If the lamps were switched from a desk at home, without walking, nothing of the kind could happen.

:::try desk
Put the two parts side by side without a twist: the places $n$ as before, and a board of finitely many switches, each of which can be pressed from anywhere. Show that now from every state some move leads further away from home. What is different?
+++ Ours
Here the way home takes $|n|$ steps and as many presses as there are switches that are on. The two numbers do not influence each other. One step away from $0$ makes the first larger by one and leaves the second. So from every state a step leads further away from home, whatever the switches show.

With the lamplighter the same step is also a step towards the last lamp of the street that has to be switched off. The way to the lamps and the way home are the same way.
:::

:::answer 3
One last time. **When does something consist of two parts, one of which carries the other along?**
:::

# Your turn
@ What moves what?

Each of these needs something from what has been said, and a little more.

## Four problems

:::try blocks
In the trick with the cards, somebody is not content with two cards. They take any even number of cards from the top, turn them over as one block, and put them back. Does the trick still work? What if they take an odd number, or if the packet has an odd number of cards?
+++ A hint
A card in the place $i$ of a block of $2j$ cards comes to which place?
+++ Ours
In a block of $2j$ cards the card from the place $i$ comes to the place $2j + 1 - i$. So each card of the block changes between even and odd, and each is turned. The sum $e$ does not change, and the trick works.

In a block of $2j + 1$ cards the place $i$ becomes $2j + 2 - i$, which is of the same kind. But the card is turned. So $e$ changes for the cards of the block and not for the others, and the order is lost.

If the packet has an odd number of cards, a cut by one card brings the top card from place $1$ to an odd place again, while all others change the kind of their place. Again $e$ changes for some and not for all.
:::

:::try prime
Let $p$ be a prime number. Put two tricks with the period $p$ into one box if they are the same trick, begun on different beats. How many tricks can a box contain? Use the number of tricks to show that $p$ divides $x^p - x$ for each whole number $x \geq 1$.
+++ A hint
Which tricks are alone in their box?
+++ Ours
Beginning one beat later sends $a_0, a_1, \dots, a_{p-1}$ to $a_1, \dots, a_{p-1}, a_0$. Doing it $p$ times changes nothing. If a trick is the same after $j$ beats with $0 < j < p$, then it is also the same after each multiple of $j$, and modulo $p$ every number is such a multiple. So all its numbers are equal. So a box contains $p$ tricks, or a single one of the form $b, b, \dots, b$.

There are $x^p$ tricks with at most $x - 1$ balls. Of these $x$ are alone, for $b = 0, \dots, x-1$. The others fill boxes with $p$ tricks each. So $p$ divides $x^p - x$. This is a theorem of Pierre de Fermat, proved by juggling.
:::

:::try twocentres
Let $f(x) = ax + c$ and $g(x) = bx + d$ be two maps of the real line to itself, with $a$ and $b$ different from $0$ and $1$. Show that it does not matter in which order one does them if and only if they have the same centre.
+++ A hint
Each has exactly one centre. If $f$ and $g$ commute, where does $g$ send the centre of $f$?
+++ Ours
As $a \ne 1$, the equation $az + c = z$ has exactly one solution. So $f$ has exactly one centre $z$, and $g$ has exactly one centre $w$.

If $fg = gf$, then $f(g(z)) = g(f(z)) = g(z)$. So $g(z)$ is a point that $f$ does not move, and so $g(z) = z$. So $z$ is the centre of $g$.

Conversely, counted from the common centre $f$ is $y \mapsto ay$ and $g$ is $y \mapsto by$, and these commute. So $f$ and $g$ lie in the same complement, the one that belongs to this centre.
:::

:::try finitely
All states of the lamplighter can be reached by repeating two things and their opposites, a step and a switch. Look at the group $N$ of those states in which the lamplighter stands at $0$. Show that $N$ cannot be made from finitely many of its elements. So a part of something that is made from two things may need infinitely many.
+++ Ours
In each element of $N$ only finitely many lamps are lit. Take finitely many elements of $N$. Together they light lamps only up to some distance $R$ from $0$. The lamplighter is at $0$ after each of them, so if one does them one after the other, the lamps are switched in the same places. So nothing that they make lights a lamp at the distance $R + 1$.

In the whole group one comes to that lamp by walking. But in $N$ there are no steps.
:::

## Still open

**Tricks that cannot be cut.** Write a trick as a walk from state to state, where the state tells on which of the next beats a ball will come down. Some tricks pass through the same state twice within one round, and so they can be cut into two shorter ones. A trick that never does this is called *prime*. All tricks with $b$ balls and the period $n$ have been counted above. How many of them are prime? For two balls [there is a formula](https://arxiv.org/abs/1508.05296), found in 2015. For three balls and more one has bounds, [a new one from March 2026](https://arxiv.org/abs/2603.17284), and no formula.

**A good order.** Hall's theorem said that a row of $n$ numbers can be put into an order that can be juggled if the average is a whole number. Ron Graham, who was a juggler and a mathematician, asked in 1971 for another good order. Given different remainders modulo a prime $p$, none of them $0$: can one put them into an order $s_1, s_2, \dots$ so that the sums $s_1,\ s_1 + s_2,\ s_1 + s_2 + s_3, \dots$ are all different? In 2026 this was proved for all primes beyond some bound, and [in December](https://arxiv.org/abs/2612.02209) two authors announced it for all finite groups, commutative or not, if the number of the given elements is large enough. So for Graham's own question only finitely many primes are left. But we have found nobody who says where the bound lies.

:::ours
It consists of two parts of this kind if one can ask a question about it that fits with doing things one after the other, and if the answers can be found again among the things themselves. Where does the ball land in the rhythm? In which order do the cards lie? By what does one multiply? Where does the lamplighter stand? The answers form a group. What is left over, the rounds, the turned cards, the summands, the lamps, forms another one, and it is attached to the first. So it is moved when the first moves.

It is not enough that the question can be asked. Footprints have a left and a right, and there is no motion that changes only this. One must be able to choose for each answer a thing, so that the choices fit together.

And if one can choose at all, one can often choose in several ways. Each choice is a point of view: where the round begins, which cards one thinks of as lying the right way up, what one takes as zero. What looks complicated from one point can be plain from another. The card trick is nothing but this.

That the one part carries the other along has consequences that neither part has by itself. Two things can be made from which infinitely many follow, and there are streets without walls in which one must go back in order to get on.
:::

:::found
- Which rows of numbers can be juggled, and that their average is the number of balls
- That there are $(b+1)^n$ tricks with at most $b$ balls, with a card for each beat
- The rule for two things one after the other when one part carries the other along
- A card trick that is a second point of view
- A track in the sand where left and right can be told apart, but not exchanged by themselves
- When the step $x \mapsto ax + c$ runs through all numbers
- Dead ends of any depth on a street without walls
:::
