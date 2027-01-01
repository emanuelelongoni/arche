title: Through a keyhole
question: How much must one see of a movement to know all of it?
design: gl
needs: vectors and matrices, what a basis is, remainders; chances in the third chapter, determinants from the sixth
colour: #0f5257
form: chapters

# Two stars
@ How much must be seen of a turn?

A probe wakes up in space. For hours it has tumbled about, and it does not know which way it points. It opens its camera and sees stars. It carries a chart that says in which direction each star stands, if the probe is held as it should be. So between the chart and the camera there is a turn, and the turn is what it needs to know.

How many stars must it look at?

:::piece stars
:::

*Press a star.* The rings are the places on the chart, the dots are what the camera sees. The star that you press is brought to its ring, by one of the turns that do it. Then use the slider.

:::try onestar
You bring one star to its place. How many turns do that? Describe all of them.
+++ A hint
Suppose that two different turns both bring the star to its ring. Do the one, and undo the other.
+++ Ours
Let $R$ and $R'$ both carry the star from $a$ to $a'$. Undo $R$ and then do $R'$. This movement is a turn too, and it leaves $a'$ where it is. So it is a turn about the axis through $a'$, by some angle. Conversely, if $R$ carries $a$ to $a'$, one may add any turn about this axis.

So there is a whole circle of them, one for each angle. This is what the slider goes through.
:::

One star is too little, and it is clear what is missing: one angle. Then take a second star.

:::law Two stars
Let $a$ and $b$ be two directions that are neither the same nor opposite, and let $a'$ and $b'$ be two directions with the same angle between them. Then exactly one turn carries $a$ to $a'$ and $b$ to $b'$.

*Proof.* From $a$ and $b$ we build three directions that are at right angles to each other. The first is $a$. The second, $u$, lies in the plane of $a$ and $b$, at a right angle to $a$, on the side of $b$. The third, $n$, is at right angles to both, in the sense of a right hand. In the same way $a'$ and $b'$ give $a', u', n'$. Exactly one turn carries the first three to the second three. Since $b$ is made from $a$ and $u$ just as $b'$ is made from $a'$ and $u'$, with the same angle, the turn carries $b$ to $b'$.

There is no other. A turn that carries $a$ to $a'$ and $b$ to $b'$ keeps lengths and angles, so it must carry $u$ to $u'$. And it cannot turn a right hand into a left one, so $n$ goes to $n'$. $\square$
:::

The proof is a recipe, and probes have used it. It is Harold Black's, from 1964.

## One number too many

Count what was seen. To say where a star stands takes two numbers, as on a map. A turn takes three: two for its axis and one for its angle. So one star is too little, and two stars tell four numbers, one more than needed.

:::try fourth
Where is the fourth number? What does it tell the probe, if not how it is turned?
+++ A hint
Can the camera see any two directions $a'$ and $b'$ that one likes?
+++ Ours
The angle between the two stars in the picture must be the angle on the chart. That is one condition, and it was known beforehand, for *every* turn.

It is not wasted. When the probe wakes up, it sees dots without names. The angle between two dots does not depend on how the probe is turned. So it can look up in the chart which pairs of stars have this angle. With a few more dots only one choice of names fits. The number that tells nothing about the turn tells which stars they are.
:::

One learns something here that is easy to miss. A movement of a certain kind has only so much freedom. If one sees less than that, much is left open. If one sees more, some of it was settled before one looked.

## A movement without manners

Turns are well behaved. They keep all lengths and angles. Now let the plane be stretched, squeezed, leaned over and turned about, as somebody likes who is not in the room. They promise two things only. The point $0$ stays where it is. And sums are respected: if the movement $g$ carries $v$ to $gv$ and $w$ to $gw$, then it carries $xv + yw$ to $x\,gv + y\,gw$. Such a movement is called *linear*. It can be undone, too: no two arrows go to the same place.

:::piece ask
:::

*Ask for some arrows, then say where the hollow point goes.* On the left are the arrows before the movement, on the right the arrows after it. How few questions are enough? Are there questions that tell you nothing?

:::try few
Find out when two questions are enough and when they are not. What is it that you do with the answers?
+++ Ours
Two arrows $v$ and $w$ are enough exactly if they do not lie on one line through $0$. Then the hollow point is $xv + yw$ with two numbers that one can read off on the left, and on the right one goes the same way with the new arrows, to $x\,gv + y\,gw$.

If they lie on one line, say $w = cv$, then $gw = c\,gv$ was known already, and the second question was wasted. One knows only what happens on this line. An arrow beside it may go anywhere beside the new line.
:::

And here nothing must fit. The two new arrows may be any two that are not on one line, long or short, at any angle.

:::law Between two bases
Let $v_1, \dots, v_n$ and $w_1, \dots, w_n$ be two bases of a space of dimension $n$. Then exactly one linear movement carries $v_1$ to $w_1$, and so on, up to $v_n$ to $w_n$.

*Proof.* Each arrow is $x_1v_1 + \dots + x_nv_n$ for exactly one choice of the numbers. So the movement must send it to $x_1w_1 + \dots + x_nw_n$, and there is no other possibility. This rule does respect sums. And it can be undone, because every arrow is $x_1w_1 + \dots + x_nw_n$ for exactly one choice, too. $\square$
:::

In space, three arrows, in dimension $n$ only $n$ of them. Everything else, infinitely many arrows, follows. If one writes the new arrows as the columns of a table with $n$ rows, one has [the matrix of the movement](A:grp.linear.ordered-bases-are-a-torsor). *A matrix is a list of answers.*

:::read R:dev.lin.bases.maps.any-values | On a basis a linear map may do anything
The same thought for maps that cannot always be undone, slowly and with examples. Open it if the last proof was too quick for you.
:::

:::answer 0
A first answer, however rough. **How much must one see of a movement to know all of it?**
:::

# Eighty-one cards
@ When does a list of answers fit exactly once?

The game *Set* has $81$ cards. Marsha Falco began to think of it in 1974, when she studied epilepsy in dogs and drew small signs on file cards. Each card has four properties: a number, a colour, a shape and a filling. Each property has three values, and each combination stands on exactly one card. Three different cards are a *set* if, in each property, they are all alike or all different.

Any two cards belong to exactly one set. For in each property the third card is forced: if the two agree, it agrees with them, and if they differ, it shows the third value.

Now somebody writes a new name on the back of each card. The new names are again the $81$ cards, each used once, and they are thoroughly mixed. There is one promise: *whenever three cards form a set, their new names form a set too.*

You may ask for the new names of some cards. How many must you ask for to know all $81$?

Begin with $27$ cards, all with the same filling.

:::piece cards
:::

*Press a card to learn its new name.* The name then stands on the card. If the name of another card now follows, it appears by itself.

:::try growth
How do the known cards grow in number, if you ask as well as you can? Why always like this? How many questions do $81$ cards need?
+++ A hint
Suppose you know the names in a collection $K$ of cards, and nothing else follows any more. Now you ask for one more card $p$. Take any $k$ in $K$, and complete $p$ and $k$ to a set.
+++ Another hint
The new cards that you find in this way, one for each $k$, are different from each other. Now take one card from $K$ and one of the new ones. What is the third card of their set?
+++ Ours
The numbers are $1, 3, 9, 27$, so $27$ cards need four questions and $81$ need five.

Let $K$ be a collection that is closed: for any two of its cards the third card of their set is in $K$ too. Let $p$ be a card outside. For each $k$ in $K$ let $k'$ be the third card with $p$ and $k$. It is not in $K$, for otherwise $p$ would be. So we have $K$, and the cards $k'$, which are as many as $K$, and they become known. The same can be done once more: for a $k'$ and a $k$ take the third card. It seems that each question makes the known cards three times as many. To see that these are all, and that nothing more follows, one needs coordinates.
:::

## Cards are arrows

Write the three values of each property as $0, 1, 2$, and calculate with remainders on division by $3$. A card is then a list of four such numbers. Three different cards $x, y, z$ form a set exactly if $x + y + z = 0$ in each place, because $0 + 1 + 2 = 0$ and $c + c + c = 0$, while two equal values and a different one never give $0$. So the third card of a set is $z = -x - y$.

A card is now an arrow in a space of dimension four, over a field with three elements. And the names? They were promised to respect sets. Nobody said a word about sums.

:::try promised
Let $f$ be the renaming, and let $g(x) = f(x) - f(0)$. Show that $g(x + y) = g(x) + g(y)$ for all $x$ and $y$.
+++ A hint
The promise says $f(-x-y) = -f(x) - f(y)$. What does this say about $g$?
+++ Another hint
Put $y = 0$ to learn about $g(-x)$. Remember that $3f(0) = 0$.
+++ Ours
For $x \neq y$ the three cards $x$, $y$, $-x-y$ form a set, so $f(-x-y) = -f(x) - f(y)$. For $x = y$ the equation holds as well, since $-2x = x$ and $-2f(x) = f(x)$. Now put $f = g + f(0)$. On the right there is $-2f(0) = f(0)$, and so
$$g(-x-y) = -g(x) - g(y) .$$
As $g(0) = 0$, the choice $y = 0$ gives $g(-x) = -g(x)$ for every $x$. So the left side is $-g(x + y)$, and $g(x + y) = g(x) + g(y)$.
:::

So the promise about sets hides a linear movement $g$ and a shift. (The multiples come for free, since the only numbers are $0$, $1$ and $1 + 1$.) To know $f$ one asks for the card $0$ and for four cards that make a basis. Any five cards will do, if none of them follows from the others.

Now the growth can be proved, too. Shift the coordinates so that $0$ is in the closed collection $K$. With $x$ also $-x$ is in $K$, the third card with $0$. With $x \neq y$ also $-x-y$ is in $K$, and so $x + y$. And $x + x = -x$. So $K$ is a space of some dimension $k$, with $3^k$ cards. Now ask for a card $p$ outside. The third cards of $p$ and the $k'$ in $K$ are the cards $-p - k'$. They make up a second group, $K - p$. The third cards of these with $K$ make up a third one, $K + p$. The three groups have no card in common, and together they are again closed. So each good question makes the known cards three times as many, and none can do more. Nothing else follows either: apart from the card $0$, the cards asked for can be completed to a basis, and the next basis card can still have any name that is not among the known ones.

:::try howmany
How many renamings are there that keep the promise?
+++ A hint
Each of them carries five fixed cards, none of which follows from the others, to five such cards. And for each such choice there is exactly one.
+++ Ours
The first card may get any of $81$ names. The second may get any of the other $80$. By then the names of three cards are taken, so there are $78$ for the next question, then $81 - 9 = 72$, then $81 - 27 = 54$:
$$81 \cdot 80 \cdot 78 \cdot 72 \cdot 54 = 1\,965\,150\,720 .$$
Almost two thousand million, and five answers tell which one it is.
:::

## Exactly once

What has happened in this count is worth a sentence of its own. We did not count movements. We counted lists of answers, and used that each list belongs to exactly one movement.

:::law Movements are lists
Take a collection of movements that contains, with any two, the one after the other, and with each one its undoing. (This is called a *group*.) Choose a kind of list such that there is at least one, every movement of the group carries lists of this kind to lists of this kind, and between any two of them there is exactly one movement of the group. Then there are as many movements as lists.

For the invertible matrices with $n$ rows over a field with $q$ elements the lists are the bases, and there are
$$(q^n - 1)(q^n - q)(q^n - q^2) \cdots (q^n - q^{n-1})$$
of them.

*Proof.* Fix one list. Send each movement to the list to which it carries the fixed one. Every list is reached, and by one movement only. For the bases choose one arrow after the other. When $k$ arrows are chosen, none of which is a combination of the others, their combinations are $q^k$ arrows, and the next one must avoid them. $\square$
:::

:::read R:dev.grp.linear.count.coin-tosses | How many invertible matrices are there?
There the same count leads to a square of coins, and to the chance that it can be inverted.
:::

*Exactly once* is rare. One can ask it of any kind of movement: is there a number $k$ such that $k$ different things may be sent to any $k$ different things, and by exactly one movement?

**Two.** Stretch the line of the real numbers, or turn it over, and shift it: $x \mapsto ax + b$ with $a \neq 0$. Two different places may go to any two different places, and by one such movement only, since two points of a graph fix its line.

**Three.** Add one place $\infty$ to the line, and take all fractions
$$x \mapsto \frac{ax + b}{cx + d} \qquad (ad - bc \neq 0) .$$
Here $\infty$ goes to $\frac ac$, and the place where the denominator is $0$ goes to $\infty$.

:::try three
Show that any three different places go to any three different places by exactly one such fraction.
+++ A hint
Send $p, q, r$ to $0, \infty, 1$ first. Where must the numerator be $0$, and where the denominator?
+++ Another hint
If one fraction does one thing and another does another, the second after the first is again such a fraction. So it is enough to compare each triple with $0, \infty, 1$.
+++ Ours
For three numbers $p, q, r$ take
$$x \mapsto \frac{(x - p)(r - q)}{(x - q)(r - p)} .$$
It sends $p$ to $0$, $q$ to $\infty$ and $r$ to $1$. If one of the three is $\infty$, leave out the two brackets in which it stands. So every triple can be sent to $0, \infty, 1$. Undo this for a second triple, and one gets from any triple to any other. (Undoing and doing one after the other gives such fractions again. Their numbers $a, b, c, d$ behave like matrices with two rows.)

*Only one.* If two of them do the same to a triple, undo the one after the other, and move the triple to $0, \infty, 1$. One gets a fraction that leaves $0$, $\infty$ and $1$ where they are. From $\infty \mapsto \infty$ follows $c = 0$, from $0 \mapsto 0$ follows $b = 0$, and from $1 \mapsto 1$ follows $a = d$. So it is $x \mapsto x$.
:::

**Four?** One can always take *all* rearrangements of $n$ things. If one knows where $n - 1$ of them go, one knows the last.

:::try even
Take only the *even* rearrangements of $n \ge 3$ things, those made of an even number of exchanges. Show that between any two lists of $n - 2$ different things there is exactly one.
+++ Ours
If $n - 2$ things and their goals are given, two things and two goals are left. They can be matched in two ways, and the two rearrangements differ by one exchange. So one of them is even and the other odd. Exactly one is even.
:::

And apart from these? Camille Jordan looked for them around 1872. If four or more things may be prescribed, and exactly one movement follows, then besides all rearrangements and all even ones there are only two such groups in the whole of mathematics. [One moves eleven things, and four may be prescribed. The other moves twelve, and five may be prescribed](A:grp.small-simple.mathieu). It has $12 \cdot 11 \cdot 10 \cdot 9 \cdot 8 = 95\,040$ movements. Émile Mathieu had found them a decade before. For infinitely many things Jacques Tits and Marshall Hall showed that there is nothing at all beyond three.

For two things one had long believed that everything looks more or less like $ax + b$, if one allows stranger numbers. For finitely many things this is true. In 2014 Eliyahu Rips, Yoav Segev and Katrin Tent announced groups in which any two different things go to any two by exactly one movement, and which are nothing of this kind. So even "two" is not finished.

# Ask at random
@ What if one cannot choose the questions?

So far we asked cleverly. Often one cannot ask at all. The movement works somewhere, arrows arrive as they come, and one sees where they go. How long must one wait?

Take arrows with $n$ places in which only $0$ and $1$ stand, and calculate with remainders on division by $2$. Each new arrow is chosen at random, all $2^n$ with the same chance. It may be $0$, and it may be one that was there already. One knows the movement as soon as the arrows seen so far contain a basis.

For $n = 100$ one needs at least a hundred arrows. How many will it be, on the average? A hundred and ten? Two hundred?

:::piece chance
:::

*Let the arrows come.* Each time, the piece waits until a basis is there, and it writes down how many arrows were *too many*, beyond the $n$ that are always needed. Compare a small $n$ with a large one.

:::try waiting
Suppose the arrows seen so far span a part of dimension $n - j$. What is the chance that the next arrow is useful? How long does one wait for a useful one, on the average? Add up.
+++ A hint
The part has $2^{n-j}$ arrows out of $2^n$.
+++ Another hint
If something happens with the chance $c$ each time, one waits $\frac1c$ times for it, on the average.
+++ Ours
The next arrow is useless if it falls into the part, and this has the chance $2^{-j}$. So it is useful with the chance $1 - 2^{-j}$, and one waits
$$\frac1{1 - 2^{-j}} = \frac{2^j}{2^j - 1} = 1 + \frac1{2^j - 1}$$
arrows for it, on the average. This happens once for each $j = n, n - 1, \dots, 1$. So the sum is
$$n + \frac11 + \frac13 + \frac17 + \frac1{15} + \dots + \frac1{2^n - 1} .$$
:::

:::law Hardly a delay
Let arrows with $n$ places, each $0$ or $1$, arrive at random, each of the $2^n$ with the same chance, and independently of the others. Until they contain a basis, one waits on the average for $n + \frac11 + \frac13 + \frac17 + \dots + \frac1{2^n - 1}$ arrows. This is less than $n + 1.607$, for every $n$.
:::

A hundred places or a million: chance needs fewer than two arrows more than the best plan in the world. More than half of this delay comes from the very last dimension, where every second arrow is useless. The last two dimensions together make up more than four fifths of it.

The sum $1 + \frac13 + \frac17 + \frac1{15} + \cdots$ is $1.60669\dots$ Paul Erdős proved in 1948 that it is not a fraction.

An average can hide rare disasters. So here is a promise for the bad days.

:::try ten
Show: the chance that $n + k$ random arrows do *not* contain a basis is less than $2^{-k}$. So ten arrows more fail less than once in a thousand times.
+++ A hint
If they contain no basis, they all lie in a part of dimension $n - 1$. How can one describe all these parts?
+++ Another hint
Such a part is the set of all $x$ with $a_1x_1 + \dots + a_nx_n = 0$, for one list $a \neq 0$.
+++ Ours
If the arrows contain no basis, they lie in a part of dimension at most $n - 1$, and so they all satisfy one equation $a_1x_1 + \dots + a_nx_n = 0$ with $a \neq 0$. There are $2^n - 1$ such lists $a$. For a fixed one a random arrow satisfies the equation with the chance $\frac12$, and all $n + k$ arrows do with the chance $2^{-(n+k)}$. The chance that *some* equation is satisfied by all is at most the sum,
$$(2^n - 1) \cdot 2^{-(n + k)} < 2^{-k} .$$
:::

:::try exact
Find the exact chance that $m \ge n$ random arrows contain a basis.
+++ A hint
Write the $m$ arrows as the rows of a table. Look at its columns.
+++ Ours
The rows span the whole space exactly if the table has the rank $n$, that is, if its $n$ columns are independent. The columns are random lists of $m$ numbers. The first must not be $0$, the second must avoid $2$ of $2^m$, the next one $4$, and so on. So the chance is
$$(1 - 2^{-m})(1 - 2^{1-m})(1 - 2^{2-m}) \cdots (1 - 2^{n-1-m}) .$$
For $m = n$ and large $n$ this is about $0.289$. So in some $29$ of a hundred cases there is no delay at all.
:::

## The real sky is different

With real numbers the question seems to vanish. Two random arrows of the plane practically never lie on one line, three random arrows in space practically never in one plane. So $n$ are enough.

But nobody measures a real arrow exactly. Go back to the probe, and suppose that the two stars stand close together.

:::try close
The first star is seen exactly. The second one stands at the angle $\theta$ from it, and its place in the picture is wrong by a small angle $\delta$, sideways. By how much is the turn wrong that the probe calculates?
+++ A hint
The probe is right up to a turn about the first star. How far does the second star move if one turns by a small angle $\varphi$ about the first?
+++ Ours
The turn that is found carries the first star to the right place. So it differs from the true one by a turn about this star, by an angle $\varphi$. The second star runs on a circle about the first, and this circle has the radius $\sin\theta$. So it moves by about $\varphi\sin\theta$. This has to be $\delta$. So
$$\varphi \approx \frac{\delta}{\sin\theta} .$$
For stars at a right angle the error of the turn is that of the star. For stars that are two degrees apart it is almost thirty times as large.
:::

So there are two different questions. *Are the arrows enough?* Over the numbers $0$ and $1$ this is all one can ask. *Are they good?* This is a question for real numbers, and "almost on one line" is almost as bad as "on one line". A good pair of stars stands at a right angle.

:::answer 1
You have now asked by plan and by chance. **How much must one see of a movement to know all of it?** What was the right amount each time, and what did it depend on?
:::

# Behind the glass
@ What is left if the arrows are hidden?

From now on we see less. First we lose the lengths. Behind a pane of glass a linear movement is at work, and one can only see *lines through* $0$ and where they go. No arrow has a length, and no arrow a head.

In the plane choose two lines and see where they go. Is that enough? No: a movement may leave the two axes in place and still stretch one of them. But a third line settles it.

:::try glass
Let a movement of the plane, over any field, leave three different lines through $0$ in their places. Show that it leaves all lines through $0$ in their places. What does it look like?
+++ A hint
Choose arrows $v$ and $w$ on the first two lines such that $v + w$ lies on the third.
+++ Ours
Let $v$ and $w$ lie on the first two lines. The third line contains some $xv + yw$, and neither $x$ nor $y$ is $0$. So we may take $xv$ and $yw$ instead, and call them $v$ and $w$. Now $gv = \lambda v$, $gw = \mu w$, and $g(v + w) = \nu(v + w)$. Compare: $\lambda = \nu = \mu$. So $g$ multiplies every arrow by the same number $\lambda$.
:::

So one learns the movement *up to one number*, by which all arrows are multiplied together. In dimension $n \ge 2$ it is enough to see $n + 1$ lines, of which [every $n$ span the space](A:grp.linear.projective-frames). With fewer it cannot be done, as soon as there are numbers other than $0$ and $1$. The missing number can never be found, from no line whatever.

:::read R:dev.grp.linear.lines.fourth-line | How much of a matrix can be read off from lines?
There the same is done in space, where a fourth line may be of no use, and it leads to the movements that commute with all others.
:::

## Five lines

Lines through $0$ are few if there are few numbers. There is a field with four elements, $0, 1, \omega, \omega + 1$. In it $1 + 1 = 0$ and $\omega^2 = \omega + 1$. Its plane has $16$ points, and $15$ of them are not $0$. Each line through $0$ has three of these, so there are *five* lines.

:::piece five
:::

*Choose where the first three lines go.* The colours show the lines, and the last two follow.

:::try fivelines
What can the invertible matrices do to these five lines? Which of the $120$ rearrangements of five things do they make?
+++ A hint
Any three lines may go to any three lines, by a movement that is unique up to a factor. How many rearrangements does this give?
+++ Another hint
Half of all rearrangements. If a group contains half of them, it contains the square of each. Which rearrangement of three things in a circle is a square?
+++ Ours
Three different lines can be sent to any three different lines, and then every line is settled. So there are $5 \cdot 4 \cdot 3 = 60$ rearrangements, half of the $120$.

They form a group $H$. We show that it consists of the even ones. If $s$ is not in $H$, then $H$ and the rearrangements $hs$ with $h$ in $H$ are together all $120$. The square $s^2$ cannot be of the form $hs$, or $s = h$ would be in $H$. So $s^2$ is in $H$, and of course it is for $s$ in $H$ too. Now let $c$ move three things in a circle. Then $c^3$ does nothing, so $c = c^4 = (c^2)^2$ is a square, and $H$ contains it. Every even rearrangement is made of such circles of three. So all $60$ even ones are in $H$, and that is all of $H$.
:::

So here both kinds of "exactly once" fall together: the fractions with three places, and the even rearrangements of five things, with $5 - 2 = 3$ places.

What about the other $60$? One of them exchanges two lines and leaves three in place. No matrix does that. But there is a movement of the plane that does: exchange $\omega$ and $\omega + 1$ in both coordinates. (In the picture above send the lines 1, 2 and 3 to themselves, and then press "Exchange the last two".) It respects sums, and it sends lines to lines. It does not respect multiples, for it changes the numbers themselves. *Whoever sees only lines cannot be sure that the movement is linear, even if it respects sums.* In the real plane something else is true. If all straight lines go to straight lines there, also those beside $0$, and $0$ stays in its place, then the movement is linear, and nobody has to promise anything about sums. This is a small miracle.

:::read R:dev.geo.affine.lines.where-did-it-go | Where did it go?
Somebody rearranges all points of the real plane and promises only that lines go to lines. Three points then tell everything.
:::

## Nothing but a table

Let us go to the end of this road. Now one sees no arrow and no line. One gets only the movements themselves, as things without content, like dots with numbers on them. For any two of them one is told which one is their sum and which one is their product, and for each one which is its double, its triple, and so on. So one knows how all the matrices with $n$ rows calculate with each other, and has forgotten that there was a space in which they moved anything.

Is the space lost?

:::try minimal
Suppose you may only add and multiply the movements, and take multiples. (In this section the matrices that cannot be undone are included.) How can you recognise the ones that press the whole space flat onto a line and leave this line as it is?
+++ A hint
Such an $E$ satisfies $E^2 = E$ and $E \neq 0$. But so does the identity. What does $EXE$ look like for an arbitrary $X$?
+++ Ours
Let $E^2 = E \neq 0$. Then $E$ presses the space onto a part of some dimension $r$ and leaves this part as it is. Look at all products $EXE$. They first go to the part, then do anything, then return to the part. So they are all the linear maps of a space of dimension $r$ into itself, and these have $r^2$ free numbers. For $r = 1$ they are just the multiples of $E$. So: $E^2 = E \neq 0$, and *each* product $EXE$ is a multiple of $E$. This uses nothing but the table.
:::

So the lines can be found again in the table. This suggests that everything can be.

:::law Renaming the movements
Let $F$ be a field, and let $\varphi$ rename the matrices with $n$ rows and columns over $F$: each matrix gets the name of a matrix, every name is used once, and sums, products and multiples are respected. Then there is an invertible matrix $P$ with
$$\varphi(g) = PgP^{-1} \quad \text{for all } g .$$

*Proof.* We have to build $P$ out of $\varphi$. Let $E$ be the matrix with a $1$ in the upper left corner and zeros elsewhere. As $\varphi(E) \neq 0$, there is an arrow $w$ with $\varphi(E)\,w \neq 0$.

For an arrow $v$ let $[v]$ be the matrix with $v$ as its first column and zeros elsewhere. For example $[e_1] = E$. Two things are clear: $[v]$ respects sums and multiples, and $g\,[v] = [gv]$. Now put
$$Pv = \varphi([v])\,w .$$
This is linear in $v$. And
$$P(gv) = \varphi(g\,[v])\,w = \varphi(g)\,\varphi([v])\,w = \varphi(g)\,Pv .$$
So $Pg = \varphi(g)P$ for all $g$.

Can $P$ be undone? Suppose that $Pv = 0$ with $v \neq 0$. Then $P(gv) = \varphi(g)Pv = 0$ for every $g$. But some $g$ carries $v$ to $e_1$, and $Pe_1 = \varphi(E)\,w \neq 0$. So $Pv = 0$ only for $v = 0$. Such a square matrix is invertible, and $\varphi(g) = PgP^{-1}$. $\square$
:::

The trick deserves a second look. *An arrow is a movement*, namely the one that sends $e_1$ there and the other basis arrows to $0$. So the space was never lost. It stands in the table, once for each column.

Thoralf Skolem and Emmy Noether proved a much more general theorem of this kind. For us it says: whoever knows how the movements calculate with each other knows them completely, except for the names of the arrows. If two people use different bases, their matrices for the same movement are $g$ and $PgP^{-1}$, and this is the only freedom that there is.

:::try twice
How many matrices $P$ belong to the same renaming $\varphi$?
+++ Ours
If $PgP^{-1} = QgQ^{-1}$ for all $g$, then $z = Q^{-1}P$ satisfies $zg = gz$ for all $g$. We show that $z$ is a multiple of the identity. Take $g = [v]$ with $v \neq 0$. The first column of $z[v]$ is $zv$, and the first column of $[v]z$ is $z_{11}v$, where $z_{11}$ is the corner entry of $z$. So $zv = z_{11}v$ for every $v$. So $P$ is a multiple of $Q$. Conversely each multiple $cP$ with $c \neq 0$ gives the same renaming. So there are as many as there are numbers other than $0$.
:::

Once again there is one number that nobody can see, and it is the same one that was hidden behind the glass.

# The keyhole
@ How long must one look?

There is another way to see little. One looks at one arrow only, but one goes on looking.

Film a single arrow $v$ while the same movement $g$ is done again and again. The pictures are $v, gv, g^2v, g^3v, \dots$

:::try film
In the plane the first three pictures of a film are $(1, 0)$, $(1, 1)$ and $(0, 2)$. What is the next one? What is the movement?
+++ Ours
The film says $g(1,0) = (1,1)$ and $g(1,1) = (0,2)$. The arrows $(1,0)$ and $(1,1)$ are a basis, so everything is known. From $(0,1) = (1,1) - (1,0)$ we get $g(0,1) = (0,2) - (1,1) = (-1,1)$. The next picture is $g(0,2) = (-2,2)$. The matrix is
$$g = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix} ,$$
an eighth of a full turn, with a stretching by $\sqrt2$.
:::

In dimension $n$ this takes $n + 1$ pictures, if $v, gv, \dots, g^{n-1}v$ is a basis. For the pictures $gv, g^2v, \dots, g^nv$ are then the answers for this basis. One question, and one keeps looking, instead of $n$ questions. It does not work for every movement and every arrow. If $g$ is the identity, the film is dull, whichever arrow one takes.

:::read R:dev.grp.linear.commuting.three-lamps | What commutes with a movement?
If one arrow and its images span the space, the movements that commute with $g$ and can be undone are easy to list. There is exactly one for each arrow that spans the space together with its images.
:::

## One number at a time

Now the worst case. The machine stands in a locked room. It has $n$ hidden numbers, together an arrow $v$, and at each tick it replaces $v$ by $gv$. You do not see the arrow. You look through a keyhole, and all you see is *one number* at each tick, made from the hidden ones in a fixed way:
$$a_k = c_1x_1 + \dots + c_nx_n, \qquad \text{where } (x_1, \dots, x_n) = g^kv .$$
You know neither $v$ nor $g$ nor $c$. You know only that there are $n$ hidden numbers. How many of the numbers $a_0, a_1, a_2, \dots$ must you see before you can tell all the following ones?

There are $n$ unknowns in $v$, $n$ in $c$ and $n^2$ in $g$. That sounds hopeless.

:::piece keyhole
:::

*There are two hidden numbers.* In such a room each number is made from the two before it by a fixed rule. Move $p$ and $q$ until the rule fits all numbers that you have seen. Then look once more. After how many numbers can the rule no longer be wrong?

:::try rule
Why is there such a rule? Let $g$ be a movement of the plane. Let $t$ be its trace, the sum of the two numbers on the diagonal, and $d$ its determinant. Show that $a_{k+2} = t\,a_{k+1} - d\,a_k$ for all $k$.
+++ A hint
Calculate $g^2$ for $g = \begin{pmatrix} a & b\\ c & e\end{pmatrix}$, and compare it with $(a + e)\,g$.
+++ Ours
One calculates
$$\begin{aligned} g^2 &= \begin{pmatrix} a^2 + bc & (a + e)b \\ (a + e)c & bc + e^2 \end{pmatrix}, \\ (a + e)g &= \begin{pmatrix} a^2 + ae & (a + e)b \\ (a + e)c & ae + e^2 \end{pmatrix} . \end{aligned}$$
The difference is $bc - ae$ times the identity.
So $g^2 = tg - d$, where $d$ stands for $d$ times the identity. Multiply by $g^k$ and apply it to $v$: $g^{k+2}v = t\,g^{k+1}v - d\,g^kv$. What one sees through the keyhole respects sums and multiples, and so the same holds for the numbers $a_k$.
:::

With $n$ hidden numbers it is the same. [The theorem of Cayley and Hamilton](A:lin.charpoly.cayley-hamilton) says that $g^n$ is a combination of $1, g, \dots, g^{n-1}$, with fixed numbers in front. So each $a_{k+n}$ is made from the $n$ numbers before it, always in the same way. The rule has $n$ unknown numbers. The first $n$ values are free. Each further one is an equation for the rule. So one would hope that $2n$ numbers are enough. But equations may repeat themselves, or say nothing. In the piece you may have met a room where three numbers seemed to settle the rule, or four did not.

The next proof does not touch any equation.

:::law Twice as many
Let two machines have $n$ hidden numbers each. If the first $2n$ numbers that one sees through their keyholes agree, then all of them agree, for ever.

*Proof.* Put both machines into one room. Together they are *one* machine with $2n$ hidden numbers: the first machine moves the first $n$ of them, the second moves the others. And make a new keyhole that shows the difference of the two old ones, $d_k = a_k - b_k$. This, too, is made from the $2n$ hidden numbers in a fixed way.

By Cayley and Hamilton, for this large machine each $d_{k + 2n}$ is made from the $2n$ numbers before it, by one fixed rule. If $d_0, d_1, \dots, d_{2n-1}$ are all $0$, then $d_{2n}$ is $0$, and then $d_{2n+1}$, and so on. $\square$
:::

So $2n$ glances through a keyhole tell everything that will ever be seen there. Nobody had to find $g$. One may not even be able to find it, and still nothing is uncertain.

:::try sharp
Show that $2n - 1$ glances are not enough, for any $n$.
+++ A hint
Let the sequence begin with $n - 1$ zeros and then a $1$. Which of the numbers of the rule is needed last?
+++ Ours
Every rule $a_{k+n} = q_1a_{k+n-1} + \dots + q_na_k$ with any $n$ starting values comes from a machine: let the hidden numbers be the last $n$ numbers seen, and let the keyhole show the oldest. (That this machine cannot always be run backwards does not matter here. If $q_n \neq 0$, it can.)

Start with $a_0 = \dots = a_{n-2} = 0$ and $a_{n-1} = 1$. In the rule $q_n$ stands in front of the oldest number. For $k \le n - 2$ this is $a_k = 0$, so $q_n$ has no influence on $a_n, \dots, a_{2n-2}$. It appears for the first time in $a_{2n-1}$, multiplied by $a_{n-1} = 1$. So two machines that differ only in $q_n$ agree in the $2n - 1$ numbers $a_0, \dots, a_{2n-2}$, and then part.
:::

:::try four
Now find the rule for $n = 2$. The numbers $a_0, a_1, a_2, a_3$ are given. When do they determine $p$ and $q$ with $a_{k+2} = p\,a_{k+1} + q\,a_k$? What happens if they do not?
+++ Ours
There are two equations, $p\,a_1 + q\,a_0 = a_2$ and $p\,a_2 + q\,a_1 = a_3$. They have exactly one solution if $D = a_1^2 - a_0a_2$ is not $0$. Then
$$p = \frac{a_1a_2 - a_0a_3}{D}, \qquad q = \frac{a_1a_3 - a_2^2}{D} .$$
The numbers come from the room, so at least one rule fits. If $D = 0$, infinitely many real rules fit. But by the law all of them continue in the same way. For example $1, 2, 4, 8$ fits $a_{k+2} = 2a_{k+1}$ and also $a_{k+2} = a_{k+1} + 2a_k$, and each of these rules goes on with $16$. In such a room one hidden number would have been enough. What one does not know has no consequences.
:::

The thought is old. Gaspard de Prony used it in 1795, when he wanted to describe how vapours expand and had measured only a few values at equal distances. Today one finds in this way the hidden decays in a fading signal. One must be careful with it: if $D$ is nearly $0$, a tiny error in the numbers becomes a large one in the rule, just as with the two close stars.

## How much of the room does one know?

One knows the future of the numbers. Does one also know the machine? Its hidden numbers might have other names, that is, another basis, and nobody at the keyhole would notice. Is this the only thing that remains open?

:::try names
Suppose that $v, gv, \dots, g^{n-1}v$ is a basis, and that no arrow except $0$ stays invisible for ever: if $c(g^kx) = 0$ for all $k$, then $x = 0$. Let the same be true for a second machine $g', v', c'$ with $n$ hidden numbers. Show: if both show the same numbers, there is exactly one invertible $P$ with $Pv = v'$, $PgP^{-1} = g'$ and $c'(Px) = c(x)$.
+++ A hint
$P$ must send $g^kv$ to $g'^kv'$. The question is whether this can be done without contradiction.
+++ Another hint
Suppose a combination of the $g^kv$ is $0$. Look at the same combination of the $g'^kv'$ through the second keyhole, now and at all later times.
+++ Ours
There is at most one, because $P$ must send $g^kv$ to $g'^kv'$, and the $g^kv$ span the space.

Let $x = \sum_k r_k\,g^kv$ be a finite combination, and $x' = \sum_k r_k\,g'^kv'$ the same one in the second room. For every $j$
$$c(g^jx) = \sum_k r_k\,a_{j+k} = c'(g'^jx') .$$
If $x = 0$, the left sides are all $0$, and so $x'$ stays invisible for ever. So $x' = 0$. Hence $Px = x'$ is well defined: two combinations that give the same $x$ give the same $x'$. By the same argument in the other direction $x' = 0$ implies $x = 0$. So $P$ is linear and can be undone. It sends $v$ to $v'$, and $gx$ to $g'x'$, so $Pg = g'P$. And for $j = 0$ the equation says $c(x) = c'(Px)$.
:::

Unless a part of the machine is never reached or never seen, one knows it completely, up to the names. Through a keyhole, from $2n$ numbers.

Now count again. There were $n^2 + 2n$ unknown numbers, and it seemed hopeless. But nobody at the keyhole can see the names, and a change of names has $n^2$ numbers. (Here even the common factor counts, for it changes the arrow $v$.) What is left is $2n$. This is no proof, but it is a good way to remember the theorem, and to guess others: *count the freedom, and take away the names.*

:::answer 2
Arrows, lines, a table, a keyhole. **How much must one see of a movement to know all of it?** What could never be seen, whatever one did?
:::

# Three slides
@ What does a single number see of a movement?

Take a photograph made of small squares, and turn it by thirty degrees. The squares then no longer lie in rows. So a program has to invent new squares, and some old ones get lost or appear twice.

But suppose you may only push rows sideways and columns up and down, each by a whole number of squares. Then no square can get lost.

:::piece slides
:::

*Choose an angle and do the three slides one after the other.* The frame shows where the photograph should be at the end.

:::law Three slides
For every angle $\theta$ except half a turn, the turn by $\theta$ is a slide of the rows, then a slide of the columns, then a slide of the rows again:
$$\begin{aligned} & \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix} \\ & = \begin{pmatrix} 1 & -t \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ \sin\theta & 1 \end{pmatrix} \begin{pmatrix} 1 & -t \\ 0 & 1 \end{pmatrix} \end{aligned}$$
with $t = \tan\frac\theta2$.

*Proof.* Multiply. The lower left entry is $\sin\theta$. The two entries on the diagonal are $1 - t\sin\theta$. As $\sin\theta = 2\sin\frac\theta2\cos\frac\theta2$, this is $1 - 2\sin^2\frac\theta2 = \cos\theta$. The upper right entry is $-t(1 - t\sin\theta) - t = -t(1 + \cos\theta) = -2t\cos^2\frac\theta2 = -\sin\theta$. $\square$
:::

Alan Paeth described this in 1986 for the slow computers of the time, and programs still use it.

:::try others
Which other movements of the plane are made of three slides? Let $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ have the determinant $1$, over any field, and let $c \neq 0$. Write it as
$$\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix} \begin{pmatrix} 1 & y \\ 0 & 1 \end{pmatrix} .$$
What does one do if $c = 0$?
+++ A hint
Multiply the three, and compare the entries $a$ and $d$ first.
+++ Ours
The product is $\begin{pmatrix} 1 + xc & (1 + xc)y + x \\ c & 1 + cy \end{pmatrix}$. So $x = \frac{a - 1}c$ and $y = \frac{d - 1}c$. The last entry then fits by itself: it is $ay + x = \frac{a(d-1) + a - 1}c = \frac{ad - 1}c = b$, since $ad - bc = 1$.

If $c = 0$, then $a$ and $d$ are not $0$. Do one more slide first, for example add the first row to the second. Then there is $a \neq 0$ in the place of $c$, three slides are enough for the new matrix, and altogether it takes four.
:::

:::try half
Show that three slides are not enough for half a turn.
+++ Ours
Half a turn is $\begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$. If rows, columns, rows are slid in this order, the lower left entry of the product is the number $c$ of the middle slide, as we have just seen. It would have to be $0$, so the middle slide does nothing, and the other two together are one slide of the rows. This is not half a turn. For columns, rows, columns look at the upper right entry in the same way. And two slides of the same kind next to each other are one. So it takes four.
:::

In the same way slides reach, in every dimension, [every movement with the determinant $1$](A:grp.linear.transvections-generate). A slide does not change the area, or the volume, and it does not turn a left hand into a right one. So more than this cannot be reached. The proof goes by clearing away one row and one column after the other.

:::read R:dev.grp.linear.slides.turned-square | What can be done with slides alone?
There the proof is given for all dimensions, and one finds out what a slide is when nobody has chosen a basis.
:::

## A witness with one number

Now to our question. Suppose a witness has watched a movement, and is allowed to tell you *one number* $N(g)$, not $0$. The witness is honest and follows a fixed method. If two movements are done one after the other, the numbers are multiplied:
$$N(gh) = N(g)\,N(h) .$$
What can the number tell you? The determinant is such a number, and so is its square. Are there methods that see something else?

:::try witness
What does a witness say about a slide? Let $E(c) = \begin{pmatrix} 1 & c \\ 0 & 1 \end{pmatrix}$ over the real numbers, and $D = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$. Calculate $D\,E(c)\,D^{-1}$, and find $N(E(c))$.
+++ A hint
$N(DED^{-1}) = N(D)\,N(E)\,N(D)^{-1}$, and numbers may be multiplied in any order.
+++ Ours
$D\,E(c)\,D^{-1} = E(2c) = E(c)\,E(c)$. The witness gives the number $N(E(c))$ on the left side, since $N(D)$ and $N(D)^{-1}$ cancel each other. On the right side the number is $N(E(c))^2$. A number that is not $0$ and equals its square is $1$. So $N(E(c)) = 1$ for every $c$: *no witness sees a slide.*
:::

:::law One number
Let $N$ give each invertible real matrix with $n$ rows a number that is not $0$, such that $N(gh) = N(g)N(h)$. Then $N(g)$ depends only on the determinant of $g$.

*Proof.* For $n = 1$ there is nothing to show. For $n \ge 2$ the calculation of the last task works for every slide, with a $2$ in the right place of a diagonal matrix. So $N$ is $1$ on all slides, and on everything that is made of slides, that is, on all matrices with the determinant $1$. Let $g$ and $h$ have the same determinant. Then $gh^{-1}$ has the determinant $1$, so $N(gh^{-1}) = 1$ and $N(g) = N(h)$. $\square$
:::

This is a strange kind of praise for the determinant. *It is all that one number can know*, if the number is to respect the doing of one thing after another. And it is very little: all turns, all slides and the identity look the same to it.

:::try exception
Over the field with two elements there are six invertible matrices with two rows, and all have the determinant $1$. Find a witness who does not say $1$ to all of them. Why does the proof fail?
+++ A hint
The plane has three arrows other than $0$. What do the six matrices do to them?
+++ Ours
The six matrices make all six rearrangements of the three arrows. Let $N(g)$ be $1$ if the rearrangement is even, and $-1$ if it is odd. This respects products. The slide $E(1)$ exchanges two arrows, so its number is $-1$.

The proof needed a matrix $D$ with a number other than $0$ and $1$ on the diagonal. Here there is none. (By [a complete list](A:grp.invertible.abelian-image) this is the only case in which an honest witness who answers in any numbers with commuting products can see more than the determinant.)
:::

# Five numbers
@ Can numbers tell whether two movements are the same?

One number is too little. So let there be several, and give up the demand that products go to products. One thing they should still do: they must not depend on the names. If one person writes the movement as $g$ and another as $PgP^{-1}$, both should get the same numbers.

For one movement of the plane this is a known story. The determinant does not depend on the names, because it respects products. Nor does the trace, the sum of the numbers on the diagonal. For in $\operatorname{tr}XY$ and in $\operatorname{tr}YX$ the same products $x_{ij}y_{ji}$ are added. So $\operatorname{tr}XY = \operatorname{tr}YX$, and $\operatorname{tr}(Pg)P^{-1} = \operatorname{tr}P^{-1}(Pg) = \operatorname{tr}g$. And if a matrix with two rows is not a multiple of the identity, [these two numbers tell everything](R:dev.grp.linear.normal-form.moved-off-its-line): two such matrices with the same two numbers are the same movement in two bases.

Now take *two* movements $A$ and $B$ at once. Another person has $A'$ and $B'$. Is there *one* change of names that carries $A$ to $A'$ and also $B$ to $B'$?

:::piece pair
:::

*Three rooms, in each a pair of matrices.* Two of the rooms hold the same pair under different names, and the third does not. Build words from $A$ and $B$. The piece multiplies them out in each room and shows the trace, which does not depend on names. Which word gives the third room away?

The numbers of $A$ alone and of $B$ alone are not enough, as you have seen. They do not say how the two movements stand to each other. But as soon as $AB$ is asked, nothing seems to escape.

## A table of four

Let $A$ and $B$ be any two matrices with two rows, over any field. Write
$$t = \operatorname{tr}A, \quad d = \det A, \quad s = \operatorname{tr}B, \quad e = \det B, \quad m = \operatorname{tr}AB .$$
We know that $A^2 = tA - d$ and $B^2 = sB - e$. (A number alone stands for that multiple of the identity.)

:::try swap
Express $BA$ by $1$, $A$, $B$ and $AB$, using only the five numbers.
+++ A hint
Apply the same rule to $A + B$. What is its trace? What is its determinant?
+++ Another hint
For two rows $\det(A + B) = \det A + \det B + \operatorname{tr}A\operatorname{tr}B - \operatorname{tr}AB$. Check it.
+++ Ours
For $A = \begin{pmatrix} a_1 & a_2 \\ a_3 & a_4 \end{pmatrix}$ and $B = \begin{pmatrix} b_1 & b_2 \\ b_3 & b_4 \end{pmatrix}$ the mixed terms of $\det(A+B)$ are $a_1b_4 + a_4b_1 - a_2b_3 - a_3b_2$. And $ts - m = (a_1 + a_4)(b_1 + b_4) - (a_1b_1 + a_2b_3 + a_3b_2 + a_4b_4)$ is the same. So $\det(A + B) = d + e + ts - m$, and
$$(A + B)^2 = (t + s)(A + B) - d - e - ts + m .$$
Multiply out on the left, and take away $A^2 = tA - d$ and $B^2 = sB - e$. What remains is
$$AB + BA = sA + tB + m - ts .$$
So $BA = -AB + sA + tB + m - ts$.
:::

This little equation does a great deal of work. In any word made of $A$ and $B$ one can move all $A$ to the left, at the price of shorter words. Where two $A$ or two $B$ stand together, one uses $A^2 = tA - d$ or $B^2 = sB - e$. At the end nothing is left but $1$, $A$, $B$ and $AB$.

:::law Every word
Let $A$ and $B$ be matrices with two rows over a field. Every product of any length made of $A$ and $B$ is a combination of $1, A, B, AB$, and the numbers in front are calculated from the five numbers $t, d, s, e, m$ alone. So the trace of every word is known from these five.
:::

:::try word
Calculate the trace of $ABAB$ and the trace of $A^2B^2$ from the five numbers. When are they equal?
+++ Ours
The matrix $AB$ has the trace $m$ and the determinant $de$. So $(AB)^2 = m\,AB - de$, and its trace is $m^2 - 2de$, because the identity has the trace $2$.

$A^2B^2 = (tA - d)(sB - e) = ts\,AB - te\,A - ds\,B + de$. Its trace is $tsm - t^2e - ds^2 + 2de$.

The difference $\operatorname{tr}A^2B^2 - \operatorname{tr}ABAB$ is
$$\Delta = 4de - t^2e - s^2d - m^2 + tsm .$$
So they are equal exactly if $\Delta = 0$. This number will be needed at once.
:::

Look at $C = AB - BA$, which measures how much the order matters. Its trace is $0$, so $C^2 = -\det C$. And its determinant can be calculated from the table: it is $\Delta$.

:::try delta
Prove that $\det(AB - BA) = \Delta$.
+++ A hint
As the trace of $C$ is $0$, we have $C^2 = -\det C$, and so $\operatorname{tr}C^2 = -2\det C$. If one may divide by $2$, it is enough to know $\operatorname{tr}C^2$.
+++ Another hint
What if $1 + 1 = 0$? The claim is an equation between two polynomials with whole coefficients in the eight entries. Where must one check it?
+++ Ours
$C^2 = ABAB - AB\,BA - BA\,AB + BABA$. The traces of $ABAB$ and $BABA$ are equal, for the trace does not change if one moves the first factor to the end. For the same reason $AB^2A$ and $BA^2B$ both have the trace of $A^2B^2$. So $\operatorname{tr}C^2 = 2\operatorname{tr}ABAB - 2\operatorname{tr}A^2B^2 = -2\Delta$. On the other side it is $-2\det C$. So $\det C = \Delta$ for real numbers.

Both sides are polynomials with whole coefficients in the eight entries. They agree for all real values, so they are the same polynomial. Then they agree over every field.
:::

## The pair is caught

:::law Five numbers
Let $A, B$ and $A', B'$ be two pairs of matrices with two rows over a field $F$. Suppose that the five numbers are the same for both pairs, and that $\Delta \neq 0$. Then there is an invertible matrix $P$ over $F$ with
$$A' = PAP^{-1} \quad\text{and}\quad B' = PBP^{-1} ,$$
and $P$ is unique up to a factor.

*Proof.* First, $1, A, B, AB$ is a basis of the space of all matrices with two rows. That space has dimension four, so it is enough that they are independent. Let $x + yA + zB + wAB = 0$. Multiply this once by $A$ from the left and once from the right, and take the difference. The first two terms disappear, and
$$zC + wAC = (z + wA)\,C = 0 .$$
As $\det C = \Delta \neq 0$, we may cancel $C$. So $z + wA = 0$. But $A$ is no multiple of the identity, or $C$ would be $0$. So $w = 0$ and $z = 0$. Then $x + yA = 0$, and for the same reason $y = 0$ and $x = 0$.

The same holds for $1, A', B', A'B'$, since $\Delta$ is the same number. Now let $\varphi$ send $x + yA + zB + wAB$ to $x + yA' + zB' + wA'B'$. It reaches every matrix once and respects sums and multiples. And it respects products, because the products of $1, A, B, AB$ among each other are calculated by a table in which only the five numbers occur, and the table is the same for both pairs.

So $\varphi$ *renames all the matrices with two rows, and respects how they calculate*. We know what such a renaming is: there is a $P$ with $\varphi(g) = PgP^{-1}$ for all $g$. In particular $A' = \varphi(A) = PAP^{-1}$ and $B' = PBP^{-1}$. Two such matrices $P$ give the same renaming on $1, A, B, AB$, so on everything, and then they differ by a factor. $\square$
:::

Here the table without a space has come back, and it does the whole work. Nobody had to look for $P$. It had to exist.

A pair of real matrices with two rows has eight entries, and the change of names takes three away, four minus the factor that nobody sees. Eight minus three is five. The freedom without the names, once again.

And if $\Delta = 0$? Then, unless $AB = BA$, there is a line that both movements keep.

:::try common
Let $C = AB - BA$ be different from $0$, but $\Delta = 0$. Show that there is exactly one line that $C$ sends to $0$, and that both $A$ and $B$ carry this line into itself.
+++ A hint
Use the equation for $AB + BA$ with $C$ in place of $B$. What is $\operatorname{tr}C$? What is $\operatorname{tr}AC$?
+++ Ours
$C \neq 0$ and $\det C = 0$, so the arrows that $C$ sends to $0$ are exactly one line.

The equation $AB + BA = sA + tB + m - ts$ holds for any two matrices. With $C$ in place of $B$ we need $\operatorname{tr}C = 0$ and $\operatorname{tr}AC = \operatorname{tr}A^2B - \operatorname{tr}ABA = 0$. So
$$AC + CA = tC .$$
Let $Cv = 0$. Then $C(Av) = t\,Cv - A\,Cv = 0$. So $Av$ is on the same line. In the same way $BC + CB = sC$, because $\operatorname{tr}BC = \operatorname{tr}BAB - \operatorname{tr}B^2A = 0$, and $Bv$ is on the line as well.
:::

If $\Delta = 0$, the numbers are not enough. Take $A = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$, and for $B$ one after the other
$$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \quad \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \quad \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} .$$
The five numbers are the same all three times. But the first pair keeps only the line on which $A$ does nothing, the second only the line on which $A$ doubles, and the third keeps both. So no two of the three pairs are the same.

That such numbers know the trace of every word is a theorem of Henri Vogt and Robert Fricke, from the end of the nineteenth century.

## Where the numbers stop

Three movements $A, B, C$ of the plane can be asked for the traces and determinants of each and for the traces of $AB$, $BC$ and $CA$. That makes nine numbers. Is it enough?

:::try triple
Let $E_{ij}$ be the matrix with a $1$ in row $i$ and column $j$ and zeros elsewhere. Compare the triple $E_{11}, E_{12}, E_{21}$ with the triple $E_{11}, E_{21}, E_{12}$. Show that the nine numbers agree, and that there is no change of names from one triple to the other. Then show that for any three matrices the *sum* $\operatorname{tr}ABC + \operatorname{tr}ACB$ is known from the nine numbers.
+++ A hint
For the first part calculate $\operatorname{tr}ABC$ for both triples.
+++ Another hint
For the second part multiply the equation for $BC + CB$ by $A$.
+++ Ours
In both triples the traces are $1, 0, 0$ and the determinants are $0$. The products of the first with the second and of the first with the third have the trace $0$, and the product of the second with the third is $E_{11}$ or $E_{22}$, with the trace $1$. So the nine numbers agree. But $E_{11}E_{12}E_{21} = E_{11}$ has the trace $1$, and $E_{11}E_{21}E_{12} = 0$. A change of names would not change this trace.

For the second part $BC + CB = \operatorname{tr}C \cdot B + \operatorname{tr}B \cdot C + \operatorname{tr}BC - \operatorname{tr}B\operatorname{tr}C$. Multiply by $A$ from the left and take the trace:
$$\begin{aligned} & \operatorname{tr}ABC + \operatorname{tr}ACB \\ & = \operatorname{tr}C\operatorname{tr}AB + \operatorname{tr}B\operatorname{tr}AC \\ & \quad + \operatorname{tr}A\,(\operatorname{tr}BC - \operatorname{tr}B\operatorname{tr}C) . \end{aligned}$$
:::

The two triples are mirror images, in the sense that rows and columns are exchanged. The nine numbers cannot tell a triple from its mirror image. This is like the two gloves of a pair, for which all lengths and angles agree.

And in larger spaces? For two real or complex matrices with three rows one needs eleven numbers to calculate the traces of all words, and for four rows thirty-two. Beyond that the lists soon become unmanageable. And even all of them together cannot see everything. They cannot tell a slide from the identity.

So one road ends here. There is another one, the road of the chosen basis, on which one looks for a normal form as one does for a single movement. For pairs it ends as well. People call the problem of the pairs *wild*: whoever could sort all pairs of large matrices up to names could also sort all triples, all quadruples, and in fact all representations of any finite list of rules. Nobody expects a readable list.

For two *given* pairs one can still decide it. The equations $PA = A'P$ and $PB = B'P$ are linear in the entries of $P$, and among their solutions one looks for one that can be undone. What is missing is the catalogue.

# Your turn
@ How much do you need to see?

## Four problems

:::try onequestion
**One question.** Somebody has thought of a matrix with $n$ rows and columns. Its entries are whole numbers, none of them negative. You may name an arrow $v$ with whole coordinates and are told $gv$. Then you may ask a second time. Find the whole matrix with these two questions, for any $n$. How is this possible, if $n$ arrows are needed?
+++ A hint
If you knew that all entries lie between $0$ and $9$, one question would be enough. Which one?
+++ Another hint
The first question should tell you how large the entries can be.
+++ Ours
Ask first for $v = (1, 1, \dots, 1)$. The answer is the list of the sums of the rows. Let $b$ be a whole number larger than all these sums. As no entry is negative, every entry is less than $b$.

Now ask for $v = (1, b, b^2, \dots, b^{n-1})$. The coordinate $i$ of the answer is
$$g_{i1} + g_{i2}\,b + g_{i3}\,b^2 + \dots + g_{in}\,b^{n-1} .$$
These are the digits of a number written in the base $b$, and there is only one way to write it. So one reads off the whole row.

That $n$ arrows are needed is true for movements about which one knows nothing. For any fixed arrow $v$ there are other real matrices with the same $gv$, if $n \ge 2$. Here one knew something beforehand, namely that only whole numbers occur, and this knowledge does the rest. (The first question was needed only to fix $b$.)
:::

:::try stay
**How many cards stay?** A renaming of the $81$ cards respects sets and is not the identity. Show that at least $54$ cards get a new name. Can it be exactly $54$?
+++ A hint
If two cards keep their names, what about the third card of their set?
+++ Ours
If $x$ and $y$ keep their names, so does the third card of their set. So the cards that stay are a closed collection, and closed collections have $0, 1, 3, 9, 27$ or $81$ cards. This follows from the coordinates: if there is a card that stays, call it $0$, and then the cards that stay are the arrows with $gx = x$. They are a part of a certain dimension, and a part of dimension $k$ has $3^k$ arrows. If all $81$ stay, it is the identity. So at most $27$ stay, and at least $54$ change.

It can be exactly $54$. Exchange two of the three colours on all cards. This respects sets, and the $27$ cards of the third colour stay.
:::

:::try squares
**Six checks prove it for ever.** The numbers $0, 1, 1, 2, 3, 5, 8, 13, \dots$ begin with $0$ and $1$, and each further one is the sum of the two before it. Their squares are $0, 1, 1, 4, 9, 25, 64, \dots$ Show that the squares satisfy
$$b_{k+3} = 2b_{k+2} + 2b_{k+1} - b_k \quad \text{for all } k ,$$
by checking *six* numbers and nothing more.
+++ A hint
The squares can be seen through a keyhole. How many hidden numbers does the machine need?
+++ Another hint
If a machine moves $(x, y)$ to $(y, x + y)$, how do $x^2$, $xy$ and $y^2$ change?
+++ Ours
The machine for the numbers themselves replaces $(x, y)$ by $(y, x + y)$ and shows $x$. Then $x^2, xy, y^2$ are replaced by
$$y^2, \quad xy + y^2, \quad x^2 + 2xy + y^2 ,$$
and these are combinations of $x^2, xy, y^2$ with fixed numbers in front. So a machine with *three* hidden numbers shows the squares.

A second machine with three hidden numbers starts with $0, 1, 1$ and follows the rule $b_{k+3} = 2b_{k+2} + 2b_{k+1} - b_k$. By the law it is enough to compare the first $2 \cdot 3 = 6$ numbers. The rule gives $2 + 2 - 0 = 4$, then $8 + 2 - 1 = 9$, then $18 + 8 - 1 = 25$. So both show $0, 1, 1, 4, 9, 25$, and they agree for ever.
:::

:::try mirror
**What did you know before?** Somebody has reflected space in a plane through $0$, and you know this, but not which plane. How many arrows must you ask for? Answer it also for the plane, where one reflects in a line, and for dimension $n$, where one reflects in a part of dimension $n - 1$.
+++ A hint
Let $u$ be an arrow at a right angle to the mirror. How do $v$ and its image differ?
+++ Another hint
If you are unlucky, the arrow that you ask for lies in the mirror. What do you know then?
+++ Ours
A reflection changes an arrow only by a multiple of $u$. So if $v$ goes to $v' \neq v$, then $v - v'$ is a multiple of $u$, and the mirror is known: it consists of all arrows at a right angle to $v - v'$. *One arrow is enough, if it moves.*

If $v \neq 0$ stays, it lies in the mirror. In the plane the mirror is a line, and so one knows it as well. There one arrow other than $0$ is always enough.

In space a $v \neq 0$ that stays leaves all planes through $v$ possible. Then ask for a second arrow that is no multiple of $v$. If it moves, the mirror is known. If it stays, the mirror contains both arrows, and it is known too. So two are always enough, and one question that always succeeds does not exist.

In dimension $n$, ask for $n - 1$ arrows of which none follows from the others. As soon as one moves, all is known. If all stay, they span the mirror. With $n - 2$ questions it can go wrong: whatever one asks, there are two different mirrors that contain all $n - 2$ arrows.
:::

## Still open

Take the matrices with ones on the diagonal and zeros below it, over a field with $q$ elements. They are the movements that one gets from slides of one row to a higher one. Sort them by names, where the changes of names are taken from the same group. How many kinds are there? For $n = 2$ there are $q$ kinds, for $n = 3$ there are $q^2 + q - 1$. Graham Higman asked in 1960 whether for every $n$ the number is given by one polynomial in $q$. Igor Pak and Andrew Soffer checked it in 2015 for all $n$ up to $16$. They also give reasons to believe that it is *false* for some much larger $n$. Nobody knows.

And how many things may one prescribe? Which groups send any two different things to any two, by exactly one movement? For finitely many things Hans Zassenhaus sorted them all in 1936. For infinitely many one knows since 2014 that there are wild ones, and one is still far from a list.

:::answer 3
**How much must one see of a movement to know all of it?** Answer for the last time. How much, seen in which way, and what can never be seen?
:::

:::ours
**Our answer.** As much as it has freedom, and the freedom can be measured. A linear movement in dimension $n$ is known from $n$ arrows of which none follows from the others. The new arrows must have the same property, and nothing else about these $n$ answers is settled beforehand. A turn is known from two directions, and one of the four numbers seen was known already. For $81$ cards that keep their sets five answers are enough. If one can count the lists of answers, one has counted the movements.

One need not even choose well. Over the numbers $0$ and $1$, random arrows are as good as chosen ones, except for fewer than two on the average. One need not see different arrows either. A film of a single one is often enough. And one need not see arrows at all: if a machine has $n$ hidden numbers, $2n$ glances through a keyhole tell all that will ever be seen there.

What can never be seen is always of the same kind. Behind the glass it is a common factor. In a table, or through a keyhole, it is the names of the arrows, the $P$ in $PgP^{-1}$. So the best that one can hope for are numbers that do not depend on names. For one movement of the plane two are enough, unless it is a multiple of the identity. For two movements with $\Delta \neq 0$ five are enough, because they already know how all matrices calculate with each other, and whoever knows this knows the space. One single number that respects products sees only the determinant of a real matrix.

And it ends. If one asks for pairs in large spaces, neither lists of numbers nor chosen bases give a catalogue that anybody could read.
:::

:::found
- Two stars that are neither the same nor opposite tell a turn, and their angle tells which stars they are
- Five cards tell what happens to eighty-one, and there are $1\,965\,150\,720$ ways
- What is known of movements that carry any four or more things to any others in exactly one way: all rearrangements, the even ones, and two famous groups
- Random arrows of zeros and ones need on the average fewer than two more than the best plan, however large the space
- Every renaming of the matrices that respects their calculation is a change of basis
- After $2n$ glances at a machine with $n$ hidden numbers, all that it will ever show is known
- Every turn except half a turn is three slides, and one number that respects products sees only the determinant of a real matrix
- A pair of movements of the plane is caught by five numbers, if no line is kept by both and $AB \neq BA$
:::
