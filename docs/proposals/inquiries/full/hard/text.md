title: All in one row
question: What separates easy problems from hard ones?
design: hard
needs: what a power and an exponential function are; proof by contradiction; simple chances; how a program works step by step
colour: #8a1c5b
form: chapters

# All in one row
@ Which of two games would you play against time?

Here is a box of dominoes. Lay all of them in one row, so that touching halves show the same number. A domino may be turned.

:::piece dominoes
:::

*Press a domino to lay it at an end of the row.* Then try the second box and the third.

And here is a party. The guests shall stand in one row for a photograph, all of them, and neighbours must know each other. A line between two of them says that they do.

:::piece guests
:::

*Press one guest after the other.* Try all three parties.

It is the same game, one would say. There are some things, and one wants all of them in one row so that neighbours fit. But let somebody bring a box with a thousand dominoes, and a party with a thousand guests. You may choose which of the two you would like to do before the evening. Before you read on, choose.

:::try twoboxes
The usual box has $28$ dominoes, one for each pair of numbers from $0$ to $6$, doubles included. A larger one has $55$, for the numbers from $0$ to $9$. For which of the two can all dominoes lie in one row?
+++ A hint
How often does the number $3$ occur in the box? Inside a row it always occurs next to another $3$.
+++ Ours
Where two dominoes touch, the same number stands twice. So if one goes through a row, each number occurs an even number of times, except perhaps for the two halves at the ends. So *at most two numbers can occur an odd number of times*.

In the box with $28$ dominoes each number occurs $8$ times, twice on its double and once with each of the six others. Nothing forbids a row, and in fact there is one. In the box with $55$ each of the ten numbers occurs $11$ times. So ten numbers occur an odd number of times, and no row holds all of them. Nobody has to try.
:::

That was quick, and it was a "no". For the "yes" we still owe something. If at most two numbers occur an odd number of times, is there always a row? Not if the box falls into two parts that have no number in common, as the third box above does. Say that a box *hangs together* if one can get from every domino to every other one by a chain of dominoes in which each has a number in common with the next.

:::try lay
A box hangs together, and at most two numbers occur an odd number of times. Show that there is a row, and give a method that finds it without ever trying in vain.
+++ A hint
Begin with a number that occurs an odd number of times, if there is one. Lay on and on, whatever fits. Where can you get stuck?
+++ Another hint
If some dominoes are left over, begin a second row with them, at a number that stands in the first row. Where does this one end?
+++ Ours
*The first row.* The number of halves is even, so two numbers occur an odd number of times, or none does. If there are two, begin with one of them, otherwise with any number. Lay on to the right whatever fits, until nothing fits.

Where can that happen? At a number $x$ of which all halves are already in the row. If $x$ is not the number with which we began, these halves stand in touching pairs, and there is one more at the end. So $x$ is an odd number, the other of the two. If $x$ is the number with which we began, the row is closed like a ring, and in it every number occurs an even number of times. So this happens only if $x$ is not odd, that is, if there are no odd numbers.

*The rest.* So in both cases exactly those numbers are odd in the row that are odd in the box. Hence among the dominoes that are left over *each* number occurs an even number of times. If any are left, one of them has a number $y$ that stands in the row, since the box hangs together. Begin with $y$ and lay as before, with the dominoes that are left. This gives a ring from $y$ to $y$. Open the row at a place where it shows $y$, and put the ring in.

So it goes on until nothing is left. *No domino that has been laid is ever taken back.*
:::

:::law The row of dominoes
A box of dominoes, not empty, can be laid in one row, with touching halves equal, exactly if it hangs together and at most two numbers occur an odd number of times.
:::

Leonhard Euler asked such a question in 1736, about a walk over the seven bridges of Königsberg. The dominoes are the bridges. That the condition is sufficient was proved in a paper by Carl Hierholzer, which was printed after his death, in 1873.

Now the guests. The second party above has ten guests, and one can go on trying for a long time.

:::try sixfour
In the second party nobody will find a row. Why?
+++ A hint
Can one divide the guests into two groups so that nobody knows anybody in their own group?
+++ Ours
Four of the guests know only people among the other six, and these six know only people among the four. So in a row the two groups would alternate. Between any two of the six there would stand one of the four. But six people in a row have five gaps between them, and there are only four to fill them.
:::

A fine reason. But it is a reason for this party. If we divide the guests into groups and count, we may find an obstacle, or we may find none and still there is no row. For dominoes a single count decides every box in the world. *For guests nobody knows anything of the kind.*

## The same thing, asked twice

:::try trap
"A domino is a guest," says somebody, "and two dominoes know each other if they have a number in common. So whoever can put guests in a row can put dominoes in a row." Find three dominoes that show that this is wrong.
+++ A hint
Three guests may know each other for one and the same reason.
+++ Ours
Take the dominoes $1|2$, $1|3$ and $1|4$. Each two have a number in common, so as guests they can stand in any order. But the number $1$ occurs three times, and $2$, $3$ and $4$ once each. These are four odd numbers. A domino with $1$ and $3$ has only one half with a $1$, and it cannot touch both neighbours with it.
:::

With pieces that may not be turned the sentence becomes true, and then something remarkable happens. A word has been cut into all its groups of three letters that follow each other, and the groups have been shuffled:

$$\text{IPP} \quad \text{ISS} \quad \text{ISS} \quad \text{MIS} \quad \text{PPI} \quad \text{SIP} \quad \text{SIS} \quad \text{SSI} \quad \text{SSI}$$

:::try shred
Find the word. Then describe the task in two ways: with groups as *guests*, and with groups as *dominoes*. Which description would you give to a machine if the word had a million letters?
+++ A hint
After $\text{MIS}$ there must come a group that begins with $\text{IS}$.
+++ Another hint
Write $\text{MIS}$ as a domino that leads from $\text{MI}$ to $\text{IS}$.
+++ Ours
The word is MISSISSIPPI.

*As guests:* each group is a guest, and a guest may stand to the left of another if the last two letters of the one are the first two of the other. All guests must stand in one row.

*As dominoes:* each group is a domino that may not be turned, with its first two letters on the left half and its last two on the right half. All dominoes must lie in one row. The method from above works for these too. Now each pair of letters must occur on the left as often as on the right, except for the two pairs at the ends of the row. And one lays on and puts in rings, without taking anything back.

Both descriptions are right, and they ask for the same thing. But for the second one there is a method that finishes a million letters in a moment.
:::

This is no invented game. A long thread of DNA cannot be read in one piece. One reads very many short pieces that overlap, and has to put them together. For a long time one saw the pieces as guests. In 2001 Pavel Pevzner, Haixu Tang and Michael Waterman proposed to cut them up further and to see them as dominoes.

So whether a task is easy cannot always be seen from the task. Perhaps somebody comes tomorrow and sees dominoes in the party, too.

:::read R:dev.comb.graphs.eulerian.every-line-once | When can one walk along every line exactly once?
Dominoes drawn as lines, with the house that one draws without lifting the pencil.
:::

:::answer 0
Dominoes and guests: one game is easy, and the other one seems to be hard. **What separates easy problems from hard ones?** Write down what you believe now, even if it is only a feeling.
:::

# Too many rows
@ How long is long?

One can do the guests without any idea. There are finitely many orders. Go through all of them.

Twenty guests can stand in $20 \cdot 19 \cdots 2 \cdot 1$ orders, and that is about $2.4 \cdot 10^{18}$. A machine that looks at a thousand million orders in each second needs $77$ years.

:::try faster
Next year there are machines that are a thousand times as fast. For how many guests can one now go through all orders in $77$ years? Another task needs $n^2$ steps for $n$ things. How much larger may $n$ be with the new machine?
+++ Ours
With a thousand times as many orders one gets from $20$ guests to $22$, for $21 \cdot 22 = 462$, and with $23$ guests it would be $462 \cdot 23 = 10\,626$ times as many. *Two more guests.*

If the task needs $n^2$ steps, $n$ may be larger by the factor $\sqrt{1000}$, which is about $31.6$. Instead of a thousand things there may be thirty thousand.
:::

So the number of steps for one size does not say much. What counts is how it *grows*. If it grows like $n$, $n^2$ or $n^3$, every better machine opens up a new world. If it doubles or worse with each new guest, a better machine gives a few guests more, and that is all.

:::law What we call fast
A method is *fast* if there are numbers $C$ and $k$ so that it needs at most $C\,n^k$ steps for every task whose description has $n$ signs, $n \ge 1$. A problem is *easy* if there is a fast method that answers it.
:::

That is an agreement, and one may quarrel with it. A method with $n^{100}$ steps is of no use to anybody. But the agreement has a great advantage: if one fast method calls another one, the whole is fast again, since a power of a power is a power. And what is a step? Let us imagine somebody with a pencil and a long strip of squared paper. They look at one square at a time and keep one of finitely many things in mind. In a step they write a sign, go one square to the left or right or stay, and change what they have in mind. *On trust:* whatever our computers do can be done like this, and the number of steps then grows at most to a fixed power of what it was.

The method for dominoes is fast. For the guests, going through all orders is not.

:::try remember
But one can do better than to go through all orders. Suppose that you know for each group of guests, and for each guest $x$ in it, whether this group can stand in a row *with $x$ at the right end*. How do you get from the small groups to the large ones? How many entries does your table have for twenty guests?
+++ A hint
If the group stands in a row with $x$ at the end, who stands before $x$, and what do the others form?
+++ Ours
A single guest can stand alone. A larger group can stand in a row with $x$ at the end exactly if there is somebody $y$ in it who knows $x$, so that the group *without* $x$ can stand in a row with $y$ at the end. So one goes through the groups by size and looks up what one has noted. At the end one looks at the group of all.

There are $2^{20}$ groups and at most twenty guests in each, so at most $21$ million entries, and for each one looks at most at twenty others. A machine that does a thousand million such looks in a second needs less than half a second, and not $77$ years.
:::

Richard Bellman, and independently Michael Held and Richard Karp, published this in 1962. Notice what has been saved. The order in which the group stands does not matter for what comes later. One only needs to remember *who* is in it and who is last. Much of the art of quick calculation is of this kind: *forget what makes no difference.*

And yet the number of groups doubles with each guest. With sixty guests the table has more than $10^{19}$ entries. It is a good method, and it is not fast.

## Found and checked

There is one thing about the guests that is easy. If somebody says "here is a row", one goes along it and looks. That takes a moment, even with a thousand guests.

:::law What we call quickly checked
A question is *quickly checked* if there is a fast test, and a bound $C\,n^k$, such that for every task with $n$ signs:

- if the answer is yes, there is a *solution*, a text with at most $C\,n^k$ signs, that the test accepts,
- if the answer is no, the test accepts nothing.
:::

Can these guests stand in a row? The solution is the row. Is this number a product of two smaller ones? The solution is a factor. Every easy question belongs here as well, since the test can find the answer by itself and need not look at the solution. The easy problems are called P for short, and the quickly checked ones NP. Whether they are the same is what the rest of the world means when it asks whether "P is equal to NP".

Look at the two halves of the definition. They are not alike. For a "yes" there is something to show. If somebody says that a thousand guests can *not* stand in a row, what should they show us? For dominoes they would show four odd numbers. For guests nobody knows.

:::try yesno
A machine tells you at once, for each party, *whether* the guests can stand in a row. It says yes or no, and not a word more. How do you find a row with it?
+++ A hint
You may tell it lies about who knows whom.
+++ Another hint
Take away an acquaintance and ask again.
+++ Ours
Ask first whether there is a row at all. If so, go through the lines one after the other. For each ask whether there is still a row *without* it. If yes, strike it out for good. If no, keep it.

At the end there is a row, for the answer was yes each time that something was struck out. And every line that has been kept is needed. When it was tested, there was no row without it, and since then only more lines have gone. So nothing is left but the lines of one row.

A party with $n$ guests has at most $\frac{n(n-1)}2$ lines. So this many questions are enough, and one more.
:::

:::law To know is to find
If there is a fast method that says whether the guests can stand in a row, then there is also a fast method that finds a row whenever there is one.
:::

So the difficulty is not that the row is long and hard to write down. It is already in the single word "yes".

# Two wishes, three wishes
@ Where does one begin to regret?

You give another party. This time your friends have sent cards. On each card stand two wishes, such as "I would like Anna to come" or "I would like Ben to stay away". A friend is content if *at least one* of the two wishes comes true. Whom do you invite?

:::piece party
:::

*Press a guest to decide about them.* The first press invites, the second one lets them stay at home, and the third takes the decision back. What then *has* to follow is done for you. Try the cards with two wishes until all are content, and then those with three.

:::try follow
A card says "A comes, or B stays away". You decide that A stays away. What must you do now? And what if you decide that A comes? Write each card with two wishes as two sentences with "if".
+++ Ours
If A stays away, the first wish has failed, so the second must come true: B stays away. If A comes, the friend is content, and nothing follows for B.

The card says: *if A stays away, then B stays away,* and *if B comes, then A comes*. Every card with two wishes is such a pair of arrows, from the failure of the one wish to the other.
:::

So decisions run on by themselves. One decision leads along the arrows to another one, and this one to further ones. In the end either nothing more follows, or somebody has to come and to stay away at the same time.

:::try noregret
All cards have two wishes. Decide about some guest, and follow the arrows until nothing more follows. Suppose that no contradiction appears. Show that *you never have to take this back*: if all friends could be made content at the beginning, they still can. Then describe a fast method.
+++ A hint
Look at a card of which one wish has failed. What has happened to the other one?
+++ Another hint
Which cards are not yet content? About whom do they speak?
+++ Ours
If a wish on a card has failed, the arrow has made the other one come true. So after the arrows have come to rest each card is either content or speaks *only of guests about whom nothing has been decided*. These remaining cards have been there from the beginning. So if there was an invitation that makes all cards content, then it also makes the remaining ones content, and we can use it for the undecided guests. The decided ones we leave as they are.

*The method:* take a guest who is still undecided, let them come, and follow the arrows. If a contradiction appears, take all of this back and let them stay away, and follow the arrows. If a contradiction appears again, there is no solution. Otherwise go on with the next undecided guest, and never come back to this one.

For $n$ guests there are at most $2n$ such walks along the arrows, and on each one looks at every card at most twice. That is fast.
:::

One may err for a moment, but the error shows at once. It is like with the dominoes: what has once been laid in the right way stays.

:::law Two wishes
For cards with at most two wishes there is a fast method that finds an invitation which makes all friends content, or says that there is none.
:::

There is even something to show for a "no". From "Anna comes" arrows lead to "Anna stays away", and from there arrows lead back to "Anna comes". Whoever sees this chain is convinced. (If the arrows lead from "Anna comes" to "Ben comes" and also to "Ben stays away", go the second way backwards. Every arrow has a partner that leads from the opposite of its head to the opposite of its tail. So one gets from "Ben comes" to "Anna stays away".)

And now a third wish on each card. If one of three wishes fails, two are left, and the card says: this one *or* that one. *The arrow has split.* Nothing follows. One decides, follows what little there is to follow, decides again, and ten decisions later a friend is unhappy with all three wishes. Which of the ten was wrong? In the piece you may have felt it.

Of course we can again go through all invitations. For $n$ guests there are $2^n$ of them. Nobody knows a fast method. But perhaps we have only not gone far enough, and four wishes are still worse than three?

:::try cut
Some cards have many wishes, four, or ten. Make from them cards with at most three wishes, so that all friends can be made content with the new cards exactly if they could be with the old ones.
+++ A hint
Cut the card into two. Something has to connect the halves. You may invent new guests.
+++ Another hint
For a card with the wishes $a, b, c, d$ invent a guest $x$, and put "$x$ comes" on the one half.
+++ Ours
Replace the card "$a$ or $b$ or $c$ or $d$" by the two cards
$$\text{“}a \text{ or } b \text{ or } x \text{ comes”} \quad\text{and}\quad \text{“}x \text{ stays away or } c \text{ or } d\text{”},$$
where $x$ is a new guest who stands on no other card.

If one of the four wishes comes true, we can satisfy both cards: if it is $a$ or $b$, let $x$ stay away, and otherwise let $x$ come. Conversely, let both new cards be content. If $x$ comes, the second card needs $c$ or $d$. If $x$ stays away, the first one needs $a$ or $b$. So one of the four has come true.

From a card with $k$ wishes one cuts off two in this way, and $k - 1$ remain. So after $k - 3$ cuts there are $k - 2$ cards with three wishes, and $k - 3$ new guests.
:::

*Three wishes are as hard as any number.* And with two the same cut does not work, for a half with $a$, $b$ and $x$ has three already. Between two and three something ends. For two the arrow leads on, for three it splits.

What we have done here is worth a name. We have solved nothing. We have *translated* one problem into another one, by a fast method, so that the answer stays the same. Whoever can do the second can now do the first.

:::answer 1
Dominoes that never have to be taken back. A table with too many groups. Arrows that lead on, and arrows that split. **What separates easy problems from hard ones?** Compare with what you wrote before.
:::

# The jigsaw
@ Can one puzzle contain all the others?

Here is a jigsaw of square tiles. They may not be turned, and neighbouring edges must show the same dots. There are as many copies of each tile as one likes.

:::piece jigsaw
:::

*Press the marks on the upper and the right rim.* The tiles then lay themselves. First play freely, and read the three numbers. Then choose a number that shall appear below, and look for a rim that leads to it.

Each tile does a small sum. A full dot is $1$, an empty one $0$. Two dots come from above, $s$ and $a$. Three come from the right, $c$, $b$ and $a'$. The tile forms $s + a \cdot b + c$. This is one of the numbers $0, 1, 2, 3$, so it has two binary digits. The last digit goes down, the other one to the left, and besides the tile passes on $b$ to the left and $a$ to the left, and $a'$ down.

:::try forced
How many different tiles are there? Show that after the upper and the right rim have been chosen, there is exactly one way to fill the frame. What do you read on the lower rim?
+++ A hint
Begin in the upper right corner.
+++ Ours
The five dots above and to the right can be chosen freely, and the others follow from them. So there are $2^5 = 32$ tiles, one for each choice.

In the upper right corner both edges are given, so the tile is determined. Then so is the one to its left, and so on through the first row. The lower edges of the first row are the upper edges of the second.

It is multiplication as one learns it in school, with binary digits. The number $a$ stands on the upper rim, and one digit of $b$ to the right of each row. Each row adds $a$ to the sum if its digit of $b$ is $1$, and the $a$ moves one place to the left from row to row. The dots $c$ are the carries. Below stands $a \cdot b$.
:::

From above to below everything is forced, tile after tile. That is *calculating*. Now turn it round. Prescribe the lower rim, and leave the digits of $a$ and $b$ above and to the right open.

:::try backwards
Only the lower edge of a tile is known. How many of the $32$ tiles fit? What has somebody found who fills the frame with $35$ on the lower rim? And what if the frame is large and there is a number with six hundred digits below?
+++ Ours
There are two dots on the lower edge, and all four cases occur equally often. For if one changes $c$, the last digit of the sum changes, and $a'$ can be chosen freely. So eight tiles fit, and nothing says which.

Whoever fills the frame with $35$ below has split $35$ into two factors, $5 \cdot 7$. With a larger frame one could split numbers with six hundred digits, if one could only fill it. Nobody knows a fast method for that. Yet to check a filled frame one only looks along the edges.
:::

The same box, the same frame, the same rule. Laid from the one side the jigsaw is a calculation, and from the other side it is a search.

:::law The jigsaw question
Given are a box of kinds of tiles with marked edges, a frame with a width and a height, and for each place on its rim a list of the marks that are allowed there. Can one fill the frame, with as many copies of each tile as one likes, so that neighbouring edges have the same mark and the rim is respected?
:::

## A tile for each step

Multiplication was only an example. Think of the person with the pencil and the strip of squared paper. Write the strip down as it is before the first step, below it as it is after the first step, and so on. This gives a large sheet, as wide as the strip and as high as the number of steps. In one of the squares of each row we also note that the pencil is here, and what the person has in mind.

From one row to the next almost nothing changes. *What stands in a square depends only on the square above and its two neighbours.* So one should be able to do it with tiles.

:::try tilesfor
The upper edge of a tile shall say what is in the square before the step, the lower edge what is in it after the step. Which tiles does one need so that each row of tiles does one step, correctly and in only one way?
+++ A hint
In most squares nothing happens. The interesting tiles are the one on which the pencil is, and the one to which it goes.
+++ Another hint
How does the neighbour learn that the pencil is coming? There are still the edges at the sides.
+++ Ours
- *Nothing happens:* for each sign $x$ a tile with $x$ above, $x$ below and empty sides.
- *The pencil is here:* for each sign $x$ and each state of mind $q$ one tile with $(x, q)$ above. The rules of the person say what is written, say $y$, what they then have in mind, say $r$, and where they go. If they stay, the lower edge is $(y, r)$. If they go to the right, the lower edge is $y$ and the right one carries the mark "$r$, to the right". If they go to the left, it is the same with the left edge and "$r$, to the left".
- *The pencil arrives:* for each sign $x$ and each $r$ a tile with $x$ above, $(x, r)$ below, and on its left edge "$r$, to the right". And one with "$r$, to the left" on its right edge.

If the upper edges of a row are given and the pencil is in one square, the tile there is fixed. If it sends a mark to the side, the neighbour must take it up, and there is only one tile for this. No other tile of the row can have a mark on its side, for such a mark needs a partner, and only the tile with the pencil sends one. (Two arriving tiles do not fit each other, because their marks have different directions.) So the row is determined, and its lower edges show the strip after the step.
:::

The number of kinds depends only on the rules that the person follows, and not on how long the strip is.

:::try holds
A question is quickly checked: there is a fast test for solutions. Show how one turns each task into a jigsaw that can be filled *exactly if there is a solution*.
+++ A hint
The person with the pencil carries out the test. On the strip stand the task and the solution. Which of the two do you not know?
+++ Another hint
The rim may allow several marks at one place.
+++ Ours
Take the rules by which the person carries out the test, and the tiles for them. The person begins in the first square of the strip and never goes to the left of it. When they have finished, they have "yes" or "no" in mind and stay where they are.

Let $T$ be a number of steps that is enough for this task and for each solution of the permitted length. The frame has $T$ rows and is wide enough for the task, the solution and $T$ steps to the right. On the upper rim we prescribe the task, sign by sign, with the pencil on the first square. In the squares for the solution *every sign is allowed, also the empty one*. Behind them all is empty. At the sides only empty edges are allowed. On the lower rim every mark is allowed, except one in which the person has something other than "yes" in mind.

If there is a solution, write it on the upper rim. The test runs through, row by row, and ends with "yes". So the frame is filled. Conversely, let the frame be filled. Then *something* stands in the squares for the solution, and the rows are the run of the test for just this text. It ends with "yes". So the test has accepted a text, and the answer is yes.

$T$ is at most $C\,n^k$ for some $C$ and $k$. So the frame has at most a power of $n$ places, and one writes it down quickly.
:::

There it is. In the whole sheet there is just one place where anything is left to choose, the few squares of the solution on the upper rim. All the rest is calculation. *But whoever fills in the frame does not have to begin above.*

:::law One puzzle for all
Every question that is quickly checked can be translated by a fast method into a jigsaw that can be filled exactly if the answer is yes. So if there is a fast method for jigsaws, there is one for every question that is quickly checked.
:::

Whoever could fill jigsaws quickly would do more than put guests in a row. "Is there a proof of this theorem with at most ten thousand signs?" is also quickly checked, if the proof is written out in every step. So the box of tiles would prove theorems. On 20 March 1956 Kurt Gödel wrote to John von Neumann, who was gravely ill, and asked how fast the number of steps grows that a machine needs to find proofs of length $n$. If it grew only like $n$ or $n^2$, he wrote, that would have consequences of the greatest importance. Fifteen years later others asked the same question again.

## The jigsaw at the party

:::try cards
Translate a jigsaw into cards with wishes. The guests are sentences: "at this place lies this tile".
+++ A hint
What must be true of a single place? What of two neighbouring ones?
+++ Another hint
"Not both of these" is a card with two wishes.
+++ Ours
For each place $p$ and each kind of tile $k$ let there be a guest $p_k$. That $p_k$ comes shall mean that a tile of the kind $k$ lies at $p$. The cards are:

- for each place $p$ *one* card with the wish "$p_k$ comes" for every kind $k$: something lies here
- for each place $p$ and any two kinds $k \ne l$: "$p_k$ stays away or $p_l$ stays away"
- for neighbouring places $p$, $q$ and kinds $k$, $l$ whose edges do not fit there: "$p_k$ stays away or $q_l$ stays away"
- for a place $p$ on the rim and a kind $k$ that is not allowed there: "$p_k$ stays away"

If all cards are content, exactly one tile lies at each place, neighbours fit, and the rim is respected. And from a filled frame one gets such an invitation. If the box has $K$ kinds, there are for each place at most $1 + K + 3K^2$ cards. That is quickly written down. At last we cut the long cards into cards with three wishes.
:::

:::law Three wishes for all
Every question that is quickly checked can be translated by a fast method into cards with at most three wishes, so that all friends can be made content exactly if the answer is yes.
:::

Stephen Cook published this in 1971, for logical formulas, and Leonid Levin found something of the same kind independently and published it in 1973.

Look once more at the list of cards. All of them have one or two wishes, except for a single one at each place: *something lies here, this tile or that one or that one.* Without these the arrows would lead on, and everything would be easy. So all the difficulty of all the problems that can be quickly checked sits in this one little word, "or", said three times.

:::try chain
Someone finds a fast translation from cards with three wishes into a problem $X$. What follows for $X$? And what follows if somebody finds a fast translation from $X$ into cards?
+++ A hint
Which problem can now be solved with a method for which other one?
+++ Ours
*From the cards into $X$:* a fast method for $X$ would give one for the cards, and so for every question that is quickly checked. One translates the question into cards, the cards into $X$, and solves $X$. The text may become longer each time, but only to a power, and a power of a power is a power. So $X$ is *at least as hard* as all these questions.

*From $X$ into cards:* that says that $X$ is at most as hard as the cards. It is no sign that $X$ is hard. Dominoes can be translated into cards, too, like everything that can be quickly checked.
:::

The direction is easily confused. Whoever wants to show that something is hard does not translate it. They translate something *into* it.

# Back to the party
@ Do the guests in a row contain everything?

We return to the thousand guests who want to stand in one row. Is this problem only hard for us, today? Or does it contain all the others? For that we must build a party out of cards, so that every row is an invitation. We must *write* in the language of rows.

A row is a walk through all points. It has no "comes" and no "stays away". But a street can be walked in two directions.

:::piece streets
:::

*Each street belongs to one guest from the cards. Press it to turn the direction.* To the right means that they come, to the left that they stay away. The walk goes through all streets from top to bottom. Above are the cards. From a street one can make a detour to a card, and only in the direction that fulfils a wish on this card.

First we allow one-way lanes: from some points one may only go in one direction. We want to visit all points, each once.

For each guest $g$ from the cards build a *street*: a row of points with lanes in both directions between neighbours. If there are $m$ cards, the points are, from left to right,
$$L,\ r_0,\ p_1, q_1,\ r_1,\ p_2, q_2,\ r_2,\ \dots,\ p_m, q_m,\ r_m,\ R .$$
For each card $j$ there is one more point $K_j$. If the card has the wish "$g$ comes", there are lanes $p_j \to K_j \to q_j$ in the street of $g$. If it has the wish "$g$ stays away", there are lanes $q_j \to K_j \to p_j$. (No card shall name the same guest twice.) Finally put crossings $S_1, S_2, \dots, S_{n+1}$ before, between and after the streets. From $S_i$ lanes lead to both ends $L$ and $R$ of the street $i$, and from both ends lanes lead to $S_{i+1}$.

:::try there
All friends can be made content. Show that there is a walk through all points.
+++ Ours
Walk from $S_1$ to $S_{n+1}$, and go through each street from the left to the right if its guest comes, and from the right to the left if they stay away. This visits everything except the points $K_j$.

On each card at least one wish has come true. Choose one, say about the guest $g$. In the street of $g$ we go in just that direction in which there is the detour over $K_j$: from $p_j$ over $K_j$ to $q_j$, or the other way round. Take it instead of the direct step. Different cards have detours at different places. So all points are visited, each once.
:::

The other direction is the critical one. Could there be a crafty walk that goes from a street to a card and from there into quite another street?

:::try back
Let a walk be given that visits all points, each once. Show that it goes through each street in one piece, except for detours, and that each detour returns to where it began. Conclude that all friends can be made content.
+++ A hint
The points $r_j$ have only two neighbours each. What does the walk do at $r_j$?
+++ Another hint
So $r_{j-1}$ is next to $p_j$ on the walk, and $r_j$ is next to $q_j$. Who can be the other neighbour of $p_j$, and who that of $q_j$?
+++ Ours
No lane leads to $S_1$, so the walk begins there. None leads away from $S_{n+1}$, so it ends there. All other points have one point before them and one after them on the walk.

Each $r_j$ has only its two neighbours in the street. So one of them comes just before it on the walk, and the other one just after it. So $p_j$ is next to $r_{j-1}$ on the walk, and $q_j$ is next to $r_j$. The point $p_j$ has besides only the neighbours $q_j$ and $K_j$, and $q_j$ only $p_j$ and $K_j$. If $p_j$ and $q_j$ are not next to each other on the walk, both are next to $K_j$. So the walk goes from the one of them directly or over $K_j$ to the other, and *never* from $K_j$ into another street.

So $r_0, p_1, q_1, r_1, \dots, r_m$ follow each other on the walk, with detours, and the ends $L$ and $R$ are next to $r_0$ and $r_m$. So each street is walked in one piece and in one direction. Let its guest come if it is to the right.

Every $K_j$ has been visited, in some street, say in that of $g$. If the walk goes there to the right, it has come over the lane $p_j \to K_j$, and this exists only if the card $j$ has the wish that $g$ comes. If it goes to the left, the card has the wish that $g$ stays away. In both cases this friend is content.
:::

:::try oneway
Now get rid of the one-way lanes. At a party "to know each other" holds in both directions. Replace each point by three guests.
+++ A hint
Let the three stand in a line: an entrance, a middle, an exit.
+++ Another hint
Why must the middle one be there?
+++ Ours
For each point $v$ let there be three guests $v_1, v_2, v_3$. Let $v_1$ and $v_2$ know each other, and $v_2$ and $v_3$. For each lane from $u$ to $v$ let $u_3$ and $v_1$ know each other.

A walk along the lanes gives a row: write $v_1, v_2, v_3$ for each point.

Conversely let all these guests stand in a row. No lane leads to the point $S_1$, so its entrance knows only its own middle, and must stand at one end. In the same way the exit of $S_{n+1}$ stands at the other end. So every middle guest stands somewhere inside, and has two neighbours. They can only be the entrance and the exit of the same point. So the three always stand together. Begin at the end with $S_1$: entrance, middle, exit. An exit knows, besides its own middle, only entrances. So an entrance comes next, then its middle, then its exit, and so on. The row runs through all points along the lanes, in the right direction.
:::

:::law The guests hold everything
Every question that is quickly checked can be translated by a fast method into a party, so that the guests can stand in one row exactly if the answer is yes. So a fast method for rows of guests would give one for jigsaws, for wishes, for splitting numbers, and for all other questions that are quickly checked.
:::

Richard Karp put together a list of $21$ problems in 1972 of which each contains all the others in this sense. Walks through all points are on it, sums of numbers, and many a task of planning and packing. By now there are thousands. A problem that is quickly checked and contains all the others is called *NP-complete*.

So we have not learned that the guests are hard. We have learned that they are as hard as *everything*. If somebody comes tomorrow and sees dominoes in the party, then on the same evening they can split numbers, fill jigsaws and find proofs. In more than fifty years nobody has come. That is why hardly anybody waits for it. It is no proof.

:::answer 2
Some problems contain all the others, and so all of these stand or fall together. For the dominoes there is a method. **What separates easy problems from hard ones?** What do you say now, and what would you have to know in order to be sure?
:::

# Where the hard part sits
@ Is every party hard?

A problem that contains all the others is hard, if it is hard, for *some* parties, namely for those that we have built from jigsaws. This says nothing about the party on Saturday. It is worth looking where the hard part sits.

## In one small number

In a museum there are rooms and corridors. A corridor is guarded if a guard stands at one of its ends. You have $k$ guards. Can you guard all corridors? This problem is on Karp's list.

:::piece guards
:::

*Press a room to post a guard there.*

:::try million
A museum has a million rooms, and you have twenty guards. To go through all choices of twenty rooms is hopeless, for there are more than $10^{101}$. Find a method that examines at most about a million cases.
+++ A hint
Look at a single corridor that is not guarded yet. What do you know for certain?
+++ Ours
Take any corridor without a guard. *At one of its two ends there must be a guard.* So there are two cases. In each of them post this guard, and look for the next corridor without a guard. Again there are two cases, and so on. After twenty guards one stops: either all is guarded, or this case has failed.

These are at most $2^{20}$ cases, about a million, and each step in them looks once through the museum. If all of them fail, twenty guards are not enough, for a good arrangement would have been met by always going into the right case.
:::

:::law Few guards
For a museum with $n$ rooms and $m$ corridors, and $k$ guards, one finds out with at most $2^k$ cases whether they can guard everything, and in each case one looks at most $k + 1$ times through the list of corridors.
:::

The bad growth has not disappeared. It sits entirely in the number $k$, and the size of the museum does no harm. For a small $k$ that is as good as fast.

## In long numbers

:::try table
You have sixty amounts, whole numbers from $1$ to $1000$. Can some of them add up to exactly $25\,000$? There are $2^{60}$ choices. Find a method with about one and a half million steps. Why does it not help if the amounts have sixty digits each?
+++ A hint
Forget how a sum has come about. Which sums can be reached with the first amounts?
+++ Ours
Keep a list with the numbers from $0$ to $25\,000$, and tick those that can be reached. At the beginning only $0$ is ticked. For each amount $a$ go once through the list, from top to bottom, and tick $t$ if $t - a$ is ticked. After sixty amounts one looks whether $25\,000$ is ticked. These are $60 \cdot 25\,000 = 1\,500\,000$ steps.

If the amounts have sixty digits, the list is longer than $10^{59}$. But the task fits on a single page, for sixty amounts with sixty digits are $3600$ digits. A method is fast if its steps are bounded by a power of the length of the *description*. So this one is not fast, although it looks like it.
:::

Here the hard part sits in the length of the numbers. With short ones many choices lead to the same sum, and one can forget the differences. It is the trick with the groups once more.

## In the right mixture

And what of cards that nobody has thought out? Write them by chance: for each card draw three different guests, and toss a coin for each whether they shall come or stay away.

:::try average
Show that a party with at most seven such cards can always be made content. Then let there be $n$ guests and $5.2$ cards for each of them. Show that for large $n$ almost never all friends can be made content.
+++ A hint
Fix an invitation, or draw one by chance. What is the chance that a given card is unhappy?
+++ Another hint
How many invitations are good on average?
+++ Ours
A card is unhappy with an invitation if all three wishes fail. If one draws the invitation by chance, with a coin for each guest, that has the chance $\frac18$. With seven cards the average number of unhappy ones is $\frac78$. That is less than $1$, so there is an invitation with none.

Now fix an invitation and draw the cards. Each is content with the chance $\frac78$, independently. So with $m$ cards the invitation is good with the chance $\left(\frac78\right)^m$. There are $2^n$ invitations, so the average number of good ones is $2^n \left(\frac78\right)^m$. For $m = 5.2\,n$ this is about $0.9988^n$, and it becomes as small as one likes. The chance that there is a good one is not larger than this average number.
:::

With few cards nearly every party succeeds, and with many nearly none does. And in between?

:::piece crowd
:::

*Choose how many cards there are for each guest.* Sixty parties with thirty guests are drawn, and a simple method decides each: it decides about a guest on one of the shortest cards, follows what must follow, and goes back when it fails. One curve shows how many of the parties succeed, the other how often it had to go back.

With few cards one finds a good invitation almost without a search. With many cards one is soon stuck wherever one begins, and it is soon clear that there is none. The work is greatest in the middle, *where it is undecided*. For large parties the change becomes sharp, and it is seen near $4.27$ cards for each guest. *On trust:* physicists who study glass and magnets have calculated the value $4.267$ for it. That beyond this value nearly all parties fail is shown in a preprint of November 2026. That below it nearly all succeed has not been proved for three wishes. For two wishes one knows it exactly: the change comes at one card for each guest.

So hard cases are not everywhere. They have to be sought, or built. But nobody can say of a method that *it* will not meet them.

# The closed box
@ Why has nobody proved that anything is hard?

Everybody believes that the guests are hard. Why does one not simply prove it? There are so many orders, and one cannot go through all of them. Is that not already a proof?

Let us take this thought seriously. There are $2^n$ doors, one for each word of $n$ letters $a$ and $b$. Behind one of them there may be a star, or behind none. *Is there a star?*

:::piece doors
:::

*Open doors until you are sure.*

:::try lastdoor
Whoever is told the right door checks it with one glance. Show that somebody who wants to be sure without help must open all $2^n$ doors in the worst case, however cleverly they choose.
+++ A hint
Play the other side. You need not fix beforehand where the star is.
+++ Ours
We answer every time "nothing here". As long as one door is still closed, both are possible: a star behind this door, or no star at all. All answers up to now fit both. So whoever decides now is wrong in one of the two cases.

So a method that is never wrong opens all doors if there is no star.
:::

This is a real proof that finding is harder than checking. One glance on the one side, and $2^n$ on the other. Have we finished?

:::try why
Why does it not follow that there is no fast method for guests in a row? Test the argument on the dominoes.
+++ Ours
For the dominoes one could say the same. A thousand of them have more than $1000!$ orders. Each order is a door, and behind some there is a star. Yet one counts the odd numbers and knows the answer without opening a single door.

The doors are all alike, and one learns nothing from one about another. But a box of dominoes is not a row of closed doors. It lies open on the table. One may look at it and *think*. In the same way the acquaintances of the guests lie open before us. Whoever wants to prove that the guests are hard would have to show that all thinking is in vain, of whatever kind it is.
:::

:::law The closed doors
Whoever may only open doors needs, in the worst case, all $2^n$ of them to be sure whether there is a star, although a single one is enough to show that there is one.
:::

## Something that is hard

Is there anything of which one can prove that it is hard? There is, but it is not anything that one meets on the way.

A program is a text. Texts can be given to programs. So there is the question what a program says about its own text. Let the following method be called $D$. It gets a text $w$ of $n$ signs. If $w$ is not a program followed by some strokes, it says no. (A program shall never end with a stroke itself.) If it is a program $P$ followed by strokes, $D$ lets $P$ work on the whole text $w$, for $2^n$ steps, and *then says the opposite*: no if $P$ has said yes, and otherwise yes.

:::try clock
Show that no fast method always says the same as $D$. What are the strokes good for?
+++ A hint
Suppose that the program $P$ does it, with at most $C\,n^k$ steps. What does it say to a text that begins with $P$ itself?
+++ Ours
Let $P$ be a program that always says the same as $D$ and needs at most $C\,n^k$ steps. Write behind $P$ so many strokes that the whole text $w$ has a length $n$ with $C\,n^k < 2^n$. That is possible, since $2^n$ outgrows every power. *That is what the strokes are for.* Now $D$ lets $P$ work on $w$. The $2^n$ steps are enough, so $P$ gives an answer, and $D$ says the opposite. So $P$ and $D$ do not say the same about $w$.
:::

:::law More time
There are questions that a method can answer with at most $C\,3^n$ steps, and that no fast method can answer.
:::

$D$ has to carry the text of $P$ along and to count the steps, and so each step of $P$ costs $D$ at most a fixed power of $n$. Altogether that remains below $C\,3^n$. Juris Hartmanis and Richard Stearns proved such theorems in 1965.

So something hard exists. Could one not catch the guests in the same way? One would need a question that is *quickly checked* and says the opposite of every fast method. For half a century people have tried. In 1975 it became clear why such attempts fail.

## Two worlds

Imagine a book in which every finite text is written, and beside each stands yes or no. Everybody has it. Whoever wants to know what the book says about a text writes the text down, sign by sign, and then reads the answer in one step. Such a book may contain very wise things or pure nonsense. "Fast" and "quickly checked" now mean: with the help of the book.

Much remains as it was. $D$ still works, for if $P$ looks into the book, $D$ looks into it too. The proof with the strokes is right in *every* such world, word for word.

:::try wise
Write a book in whose world *every question that is quickly checked is easy*. Let it say yes to the text "$P$, $x$, $t$ strokes" if there is some text $y$ so that the program $P$ says yes to $x$ and $y$ within $t$ steps. To every other text it says no. But $P$ may look into this same book! Why is this no circle? And how does one now find out quickly whether there is a solution?
+++ A hint
How long can a question be that $P$ asks within $t$ steps? How long is the text about which we are just deciding?
+++ Ours
*No circle.* Within $t$ steps $P$ writes at most $t$ signs. So it can ask the book only about texts with at most $t$ signs. The text "$P$, $x$, $t$ strokes" is longer than $t$. So one can write the book in the order of the lengths of the texts. When a line is to be written, all lines to which it refers are there already. (Within $t$ steps $P$ can also read only $t$ signs of $y$, so only finitely many $y$ matter.)

*Easy.* Let a question be quickly checked, with the test $P$, which uses the book. For a task $x$ with $n$ signs and each solution of the permitted length it needs at most $C\,n^k$ steps, and in this time it accepts nothing if the answer is no. So write "$P$, $x$" and $C\,n^k$ strokes, and look into the book. That is one single look.
:::

:::try hide
Now write a book in whose world *some question is quickly checked and not easy*. For each $n$ let the book say yes to at most one word of $n$ letters $a$ and $b$, and no to all other texts. The question about $n$ strokes is: *is there a word of $n$ letters to which the book says yes?*
+++ A hint
There are the doors again. Write the book while the methods are asking.
+++ Another hint
The fast methods can be put on a list, each with its bound. Take care of one after the other, each at a length of its own.
+++ Ours
*Quickly checked:* the solution is the word, and the test looks it up.

*Not easy:* put all programs with all bounds $C\,n^k$, for whole numbers $C$ and $k$, on one list. We go through the list, and at each moment only finitely many lines of the book are fixed. When it is the turn of the program $P$ with the bound $C\,n^k$, choose a length $n$ that is larger than that of all texts fixed so far, and so large that $C\,n^k < 2^n$. Let $P$ work on $n$ strokes, for $C\,n^k$ steps. Whenever it asks something that is not fixed yet, fix the answer *no*.

If $P$ then says yes, fix no for all words of $n$ letters. Then $P$ is wrong. If it says no, or nothing, there is a word of $n$ letters about which it has not asked, since it has asked fewer than $2^n$ questions. To this one the book says yes, to the others no, and $P$ is wrong again. Then the next one has its turn.

In the end all that has not been fixed gets the answer no. No fast method answers the question for all $n$.
:::

:::law Two worlds
There is a book with which every question that is quickly checked is easy, and there is another one with which that is not so.
:::

Theodore Baker, John Gill and Robert Solovay published this in 1975. It is a theorem about *proofs*. Whoever proves that the guests are hard, and in doing so uses only what holds in both worlds, has made a mistake, for in the first world the claim is false. Whoever proves in this way that they are easy has also made one. That one program can carry out another one and say the opposite holds in both worlds. So one cannot get through with this alone.

One has to use something that is only true in ours. We have seen something of this kind, the jigsaw. In our world each step of a calculation can be tested on neighbouring squares. A look into the book cannot. Between the question and the answer there is no row of tiles, only a book as thick as one likes.

So the hard thing about the great question is that one has to open the box. One must not only say that there are many doors. One must understand what *every possible* clever thought can do with a party, and what it cannot.

# Your turn
@ Which way does the translation go?

In each of these problems ask first: does something follow, or does it split? Is there anything that one may forget?

## Four problems

:::try horn
**Shy guests.** The cards may again have many wishes, but on each there is *at most one* wish that somebody comes. All other wishes are that somebody stays away. Find a fast method.
+++ A hint
Begin with an empty house. Which cards are unhappy?
+++ Another hint
A card that is unhappy with an empty house has a single wish, that somebody comes. So this one must be invited. What then?
+++ Ours
Begin with nobody. As long as there is an unhappy card, look at it. All its wishes that somebody stays away have failed, so all these people have been invited. If there is a wish on it that somebody comes, invite them. If not, stop and say that there is no solution.

*Everybody whom we invite must come in every solution.* This is true at the beginning, when nobody is invited. And if all who are invited up to now must come in every solution, then on an unhappy card all wishes to stay away fail in every solution. So its one other wish must come true. If there is none, there is no solution. So the method is right in both cases. It invites at most $n$ guests, and never sends one back.

The number of wishes was not to blame, then. "If these all come, then that one comes" is an arrow with many tails, but with only one head. It does not split.
:::

:::try digits
**Sums that think.** Given are whole numbers and a target. Can some of the numbers add up to exactly the target? Translate cards with at most three wishes into this question. Begin with the two guests $A$, $B$ and the cards "A stays away or B comes", "A comes or B stays away", and with the numbers
$$1001,\ 1010,\ 110,\ 101 .$$
+++ A hint
Write the numbers under each other. The first two digits belong to the guests, the other two to the cards. What must the target be in the first two places?
+++ Another hint
The sum at the place of a card says how many of its wishes have come true. It may be $1$, $2$ or $3$. Add small numbers that fill it up to the same target.
+++ Ours
Each *guest* and each *card* gets a decimal place. For each guest there are two numbers, one for "comes" and one for "stays away". Both have a $1$ at the place of the guest, and a $1$ at the place of each card on which this wish stands. In the example $1001$ says that $A$ comes, $1010$ that $A$ stays away, $110$ that $B$ comes and $101$ that $B$ stays away. For each card there are also two numbers that have a single $1$, at the place of this card. The target has a $1$ at each guest and a $3$ at each card. In the example it is $1133$.

At the place of a guest there are only two ones, and at that of a card at most $3 + 2 = 5$. So there is never a carry, and each place can be considered by itself. The $1$ at a guest forces that exactly one of the two numbers is taken: they come or they stay away. The $3$ at a card can be reached exactly if one, two or three wishes come true, with two, one or none of the small numbers. If no wish comes true, there are at most $2$.

So the target can be reached exactly if all friends can be made content. The numbers have as many digits as there are guests and cards together. These are the *long* numbers for which the list with the ticks does not help.
:::

:::try salesman
**A thousand times too long.** Somebody claims to have a fast method for round trips. Given are towns and the lengths of all roads between them, any positive whole numbers. The method finds a round trip through all towns that is at most a *thousand* times as long as the shortest one. That sounds modest. Show that with it you could put guests in a row, quickly.
+++ A hint
Make a road short if two guests know each other. How long must the others be?
+++ Another hint
A row is not a round trip. Invite somebody whom all know.
+++ Ours
Let the guests be towns, and add one more town, a host whom everybody knows. Altogether there are $N$ towns. Let a road have the length $1$ if the two know each other, and otherwise the length $1000\,N + 1$.

If the guests can stand in a row, one goes along the row and back over the host. This round trip has the length $N$. The method then finds one with a length of at most $1000\,N$. So it uses no long road. Cut out the host, and there is a row.

If the guests cannot stand in a row, there is no round trip on short roads alone. Then the method finds one that contains a long road, and we see it. So the method answers our question in every case.

It is different if no road is longer than a detour over another town. Then there is a fast method that is never more than half as long again as the shortest trip. In our construction the long roads are much longer than the detour over the host.
:::

:::try paper
**With little paper.** The table of all groups needs a lot of paper. Here is a way to do without it. For a group $W$ of guests let $N(W)$ be the number of lists of $n$ names from $W$ in which neighbours know each other. Names *may be repeated*. Here $n$ is the number of all guests. Show how to find $N(W)$ quickly, and that the number of rows of all guests is
$$\sum_W (-1)^{\,n - |W|}\, N(W),$$
where $W$ runs through all groups.
+++ A hint
For $N(W)$ remember only how many lists of a certain length end with $x$.
+++ Another hint
Take a single list, and let $V$ be the set of names that occur in it. For which $W$ is it counted, and with which sign?
+++ Ours
*The lists.* Let $f_1(x) = 1$ for each $x$ in $W$, and let $f_{l+1}(x)$ be the sum of $f_l(y)$ over all $y$ in $W$ who know $x$. Then $f_l(x)$ is the number of lists with $l$ names that end with $x$, and $N(W)$ is the sum of all $f_n(x)$. For this one needs only two columns with $n$ numbers each.

*The sum.* A list in which exactly the names from $V$ occur is counted in $N(W)$ for all $W$ that contain $V$. If $V$ is not the set of all guests, choose somebody $z$ who is not in $V$. The groups $W$ that contain $V$ come in pairs, once with $z$ and once without. The two have opposite signs, so this list cancels out. If $V$ is the set of all guests, only $W = V$ is possible, and the list is counted once, with the sign plus. But a list of $n$ names in which all $n$ guests occur is a row.

One goes through all $2^n$ groups, one after the other, and keeps only the sum. That still takes long, but it needs only a few sheets of paper.
:::

## Still open

**Is what can be quickly checked also easy?** There is a prize of a million dollars for the answer, and in December 2026 it has not been awarded. It is enough to find a single fast method, for guests, for jigsaws, for wishes, for sums. Or it is enough to show for a single one of them that there is none.

**Is there anything in between?** For many problems it was found out in the end that they are easy or that they contain all the others. For some it is not known. Two parties are given. Are they the same, up to the names of the guests? László Babai has found a method whose number of steps grows faster than every power, but only a little. Nobody knows a fast one, and nobody has been able to translate the cards into this question. *On trust:* Richard Ladner proved in 1975 that there must be questions in between, unless everything that is quickly checked is easy.

:::answer 3
**What separates easy problems from hard ones?** Answer once more. Say what one knows, what one only believes, and what one would have to show.
:::

:::ours
**Our answer.** It is not the number of possibilities. A thousand dominoes have more orders than there are atoms in the world, and one counts odd numbers. Nor does the wording show it. The same word was a row of guests and a row of dominoes.

Where we have found something easy, there was a reason why one never has to go far back. A decision leads on to others until all is settled, or a ring can always be put in, or so much may be forgotten that little remains to be remembered. Where nobody has found such a reason, the arrow splits: this one *or* that one *or* that one.

Some of these problems contain all the others. In them one can write down every test, tile by tile, and what is unknown is only what stood at the beginning. So they are easy all together, or hard all together. Forwards they are a calculation, and backwards a search.

That the search is really longer than the calculation is not known. It has been proved for closed doors. But a problem is not a closed door, for it lies open before us, and nobody can say yet what one may see in it.
:::

:::found
- Dominoes in one row, and why nothing has to be taken back
- What it means that a method is fast, and that a question is quickly checked
- Two wishes that lead on, and three that split
- A jigsaw that multiplies, and one that contains every test
- A party in which every row is an answer to the wishes
- Where the hard part can sit: in one number, in long digits, in the middle between few and many
- What is proved about closed doors, and why this is not enough
- Two worlds with different answers
:::
