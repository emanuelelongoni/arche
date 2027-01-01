title: Taking turns
question: Two people write one number together. Who decides what it becomes?
design: baire
needs: decimal numbers, polynomials, continuous functions, limits, what a list of infinitely many things is
colour: #2f4858
form: chapters

# Write a number with me
@ Can one of two writers have their way?

Let us write a number together. It begins with $0.$, and then we write its digits in turn. At each turn one writes as many digits as one likes, at least one, but finitely many. You begin. We never stop, so in the end there is an endless row of digits, and the row is a number between $0$ and $1$.

You have a wish for it. Perhaps you want it to be a fraction. I want to spoil your wish, whatever it is.

Wishes about digits are about the row that we write, even if the same number has a second row. ($0.7999\dots$ and $0.8000\dots$ are the same number, and only one of the two rows has a $7$ in it.)

It looks fair. Each of us has infinitely many turns, nobody has the last word, and you may write a million digits at a time.

:::piece pen
:::

*Choose a wish, write some digits, and hand over the pen.*

:::try observe
Which of the four wishes can I spoil, and which not? Is there a moment at which it is decided?
+++ Ours
- "No $7$ in the written row" is lost at my first turn at the latest. If you have not written a $7$ yourself, I write one, and it stands there for ever.
- The number that begins with $0.7071$ and whose square is $\frac12$ is lost at my first turn at the latest as well. If all your digits are right, I write one that is not.
- "A fraction" is not lost at any single turn. After each turn there are still infinitely many fractions that begin like this. And yet it seems to be lost in the end.
- "The $7$ comes again and again" cannot be spoiled. I may write what I like. At your next turn you write a $7$.

So sometimes one digit decides, sometimes no turn decides and still the outcome is sure.
:::

## A fraction?

The third wish deserves a closer look. For fractions, the digits repeat from some place on, as in $\frac{5}{12} = 0.41666\dots$ However many digits stand there, you can still make a fraction out of them: you only have to write $000$ from now on. But I am there too.

:::try fraction
Find a plan for me with which the number never becomes a fraction, whatever you write. You may use that all fractions between $0$ and $1$ can be put on a list: $0, 1, \frac12, \frac13, \frac23, \frac14, \frac34, \frac15, \dots$
+++ A hint
I have infinitely many turns, and there is a first fraction, a second, a third.
+++ Another hint
One digit is enough to make sure that the row is not a given row. A few fractions have two rows, like $\frac12 = 0.5000\dots = 0.4999\dots$
+++ Ours
Make a list of all rows that belong to fractions: first the row or the two rows of $0$, then those of $1$, then those of $\frac12$, and so on. At my first turn I write one digit that differs from the digit which the first row has at this place. At my second turn I do the same with the second row, and at my turn number $n$ with the row number $n$. In the end the row that we have written differs from every row on the list at some place. So the number is not a fraction.
:::

Look at what I did *not* do. I never thought about the whole number. At each turn I ruled out one row of the list and then forgot it, because a digit that has been written cannot be taken back. *What is settled stays settled.* And each fraction had a turn for each of its rows.

The plan did not use anything about fractions except that they fit on a list. Take the numbers that solve an equation such as $x^5 - 3x + 1 = 0$, with integers as coefficients that are not all $0$. They [fit on a list too](A:nt.approx.transcendental-count). So I can also prevent the number from solving any such equation. It has been much harder to show this for a number that one knows, for $\pi$ for instance.

:::try alone
Suppose that you always write a single $5$. The list has the reduced fractions in the order of their denominators, and for equal denominators in the order of their numerators. At each of my turns I take the first fraction on the list that has a row beginning with the digits already on the page. I do not use that I know your future fives. Then I write the smallest digit that rules this fraction out. (If it has two rows and both begin with these digits, the digit has to rule out both.) Which number comes out? Is it a number that one can *know*?
+++ Ours
Everybody can calculate it, digit after digit, as far as they like. The list of the fractions is given, your digits are given, and my digits follow from a rule. At my first four turns I find the fractions $\frac12$, $\frac{17}{33}$, $\frac{154}{299}$ and $\frac{1249}{2425}$, and I write $1$, $0$, $1$ and $0$. So the number begins with $0.51505150$. This looks as if it repeated itself, but it cannot go on like this for ever. For $0.51505150\dots$ would be the fraction $\frac{5150}{9999}$, and that is on the list too. What is ruled out stays ruled out, and at each turn I rule out the first fraction that is left. So after my turn number $n$ at least the first $n$ fractions are gone, and the number is not a fraction.

So the plan is more than a proof that there are numbers which are not fractions. It is a recipe for one, although the number will never have a name of its own.
:::

## Your wishes

:::try yours
Find a wish that sounds much bolder than "the $7$ comes again and again" and that I still cannot spoil.
+++ A hint
You have infinitely many turns too.
+++ Ours
For instance: "Every finite row of digits occurs in it." Put all finite rows on a list, $0, 1, \dots, 9, 00, 01, \dots$, and at your turn number $n$ write the row number $n$. Then your birthday occurs in the number, and so does each novel that was ever written, with numbers in place of letters, and I can do nothing about it. Each of them even occurs infinitely often. For take a row $w$ of at least one digit. For each $m$ the row that consists of $m$ copies of $w$, one after the other, is on the list too. So $w$ occurs at $m$ different places at least, for each $m$.
:::

So the same trick serves us both. To write more digits is no advantage as such. To begin is one, for you can settle the first digits. Everything else depends on the wish.

:::try short
Change the rules: I may write only *one* digit at each turn, and you as many as you like. Can I still prevent a fraction? Then let the wish be "there are never ten sevens in a row". Can I spoil it under the new rules?
+++ Ours
The fraction, yes. My plan needed only one digit at a time.

The other wish, no. With one digit per turn I may write a $7$ each time. You then write a $0$, and no two sevens ever stand side by side. Under the old rules I would write ten sevens at once. So it matters that one may write as much as one likes.
:::

:::answer 0
A first answer, however rough. **Two people write one number together. Who decides what it becomes?**
:::

# Settled for good
@ What must a wish be like, so that I can spoil it?

Let us go back to the old rules and find out what the spoiled wishes have in common. A wish is a set of rows: all the rows with which you would be content.

The simplest case was "no $7$ in the written row". Whatever has been written, I can go on in such a way that the wish is lost for ever. Let us give this a name. A set of rows is *thin* if every beginning can be continued to a longer beginning with which no row of the set begins.

:::piece zoom
:::

*Each box stands for the next digit. Grey boxes lead out of the set. Find a way out of each set, from wherever you are. In one set there is a place from which there is none.*

:::try sort
Which of these sets are thin?

1. The rows with exactly one $7$.
2. The rows in which two neighbours are never equal.
3. The rows that begin with $4$.
4. The rows with only finitely many sevens.
+++ A hint
For the fourth, take any beginning. Is there a row in the set that begins like this?
+++ Ours
1. Thin. Write $77$ after any beginning.
2. Thin. Write the last digit once more, and for the empty beginning write $00$.
3. Not thin. After the beginning $4$ every row belongs to the set.
4. Not thin. Every beginning can be continued by $000\dots$, and that is a row of the set. No beginning leads out.
:::

And yet I can spoil the fourth wish. I write a $7$ at every turn. So "thin" is not yet the right word. But look at how the wish is made. A row with finitely many sevens has at most $0$ sevens, or at most $1$, or at most $2$, and so on. Each of *these* sets is thin: after any beginning one writes a few sevens too many. The wish is made of a list of thin sets.

Call a set of rows *small* if it lies in the union of a list of thin sets $T_1, T_2, T_3, \dots$ The rows of fractions form a small set. For one single row is a thin set.

:::law Small wishes can be spoiled
If the rows that you wish for form a small set, I have a plan with which the row never belongs to it.
:::

:::try spoil
Prove it.
+++ Ours
Let $T_1, T_2, \dots$ be the thin sets. At my turn number $n$ there stands some beginning. As $T_n$ is thin, I can continue it so that no row of $T_n$ begins like this. Whatever comes afterwards, the row does not belong to $T_n$. In the end it belongs to none of them, and so not to your wish.
:::

That was short, for the word was made for it. But it has a consequence that is not a matter of words.

:::try all
Show that the set of *all* rows is not small. More than this: for any beginning $p$ the set of all rows that begin with $p$ is not small.
+++ A hint
What would I be able to do otherwise?
+++ Ours
If the rows that begin with $p$ were a small set, I would have a plan to spoil the wish "it begins with $p$". But you fulfil this wish at your first turn. (If $p$ is empty, you fulfil it by doing anything.) So no plan can spoil it.
:::

So a list of thin sets, however cleverly chosen, never contains all rows. One can see here again that the numbers between $0$ and $1$ do not fit on a list. For each of them has one or two rows, and a single row is thin.

## From rows to the line

What has this to do with the line? The numbers that begin with $0.41$ fill the interval from $0.41$ to $0.42$. To write further digits is to choose a smaller interval inside the one that we have. So we could throw away the digits and play with intervals.

A set $F$ of numbers is *closed* if every number outside $F$ has an interval around it that is free of $F$. Let $F$ be closed, and suppose that $F$ contains no interval, however short. (Here an interval is always longer than $0$.) Then the rows of the numbers in $F$ form a thin set. For take a beginning and its interval. $F$ does not contain the whole interval, so inside it there is a number outside $F$, and around this one a small interval that is free of $F$. In there we find the interval of a longer beginning.

(The number can be chosen away from the two ends of the interval. For if everything between the ends belonged to $F$, the ends would belong to it too, since $F$ is closed.)

So my plan works against a list of such sets as well. Nothing in it needs the line. Let us say it for any world with distances. The distance of two points is the same in both directions, it is $0$ if the two points are the same and positive if they are not, and a way through a third point is never shorter: $d(x, z) \le d(x, y) + d(y, z)$. A *ball* consists of all points of the world whose distance from some centre is less than some radius $r > 0$. A set is *closed* if around every point outside it there is a ball that is free of the set.

The world must keep one promise.

:::try promise
Imagine that only fractions existed, and that a row counts only if it belongs to a fraction. You have the most modest wish of all: "In the end there is a number, whichever." Who wins? Is there a moment at which your wish is lost?
+++ Ours
I win, with my plan against the fractions: the rows of the fractions form a small set. And yet the wish is lost at no moment. However many digits stand there, there are fractions that begin like this. Only at the end there is none, and we have written nothing. So in this world *every* wish can be spoiled, and my victory is worth nothing.
:::

When we have finished, there must *be* a point. We say that the points $x_1, x_2, x_3, \dots$ *crowd together* if for each $\varepsilon > 0$ any two of them are closer than $\varepsilon$ from some place on. It is not enough that each is close to the next. A world is called *complete* if points that crowd together always have a point to which they tend. The line is complete, and the world of the fractions is not.

:::law Baire's theorem
In a complete world let $F_1, F_2, F_3, \dots$ be closed sets, none of which contains a ball. Then in every ball there is a point that belongs to none of them.
:::

:::try rooms
Prove it. At my turn number $n$ I do not write digits. I choose a ball.
+++ A hint
If one chooses only a point outside $F_1$, then a point outside $F_2$ near to it, and so on, the limit may lie on $F_1$ again. What does one have to keep?
+++ Another hint
Each new ball lies in the one before and is free of the next set, together with its rim. How small should it be, so that the centres crowd together?
+++ Ours
Let $B_0$ be the given ball. Suppose that $B_{n-1}$ has been chosen. It is not contained in $F_n$, so it has a point $x_n$ outside $F_n$. As $F_n$ is closed, there is an $r > 0$ such that all points closer than $r$ to $x_n$ are outside $F_n$. Take $r$ also at most as large as the radius of $B_{n-1}$ minus the distance of $x_n$ from the centre of $B_{n-1}$. Then all these points are in $B_{n-1}$ too, because a way through $x_n$ is never shorter. Let $r_n$ be a number less than $r$ and at most $\frac1{2^n}$, and let $B_n$ be the ball round $x_n$ with the radius $r_n$. Then every point whose distance from $x_n$ is at most $r_n$ lies in $B_{n-1}$ and outside $F_n$.

All later centres lie in $B_n$. So any two of the centres $x_n, x_{n+1}, \dots$ are closer than $\frac2{2^n}$, and the centres crowd together. As the world is complete, they tend to a point $x$. The distances from $x_n$ to the later centres are less than $r_n$, so the distance from $x_n$ to $x$ is at most $r_n$. Hence $x$ is outside $F_n$, for every $n$, and it lies in $B_0$.
:::

William Osgood proved this for the line in 1897, and [René Baire](https://en.wikipedia.org/wiki/Baire_category_theorem) for space of any dimension in 1899. [It holds in every complete world](A:top.most.baire). In such a world, too, call a set *small* if it lies in the union of a list of closed sets that contain no ball. Then the theorem says: *no ball is small.*

:::read R:dev.top.most.baire.keep-some-room | Can countably many thin sets fill the plane?
The same theorem at a slower pace, in the plane, with a set that surprises everybody who counts points. Open it if "closed" or "complete" was too quick for you here.
:::

# If I have a plan
@ Could I spoil a wish that is not small?

I can spoil small wishes. Perhaps I can spoil others as well, with a cleverer plan. The plans so far were simple: they went through a list. A plan can be anything. It may look at all the digits that stand there and answer in the most complicated way.

But let us be exact. A *plan* for me is a rule that says for each beginning with at least one digit which digits I write next, at least one and finitely many. (You begin, so I never answer the empty beginning.) For such a beginning $q$ let $q^*$ be the longer beginning that stands there after my answer. So $q^*$ is $q$ and then what the plan writes.

(The plan against a list $T_1, T_2, \dots$ of thin sets can be put into this form. If $k$ digits stand there, I continue so that the row leaves $T_1$, then so that it leaves $T_2$, and so on up to $T_k$. The number of digits grows, so each set has its turn.)

Suppose that a plan always spoils your wish. What can we find out about the wish from the plan alone?

Take the simplest plan of all: *write the last digit once more.* It spoils the wish "two neighbours are never equal". Which rows can come out of a game against this plan? And which cannot?

:::piece plan
:::

*Write a row of up to 14 digits. Under each digit you see what the plan would have answered at this moment, the first three digits at most. Gold means that your row went on with the whole answer. A dotted line means that there are too few digits to tell, and a solid grey line that your row went on differently.*

:::try miss
The plan writes the last digit once more. Find a row that never goes on as the plan says. Then find one that does so exactly once. Finally, let the plan be "write once more everything that stands there". Can you avoid it, too?
+++ Ours
$0.12121212\dots$ never repeats a digit at once. $0.1221212\dots$ does so once, after the beginning $12$.

For the second plan it is enough to change a digit. After $1$ it says $1$, so go on with $2$. After $12$ it says $12$, so go on with a digit that is not $1$. At each place there is only one digit to avoid.
:::

A row that never goes on as the plan says can never come out of a game with this plan. That is clear. There can also be rows that do so a few times and then never again. For the plan "the last digit once more", for instance, some do it exactly once, and some exactly five times. Whatever the plan is, such rows cannot come out either, for I have infinitely many turns.

So let us collect the rows that go on as the plan says only finitely often. For each of them there is a beginning after which it never does so again, and then every longer beginning is of this kind too. For a beginning $p$, the empty one included, let $M_p$ be the set of all rows $x$ that begin with $p$ and that miss the plan ever after: for no beginning $q$ of $x$ that is longer than $p$ does $x$ begin with $q^*$. The same row can lie in many of these sets.

:::try example
Let the plan be: write a $7$. Which rows belong to $M_p$ if $p$ is empty? And which if $p$ is the beginning $1$?
+++ Ours
If $p$ is empty, $q$ may be any beginning with at least one digit. After none of them may a $7$ follow. So these are the rows without a $7$ from the second digit on. The first digit is free, because you write before the plan says anything.

If $p$ is $1$, the row begins with $1$, and there is no $7$ from the third digit on. So $0.17333\dots$ belongs to this set and not to the first one. It has gone on as the plan says once, after the $1$, and then never again.
:::

:::try thin
Show that $M_p$ is thin.
+++ A hint
Let a beginning $r$ be given. You want to continue it so that no row of $M_p$ begins like this. What would the plan say?
+++ Ours
If no row begins both with $p$ and with $r$, there is nothing to do. (Any digit will do as a continuation.) If $r$ is a beginning of $p$ or $p$ itself, first continue it to $p$ and one digit more. So we may assume that $r$ begins with $p$ and is longer. Now let the plan speak: continue $r$ to $r^*$. A row that begins with $r^*$ also begins with $r$, and after $r$ it goes on as the plan says. So it does not belong to $M_p$.
:::

:::try follow
Let $x$ be a row that belongs to *none* of the sets $M_p$. Show that $x$ comes out of some game in which I follow the plan.
+++ A hint
Begin with the empty $p$. What does it mean that $x$ is not in $M_p$?
+++ Ours
Let $p$ be empty. As $x$ is not in $M_p$, there is a beginning $q_1$ of $x$, not empty, such that $x$ begins with $q_1^*$. Write $q_1$ at your first turn. I follow the plan, and $q_1^*$ stands there.

Now let $p = q_1^*$. The row $x$ begins with $p$ and is not in $M_p$. So there is a longer beginning $q_2$ of $x$ such that $x$ begins with $q_2^*$. At your second turn continue $q_1^*$ to $q_2$. I follow the plan, and $q_2^*$ stands there. Go on like this. At each moment what stands there is a beginning of $x$, and it gets longer and longer. So the row that we write is $x$.
:::

Put the two together. The plan spoils your wish in *every* game. So no row that you wish for comes out of a game with this plan. Hence each of them lies in one of the sets $M_p$. These sets are thin. And how many are there? One for each beginning, and beginnings are finite rows of digits. They fit on a list!

:::law What a plan is worth
I have a plan that always spoils your wish if and only if the rows that you wish for form a small set.
:::

So the simple plans were all there is. Whoever can spoil a wish by some unheard-of cunning could also do it by going through a list. This holds even if a plan looks at who wrote which digit. Then one takes for $p$ the whole record of the game so far. A record is finite, so the records fit on a list too, and the proof goes on as before.

The game is due to Stanisław Mazur. He wrote it into the Scottish Book, a book of problems, with intervals in place of digits, and with a conjecture about who wins. [The prize was a bottle of wine](https://encyclopediaofmath.org/wiki/Banach-Mazur_game). On 4 August 1935 Stefan Banach noted in the same book that the conjecture was true, but his proof was never published. John Oxtoby published one in 1957. [The theorem](A:logic.games.banach-mazur) holds in every space that is not empty. There the two choose open sets that are not empty, each inside the one before, and the one who answers wins if no point of the wish lies in all of them. The proof is harder. With digits there are so few beginnings that they fit on a list, and this has made it easy for us.

:::try first
And you? Show that you have a plan that always fulfils your wish if and only if there is a beginning $p$ with this property: the rows that begin with $p$ and that you do *not* wish for form a small set.
+++ A hint
After your first turn the parts are exchanged. Now I am the one who begins, and you are the one who answers.
+++ Ours
*If there is such a $p$*, write it at your first turn (and any digit more if $p$ is empty). Choose a list of thin sets that together contain all bad rows. From now on you play as I did: at your $n$th turn after this one you deal with the $n$th set on the list. In the end the row begins with $p$ and is not bad.

*If you have a plan*, let $p$ be what it writes at the first turn. From there on I begin, you answer, and by the plan the row is never one of the bad rows, those that begin with $p$ and that you do not wish for. So in the game after $p$ you spoil the wish for a bad row. By the theorem the bad rows form a small set in the game after $p$. They do so in the whole game, for a set of rows that all begin with $p$, and that is thin after $p$, is thin. For a beginning that does not fit with $p$ already leads out of the set. Any other can be continued, if it is too short, until it begins with $p$, and from there a way leads out.
:::

:::answer 1
You know now which wishes I can spoil and which you can fulfil. **Two people write one number together. Who decides what it becomes?** Compare with your first answer.
:::

# Always the same
@ How much can one of the two decide?

I cannot decide what the number will be. You can ruin any number that I have in mind with a single digit. All that I can force is a property. But how precise can a property be?

Let us write something else. We have the numbers $1, 2, 3, \dots$, and we draw arrows between them. In the end there should be a *shuffle*: from each number goes exactly one arrow, and at each number arrives exactly one. An arrow may lead from a number to itself. At each turn one draws finitely many arrows, at least one, such that no two arrows leave the same number and no two arrive at the same number.

:::piece cycles
:::

*Press a number, then the number to which its arrow should go. Try to make a chain that never closes.*

After finitely many arrows there are closed rings and open chains. If you follow the arrows of a shuffle from some number, either you come home after some steps, and you have walked round a ring, or you never come home.

:::try rings
Show that I can force all of this at once: the arrows make a shuffle, everybody comes home, and for each length $n = 1, 2, 3, \dots$ there are infinitely many rings of the length $n$.
+++ A hint
At any moment there are only finitely many open chains. How does one get rid of them?
+++ Ours
At my turn number $n$ I do three things. First I close every open chain: I draw an arrow from its last number to its first. Then, if the number $n$ still has no arrow, I draw one from $n$ to itself. Then I take numbers that nobody has touched yet and make one new ring of each of the lengths $1, 2, \dots, n$.

So after my turn number $n$ the number $n$ lies in a ring, and a ring never changes any more. In the end each number has its arrows, and everybody comes home. And for each length a new ring was made at all turns from some turn on.
:::

You could have drawn a million arrows each time. At your first turn you can prescribe as many rings as you like, finitely many, with the numbers that stand in them. But suppose that somebody rubs out the numbers and leaves only the points and the arrows.

:::try same
Two games have been played, and I have followed my plan both times. Show that after the numbers have been rubbed out, one cannot tell the two drawings apart.
+++ Ours
Each drawing consists of rings only. For each $n$ both have infinitely many rings of the length $n$, and these stand on a list. So pair the first ring of the length $n$ in one drawing with the first in the other, the second with the second, and so on. Rings of the same length look the same. So the points of one drawing can be laid on the points of the other, and the arrows on the arrows.
:::

*You draw as you please, and I still decide everything but the names.*

This is a strange object, by the way. A shuffle $s$ has a *square root* if there is a shuffle $t$ such that $t$, done twice, is $s$. Many shuffles have none. Suppose that $s$ exchanges two numbers and leaves all others where they are. Then there is no such $t$. For if $t$ led one of the two to a third number $c$, then $s$ would lead $c$ to where $t$ leads the other one, and not to $c$. So $t$ would exchange the two or leave them, and done twice it would leave them.

:::try roots
Show that the shuffle which I force has a square root, a third root, and a root of every order $k$.
+++ A hint
Walk round a ring of the length $nk$ in steps of $k$. What do you see?
+++ Ours
In steps of $k$ a ring of the length $nk$ falls apart into $k$ rings of the length $n$. Read this backwards. Take $k$ rings of the length $n$,
$$a_1 \to a_2 \to \dots \to a_n, \quad b_1 \to b_2 \to \dots \to b_n, \quad \dots$$
and make one ring of them: first all the numbers with the index $1$, one from each ring, then in the same order all those with the index $2$, and so on. In this ring $k$ steps lead from each number to the next one in its old ring, and from the last one, with the index $n$, back to the first. (For $n = 1$ they lead from each number to itself.) For each $n$ there are infinitely many rings of the length $n$, so they can be divided into groups of $k$, and nobody is left over.
:::

## Lines at will

Now we draw points and lines. At each turn one adds finitely many new points, at least one, and decides for each of them to which other points it is joined by a line. Between two points that are there already nothing changes any more.

I should like to have this in the end: *for any two finite groups $U$ and $W$ of points, without a common point, there is a further point that is joined to all of $U$ and to nobody in $W$.* Call such a drawing *obliging*.

:::try oblige
How do I force it? Then let two obliging drawings be given, each with its points on a list. Show that one can be laid on the other, points on points and lines on lines.
+++ A hint
At my turn there are only finitely many points. How many pairs $U, W$ do they have?
+++ Another hint
For the second part go to and fro. Take the first point of the one drawing that has no partner yet, and look for a partner in the other one. Then exchange the drawings.
+++ Ours
At my turn I take all pairs $U, W$ of groups among the points that are there, finitely many, and add for each pair a new point that is joined to $U$ and to nobody else. Every pair of finite groups is there at some turn of mine.

*To and fro.* Suppose that finitely many points of the one drawing already have partners in the other, such that lines go with lines. Take the first point $x$ of the first drawing that has no partner. Let $U$ be the partners of the points to which $x$ is joined, and $W$ the partners of the others. As the second drawing is obliging, there is a further point $y$ that is joined to all of $U$ and to nobody in $W$. Make $x$ and $y$ partners. Now take the first point of the *second* drawing without a partner, and look for a partner in the first one in the same way. Go on, in turns. Each point of either drawing has its turn at last. In the end all have partners, and two points are joined exactly if their partners are.
:::

So again all our games lead to the same drawing, and it does not matter in the least what you do. This drawing [is well known](A:logic.models.random-graph), and it keeps turning up where nobody expects it. Here are two places.

- *Digits.* The points are the numbers $0, 1, 2, 3, \dots$ Write the larger of two numbers in the binary system, as a sum of different powers of $2$. The smaller number $m$ is joined to it if $2^m$ occurs in this sum. So $1$ is joined to $6 = 2^1 + 2^2$, and $0$ is not.
- *Primes.* The points are the primes $5, 13, 17, 29, 37, \dots$ that leave the remainder $1$ when divided by $4$. Two of them, $p$ and $q$, are joined if some square leaves the same remainder as $p$ when it is divided by $q$. (It does not matter which of the two one calls $p$. That is [a theorem of Gauss](A:nt.reciprocity.reciprocity).)

:::piece same
:::

*Press a point on either side. The picture looks for a partner on the other side, so that lines go with lines. It has room for seven pairs, and it looks no further than $400\,000$. If it finds no partner there, a larger one exists all the same, as the next task shows.*

:::try digits
Show that the drawing with the digits is obliging.
+++ A hint
You need a number in whose sum certain powers of $2$ occur and others do not. And it should be larger than all points of $U$ and $W$.
+++ Ours
Let $N$ be larger than all numbers in $U$ and $W$, and let $z$ be the sum of $2^N$ and of all $2^u$ with $u$ in $U$. Then $z > N$, so $z$ is larger than all points of $U$ and $W$ and is none of them. In the sum of $z$ the power $2^u$ occurs for $u$ in $U$, and $2^w$ does not occur for $w$ in $W$. So $z$ is joined to all of $U$ and to nobody in $W$.
:::

For the primes one needs a prime that leaves prescribed remainders: when divided by each $u$ in $U$ the remainder $1$, which is that of a square, when divided by each $w$ in $W$ one that no square leaves, and $1$ when divided by $4$. For each $w$ there is such a remainder. The numbers $a$ and $w - a$ have squares with the same remainder, so the $w - 1$ remainders other than $0$ have at most $\frac{w-1}2$ squares. As $4$ and the different odd primes have no common factors, [these wishes can be put together](A:grp.products.crt-congruences) to one remainder for the product of all these numbers. This remainder is odd and is not divisible by any of the primes, so it has no common factor with the product. And then [Dirichlet's theorem](A:nt.analytic.dirichlet) says that infinitely many primes leave this remainder. So there is one outside $U$ and $W$, and the primes are obliging too. Digits and primes make the same drawing!

In 1937 Wilhelm Ackermann had [a relative of the drawing with the digits](https://en.wikipedia.org/wiki/Rado_graph). Paul Erdős and Alfréd Rényi found in 1963 that chance produces the same drawing: take infinitely many points that fit on a list, throw a fair coin for each pair of them, each throw independent of the others, and join the pair if it shows heads. With probability $1$ the result is obliging.

# One series for everything
@ What can be forced if there are too many wishes for a list?

So far there was a turn for each demand. The fractions, the finite rows, the pairs $U, W$, all of them fit on a list. What if the demands do not?

Now we write a row of real numbers $a_1, a_2, a_3, \dots$ in turns, each time finitely many. We read it as a series
$$a_1x + a_2x^2 + a_3x^3 + \cdots$$
and look at its sums $s_n(x) = a_1x + \dots + a_nx^n$ on the interval from $0$ to $1$. The well-known series of the sine is made for one function. On our interval its sum up to the power $x^n$ differs from the sine by at most $\frac1{(n+1)!}$, [by Taylor's theorem](A:ana.deriv.taylor), because all derivatives of the sine lie between $-1$ and $1$. So the curves of its sums come closer and closer to the sine on the whole interval, and to nothing else. I want something different. I want the sums to come close to *every* continuous function on the interval that is $0$ at $0$. Close to the sine at one time, then close to a zigzag, then close to the outline of a mountain, and to each of them again and again, closer each time.

There is only one series. And curves do not fit on a list.

:::try one
Begin with one curve. The numbers $a_1, \dots, a_m$ stand there, written by whomever. Let $f$ be a continuous function on $[0, 1]$ with $f(0) = 0$, and let $\varepsilon > 0$. Show that I can continue the row by finitely many numbers such that a sum comes within $\varepsilon$ of $f$ on the whole interval. You may use a theorem of Weierstrass: [every continuous function on a closed interval from $a$ to $b$ can be approximated by polynomials](A:ana.integral.weierstrass) as closely as one likes, on the whole interval at once.
+++ A hint
The sum so far is a polynomial $s_m$ that you cannot change. What is left to do is $g = f - s_m$. But you may use only powers from $x^{m+1}$ on, and Weierstrass does not promise you this.
+++ Another hint
Make $y = x^{m+1}$ the new variable. What is $g$, as a function of $y$?
+++ Ours
Let $g = f - s_m$. It is continuous, and $g(0) = 0$. For $y$ in $[0, 1]$ let $h(y) = g\bigl(y^{1/(m+1)}\bigr)$. This is continuous, and $h(0) = 0$. By Weierstrass there is a polynomial $r$ with $|r(y) - h(y)| \le \frac\varepsilon2$ on $[0, 1]$. In particular $|r(0)| \le \frac\varepsilon2$. So the polynomial $r(y) - r(0)$ has no constant term and is within $\varepsilon$ of $h$. Put $y = x^{m+1}$ again. We get a polynomial in the powers $x^{m+1}, x^{2(m+1)}, \dots$ that is within $\varepsilon$ of $g$ on $[0, 1]$. Its coefficients are what I write (and $0$ for the powers between them, and one more $0$ if there is nothing to write).
:::

So the past does no harm. However you have spoiled the beginning, the high powers can repair it, though they are all tiny near $0$. This is the room that each move leaves to the next.

:::piece series
:::

*Shape the curve with the five points, and let the series follow it. Then shape another one. Nothing that has been written is taken back.*

:::try every
Now force all curves at once. With a list!
+++ A hint
The curves do not fit on a list. But one need not hit a curve exactly.
+++ Ours
The polynomials without a constant term and with fractions as coefficients fit on a list. So do the pairs $(r, k)$ of such a polynomial $r$ and a number $k = 1, 2, 3, \dots$ At my turn number $n$ I take the pair number $n$ and continue the row so that some sum is within $\frac1k$ of $r$.

Let $f$ be any continuous function with $f(0) = 0$, and let $k$ be given. By Weierstrass there is a polynomial within $\frac1{3k}$ of $f$. Its constant term is at most $\frac1{3k}$ in size, so without it the polynomial is within $\frac2{3k}$. Changing its coefficients a little, one gets a polynomial $r$ on the list that is within $\frac1k$ of $f$. So at some turn a sum was within $\frac2k$ of $f$. This holds for each $k$, and for all larger ones too, so it happened at infinitely many turns.
:::

:::law One series
There is a row of real numbers $a_1, a_2, \dots$ with this property: for each continuous function $f$ on $[0, 1]$ with $f(0) = 0$ and each $\varepsilon > 0$ there are infinitely many $n$ such that $|a_1x + \dots + a_nx^n - f(x)| \le \varepsilon$ for all $x$ in $[0, 1]$.
:::

Michael Fekete found such a series, and [Julius Pál reported it in 1914](https://en.wikipedia.org/wiki/Universal_Taylor_series). Many "universal" things of this kind have been found since.

The trick for the list is worth keeping. There were too many wishes. But each of them was near to one of the wishes on a list, and near was enough, because the error can be shared. For the error $\varepsilon$ take $k$ with $\frac2k < \varepsilon$. A polynomial on the list is within $\frac1k$ of the curve, and a sum of the series is within $\frac1k$ of the polynomial.

:::read R:dev.top.most.one-bound.hair-wide-targets | Targets as narrow as a hair stand on an endless road. Can equal strides hit infinitely many of them?
Here a small change of the stride is the room. A whole interval of strides hits a target far away. Inside this interval one can choose a smaller one whose strides also hit some later target, if that is far enough away.
:::

:::try nowhere
What does such a series do at a single point, for instance at $x = \frac12$? For which $x$ does it converge?
+++ Ours
Let $0 < x_0 \le 1$, and let $c$ be any number. The function $f(x) = c\,\frac x{x_0}$ has the value $c$ at $x_0$. So the sums come as near to $c$ as one likes at $x_0$, again and again, and that for *each* $c$. They do not converge there. And a power series that converged at some number $z$ with $|z| = r > 0$ [would also converge](A:ana.series.radius) at all positive numbers $x$ below $r$. For its terms $a_nz^n$ would tend to $0$, so there would be a number $C$ with $|a_n|r^n \le C$ for all $n$, and then $|a_nx^n| \le C\bigl(\frac xr\bigr)^n$. So it converges only at $x = 0$.

It is the worst power series that one can think of, if one asks for convergence. And it knows more than all the good ones.
:::

:::try split
Let any series $c_1x + c_2x^2 + c_3x^3 + \cdots$ with real coefficients be given, for instance the one in which all $c_n$ are $1$. Show that it is the sum of two series of this kind: $c_n = a_n + b_n$ for each $n$, and both rows have the property of the law.
+++ A hint
Play against nobody. When you write $a_n$, you have also written $b_n$.
+++ Ours
Let $c_1, c_2, \dots$ be the given coefficients. Write the numbers $a_n$ in blocks, and always put $b_n = c_n - a_n$. In the first block choose the $a_n$ so that a sum of the first series fulfils the first demand on the list. In the second block choose the $b_n$ so that a sum of the *second* series fulfils the first demand, and take $a_n = c_n - b_n$. In the third block it is the turn of the first series again, with the second demand, and so on. By the first task each block can be found, whatever stands there before. So both series fulfil all demands.
:::

Here the two writers have become one person who plays both parts, and both have won. So each series, however tame, is made of two that come near to every continuous curve on $[0, 1]$ which begins at $0$.

:::read R:dev.ana.second-proofs.nowhere.one-more-wish | Can a continuous function have no derivative anywhere?
Another thing that nobody can draw and that is easy to force: a continuous function that has no finite derivative at any point. There a turn adds a zigzag that is finer than all before.
:::

# Cut the stick
@ What does it help when nobody plays?

Now something quite different. Take the stick from $0$ to $1$, with both ends. Cut it into two pieces, for instance at $\frac12$. To which piece does the point $\frac12$ belong? It belongs to one of them, and then the other one has an end that is missing. It is a *closed* piece that has all its ends. Can one cut the stick into closed pieces so that no point is lost and no point belongs to two of them?

:::try two
Show that it cannot be done with two pieces, even if a piece may be any closed set and not only an interval: the stick is not the union of two closed sets $A$ and $B$ that are not empty and have no common point.
+++ A hint
Let $0$ belong to $A$. How far can you walk to the right from there and stay in $A$?
+++ Ours
Let $0$ belong to $A$, and let $z$ be the largest number such that all points from $0$ to $z$ belong to $A$. There is a largest one, because $A$ is closed. As $B$ is not empty, $z < 1$. Then to the right of $z$ there are points of $B$ as near to $z$ as one likes. As $B$ is closed, $z$ belongs to $B$. But it belongs to $A$.
:::

:::try few
And with three pieces, or a thousand?
+++ Ours
The union of finitely many closed sets is closed. So take one piece as $A$ and the union of all others as $B$.
:::

A union of infinitely many closed sets need not be closed. So there is still hope. The single points are closed pieces, and all points together make the stick, but these are more pieces than fit on a list. So the question is: *can the stick be cut into a list of closed pieces, at least two?*

:::piece cut
:::

*Press on a gap and lay a piece into it. Only the eight widest gaps can be pressed one by one. Can you close a gap?*

:::try gap
What do you see? Why does this not yet prove that it is impossible?
+++ Ours
A gap lies between two pieces, and the ends of the gap belong to these pieces. A new piece may not touch them, or one point would belong to two pieces. So it leaves a new gap on either side. After finitely many turns there are gaps, always one fewer than there are pieces.

But we go on for ever. In the end every point might be covered. In the first gap we could lay a piece that covers nearly all of it, then in the remaining gaps again, so that the gaps have no length left in the end. And the pieces need not even be intervals. What remains may be a dust, and we would have to cover the dust as well.
:::

Suppose now that somebody claims to have done it. They have closed pieces $F_1, F_2, F_3, \dots$, no two with a common point, at least two of them not empty, and together they are the stick. Nobody plays here. The pieces are given, and we are looking for the mistake.

Here [Baire's theorem](A:top.most.baire) helps, if one reads it backwards.

:::try backwards
Each point of a complete world has written down one of the numbers $1, 2, 3, \dots$ For each $n$ the points that have written $n$ form a closed set. The world is not empty. Show that in some ball all points have written the same number.
+++ Ours
Let $F_n$ be the set of the points that have written $n$. If none of these closed sets contained a ball, there would be a point that belongs to none of them. But each point has written a number. So one $F_n$ contains a ball.
:::

It does not matter if some sets overlap: *if a list of closed sets fills a complete world that is not empty, one of them contains a ball.* So one of the pieces contains an interval. That is not much. We knew that pieces may contain intervals.

Say that a point *has room* if some interval round it lies in one single piece. (For the ends $0$ and $1$ of the stick an interval to one side is enough.) Points with room are harmless. Let $D$ be the set of all points of the stick *without* room.

:::try rest
Show that $D$ is closed, and that it is not empty.
+++ A hint
If all points had room, look at one piece and at the rest of the stick.
+++ Ours
If a point has room, then all points near it have room too, in the same piece. So the points with room have intervals around them that are free of $D$, and $D$ is closed.

Suppose that all points had room. Take a piece $F$ that is not empty, and let $G$ be the union of all others, which is not empty either. A point of $F$ has an interval round it in $F$, so free of $G$. Hence $G$ is closed. The stick would be the union of two closed sets without a common point, and we have seen that this is impossible.
:::

Now comes the step on which everything turns. $D$ may be a dust, without any interval in it. But it is *a world of its own*. If points of $D$ crowd together, they tend to a point of the stick, and this one belongs to $D$, since $D$ is closed. So $D$ is a complete world. The pieces fill it: $D$ is the union of the closed sets that the pieces $F_1, F_2, \dots$ have in common with $D$. So read the theorem backwards *in this world*. One of these sets contains a ball of $D$. In plain words:

*There are an interval $J$ without its ends, in which there are points of $D$, and one piece $F$ such that all points of $D$ in $J$ belong to $F$.* (If $J$ reaches beyond the stick, we speak only of the points of the stick in $J$.)

:::try swallow
Show that then *all* points of $J$ belong to $F$. Why is this the end?
+++ A hint
Suppose that a point $y$ of $J$ belongs to another piece $G$. Walk from $y$ towards a point of $D$ in $J$, and stop where you leave $G$.
+++ Ours
Let $y$ be a point of $J$ in another piece $G$, and let $b$ be a point of $D$ in $J$, say to the right of $y$. Then $b$ belongs to $F$ and not to $G$. Let $z$ be the largest number such that all points from $y$ to $z$ belong to $G$. As $G$ is closed, $z$ belongs to $G$, and so $z < b$. Hence $z$ lies in $J$. No interval round $z$ lies in $G$, or $z$ would not be the largest such number. And none lies in another piece, for $z$ is in $G$. So $z$ has no room, it is a point of $D$ in $J$, and it belongs to $F$. But it belongs to $G$, a contradiction.

So $J$ lies in $F$. Then every point of $J$ has room, also the point $b$ of $D$. This is impossible. So nobody can have cut the stick in this way.
:::

:::law The stick
The interval $[0, 1]$ is not the union of finitely or countably many closed sets, at least two of them not empty, of which no two have a common point.
:::

This is [a theorem of Wacław Sierpiński from 1918](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/spaces-which-cannot-be-written-as-a-countable-disjoint-union-of-closed-subsets/D24FAD263DF49239740F1A548826CA1B). What did Baire's theorem do here? It did not find a point that somebody had wished for. It took a statement of the form "each point lies in some piece", in which every point has its own piece, and turned it into "all points of a whole neighbourhood lie in *the same* piece". The proof of the theorem is a game, and one of the two always wins it. So if there is a list of closed sets that nobody can avoid, one of them is not thin.

And it did so where one would expect it least, on a dust. *When you know what is harmless, look at the rest, and begin again in the rest as in a world of its own.*

:::read R:dev.top.most.vanishing-derivative.name-a-point | A function on the line has derivatives of every order, and at each point one of them is zero. Is one of them zero everywhere?
The same walk into the dust, with a function in place of the stick. At its end stands a polynomial.
:::

:::answer 2
**Two people write one number together. Who decides what it becomes?** You have seen the game with rings, drawings and curves, and a proof in which nobody played. What would you add to your answer?
:::

# Where turns do not help
@ What can writing in turns not decide?

A rule is understood when one knows where it ends. This one ends in four places.

## Chance is another writer

Let the digits be thrown with a fair die that has ten sides, each throw independent of the others. A given beginning of $n$ digits then comes with the probability $\frac1{10^n}$, and this is the length of its interval. So to throw the digits is to choose a number between $0$ and $1$ evenly. (The numbers with two rows do not matter, for they have the probability $0$.) With probability $1$ [each digit has its fair share](A:prob.limits.normal-numbers): among the first $n$ digits about $\frac n{10}$ are sevens, and the share tends to $\frac1{10}$ as $n$ grows.

:::try share
Now let this be your wish: "the share of the sevens tends to $\frac1{10}$". Show that I can spoil it. What does this say about the word *small*?
+++ Ours
At each turn I write at least one seven, and I go on with sevens until more than half of all the digits are sevens. So the share is above $\frac12$ again and again, and it does not tend to $\frac1{10}$. By our theorem the rows that you wish for form a small set. And yet a row that is thrown with the die belongs to this set with probability $1$.
:::

So *small* does not mean *rare*. Chance asks how often a thing happens. The game asks whether one can still get there. A set can be nearly everything for the one and nearly nothing for the other. Sometimes they agree: the die too writes every finite row at some time, with probability $1$. But one must ask each time.

:::read R:dev.top.most.two-mosts.halving-the-umbrellas | Do most coin tosses obey the law of large numbers?
The line falls into two heaps. One is nothing in the sense of length, the other is nothing in the sense of the game.
:::

## A wish that nobody controls

There are wishes that I can spoil and wishes that you can fulfil. Is each wish of one of the two kinds? You might think so, since at the end of a game one of us has won.

Here is a wish with a switch in it. Suppose that a set $S$ of rows has this property: *if one changes a single digit of a row by $1$, the row passes from $S$ out of it, or from outside into $S$.* So each digit, however far away, can turn the result round.

:::try switch
Let $S$ be such a wish. Show that I have no plan that always spoils it, and that you have none that always fulfils it. Use what a plan is worth.
+++ A hint
Exchange the first digit in all rows: $0$ with $1$, $2$ with $3$, $4$ with $5$, $6$ with $7$, $8$ with $9$. What becomes of $S$? What becomes of a thin set?
+++ Ours
This exchange turns each thin set into a thin set: take a beginning, with one digit more if it is empty. Exchange its first digit, continue it so that it leaves the old set, and exchange back. So small sets become small sets. And it turns $S$ into the set of all rows outside $S$.

If I had a plan, $S$ would be small. Then the rows outside $S$ would form a small set too, and so would all rows together. But they do not.

If you had a plan, there would be a beginning $p$ such that the rows that begin with $p$ and are outside $S$ form a small set. Now exchange in the same way the digit that comes right after $p$. Again thin sets become thin sets: a beginning that does not reach this place is first continued until it does. So the rows that begin with $p$ and lie in $S$ form a small set, too. Then all rows that begin with $p$ form a small set, and they do not.
:::

Is there such a wish? Call two rows related if they differ at finitely many places only. Choose from each family of related rows one member. Let $S$ contain a row if its differences from the chosen member of its family, added up over all places, give an even number. This does what we want. But we had to choose one member from each of infinitely many families, without any rule, and more families than fit on a list. This is the *axiom of choice*. Can one also build such a wish step by step, from beginnings?

:::try simple
Let $B_p$ be the set of all rows that begin with $p$. Call a wish *simple* if one can make it from the sets $B_p$ by taking unions of lists and complements, again and again. Show that for a simple wish one of us has a plan.
+++ A hint
Show that a simple wish is nearly a union of sets $B_p$: the rows that belong to only one of the two form a small set.
+++ Another hint
What does the complement of a union $U$ of sets $B_p$ look like? Take all $B_p$ that have no row in common with $U$.
+++ Ours
Say that a wish is *nearly open* if there is a union $U$ of sets $B_p$, perhaps of none, such that the rows that belong to only one of the two form a small set. Each $B_p$ is nearly open. For a list of nearly open wishes take the union of their sets $U$. The errors form a small set again, a list of lists being a list.

For a complement let $V$ be the union of all $B_p$ that have no row in common with $U$. The rows that are in neither $U$ nor $V$ form a thin set: given a beginning $q$, either $B_q$ is one of the sets in $V$, or some row of $U$ begins with $q$, and then $q$ can be continued to a $q'$ with $B_{q'}$ inside $U$. So the complement of $U$, and with it that of the wish, is $V$ up to a small set.

Hence each simple wish is nearly open. If $U$ is empty, the wish is small, and I have a plan. If not, $U$ contains some $B_p$, all but a small set of the rows in $B_p$ belong to the wish, and you have a plan.
:::

So a wish with a switch can never be simple. The wishes with digits in our examples all were. Take the share of the sevens: for each $k$ there is a number $N$ such that for all $n \ge N$ the share among the first $n$ digits is within $\frac1k$ of $\frac1{10}$. For fixed $k$ and $n$ this is a union of finitely many sets $B_p$, and the words "for each" and "there is" stand for lists and complements.

## Too many wishes

I have as many turns as there are numbers $1, 2, 3, \dots$ So I can deal with a list of thin sets. How far can one go beyond a list?

:::try many
Show that thin sets can fill everything if there are as many of them as there are rows. Where does my plan break?
+++ Ours
Take for each row $x$ the set that contains only $x$. It is thin, and together these sets contain all rows. My plan breaks because I would need a turn for each row, and there are more rows than turns.
:::

And between the two? Are there collections of thin sets that are larger than a list and smaller than the collection of all rows, and can such a collection fill everything? This question has a strange fate. The usual axioms of mathematics, if they do not contradict themselves, do not decide whether there is any size in between. Kurt Gödel showed that [one may assume that there is none](A:logic.sets.constructible-gch), and Paul Cohen that [one may assume that there is one](A:logic.forcing.not-ch). Cohen's method of 1963 is a relative of our game: a new object is written in finite steps, and each demand is dealt with at one of them.

If there is no size in between, the question has no object: a smaller collection is a list, and it does not fill everything. One can also assume that there are sizes in between, together with an axiom named after Donald Martin. Then [no collection of such a size](A:logic.forcing.baire), made of closed sets without an interval, fills the line, and not even a piece of it. The same is then true for thin sets of rows. For add to the numbers of a thin set all numbers that have some of them as near as you like. This gives a closed set of numbers from $0$ to $1$, and it contains no interval. For an interval in it would lie between $0$ and $1$, so it would contain the interval of some beginning, and in this one that of a longer beginning $p$ with which no row of the thin set begins. Inside the interval of $p$, its ends left out, all rows of a number begin with $p$, so there is no number of the thin set. Now some number between $0$ and $1$ lies in none of these closed sets, and its rows lie in none of the thin sets. So under each of these two assumptions the smaller collections fail. We have not shown that this must be so under others.

## A given number

The most important limit is the simplest one. I can write a number in which every finite row of digits occurs. Nearly every number, in the sense of the game and in the sense of the die, is of this kind. But show me a number that was not made for the purpose, $\pi$ or $\sqrt2$. Is it of this kind? The theorem is silent. It speaks about what one can force while one is writing, and $\pi$ has been written already.

:::try wrong
Somebody says: "Most numbers contain my telephone number. So $\pi$ probably does." Somebody else says: "Most numbers contain my telephone number. So there is one that does, does not begin with $0.3$, and is no root of a polynomial with integer coefficients that are not all $0$." Which of the two conclusions follows from what is said about most numbers and from our results, if nobody looks at the digits of $\pi$?
+++ Ours
The second. Each of the three demands can be met: the first by writing the telephone number at some turn, the second by the first digit, the third by going through a list. So there is a number that meets all of them. The first conclusion does not follow. Perhaps one finds a particular telephone number in $\pi$ by looking, and then one knows it. But what is said about most numbers gives no probability for this one fixed number. From "most" one learns that something exists. If one knows only that most numbers have a property, one does not know whether a given number such as $\pi$ has it.
:::

# Your turn
@ What would you write, and which list would you go through?

In each of these problems somebody has to choose what is written, or in which world one looks for a ball. Open the hints late.

## Four problems

:::try queue
**A queue without gaps.** Two people arrange points in a row, from left to right. At each turn one adds finitely many new points, at least one, wherever one likes: between two points that are there, before the first or after the last one. Show that one of them can force the result, up to the names of the points. Which familiar row is it?
+++ A hint
What could one demand of the row that can be met at each turn for all points that are there?
+++ Another hint
Go to and fro, as with the obliging drawings. Which place must be free for the next point?
+++ Ours
At each of my turns I put a new point between any two neighbours, one before the first and one after the last. In the end there is a point between any two points, and there is neither a first nor a last one.

Two such rows are the same up to the names, by going to and fro as with the drawings. Only one step is new: the next point lies between two points that have partners, or before all of them, or after all. In the other row there is a point at the corresponding place, for that is just what was forced.

The fractions, in their usual order, are such a row. So the result is always [the row of the fractions](A:logic.models.dense-orders), even if you have put your points as crookedly as you could.
:::

:::try summands
**Two wild numbers.** Let $K$ be a small set of real numbers: it lies in the union of a list of closed sets that contain no interval. Show that every real number $t$ is a sum of two numbers that are both outside $K$. Conclude that every number, $\frac12$ for instance, is the sum of two numbers in each of which every finite row of digits occurs. (One of the two may be negative.)
+++ A hint
You are looking for one number $x$. What must $x$ avoid?
+++ Ours
We want $x$ outside $K$ with $t - x$ outside $K$. So $x$ must avoid $K$ and the set of all $t - k$ with $k$ in $K$. The second set is $K$, turned round and shifted. It is small as well. Together they are small, for two lists make one list. By Baire's theorem the line is not small. So there is such an $x$, and $t = x + (t - x)$.

For the conclusion let $K$ be the set of numbers whose digits after the point, in one of the ways to write the number, lack some finite row $w$. For one $w$ this set contains no interval. For inside any interval we find all numbers with a certain sign, a certain whole part and certain first digits. Among them take the one that goes on with $w$ and then with $010101\dots$ It can be written in one way only, and $w$ occurs there. The set is also closed: let numbers $x_1, x_2, \dots$ with such digits tend to $x$. Infinitely many of them have the same sign and the same whole part, and among these infinitely many have the same first digit, among these infinitely many have the same second digit, and so on. This gives digits of $x$ that lack $w$. And the finite rows $w$ fit on a list.
:::

:::try discs
**A floor of round tiles.** Can the whole plane be covered with round tiles, that is, discs with their rims, of any sizes greater than $0$, so that no two have a common point?
+++ A hint
How many tiles can there be at most?
+++ Another hint
Look at the plane along a line.
+++ Ours
No. Each tile contains a point whose two coordinates are fractions. These points fit on a list, and no two tiles share one. So the tiles fit on a list too.

There must be at least two tiles, for one disc is not the plane. Take a point in each of two different tiles, and the stick between them. Each tile has a closed part of this stick, an interval, a single point or nothing. No two of these parts have a common point, together they are the stick, and at least two are not empty. This contradicts the theorem on the stick.
:::

:::try words
**No rule at all.** Two people draw arrows of *two* colours, red and blue, on the numbers $1, 2, 3, \dots$, so that in the end there are two shuffles $r$ and $b$. A *word* is a finite row of steps, each of them forwards or backwards along a red or a blue arrow, such as: red forwards, blue forwards, red backwards. It is not allowed that a step is followed at once by the same step taken back. Show that I can force this: no word, except the empty one, leads *every* number back to itself.
+++ A hint
Take one word. It is enough that one number is not led back.
+++ Another hint
Take numbers that nobody has touched, and lay the arrows along the word.
+++ Ours
Put all words except the empty one on a list. At my turn number $n$ I take the word number $n$. It has some number $k \ge 1$ of steps. I take $k + 1$ numbers $x_0, x_1, \dots, x_k$ that nobody has touched, and draw for each $i$ an arrow between $x_{i-1}$ and $x_i$, with the colour of step $i$: from $x_{i-1}$ to $x_i$ for a step forwards, and from $x_i$ to $x_{i-1}$ for a step backwards. Is this allowed? Two arrows of the same colour could leave the same number $x_i$ only if step $i$ goes backwards and step $i + 1$ goes forwards along the same colour. This is a step that is taken back at once, and it does not occur in a word. In the same way no two arrive at the same number. So the word leads $x_0$ to $x_k$, which is another number.

At the same turn I see to it that the number $n$ has a red and a blue arrow that leaves it, and one of each colour that arrives, drawing the missing ones to or from numbers that nobody has touched. So in the end there are two shuffles. They obey no rule at all: together they generate what is called a free group.
:::

## Still open

**The digits of $\pi$.** Nobody knows whether the digit $7$ occurs infinitely often among the digits of $\pi$, or of $\sqrt2$. [For $\pi$](https://arxiv.org/abs/2403.16761) this is open for every digit that one names, and for $\sqrt2$ too. Whoever writes a number in turns can force every finite row of digits, and of $\pi$ one cannot even show that the sevens never stop.

**How many are too many?** Can a collection of thin sets that is smaller than the collection of all rows fill everything? This is left open here, not by mathematics as a whole. We have seen two assumptions under which the answer is no. What other axioms say about it is studied in set theory. And whether one *should* add one of these axioms to the usual ones is a question that no proof from the usual axioms can settle.

:::answer 3
**Two people write one number together. Who decides what it becomes?** Answer for the last time. Say which wishes can be forced, by whom, what the world must be like, and what one learns from it when nobody plays.
:::

:::ours
**Our answer.** Nobody decides which number it becomes, for a single digit ruins any plan for one number. But each of the two can force properties, and the properties that can be forced can be described exactly. The one who answers can prevent the row from lying in a set if and only if the set is small, that is, if it lies in the union of a list of sets each of which can be left for good from every beginning. The one who begins can force the row into a set if and only if, after some beginning, all rows but a small set belong to it. For wishes that are built up from beginnings by lists one of the two always has a plan. With the axiom of choice there are wishes for which neither has one.

What can be forced may be very precise. With rings, with lines or with points in a row, one of the two decides everything but the names. And what cannot be put on a list may still be forced, if each wish lies near to one on a list and being near is enough.

Two things are needed: a turn for each demand, and a world in which what is written step by step is there at the end. In a complete world a list of closed sets that contain no ball never fills a ball. When nobody plays, this is what remains. If a list of closed sets does fill a complete world that is not empty, one of them contains a ball. The same holds for every closed part $D$ of the world that is not empty, even for a dust: one of the sets contains a ball *of $D$*, that is, all points of $D$ that are nearer than some distance to a point of $D$. It may be a different set for a different $D$.

One learns in this way that things exist, and often how to calculate one. But if one knows only that most real numbers have a property, one does not know whether a given number has it.
:::

:::found
- A plan against all fractions at once, one digit at a time
- What thin and small mean, and why no list of thin sets contains everything
- Why every plan, however cunning, can be replaced by a list
- A shuffle and a drawing that one player can force up to the names
- One series whose sums come near to every continuous curve on $[0, 1]$ that begins at $0$, again and again
- Why a stick cannot be cut into a list of closed pieces, and a floor not covered with round tiles that nowhere touch
- That small is not the same as rare, and that some wishes are in nobody's hand
:::
