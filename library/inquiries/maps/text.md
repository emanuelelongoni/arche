title: Everybody points at one
question: What can be said with sets and maps alone?
design: maps
needs: a map, its values, one to one and onto; finite and infinite sets; remainders on division
colour: #00553d
form: chapters

# Nine fingers
@ What does one know about a crowd if one knows only who points at whom?

Nine people sit round a table. At a sign each of them points at one person. Pointing at oneself is allowed, two may point at the same person, and nobody may point at two. Nothing else is known: no names, no reasons, no order at the table.

Is there anything that *must* be true of such a crowd, however they point?

:::piece crowd
:::

*Press a person, and then the one they are to point at.* With "All move" each walker goes to the place at which the finger there points. The fingers stay with the places. Two walkers may meet, and then they go on together for ever.

:::try ring
Begin with anybody, and go where they point, and on from there. Show that this walk must come back to a place where it has been, and that somewhere at the table people point at one another in a ring. A ring of two is a pair, and somebody who points at themselves is a ring of one.
+++ A hint
There are nine places, and the walk never ends.
+++ Ours
Among the first ten places of the walk two are equal, since there are only nine different ones. Take the first time that a place comes again. From its first visit to its second the walk has gone through different places, each pointing at the next, and the last one at the first. That is a ring.
:::

For this the crowd had to be finite, and not empty. Nothing else was used. Fingers never branch, so a walk has no choices, and a walk that comes back once goes round for ever.

:::try both
Suppose that nobody is left out: at everyone somebody points. Show that then no two people point at the same one. And the other way round: if no two point at the same one, then nobody is left out.
+++ A hint
Count fingers and people.
+++ Ours
There are as many fingers as people. If at each of the $n$ people at least one finger points, then $n$ fingers are used up with one for each, and nobody has a second. If no two fingers point at the same person, then $n$ fingers point at $n$ different people, and these are all.
:::

In that case the whole crowd consists of rings. For a walk that comes back must come back to its very first place. Otherwise the place where it meets itself would be pointed at from two sides, from outside and from within the ring.

## Who is left

Now let everybody move, again and again. In the piece the number of occupied places never grows. At some time it stops falling. When, and who is left?

:::try steps
Let there be $n$ places. Show:
1. If in one move the number of occupied places does not fall, then it never falls again.
2. After at most $n - 1$ moves it has stopped falling.
3. The places that are still occupied then are exactly those in the rings.
+++ A hint
Let $S_k$ be the set of the places that are occupied after $k$ moves. Can a place be in $S_{k+1}$ and not in $S_k$?
+++ Another hint
If $S_{k+1} = S_k$, then the people in $S_k$ point only at people in $S_k$, and nobody in $S_k$ is left out by them.
+++ Ours
A place in $S_{k+1}$ is where some walk arrives after $k + 1$ moves. Leave out the first step, and it is where another walk arrives after $k$. So $S_{k+1}$ is a part of $S_k$.

1. If the number has not fallen, then $S_{k+1} = S_k$. One more move does the same to both, so $S_{k+2} = S_{k+1}$, and so on.

2. At the beginning there are $n$ places, and there is always at least one. So the number can fall at most $n - 1$ times, and by the first part these falls come one directly after the other, with no pause.

3. A place in a ring is always occupied, as the walkers in the ring only change places. Conversely, let $S$ be the set that is left. Its people point into $S$, and everyone in $S$ is pointed at by someone in $S$. By the last task no two of them point at the same one, so $S$ consists of rings.
:::

Can it take all $n - 1$ moves? *Try to find the crowd of nine that needs eight.*

So one picture fits every finite crowd.

:::law What a finite crowd looks like
Let everyone in a finite crowd point at one member of the crowd. Then the crowd falls into pieces that do not point at each other. Each piece has exactly one ring, and everyone else in the piece reaches this ring after finitely many steps.
:::

*Proof.* Put two people into the same piece if their walks meet somewhere. If the walks of $a$ and $b$ meet and those of $b$ and $c$ do, then all three go round the same ring in the end, so those of $a$ and $c$ meet too. Everyone is in the same piece as the one they point at, so no finger leads from one piece to another. Each walk ends in a ring, and two walks that meet end in the same one. $\square$

What we call a crowd here is a set with a map from it to itself. A finger is an arrow from $x$ to $f(x)$, and "nobody points at two" is what makes it a map. To move twice is to form $f(f(x))$. So the picture speaks about every rule whatever that turns things of one kind into things of the same kind, as long as there are only finitely many: a shuffle, a program with a finite memory, the last three digits of the square of a number.

:::answer 0
Only who points at whom is known. Nobody has a name, a size or a place. **What can be said with sets and maps alone?** Give a first answer, however rough.
:::

# A book that must not be marked
@ How does one find a ring that one cannot see?

Here is a use for rings where nobody expects one. A book has the pages $0$ to $n$. On every page one number is printed, and each of them lies between $1$ and $n$. There are more pages than numbers, so some number is printed twice. *Find one.*

With a sheet of paper this is easy: one notes what one has seen. But the book is long, you have no paper, and the book belongs to a library, so you may not make marks in it. You may keep two bookmarks and a few numbers in your head.

:::try slowway
How would you do it without any idea? About how often do you have to look at a page?
+++ Ours
Put a finger on page $0$, and compare its number with that of every later page. Then do the same with page $1$, and so on. In the worst case one looks at each pair of pages, and that is about $\frac{n^2}2$ comparisons. With a million pages nobody lives long enough.
:::

Now let the book point. Page $x$ points at the page whose number is printed on it. Nobody points at page $0$, since $0$ is not printed anywhere. So start there, and walk.

:::try entrance
The walk from page $0$ has a beginning that it never sees again, and then a ring. Look at the page at which it enters the ring. Why does this solve the task, if one can find it?
+++ Ours
Two different pages point at the entrance: the last one before the ring, and the last one of the ring. The first exists because page $0$ is not in the ring: nobody points at it. So on both of them the same number is printed, the number of the entrance.
:::

The whole difficulty is that one does not notice when one has entered. In a ring all pages look alike. Here is the trick. Take two bookmarks, and put both at page $0$. The first goes one step at a time, and the second goes two.

:::piece marks
:::

*Let them go until they meet again.* Then put one of them back to page $0$, and let both go one step at a time.

:::try meet
Let the walk have $a$ steps before the ring, and let the ring have $r$ pages. Let $x_t$ be the page after $t$ steps.
1. When is $x_s = x_t$, for $s < t$?
2. Show that the slow bookmark and the fast one meet after at most $a + r - 1$ moves. Here $a \ge 1$.
3. They have met after $t$ moves. One goes back to page $0$, and the other stays at $x_t$. Show that they meet for the first time at the entrance.
+++ A hint
For the first part: both places must lie in the ring, and the difference must be made of whole rounds.
+++ Another hint
For the third part: after $s$ more steps they are at $x_s$ and $x_{t+s}$. Use the first part, and remember what $t$ has to do with $r$.
+++ Ours
1. Exactly if $s \ge a$ and $t - s$ is a multiple of $r$.

2. After $t$ moves they are at $x_t$ and $x_{2t}$. These are equal exactly if $t \ge a$ and $t$ is a multiple of $r$. Among the $r$ numbers $a, a+1, \dots, a + r - 1$ one is a multiple of $r$.

3. After $s$ steps they are at $x_s$ and $x_{t + s}$, and $t$ is a multiple of $r$. So they are equal exactly if $s \ge a$. The first time is $s = a$, and $x_a$ is the entrance. One step before, they stood on two different pages, and the same number was printed on both.
:::

How long does it take? The walk sees $a + r$ different pages, so $a + r \le n + 1$, and $t \le n$. The first round costs $t$ looks for the slow one and $2t$ for the fast one, the second round $2a$. That makes at most $5n$ looks. For a million pages that is at most five million looks in the place of five hundred thousand million, and no page has been marked.

Donald Knuth gave this method the name of Robert Floyd. Nobody has found it in Floyd's papers. It may be one of those ideas that belong to nobody.

## A ring behind a curtain

There is a stranger use. Take the number $6557$. It is not a prime, and we look for a divisor. Consider the crowd of the numbers $0, 1, \dots, 6556$, in which $x$ points at the remainder of $x^2 + 1$ on division by $6557$. From $2$ one walks
$$2, \ 5, \ 26, \ 677, \ 5897, \ \dots$$
Send a slow walker and a fast one, and after every move compute the greatest common divisor of $6557$ and the difference of their places. After the first move the places are $5$ and $26$, and the divisor is $1$. After the second and the third move it is $1$ again. After the fourth the walkers are at $5897$ and $1315$. The difference is $4582$, and the greatest common divisor of $4582$ and $6557$ is $79$. So $6557 = 79 \cdot 83$.

:::try curtain
The two walkers have not met. What has happened?
+++ A hint
Somebody who knew the divisor $79$ could look only at remainders on division by $79$. What would this person see?
+++ Ours
If two numbers have the same remainder on division by $79$, then so have the numbers at which they point, because $x^2 + 1$ may be calculated with remainders, and because $79$ divides $6557$. So behind the large crowd there stands a small one, of the $79$ remainders. Each member of it points at one, and while we walk in the large crowd, a shadow walks in the small one.

The small crowd has only $79$ places, so its rings come early. After four moves the two *shadows* have met. We cannot see the shadows. But "the shadows are at the same place" means that $79$ divides the difference, and that can be noticed without knowing $79$: the greatest common divisor is no longer $1$.
:::

John Pollard found this in 1975. The name of his method comes from the picture of a walk that runs into a ring: it looks like the Greek letter $\rho$. What matters for us is the shadow. Everyone in the large crowd has a place in the small one, and if $x$ points at $y$, then the shadow of $x$ points at the shadow of $y$. Call such a thing a *picture* of one crowd in another. It will come back, and then it will do more than find a divisor.

:::read R:dev.set.maps.quotient.what-a-map-forgets | What does a map forget?
A number forgets everything except its remainder, and the rule $x^2 + 1$ survives the forgetting. Which rules do? Open it if "the same remainder" was too quick.
:::

# Houses
@ What can a crowd do with its rings?

Each of six people owns a house. Each of them would perhaps rather have another one, and has put all six houses, the own one included, into an order, without ties. They may swap. Nobody has money, and nobody can be forced: whoever comes out worse than they were stays at home.

How should they swap? One could look for pairs who like each other's houses. Often there are none.

:::piece houses
:::

*Everybody points at the owner of the house that they like best among those that are left.* Press somebody who stands in a ring.

There is always a ring! That was the first thing that we learned about crowds. And a ring is exactly a swap in which everybody gets what they want most: each takes the house at which they point. They move in and leave with their houses. The others point anew, among the houses that are left, and there is a ring again.

:::law The rings decide
Finitely many people each own one house, and each has an order of all the houses without ties. Let rings swap and leave, one after the other, until nobody is left. Then no group of these people could do better among themselves: there is no way to hand out the houses that the group owned at the beginning inside the group, so that each of them gets at least as good a house as now, and somebody a better one. And this is the only way of handing out all the houses with this property.
:::

Why should that be so? The people of the first ring have got the best houses of all, each in their own eyes, so nobody can offer them anything. The people of the second ring could only be tempted by houses of the first, and those are gone for good. So it goes on. Two tasks make an argument of it. Number the rings in the order in which they leave.

:::try nobetter
Prove the first half. Suppose that a group could do better. Look, among those who would get a better house, at the one who left first, and call them Ada.
+++ A hint
Ada did not get the better house, because its owner had left in an earlier ring. So who is this owner, and what happens to them in the new plan?
+++ Another hint
Somebody in the group who left before Ada gets the *same* house as before. Follow the ring of the owner.
+++ Ours
In the new plan Ada gets a house that she likes better than her present one. When she pointed for the last time, she pointed at the best house that was left. So the better house was gone. It belonged to somebody, Ben, who had left in an earlier ring. As the group uses only its own houses, Ben belongs to the group.

Nobody in the group who left before Ada gets a better house in the new plan. They do not get a worse one either, and there are no ties, so they get the same one as before. Ben gets the house of the next one in his ring. So this next one is in the group too, and left before Ada too, and gets the same house as before. Go on round the ring: all of it belongs to the group, and everyone in it keeps the house of the first plan. But one of them had got the house of Ben. Now Ada has it as well. That cannot be.
:::

:::try onlyone
Prove the second half. Let the houses be handed out in another way. Find a group that could do better.
+++ A hint
Look at the first ring in which somebody does not get what the rings gave them.
+++ Ours
All the earlier rings get the same as before, so their houses are used up by them. The people in this ring get houses from among the others, and the best of those for each of them is the one at which they pointed. So each of them gets at most as good a house as by swapping in the ring, and at least one of them gets a worse one. So the people of the ring would do better to swap among themselves, and they need only their own houses for it.
:::

## Does it pay to lie?

Everyone has to say what they like. Could somebody get a better house by naming a wrong order? In the piece you can change the order of one of them, and see what they get.

:::law Lying does not help
If the rings decide, nobody can get a house that they really like better by giving a false order, whatever the others say.
:::

:::try lie
Prove it. Suppose that Ada, if she tells the truth, leaves in the ring number $k$. What can she change about the rings that leave before?
+++ A hint
Do the people in an earlier ring ever point at Ada?
+++ Another hint
It does not matter in which order one lets rings go that exist at the same time. A ring that is there stays there until it goes.
+++ Ours
The first ring does not contain Ada, and its people point at one another from the beginning. Whatever Ada says, they go on pointing so until they leave, since the houses at which they point belong to members of the ring, and these stay as long as the ring does. So their houses go to them, and never to Ada. When the first ring has gone, the same holds for the second, and so on up to the ring number $k - 1$. So whatever Ada says, she cannot get any of the houses that left in the rings before hers.

Among all the other houses she gets the best one by telling the truth, for that is the one at which she pointed.
:::

The idea of the rings is due to David Gale. Lloyd Shapley and Herbert Scarf published it in 1974, and Alvin Roth proved in 1982 that it does not pay to lie. Variants of it have been proposed for the exchange of donor kidneys, where somebody wants to give a kidney to a relative and has the wrong blood type. Nobody may sell one, but a ring can swap.

Look at what went into all this. Orders were used, so it is not a theorem about maps alone. But the step that could have failed, that there is always somebody to begin with, is the theorem on the nine people.

:::answer 1
A finite crowd has its rings, a walk finds them without a memory, and a ring is something that one can use. **What can be said with sets and maps alone?** Is there more to say about a finite crowd than its rings, and who runs into them?
:::

# The crowd without end
@ What is left of this if the crowd never ends?

Let the numbers $0, 1, 2, 3, \dots$ be the crowd, and let everyone point at the next one. Nobody points at $0$, and yet no two point at the same one. There is no ring. Both of the things that we proved first are wrong here.

But something is left. Consider a crowd, finite or not, in which *no two point at the same one*. Then one can also walk backwards without having a choice: to each person there is at most one who points at them.

:::try shapes
Which shapes can the pieces of such a crowd have? Find all of them.
+++ A hint
Take anybody. Walk forwards, and walk backwards as long as possible.
+++ Ours
Forwards the walk never stops. If it comes back to a place where it was, then it comes back to its start first, and the piece is a **ring**. Otherwise all places are different, and one walks backwards. Either this stops at somebody at whom nobody points. Then the piece is a **row with a beginning**, like $0, 1, 2, \dots$ Or it never stops. Then it is a **row without a beginning**, like all whole numbers, the negative ones too.

There are no others: rings of any finite length, rows with a beginning, and rows without.
:::

So among infinite crowds the old theorem has its exact place. If no two point at the same one, then nobody is left out exactly if there is no row with a beginning.

## Two crowds that point at each other

Now two crowds, $A$ and $B$. Everyone in $A$ points at somebody in $B$, and no two at the same one. Everyone in $B$ points at somebody in $A$, and again no two at the same one. So each crowd fits into the other. Do they fit exactly? Can one marry them off, each in $A$ with one in $B$, so that nobody is left?

If they are finite, this is a matter of counting. If they are infinite, counting says nothing. But one can put the two crowds into one room. Then there is *one* crowd, everyone in it points at one, and no two at the same one. We know its shapes.

:::piece rows
:::

*Here are the pieces that can occur.* For each of them choose whether everyone in $A$ marries the one they point at, or the one who points at them.

:::try marry
For which of the pieces do both choices work, and for which only one? Conclude that $A$ and $B$ can be married off.
+++ Ours
In every piece people from $A$ and from $B$ alternate. In a ring and in a row without a beginning both choices work: everyone in $A$ has one whom they point at, and one who points at them, both in $B$, and everyone in $B$ is used.

If a row begins in $A$, its first member has nobody who points at them. So everyone in $A$ has to marry the one they point at, and then nobody in the row is left. If it begins in $B$, everyone in $A$ has to marry the one who points at them, for otherwise the beginning in $B$ stays alone.

Make the right choice in each piece. To have a definite rule, let those in $A$ marry the one who points at them if the row begins in $B$, and in all other cases the one they point at.
:::

This is the [theorem of Cantor, Schröder and Bernstein](A:set.size.schroeder-bernstein). It usually appears as a theorem on the sizes of infinite sets. Here it has come out of the shapes of a crowd.

:::try interval
Let $A$ be all real numbers from $0$ to $1$, both ends included, and $B$ the same without the $1$. Match them one to one. Let each $x$ in $A$ point at $\frac x2$ in $B$, and each $y$ in $B$ at the same number $y$ in $A$.
+++ A hint
Which rows have a beginning? Who in $A$ has nobody who points at them?
+++ Ours
Nobody in $B$ points at the $1$ of $A$, and at all other numbers of $A$ somebody points. So only one row begins in $A$:
$$1 \to \tfrac12 \to \tfrac12 \to \tfrac14 \to \tfrac14 \to \cdots$$
where the numbers belong to $A$ and $B$ in turn. In this row everyone in $A$ marries the one they point at, so $1, \frac12, \frac14, \dots$ go to $\frac12, \frac14, \frac18, \dots$ The row does not reach any other number. Many rows begin in $B$, at the numbers above $\frac12$, and there those in $A$ marry the one who points at them, which is the same number. The $0$ makes a ring with the other $0$, and may marry it.

So the rule is: halve the numbers $1, \frac12, \frac14, \dots$, and leave all others where they are. The hole at $1$ has been pushed along the row until it was gone.
:::

:::read R:dev.set.maps.composite.the-way-back | When can a map be undone?
There one looks at maps between two sets, and at ways to go back. The crowd in which nobody is pointed at twice is the case that can be undone.
:::

# Half a step
@ Can one do half of a thing?

Everyone in a crowd points at one. Can one find *other* fingers, so that two steps along the new ones are always one step along the old ones? This would be half a step. In signs: given $f$, find $g$ with $g(g(x)) = f(x)$ for all $x$.

Begin with small rings.

:::piece half
:::

*Say where the half step takes the first person.* Everything that follows from it is drawn at once. For if $g(a) = b$, then $g(b)$ must be $f(a)$, and so on.

:::try rings
For which numbers does one ring with this number of people have a half step? When do several rings of four have one?
+++ A hint
In a ring of five, go three steps. Then do it again.
+++ Another hint
Let $g$ be a half step of a ring of four. How does a walk along $g$ look, and which of its places does $f$ visit?
+++ Ours
In a ring of odd length $r$ go $\frac{r+1}2$ steps at once. Twice this makes $r + 1$ steps, and that is the same as one.

For a ring of four, look at a walk along the half step: $x$, $g(x)$, $f(x)$, $g(f(x))$, … In it every second place belongs to the ring of $x$. Everyone in these rings is pointed at, so $g$ misses nobody in them, and its walk is a ring too, of some length $m$. If $m$ is odd, then taking every second place visits all of them, and one gets a ring of length $m$. If $m$ is even, one gets two rings of length $\frac m2$. So a ring of length four never comes from an odd $m$. It comes from $m = 8$, and then two of them come together.

So several rings of four have a half step exactly if their number is even. Put two of them on each other like a zip.
:::

The same argument works for every even length.

:::law Even rings come in pairs
Let every member of a crowd be pointed at by exactly one member, and let the crowd have a half step. Let $r$ be even. If there are only finitely many rings of length $r$, then their number is even.
:::

*Proof.* Let $g(g(x)) = f(x)$. As $f$ misses nobody and never points twice at the same one, the same is true of $g$. Take somebody in a ring of $f$ of length $r$. The walk along $g$ comes back after $2r$ steps at the latest, so it is a ring, of some length $m$. As in the task, $m$ is not odd, since an odd $m$ would give $m = r$. So $m = 2r$, and this ring of $g$ is made of two rings of $f$ of length $r$. Every ring of length $r$ is in exactly one such pair. $\square$

## A theorem without a formula

Here is a question that looks as if it needed analysis. *Is there a map $g$ from the real numbers to the real numbers with*
$$g(g(x)) = x^2 - 2 \quad \textit{for all } x\,?$$
It need not be given by a formula. It may jump as it likes. Who could look through all maps?

Let every real number $x$ point at $x^2 - 2$. This is a crowd, but not one of those in the theorem: $3$ and $-3$ both point at $7$, and nobody points at $-3$. All the same, the theorem helps.

:::try pairs
1. Find all rings of length two in this crowd. They are made of numbers with $f(f(x)) = x$ and $f(x) \ne x$.
2. Suppose that there is a half step $g$. Where does it take the two numbers of such a ring? Conclude that there is none.
+++ A hint
$f(f(x)) - x = x^4 - 4x^2 - x + 2$. The numbers with $f(x) = x$ are $2$ and $-1$, so one can divide by $x^2 - x - 2$.
+++ Another hint
Always $g(f(x)) = g(g(g(x))) = f(g(x))$. So if $x$ comes back after two steps along $f$, then what about $g(x)$?
+++ Ours
1. $x^4 - 4x^2 - x + 2 = (x^2 - x - 2)(x^2 + x - 1)$. So the numbers that we want are the two zeros of $x^2 + x - 1$,
$$a = \frac{-1 + \sqrt5}2, \qquad b = \frac{-1 - \sqrt5}2 .$$
They are different, and neither is $2$ or $-1$. As $f(a)$ also comes back after two steps and is not $a$, it must be $b$. So there is exactly *one* ring of length two.

2. Put $c = g(a)$. As $g(f(x)) = f(g(x))$ for all $x$, we get $f(f(c)) = g(f(f(a))) = g(a) = c$. If $f(c)$ were $c$, then $b = f(a) = g(c)$ would also be fixed by $f$, since $f(g(c)) = g(f(c)) = g(c)$. It is not. So $c$ belongs to a ring of length two, and there is only one. So $c = a$ or $c = b$.

If $g(a) = a$, then $f(a) = g(g(a)) = a$, which is false. If $g(a) = b$, then $g(b) = g(g(a)) = f(a) = b$, and so $f(b) = b$, which is false too. So there is no $g$.
:::

:::law No half of $x^2 - 2$
There is no map $g$ from the real numbers to themselves with $g(g(x)) = x^2 - 2$ for all $x$.
:::

The reason fits into three sentences. A half step would have to take every ring of two to a ring of two. There is only one, $a$ and $b$, and a ring of two cannot be halved within itself. So a half step would not know what to do with $a$.

Not one of infinitely many maps works, and all that we had to know was that a quadratic equation has two solutions. And it is not a matter of squares as such.

:::try square
Find a map $g$ from the real numbers to themselves with $g(g(x)) = x^2$. Then find all numbers $c$ for which the argument above shows that $x^2 + c$ has no half.
+++ A hint
For the first part try $|x|$ to some power.
+++ Ours
$g(x) = |x|^{\sqrt2}$ works: $g(g(x)) = |x|^{\sqrt2 \cdot \sqrt2} = |x|^2$.

For $f(x) = x^2 + c$ one gets $f(f(x)) - x = (x^2 - x + c)(x^2 + x + c + 1)$. The second factor has two different real zeros exactly if $1 - 4(c + 1) > 0$, that is, if $c < -\frac34$. A zero $x$ of it that also has $f(x) = x$ satisfies $2x + 1 = 0$, if one subtracts the two factors. So $x = -\frac12$, and then $c = -\frac34$. So for each $c < -\frac34$ there is exactly one ring of length two, and no half. For other $c$ there is no such ring, and the argument is silent. For $c = 0$ we have just seen a half.
:::

With the complex numbers it is worse for the squares. There the factor $x^2 + x + c + 1$ always has two zeros, and they are different unless $c = -\frac34$. So apart from this one $c$ no $x^2 + c$ has a half on the complex numbers, and not even $x^2$ has one. What can be halved depends on who is in the crowd.

## Rows

Let the crowd be the numbers $0, 1, 2, \dots$, and let each $n$ point at $n + 2027$. Is there a half step? With real numbers one would add $1013.5$. Here one may not.

:::try addition
Show that for a whole number $k \ge 1$ there is a map $g$ from the numbers $0, 1, 2, \dots$ to themselves with $g(g(n)) = n + k$ for all $n$ exactly if $k$ is even.
+++ A hint
Of how many rows does this crowd consist? Where does $g$ take a whole row?
+++ Another hint
Suppose $g$ takes a row to itself. Number this row $0, 1, 2, \dots$ Where does the beginning go?
+++ Ours
If $k$ is even, take $g(n) = n + \frac k2$.

In general the crowd consists of $k$ rows with a beginning. They start at $0, 1, \dots, k - 1$. As $g(f(x)) = f(g(x))$, people in the same row are taken by $g$ to people in the same row. So $g$ tells each *row* at which row to point, and if one does it twice, one is back in the same row, because $f$ stays in the row.

Can a row point at itself? Number its members $0, 1, 2, \dots$, so that $f$ adds $1$. If $g(0) = m$, then $g(j) = g(f^j(0)) = f^j(g(0)) = m + j$, where $f^j$ means $j$ steps. So $g(g(0)) = 2m$. But this should be $f(0) = 1$, and $1$ is odd.

So the rows are grouped into pairs of two different ones, and their number $k$ is even.
:::

Look at the last step but one. The same little fact, that $2m = 1$ has no whole solution, decides about a single row, and then the pairing of the rows decides about all of them. At the International Mathematical Olympiad of 1987 this was a problem, with the number of the year: $1987$ is odd.

:::answer 2
Crowds without end have only three shapes if nobody is pointed at twice. And a question on all maps of the real numbers was decided by one ring. **What can be said with sets and maps alone?**
:::

# Three colours
@ Can one dress a crowd so that nobody sees their own colour?

From now on nobody points at themselves. Everyone gets a hat, and nobody may wear the same colour as the person at whom they point. How many colours does one need?

:::piece colours
:::

*Press a person to change the colour.* A finger between two hats of the same colour is drawn thick.

:::try two
Show that two colours are not always enough. When are they enough for a finite crowd?
+++ Ours
In a ring the colours must alternate if there are only two, and this works only if its length is even. So a ring of three needs three colours.

If every ring has an even length, two are enough. Colour the rings. Everyone else reaches a ring after finitely many steps. Begin with those who point directly at a ring and give them the other colour, then those who point at them, and so on.
:::

Is there a crowd that needs four? Many people may point at the same one, so somebody can have a great many neighbours with many colours.

:::try three
Show that three colours are enough for every finite crowd in which nobody points at themselves.
+++ A hint
There are as many fingers as people. Who has few neighbours?
+++ Another hint
If you send somebody away, the one who pointed at them has nobody to point at. Allow this from the start: everyone points at *at most* one.
+++ Ours
Let everyone point at at most one other person. Then there are at most as many fingers as people, so somebody, say Ada, is pointed at by at most one. She has at most two neighbours: the one she points at and the one who points at her.

Send Ada away. In the smaller crowd everyone still points at at most one. If one can colour it with three colours, then bring Ada back and give her a colour that neither of her two neighbours has. The crowd with one person needs only one colour. So one can go up from there to every finite crowd.
:::

And an infinite crowd? There one cannot send people away one by one and come to an end. But one can use the shapes.

:::law Three colours for every crowd
Let $f$ be a map from a set $X$ to itself with $f(x) \ne x$ for all $x$. Then $X$ is the union of three sets $A_1, A_2, A_3$, no two with a common element, such that no $x$ lies in the same set as $f(x)$.
:::

*Proof.* Divide the crowd into pieces: two people are in the same piece if their walks meet. As before, no finger leads from one piece to another, so each piece can be coloured for itself.

If a piece has a ring, it has only one, since two walks in it meet. Colour the ring with three colours, and everyone outside with the first or the second: let $d$ be the number of steps to the ring. Those with $d = 1$ get one of the two colours that differs from the one they point at. Those with $d = 2$ get the other one of the two, compared with the one they point at, and so on.

If a piece has no ring, choose one person $p$ in it. For each $x$ in the piece the walks from $x$ and from $p$ meet, say after $m$ steps from $x$ and $n$ steps from $p$. The difference $m - n$ does not depend on where one looks: if the walks also meet after $m'$ and $n'$ steps, then, if $n' \ge n$, the walk of $x$ is at the same place after $m + (n' - n)$ steps and after $m'$ steps. Without a ring no place comes twice, so $m' - n' = m - n$. Call this difference the height of $x$. If $x$ points at $y$, then the height of $y$ is one less. So colour the even heights with one colour and the odd ones with another. $\square$

In each piece without a ring we had to choose somebody. If there are infinitely many such pieces, and nothing by which one could tell the people apart, this needs the axiom of choice.

The theorem has been found several times. It is called after Nicolaas de Bruijn and Paul Erdős, and after Miroslav Katětov. What can one do with it?

:::try third
Nobody points at themselves. Show that in a crowd of $n$ people one can always find a group with at least $\frac n3$ people of whom nobody points at another one of the group. Show that one cannot promise more.
+++ Ours
Dress them in three colours. At least one colour is worn by at least a third of them, and nobody points at somebody with the same colour.

If the crowd consists of rings of three, then at most one of each ring can be in the group, and that is exactly a third.
:::

:::try hands
Now everyone points at $k$ others, with $k \ge 1$ fingers. Show that $2k + 1$ colours are enough for a finite crowd. Then find, for each $k$, a crowd that needs so many.
+++ A hint
How many fingers are there altogether? Find somebody with at most $2k$ neighbours.
+++ Another hint
For the second part look for $2k + 1$ people of whom any two are joined by a finger.
+++ Ours
Let everyone point at at most $k$ others. There are at most $kn$ fingers, so somebody is pointed at by at most $k$, and has at most $2k$ neighbours. Send this person away, colour the rest, and bring them back: one of the $2k + 1$ colours is free.

Put $2k + 1$ people round a table, and let everyone point at the next $k$ to the left. Of any two people one sits at most $k$ places to the left of the other. So each two are joined by a finger, and all colours are different.
:::

So for the hats it is *not* the size of the crowd that counts, and not how many point at you. It counts only how many fingers each one has. That is once more the difference between the two directions of an arrow.

# An order for everybody
@ Which orders can one give to people of whom one knows nothing but the fingers?

What we have said so far we said in the form of theorems. Now let us ask for *everything* that can be said, in a sense that one can test. Think of an order that you shout into a room without knowing who is there. You know only that each of them points at one. The order has to make sense in every crowd, and it shall tell everyone where to go.

"Go to the one at whom you point." "Go two steps." "Stay where you are." These are good orders. "Go to the tallest one" is none, as nobody knows who is tall. And "go to somebody who points at you"? Perhaps there is nobody, or there are several.

:::try order
Find an order that makes sense in every crowd and is not of the form "go $k$ steps".
+++ A hint
Who is pointed at by exactly one person, or stands in a ring?
+++ Ours
For example: "If you stand in a ring, go one step *back* in the ring. Otherwise stay." In a ring there is exactly one member of the ring who points at you. Another one: "If nobody points at you, go one step. Otherwise stay." Or: "If exactly seven people point at you, go three steps, and if not, go five."
:::

So there are very many orders, if one demands only that the order does not use names. Now recall the shadows behind the curtain. The large crowd of $6557$ numbers had a *picture* in the small crowd of $79$ remainders: whoever points at $y$ has a shadow that points at the shadow of $y$. In signs, a picture of the crowd $(X, f)$ in the crowd $(Y, g)$ is a map $h$ from $X$ to $Y$ with
$$h(f(x)) = g(h(x)) \quad \text{for all } x .$$
It would be good if an order did not notice the difference: whether one first follows the order and then looks at the shadow, or the shadow follows the same order in its own crowd, one should see the same.

:::piece orders
:::

*Choose an order and a picture.* On the left is a crowd, and on the right the one in which it has its shadows. Somebody for whom it makes a difference is marked.

:::try fits
Let $h$ be a picture of $(X, f)$ in $(Y, g)$. Show that "go $k$ steps" fits it. Show that "if nobody points at you, go one step, otherwise stay" does not fit every picture.
+++ Ours
$h(f(f(x))) = g(h(f(x))) = g(g(h(x)))$, and so on for each further step. This also holds for $k = 0$, where everybody stays.

For the other order map the row $0 \to 1 \to 2 \to \cdots$ to a ring of two, the even numbers to one member and the odd ones to the other. This is a picture. At $0$ nobody points, so $0$ goes to $1$. But its shadow stands in a ring, is pointed at, and stays.
:::

:::law Every order is a number
Suppose that an order tells every member of every crowd where in the crowd to go, and that it fits every picture of one crowd in another. Then there is a whole number $k \ge 0$, the same for all crowds, so that the order is: go $k$ steps.
:::

This is a statement about all orders that anybody will ever invent, and about all crowds, the finite and the infinite ones. The idea of the proof is to give the order only once, to one person in one crowd, and to read off from it what it does to everybody else.

:::try universal
Find the number $k$, and prove the theorem.
+++ A hint
There is one crowd whose pictures can be found in every other.
+++ Another hint
Give the order to the crowd $0 \to 1 \to 2 \to \cdots$ and see where the $0$ goes. Then take any $x$ in any crowd, and look for a picture that takes $0$ to $x$.
+++ Ours
Give the order to the row $0 \to 1 \to 2 \to \cdots$ It sends $0$ somewhere, to some number. Call this number $k$.

Now let $x$ be anybody in any crowd $(X, f)$. Let the number $n$ have as its shadow the place that $x$ reaches after $n$ steps. This is a picture $h$ of the row in the crowd: $n$ points at $n + 1$, and the place after $n$ steps points at the place after $n + 1$ steps. The shadow of $0$ is $x$.

The order fits this picture. In the row it sends $0$ to $k$, whose shadow is the place after $k$ steps. So in the crowd it must send $x$, the shadow of $0$, to this place. That is: go $k$ steps. $\square$
:::

The $0$ of the row is somebody of whom *nothing* is known except that they point, and that the one at whom they point points, and so on. Nothing more is true of them by accident. So whatever an order does to them, it has to do to everybody.

We have found the whole numbers in an unexpected place. Nobody counted anything. They are all the things that one can say to a crowd of which one knows only the fingers, if the saying has to survive every forgetting.

:::read R:dev.set.maps.by-parts.known-in-pieces | How is a map known by its parts?
There is the same trick with pairs: one thing, about which nothing is known but what the definition says, decides for all.
:::

# Your turn
@ What does the picture show?

## Four problems

:::try rest
**At rest.** In a crowd of four people it is so that after one move everybody is at rest: whoever is pointed at points at themselves. In how many ways can four people point like this?
+++ A hint
Sort by the people who point at themselves.
+++ Ours
Let $k$ people point at themselves, with $k \ge 1$. Everyone else must point at one of these $k$, since whoever is pointed at points at themselves. So there are $\binom4k k^{4-k}$ ways:
$$4 \cdot 1 + 6 \cdot 4 + 4 \cdot 3 + 1 = 41 .$$
In general, $f(f(x)) = f(x)$ for all $x$ means exactly that. Such a crowd chooses for each of its pieces one member who speaks for all.
:::

:::try thirds
**A third of a step.** For which whole numbers $k \ge 1$ is there a map $g$ from the numbers $0, 1, 2, \dots$ to themselves for which three steps are always an addition of $k$, that is, $g(g(g(n))) = n + k$? And for $N$ steps in the place of three?
+++ A hint
Again $g$ makes the $k$ rows point at one another. What kind of rings can they form?
+++ Another hint
Suppose that $d$ steps of $g$ lead a row back to itself, and add $m$ there. If $d$ divides $N$, what does $N$ steps do?
+++ Ours
Exactly if $N$ divides $k$. Then one takes $g(n) = n + \frac kN$.

Let $g$ be given, and let $f(n) = n + k$. Again $g(f(n)) = f(g(n))$, so $g$ makes each of the $k$ rows point at a row, and after $N$ steps each row has come back to itself. So the rows form rings, and the length $d$ of each ring divides $N$. In such a row, numbered $0, 1, 2, \dots$, the map $g$ done $d$ times sends $0$ to some $m$, and so $j$ to $m + j$. Done $N$ times it adds $\frac Nd \cdot m$. This must be $1$. So $d = N$ and $m = 1$. All rings of rows have length $N$, and $N$ divides the number $k$ of the rows.
:::

:::try twohands
**Left hand, right hand.** Now everyone has two hands and points at one person with the left and at one with the right. Which orders fit every picture, if in a picture both hands have to agree? How many of them send nobody further than three steps?
+++ A hint
Which crowd knows nothing by accident now? Where can one get from a person $0$ with two hands?
+++ Ours
An order is a word made of the letters $L$ and $R$, such as "left, left, right": go to the one at whom your left hand points, then again, then to the one at whom the right hand points there. Also the empty word is allowed.

The crowd that decides consists of all such words. The word $w$ points with the left hand at $wL$ and with the right at $wR$. If one gives the order to the empty word, it goes to some word $w$. For any $x$ in any crowd let the shadow of each word be the place where one arrives from $x$ if one follows it. This is a picture, and the empty word goes to $x$. So the order sends $x$ along $w$.

There are $1 + 2 + 4 + 8 = 15$ words with at most three letters. With one hand an order was a number, and with two it is a word.
:::

:::try commuting
**Somebody stands still.** In a finite crowd everyone points with the left hand and with the right. For everyone it is the same whether one goes first along the left and then along the right, or the other way round. Show that the right hands of those who stand in rings of the left hand point again at people in such rings. What follows if only one single person points with the left hand at themselves, and there is no other ring of the left hand?
+++ A hint
Let $x$ come back to itself after $r$ steps along the left. What about the one at whom its right hand points?
+++ Ours
Let $l$ and $r$ be the two maps, with $l(r(x)) = r(l(x))$. If $x$ comes back to itself after $m$ steps along $l$, then $r(x)$ comes back too: to go $m$ steps along $l$ from $r(x)$ is the same as to go $m$ steps from $x$ and then once along $r$. So $r(x)$ stands in a ring of $l$.

If there is only one such person $p$, then $r(p) = p$. So $p$ points at themselves with both hands. One has found a solution of $r(x) = x$ without knowing anything about $r$, except that it does not quarrel with $l$.
:::

## Still open

Let every whole number $n \ge 2$ point at the sum of its divisors that are smaller than $n$. So $12$ points at $1 + 2 + 3 + 4 + 6 = 16$, and $16$ at $15$, then $9$, $4$, $3$ and $1$, where the walk ends. The number $6$ points at itself. $220$ and $284$ point at each other. Rings with $4$, $5$, $6$, $8$, $9$ and $28$ members are known. *Nobody knows a ring of three, and nobody has proved that there is none.*

Eugène Catalan supposed that every walk in this crowd ends at $1$ or runs into a ring. Nobody knows whether this is so for the start $276$. By October 2026 computers had followed it for $2162$ steps, to a number with $215$ digits. Richard Guy and John Selfridge thought that some of these walks grow without bound.

The hidden ring behind a large number is not quite understood either. One expects that the shadows of $x^2 + 1$ on division by a prime $p$ run into a ring after about $\sqrt p$ steps, as they would if everyone pointed at random. It is used every day, and nobody has proved it.

:::answer 3
**What can be said with sets and maps alone?** Answer once more. What has become of your first answer?
:::

:::ours
**Our answer.** If one knows only where each thing goes, one can still follow. All that we have said came from following.

If the things are finitely many, the walk comes back. So there are rings, and everybody else runs into one. This is enough to find a repeated number without a memory, and a divisor behind a curtain, and to begin a fair exchange. If there are infinitely many, and nothing is hit twice, there are rings, rows with a beginning and rows without one. Two sets that fit into each other fit exactly, because one can lead every loss along such a row to where it disappears.

The shapes also say what cannot be. A half step has to treat the rings of even length in pairs. So a single ring is enough to refute every map of the real numbers that might be half of $x^2 - 2$. And colours need not know the shape: three are always enough, because each one has only one finger.

What cannot be said is everything that needs a name. And if what is said shall also hold for every shadow, nothing remains but "go on so many steps". That is little. But it is the whole numbers.
:::

:::found
- In a finite crowd that is not empty there is always a ring
- Two bookmarks that find a repeated number without a memory
- A walk whose shadow runs into a ring long before the walk itself does
- Exchanges that no group can better, and in which a lie does not help
- Three shapes of a crowd in which nobody is pointed at twice, and a marriage of two such crowds
- Half steps, and why there is none for $x^2 - 2$
- Three colours for every crowd in which nobody points at themselves
- The whole numbers, as everything that can be said to everybody
:::
