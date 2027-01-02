title: Nothing more than asked
question: What does it mean to be the best solution?
design: best-solution
needs: sets, maps, proof by induction, polynomials, remainders, groups for the later chapters, eigenvalues for one task
colour: #4b4f9e
form: chapters

# Fire on the board
@ Does the order matter?

A chessboard is made of dry wood. Some of its fields are set on fire. A field that does not burn catches fire as soon as at least two of its neighbours burn. (Neighbours share a side. A field in the middle has four, one in the corner has two.) What burns goes on burning.

:::piece fire
:::

*Press the fields that you want to set on fire, and then let it spread.* The threatened fields catch fire one after the other, in an order that is drawn by lot. Try to burn down the whole board with as few matches as you can.

:::try order
Light the same fields again and let the fire take another way. Is the end always the same? Give a reason.
+++ A hint
Suppose that a field burns at the end of the first fire and not at the end of the second. Among all these fields look at one of them.
+++ Another hint
Look at the one that was the earliest to burn in the first fire.
+++ Ours
The end is always the same. Suppose that some fields burn at the end of the first fire, but not at the end of the second. Take the one among them that caught fire first. It was not lit by a match, for both fires began with the same fields. So it had two burning neighbours at that moment. These burned before it, so they are not among the exceptions, and they burn at the end of the second fire too. But then the second fire was not at its end: our field has two burning neighbours and does not burn. That is a contradiction. With the two fires exchanged we see that they burn the same fields.
:::

So one may speak of *the* end of a fire. And there is a way to describe it without any fire. Call a set of fields **quiet** if no field outside has two neighbours in it. A quiet set can burn for ever, and nothing happens.

:::law The end of a fire
Among all quiet sets that contain the lit fields there is a smallest one. It lies in every other one, and it is what burns at the end.
:::

:::try quiet
Prove it. And show that one can also find the end from outside: it is what all quiet sets that contain the lit fields have in common.
+++ A hint
Watch the fire from the point of view of a quiet set $Q$ that contains all lit fields. Which is the first field outside $Q$ to burn?
+++ Ours
The end $E$ is quiet, or the fire would go on, and it contains the lit fields. Let $Q$ be any quiet set that contains them. If some field outside $Q$ burned at some time, take the first one. Its two burning neighbours were in $Q$, and this cannot be, because $Q$ is quiet. So $E$ lies in $Q$.

What all these sets $Q$ have in common contains $E$, because each of them does. And it lies in $E$, because $E$ is one of them.
:::

Somebody who has never seen a fire could look through all quiet sets, keep the ones that contain the lit fields, and take what they have in common. No step, no time, no order.

:::try eight
Eight matches are enough for the whole board. Where do you put them? And why are seven never enough?
+++ A hint
Measure something that the fire cannot increase.
+++ Another hint
How long is the border of the burning part, all inner and outer borders together? What happens to it when a field catches fire?
+++ Ours
Eight on a diagonal are enough. The field beside two of them, next to the diagonal, has two burning neighbours, so the two rows of fields along the diagonal burn, then the next two, and so on into both corners.

For seven, count the sides of fields that have fire on exactly one of their two sides (outside the board nothing burns). When a field catches fire, at least two of its sides were such borders and disappear, and at most two new ones arise. So the border never becomes longer. Seven fields have a border of at most $7 \cdot 4 = 28$ sides. The whole board has $4 \cdot 8 = 32$.
:::

The end of a fire has a simple form as well.

:::try rectangles
Show that the end consists of full rectangles, and that no two of them touch each other, not even at a corner.
+++ A hint
Can a quiet set contain exactly three of the four fields of a $2$ by $2$ square? Or two that lie diagonally?
+++ Another hint
Take a burning rectangle that is as large as possible, and suppose that a field beside it burns too.
+++ Ours
In a $2$ by $2$ square each field has two neighbours, and a quiet set that contains both contains the field too. So if two fields that lie diagonally burn, or three of the four, the whole square burns.

Take a burning rectangle in the end that is contained in no larger one. Suppose that a field beside one of its sides burns. Together with two fields of the rectangle it lies in a $2$ by $2$ square, if the side is longer than one field, so its neighbour along the side burns too, and the next one, and at last the whole row beside the rectangle. If the side has only one field, the row is this one field. So there is a larger burning rectangle, against the choice. If a field that touches the rectangle at a corner burns, the $2$ by $2$ square there burns, and with it a field beside the rectangle.

So nothing burns round about such a rectangle, and every burning field lies in one.
:::

Three things came together here. The end contains what was given. It breaks no rule. And everything else that contains the given and breaks no rule contains the end as well. There is nothing in it that did not have to be there.

:::answer 0
A first answer, however rough. **What does it mean to be the best solution?**
:::

# If and or
@ Which wishes have a smallest fulfilment?

With the fire there was always a smallest quiet set. Was that luck? Take another set of rules. There are six lamps and four rules, each of the form "if these lamps are on, that one has to be on". One of the rules can be changed by a single word.

:::piece lamps
:::

*Press some lamps.* The others that have to follow light up of their own accord. Then exchange the rule "if $1$ and $2$, then $3$" for "if $1$ and $2$, then $3$ *or* $4$", and light $1$ and $2$ again. Now there are two ways to obey with as little as possible, and neither lies in the other. Each has a lamp that the other one can do without.

A little word has destroyed the best solution. Which rules are harmless? We have some lamps, finitely many. Certain sets of lamps are allowed, and the others are forbidden.

:::law If, and then
Let there be finitely many lamps. For a collection of allowed sets the following three statements say the same.
- Every set of lamps lies in a *smallest* allowed set, one that is contained in each allowed set around it.
- All lamps together are allowed. And what two allowed sets have in common is allowed.
- The allowed sets are the ones that obey some list of rules of the form "if all lamps of $A$ are on, then $b$ is on". (Here $A$ may be empty.)
:::

:::try common
Show that the second statement follows from the first.
+++ A hint
Let $P$ and $Q$ be allowed. Around the common part of $P$ and $Q$ there is a smallest allowed set $C$. Where does it lie?
+++ Ours
The set of all lamps lies in an allowed set, and only itself is large enough. So it is allowed.

Let $D$ be what $P$ and $Q$ have in common, and $C$ the smallest allowed set around $D$. Now $P$ is an allowed set around $D$, so $C$ lies in $P$. In the same way $C$ lies in $Q$. So $C$ lies in $D$. As $D$ lies in $C$, they are equal, and $D$ is allowed.
:::

:::try rules
Show that the third follows from the second, and the first from the third.
+++ A hint
For a set $A$ of lamps take everything that all allowed sets around $A$ have in common. Call it $\bar A$. Which rules suggest themselves?
+++ Ours
*Third from second.* For each set $A$ let $\bar A$ be what all allowed sets around $A$ have in common. There is at least one such set, all lamps together, and there are only finitely many, so $\bar A$ is allowed. Now write down the rules "if $A$, then $b$" for every set $A$ and every $b$ in $\bar A$. An allowed set $S$ obeys them: if it contains $A$, it contains $\bar A$. And a set $S$ that obeys them contains $\bar S$, by the rules for $A = S$. So $S = \bar S$ is allowed.

*First from third.* Light the lamps of a given set, and then, as long as some rule is broken, light the lamp that it demands. This ends, because there are finitely many lamps. Every allowed set around the given one contains each lamp that is lit on the way, for the same reason as with the fire. So the end is the smallest.
:::

Which rules one writes down is a matter of taste. The same allowed sets can be described by few rules or by many. But whether a wish can be written with "if" and "then" alone can be seen without looking for the words. One only has to take two fulfilments and look at what they have in common.

:::try wishes
There are two lamps, $1$ and $2$. For each of these wishes say whether every set that lies in an allowed one lies in a smallest allowed one. "If $1$, then $2$." "At least one of the two." "Exactly one of the two." "Not both." "Both or none."
+++ Ours
*If $1$, then $2$*, and *both or none*, which is "if $1$, then $2$, and if $2$, then $1$": yes, by the law.

*At least one* and *exactly one*: no. The empty set lies in the allowed sets $\{1\}$ and $\{2\}$, and what they have in common is empty, which is not allowed.

*Not both*: here all lamps together are forbidden, so the law does not apply. But the allowed sets are the empty one, $\{1\}$ and $\{2\}$, and each of them is the smallest one around itself. So yes. A rule that only forbids does no harm to the smallest set. It may only happen that there is none at all.
:::

Reasoning itself is of this kind. Facts are lamps, and what is known in the form "if this and this, then that" lets one lamp light the next. To find everything that follows, one never has to guess and never has to go back. One "or" among the rules, and one has to follow two roads.

Whole numbers bring a new turn. Somebody has only the numbers $12$ and $20$, and may subtract any number that they have from any other, or from itself. Which numbers can be reached?

:::try subtract
Find the smallest set of whole numbers that contains $12$ and $20$ and, with any two numbers, their difference. Then show for any two whole numbers $a$ and $b$, not both $0$: the smallest such set consists of the multiples of a number $d$, and $d$ is a multiple of *every* common divisor of $a$ and $b$.
+++ A hint
If $x$ and $y$ are in the set, so are $x - x = 0$, $-y$ and $x + y$. What is the smallest positive number in it? Divide with a remainder.
+++ Another hint
Each number in the set has the form $xa + yb$ with whole numbers $x$ and $y$.
+++ Ours
With $x$ and $y$ the set contains $0$, then $0 - y = -y$, and $x - (-y) = x + y$. So one may add and subtract. Let $d$ be the smallest positive number in the set. For a number $m$ in the set the remainder of $m$ on division by $d$ is $m$ minus a multiple of $d$, so it is in the set as well. It is smaller than $d$, so it is $0$. So the set consists of the multiples of $d$. For $12$ and $20$ this is $d = 4$, because $4 = 2 \cdot 12 - 20$, and nothing but multiples of $4$ can ever be reached.

The numbers $xa + yb$ form a set of the kind that we want, so the smallest one lies in it. So $d = xa + yb$ for some $x$ and $y$. Whatever divides $a$ and $b$ divides $d$. And $d$ divides $a$ and $b$, because they are in the set.
:::

At school $4$ is called the *greatest* common divisor of $12$ and $20$. This is true and says too little. Among the divisors there is always a greatest one, for the poor reason that finitely many numbers have a greatest among them. That it is a *multiple* of all the others is another matter. Being the greatest is a comparison of sizes. Being the best says how all the others come about.

:::read R:dev.grp.order.closure-operator.rubber-band | What does a rubber band do?
Smallest sets of a chosen kind in many places, and what the step from a set to the smallest one around it always obeys.
:::

# Everybody's best
@ Can one solution be the best for many at once?

Four students look for a place in four hospitals, one in each. Every student has a list of the hospitals in the order of preference, and every hospital has a list of the students. Somebody makes a plan. The plan is worth nothing if there are a student and a hospital who would both rather have each other than what the plan gives them. They would simply telephone. Call a plan **stable** if there is no such pair.

What should be the best plan here? Four students want something, and they stand in each other's way. One expects a compromise.

Let them ask. A student who has no place asks the next hospital on their list, one that has not refused them yet. The hospital keeps the better one of the student who asks and the student it has so far, and sends the other one away. No promise is final, until everybody has a place.

:::piece ask
:::

*Press a student who is without a place, and they ask.* In which order you let them ask is up to you. When all have a place, begin again and take another order.

:::try ends
Show that this comes to an end, that then everybody has a place, and that the plan is stable.
+++ A hint
A hospital that has been asked once is never empty again. And its students become better and better.
+++ Ours
No student asks the same hospital twice, so there are at most $n \cdot n$ questions for $n$ students and $n$ hospitals. Could a student be refused by all? A hospital that refuses has another student, and from then on it always has one. So all $n$ hospitals would be occupied, by $n$ *other* students. There are only $n - 1$ of these.

Suppose that at the end a student $s$ would prefer a hospital $H$ to their own. Then $s$ has asked $H$ earlier, because they go through the list from the top. $H$ has sent $s$ away for someone better, at once or later, and after that it has only improved. So $H$ does not want to exchange. The plan is stable.
:::

You will have noticed that the plan does not depend on the order. With the fire this had a reason: the end was the smallest quiet set. What is the reason here? Again there is something that grows and never comes back: the list of refusals. And again nothing is entered in it without need.

:::law Everybody at once
However the students take turns in asking, the end is the same plan. In it *every* student has the best hospital that they have in any stable plan.
:::

:::try everybest
Prove it. Show that no student is ever refused by a hospital that they have in some stable plan.
+++ A hint
Look at the first refusal of this kind. For whom was the student sent away?
+++ Another hint
Let $H$ send away $s$ in favour of $t$, and let $s$ have $H$ in the stable plan $P$. Where is $t$ in the plan $P$, and what do $t$ and $H$ think of it?
+++ Ours
Suppose that it happens, and look at the first time. The hospital $H$ sends away $s$ and prefers $t$, and in some stable plan $P$ the student $s$ has the hospital $H$. In $P$ the student $t$ has another hospital $K$. Up to now nobody has been refused by a hospital that they have in a stable plan. So $t$ has not been refused by $K$. But $t$ has asked $H$, and they ask in the order of their list, so $t$ prefers $H$ to $K$. And $H$ prefers $t$ to $s$. In the plan $P$ these two would telephone. So $P$ is not stable, a contradiction.

At the end a student has the first hospital on their list that did not refuse them. All those above have refused, so the student has none of them in any stable plan. And the end itself is a stable plan. So everybody has their best, and this describes the plan without saying a word about the order.
:::

No compromise at all. Among the stable plans there is one that all students together would choose, each of them thinking only of themselves. David Gale and Lloyd Shapley published this in 1962.

But somebody pays.

:::try worst
Show that in this plan every hospital has the *worst* student that it has in any stable plan.
+++ A hint
Suppose that $H$ has $s$ in our plan and somebody whom it likes less in another stable plan. What does $s$ think?
+++ Ours
Let $H$ have $s$ in our plan and $t$ in the stable plan $P$, with $t \ne s$. In $P$ the student $s$ has another hospital, and it is worse for $s$ than $H$, because $H$ is their best. If $H$ liked $t$ less than $s$, then $s$ and $H$ would both prefer each other to what they have in $P$, and $P$ would not be stable. So $H$ likes $t$ better.
:::

If the hospitals ask and the students decide, everything is the other way round. *Best* is only a complete word if one says for whom. In the United States young doctors have been given their places by a central office since 1952. Students complained that the procedure favoured the hospitals. In 1997 a new one was adopted, in which the applicants ask. A study found that for the actual places the difference was very small.

The proof used the asking. But one can also see from the plans alone that there has to be a best one. With the lamps two allowed sets could be combined into a third, by taking what they have in common.

:::try combine
Take two stable plans. Now every student chooses the better one of the two places that they have in these plans. Show that no two students choose the same hospital, and that this is a stable plan again.
+++ A hint
Let $s$ choose $H$ from the plan $P$ and $t$ choose the same $H$ from the plan $Q$. What does $H$ think in $P$, and what in $Q$?
+++ Ours
Suppose that $s \ne t$ choose the same hospital $H$, $s$ from $P$ and $t$ from $Q$. In $Q$ the hospital has $t$, while $s$ prefers $H$ to their place there. As $Q$ is stable, $H$ prefers $t$ to $s$. In $P$ it has $s$, while $t$ prefers $H$ to their place there. As $P$ is stable, $H$ prefers $s$ to $t$. That is a contradiction. So all choices are different, and we have a plan.

Is it stable? Let a student $s$ prefer a hospital $H$ to the chosen place. Then $s$ prefers $H$ to both their places. In the new plan $H$ has a student from $P$ or from $Q$, say from $P$. As $P$ is stable, $H$ prefers this student to $s$. So $H$ does not telephone.
:::

There are finitely many plans. So if there is a stable one at all, one combines them all and has the best. That something can be combined is the secret of all best solutions so far. And it is not always so.

:::try roommates
Now four students want to share two rooms, two in each. Everybody has a list of the three others. Again a plan is stable if no two who do not live together would both prefer each other. Find four lists for which *no* plan is stable.
+++ A hint
Nobody wants the fourth. The other three like each other in a circle.
+++ Ours
Student $1$ prefers $2$ to $3$, student $2$ prefers $3$ to $1$, and student $3$ prefers $1$ to $2$. All three put $4$ last. The wishes of $4$ do not matter. In every plan somebody lives with $4$. If it is $1$, then $2$ and $3$ live together. But $3$ prefers $1$, and $1$ prefers anybody to $4$. So $1$ and $3$ telephone. If it is $2$, then $1$ prefers $2$, and $2$ prefers anybody to $4$. If it is $3$, then $2$ prefers $3$, and so does the lonely $3$. No plan is stable.
:::

:::answer 1
**What does it mean to be the best solution?** You have seen a smallest set, a divisor of a special kind, and a plan that everybody would choose. What is common to them?
:::

# One, and the next
@ How does one compare things that are not larger or smaller?

So far two solutions could be laid beside each other, and one saw that the one lies in the other, or divides it, or is better for all. Mostly this is not so. Take a very simple task.

*Something has a beginning, and at each place one knows where to go next.*

That is all. A solution is a set of places with one of them marked as the **start**, and a **step** that names for each place the next one. Call this a walk. A clock is a walk: start at $12$, step one hour onwards. The last digits $1, 2, 4, 8, 6, 2, 4, \dots$ of the doubled numbers are a walk through the ten digits, with the start $1$. Which of all these is the best?

:::piece walk
:::

*Turn the arrows of the eight places by pressing the places, and then count.* What you see is always the same picture. A tail, which may have the length $0$, runs into a ring. Some places may never be reached.

To compare walks one has to translate them. A **translation** from one walk to another sends each place of the first to a place of the second, and it respects what the task is about: the start goes to the start, and the next place of $x$ goes to the next place of the image of $x$.

:::try count
Take the numbers $0, 1, 2, 3, \dots$ with the start $0$ and the step from $n$ to $n + 1$. Show that there is a translation from this walk to *every* walk, and that there is never more than one.
+++ Ours
Let the other walk have the start $s$ and the step $f$. A translation $h$ must have $h(0) = s$, then $h(1) = f(s)$, then $h(2) = f(f(s))$, and so on. So there is no choice, and at most one translation. And this is one: $h(n)$ is the place that is reached from the start in $n$ steps, and the next place of $h(n)$ is reached in $n + 1$ steps.
:::

So everything that has a beginning and a next is a picture of counting. The clock comes from counting if one forgets how often it has gone round. Counting does not come from the clock: after twelve steps the clock is back at the start, and the numbers are not.

:::try rivals
Two rivals for the numbers. The first is the clock with $12$ hours. The second is the numbers $0, 1, 2, \dots$ together with an extra place $\ast$, whose next place is $\ast$ itself. To which walks do they have translations, and how many?
+++ A hint
For the second one count the translations to a clock with $12$ hours, and to a walk that has a place which is its own next one.
+++ Ours
From the clock with $12$ hours there is a translation only if in the other walk twelve steps from the start lead back to the start. So for most walks there is none. The clock has *too many rules*: it claims that $12$ is $0$, and nobody asked for that.

From the second one the numbers go where they must. The extra place must go to a place that is its own next. In a clock with $12$ hours there is none, so there is no translation. To the walk of two places in which the start leads to the other place and this one leads to itself, there is one. To a walk with a start and two places outside that stand still there are several. The second has *something superfluous*, and a loose thing can be laid anywhere or nowhere.
:::

Now we can say it.

:::law Best
A solution of a task is **best** if there is *exactly one* translation from it to every solution of the same task.
:::

*At least one* says that nothing was demanded that need not be. *At most one* says that there is nothing in it that nobody asked for. Among sets of fields, where a translation from $A$ to $B$ can only mean that $A$ lies in $B$, this is the old smallest set.

The definition says nothing about what a best solution is made of. It only speaks of its relations to all others. That seems little. But it is enough to pin it down completely.

:::law There is only one
Let $X$ and $Y$ both be best solutions of the same task. Then there is exactly one translation from $X$ to $Y$ and exactly one back, and each undoes the other.
:::

:::try twobest
Prove it. Use only that two translations, one after the other, are a translation, and that leaving everything in its place is one.
+++ A hint
Go from $X$ to $Y$ and back. Which other translation from $X$ to $X$ do you know?
+++ Ours
As $X$ is best, there is exactly one translation $h$ from $X$ to $Y$. As $Y$ is best, there is exactly one $k$ from $Y$ to $X$. First $h$ and then $k$ is a translation from $X$ to $X$. To leave everything in its place is one too. But $X$ is best, so there is only one translation from $X$ to $X$. So $h$ followed by $k$ leaves everything in its place, and in the same way $k$ followed by $h$.
:::

You count *one, two, three*, somebody else *uno, due, tre*, and a third one makes strokes. As soon as what they use is a best solution for a beginning and a next, there is exactly one dictionary between them.

And everything that one knows about counting is in these words.

:::try peano
Let $N$ with the start $0$ be *any* best walk. Use only this. Show that (a) a set of places that contains $0$ and with each place the next one contains all places, (b) $0$ is not the next of any place, (c) different places have different next places.
+++ A hint
In each case find a walk to which you translate. For (a) take the set itself as a walk, and go there and back.
+++ Another hint
For (b) two places are enough. For (c) take the pairs $(m, n)$ of places of $N$, with the start $(0, 0)$, and let the next of $(m, n)$ be $(n, \text{next of } n)$.
+++ Ours
(a) Let $A$ be such a set. With the same start and step it is a walk. So there is a translation from $N$ to $A$. Followed by the inclusion of $A$ in $N$, it is a translation from $N$ to $N$, so it leaves everything in its place. So every place of $N$ is in $A$.

(b) Take a walk with two places, the start $s$ and a place $t$, where the next of $s$ is $t$ and the next of $t$ is $t$. The translation from $N$ sends $0$ to $s$, and every next place to $t$. So $0$ is not a next place.

(c) Let $h(n) = (p(n), q(n))$ be the translation from $N$ to the pairs. The second member alone is a translation from $N$ to $N$: it sends $0$ to $0$, and the next of $n$ to the next of $q(n)$. So $q(n) = n$. Now the next of $n$ goes to the next of $(p(n), n)$, which is $(n, \text{next of } n)$. So $p$ of the next of $n$ is $n$. The next place knows where one came from. If two places have the same next one, they are equal.
:::

What is called proof by induction is (a). Giuseppe Peano put these three statements, among others, at the head of arithmetic in 1889. A year earlier Richard Dedekind had proved that any two systems of this kind can be translated into each other. Here they are what it means that nothing more was asked for than a beginning and a next.

:::try rows
Change the task: a set of places without a start, but with a step that can be taken back, so that every place is the next one of exactly one place. The whole numbers $\dots, -2, -1, 0, 1, 2, \dots$ with the step $+1$ are a solution. Show that this task has a best solution, and that it is not this one. How does one have to change the task so that the whole numbers become the best?
+++ A hint
How many translations are there from the whole numbers to themselves?
+++ Another hint
A set of places may be empty.
+++ Ours
From the whole numbers to themselves there are infinitely many translations: move everything by $5$, or by $-3$. So they are not best. The best solution has no place at all. From the empty set there is exactly one map to every set, the one that has nothing to do. Where nothing is demanded, nothing is the best answer.

One has to ask for a marked place too. Then a translation from the whole numbers must send $0$ to the marked place $s$, and $n$ to the place that is reached from $s$ in $n$ steps, forwards or backwards. So there is exactly one.
:::

The row of whole numbers has many symmetries, and the row with a marked place has none. What is unique is not the object alone. It is the object together with what the task has marked in it.

:::read R:dev.cat.quotients.initial-iso.counting-through-everything | What does counting have to do with everything else?
The same thought for the numbers, with more examples of rules that are defined step by step.
:::

# Ask the letters
@ Can one example answer for all?

For all whole numbers
$$(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2 .$$
Try it with $1, 2, 3, 4$: on the left $5 \cdot 25 = 125$, on the right $25 + 100$. Now somebody asks whether it is also true on a clock with $12$ hours, where $7 \cdot 8 = 8$. And for polynomials. And in worlds that nobody has thought of yet.

By a **world of numbers** we mean here a set in which one can add, subtract and multiply, with a $0$ and a $1$, by the usual rules. (The order of factors does not matter. Of division nothing is said.) A **translation** between two such worlds respects sums, products, $0$ and $1$. The task is now: *a world of numbers in which some places, called $x$ and $y$, are marked.* What is its best solution?

:::try letters
In a world with two marked numbers $x$ and $y$ there must also be $x + y$, $3x^2y - 1$, and so on. Say what the best solution is, and why there is exactly one translation from it to each world $W$ with two marked numbers $u$ and $v$.
+++ Ours
It consists of the polynomials in the letters $x$ and $y$ with whole coefficients. A translation that sends $x$ to $u$ and $y$ to $v$ has no choice: $1$ goes to $1$, so $3$ goes to $1 + 1 + 1$, and $3x^2y - 1$ goes to $3u^2v - 1$. One puts $u$ and $v$ in the place of the letters. That this respects sums and products is what one learns when one learns to calculate with letters: two polynomials are multiplied by rules that hold in every world.
:::

So a letter is a number about which nothing is known. This is the reason why one may put anything in its place. What is true for the letters is true for all. In the world of the letters somebody has carried out the calculation once, and every other world receives a copy.

There is a second, more surprising side to it. The letters answer for everybody. But who answers for the letters?

:::law Proved for whole numbers, proved for all
Let $p$ and $q$ be two expressions built from letters, $0$ and $1$ by adding, subtracting and multiplying. If they agree whenever one puts whole numbers for the letters, they agree in every world of numbers, whatever one puts for the letters.
:::

:::try whole
Prove it. It is enough to show that a polynomial with whole coefficients that is $0$ for all whole numbers has only the coefficient $0$.
+++ A hint
With one letter: how many zeros can a polynomial have that is not the zero polynomial?
+++ Another hint
With several letters, sort by powers of the last one.
+++ Ours
Multiplied out, $p - q$ is a polynomial in the letters with whole coefficients. If all its coefficients are $0$, then $p$ and $q$ are the same polynomial, and every translation sends them to the same number.

*One letter.* A polynomial of degree $m$ that is not the zero polynomial has at most $m$ zeros. Ours has all whole numbers as zeros. So it is the zero polynomial.

*More letters.* Sort by powers of the last letter $z$, so that the coefficients are polynomials in the other letters. Put any whole numbers for the others. What remains is a polynomial in $z$ that is $0$ for all whole $z$, so its coefficients are $0$. So each coefficient, as a polynomial in the other letters, is $0$ for all whole numbers. With one letter less we already know that it is the zero polynomial.
:::

In 1858 Arthur Cayley wrote that every square table of numbers satisfies its own equation. For a table $A$ with the rows $a, b$ and $c, d$ it says
$$A^2 - (a + d)\,A + (ad - bc)\,I = 0 .$$
He proved it for two rows, stated it for three, and did not think it necessary to prove it in general. For larger tables the equation is $\chi(A) = 0$, where $\chi(t)$ is the determinant of $tI - A$, multiplied out. Ferdinand Frobenius proved it in general in 1878.

:::try cayley
Prove it for tables with $n$ rows and entries from *any* world of numbers, a clock with $12$ hours included. Do the work where it is easiest.
+++ A hint
What does $\chi(A) = 0$ say, if one writes it out? It is a list of $n^2$ equations between expressions in $n^2$ letters.
+++ Another hint
So it is enough to prove it for whole numbers, and these are complex numbers. For complex tables with $n$ different eigenvalues it is easy. How far away is such a table from any given one?
+++ Ours
Written out, $\chi(A) = 0$ says that $n^2$ polynomials in the entries, with whole coefficients, are $0$. So by the law it is enough to know it for whole entries, and we prove it for all complex ones.

If $A$ has $n$ different eigenvalues $\lambda_1, \dots, \lambda_n$, there is a basis of eigenvectors. On an eigenvector with the eigenvalue $\lambda$ the table $\chi(A)$ multiplies by $\chi(\lambda) = 0$. So $\chi(A)$ sends a basis to $0$, and it is $0$.

Every complex table can be written as $A = PTP^{-1}$, where $T$ has only zeros below the diagonal. The eigenvalues are the numbers on the diagonal of $T$. Change these by as little as you like, so that they become different. So $A$ is a limit of tables with $n$ different eigenvalues. The entries of $\chi(A)$ are polynomials in the entries of $A$, so they change continuously. On tables arbitrarily near to $A$ they are $0$. So they are $0$ for $A$.
:::

A limit was used, and eigenvalues, and complex numbers. On a clock with $12$ hours none of this exists. The proof has never been there, and what it proves holds there.

The marked places may also have to obey a rule. *A world of numbers with a marked number $i$ for which $i^2 = -1$.* The best solution consists of the numbers $a + bi$ with whole $a$ and $b$, for every higher power of $i$ can be replaced. What are the translations from it to a clock with $n$ hours? One has to send $i$ to an hour $r$ with $r^2 = -1$ on this clock, and every such hour will do.

:::piece clocks
:::

*Choose a clock.* Each point $a + bi$ of the grid is coloured by the hour $a + br$ to which it goes. The points of the hour $0$ are marked.

:::try hours
How many translations are there to the clocks with $5$, $7$, $10$ and $65$ hours? And if there is one to a clock with $n$ hours: why do the marked points form a grid of squares?
+++ A hint
If $z$ is marked, what about $iz$?
+++ Ours
For $5$ hours $2^2 = 4 = -1$ and $3^2 = 9 = -1$, so there are two. On the clock with $7$ hours the squares are $0, 1, 2, 4$, and $-1 = 6$ is not among them, so there is none. For $10$ hours $3$ and $7$ do it, two again. For $65$ hours there are four, $8, 18, 47$ and $57$.

If $z$ goes to $0$, then $iz$ goes to $r \cdot 0 = 0$. So the grid of the marked points is carried into itself by a quarter turn about $0$. Let $w$ be a marked point other than $0$ that is as near to $0$ as possible. The points $(a + bi)w$ are all marked, and they are the corners of a net of squares with the side $|w|$. A marked point $z$ that is not one of them would lie in such a square, at a distance of less than $|w|$ from the nearest corner, and the difference would be a marked point nearer to $0$ than $w$. So there are no others.
:::

So "to solve $r^2 = -1$ on a clock" and "to translate this one world to the clock" are the same thing. A question that can be put to every world has become a single object, and the answers in $W$ are the translations to $W$.

But one must not ask the letters everything. They only know *equations*. It is true for the letter $x$ that $x \ne 0$, and it is not true for everything that one can put in its place. An equation that holds for the letters holds for everybody. An equation that does not hold for the letters fails for somebody, namely for the letters. That is all they can say.

:::read R:dev.cat.universal.represented.ask-one-group | Which questions about all groups does one group answer?
Pairs that commute, elements of a given order, and a question that no single group can answer for all.
:::

# What never changes
@ What is the best thing to observe?

Thirty-three holes in the form of a cross, and a peg in each, except in the middle. A peg jumps over a neighbour into the empty hole behind it, along a row or a column, and the neighbour is taken away. In the end a single peg should be left.

:::piece pegs
:::

*Press a peg and then the hole to which it jumps.* It is a hard game, known since the days of Louis XIV. Before you spend an evening on it, ask what *cannot* happen. Where can the last peg be?

One looks for something that no move changes. Give every hole a value, and observe the sum of the values of all holes that have a peg. In a move from $x$ over $y$ to $z$ the values $x$ and $y$ disappear and $z$ appears. So the sum never changes if
$$x + y = z$$
for any three neighbouring holes $x, y, z$ in a row or column, in both directions. What kind of values? Any things that can be added, in any order, with a $0$ and with negatives. We call this an **observation**: such a world of values, and a value for each hole, so that these equations hold.

Every observation can forbid something. But one does not want to look for them all. Is there a best one, from which all others can be calculated?

:::try values
Let some observation be given. Show that $y + y = 0$ for each hole $y$ that lies between two others, and that the values repeat along each row and column after three holes.
+++ A hint
The jump can go in both directions.
+++ Another hint
Take four neighbouring holes $u, x, y, z$.
+++ Ours
From $x + y = z$ and $z + y = x$ we get $x + y + y = x$, so $y + y = 0$. For four in a row $u + x = y$ and $x + y = z$. So $z = x + u + x = u + (x + x) = u$, because $x$ lies between $u$ and $y$.
:::

So along a row there are only three values, $a$, $b$ and $a + b$, and then they begin again. One example is easily found. Colour the holes with three colours along the diagonals, so that three neighbours in a row or column always have three different colours. Take a world with four values, $0$ and the three colours, in which each colour added to itself is $0$ and two different colours together make the third.

There are two ways to do this, along the rising diagonals and along the falling ones. In the piece you see both at once: the observation shows two colours, one for each direction.

:::law The best observation
The two colourings together are a best observation. The value of any observation can be calculated from the two colours, in exactly one way.
:::

:::try bestobservation
Prove it. Look at the four holes of a $2$ by $2$ square in the middle.
+++ A hint
How many holes must one know to know all values? And are there any relations between the four colour pairs of the square?
+++ Another hint
Number the colours $1, 2, 3$, and give the hole with the coordinates $(x, y)$ the colours $x + y$ and $x - y$, counted on a clock with three hours. For the square take the holes $(0, 0), (1, 0), (0, 1), (1, 1)$.
+++ Ours
*Four values determine all.* If one knows two neighbours in a row, one knows the whole row: the third is their sum, and so on in both directions. From the square one gets the two middle columns, $x = 0$ and $x = 1$, and the two rows $y = 0$ and $y = 1$, as far as the board reaches. The column $x = -1$ is found from the rows, and the outer holes on the arms from the three columns or rows beside them. So all values of an observation are sums of the four values of the square. And each of the four holes lies between two others, so each of the four values, added to itself, gives $0$. So there are at most $16$ sums, one for each choice among the four.

*The colours obey nothing else.* For the two colourings the four holes have the colour pairs $(1, 1)$, $(2, 2)$, $(2, 3)$, $(3, 1)$, if we call the colour of the middle $1$. Can some of them add up to $(0, 0)$? In the first place we have $1, 2, 2, 3$, and the sum of some of them is $0$ only if one takes none, the two $2$s, or $1$ and $3$ with exactly one of the $2$s. In the second place these choices give $2 + 3 = 1$, then $1 + 1 + 2 = 2$ and $1 + 1 + 3 = 3$. Only the choice of none gives $0$. So all $16$ sums are different, and they are all the pairs of values.

So every pair of values is in exactly one way a sum of some of the four, and we may send this sum to the sum of the same holes in the other observation. This respects adding, because in both worlds every one of the four, added to itself, gives $0$. It sends the four holes to the right values, and with them all the others. And it was the only possibility.
:::

So nobody will find a better one. Whatever can be learned by adding up values, whoever may invent them, is already in the two colours. Now use them.

:::try last
Where can the last peg be if the middle was empty at the beginning? And show: whoever can end with one peg can also end with the last peg in the middle.
+++ A hint
What do the $32$ pegs add up to? The full board is quickly added in rows of three.
+++ Another hint
Three neighbours in a row have the sum $0$.
+++ Ours
Three neighbours in a row add up to $0$. The full board can be cut into eleven such threes. (Four arms of two threes each, and three rows in the middle.) So the full board has the sum $(0, 0)$, and without the middle it is $(1, 1)$, the value of the middle, since a value and itself make $0$.

So the last peg lies in a hole with the colours $(1, 1)$. This means that $x + y$ and $x - y$ are multiples of $3$, and so $2x$ and $2y$ too, and $x$ and $y$. On the board these are the middle and the four holes $(3, 0)$, $(-3, 0)$, $(0, 3)$, $(0, -3)$, the middles of the outer edges.

Suppose that the last peg arrives at $(3, 0)$. Its last jump came from $(1, 0)$, over a peg in $(2, 0)$, for there is no other way to get there. At that moment there were two pegs, in $(1, 0)$ and $(2, 0)$. Let the one in $(2, 0)$ jump over the other one instead. It lands in the middle. For the other three ends it is the same.
:::

It can be done, in $18$ moves if several jumps of the same peg count as one, and not in fewer. Ernest Bergholt found this solution in 1912, and John Beasley proved in 1964 that there is no shorter one.

Do not expect too much from the best observation. It is the best among the observations *of this kind*. It says what is impossible, and not what is possible: a single peg on an outer edge and a single peg in the middle have the same colours, and no move leads from the one to the other, because a single peg cannot move at all. A best solution is best for its task. Whether the task was the right one is another question.

:::answer 2
**What does it mean to be the best solution?** You have now seen it for walks, for numbers and for observations.
:::

# Knight and night
@ What is left if one demands too much?

A best solution contains nothing that was not asked for. So if one asks for more equations, it becomes smaller. How small?

Take the $26$ letters of the alphabet. They are to be things that can be put one after the other, as in words, and each of them can also be undone. Nothing more is known about them. A world of this kind is called a **group**, and the order of the factors does matter in it. Now we demand something. *Two English words that sound alike are to be equal.* What does the best solution look like?

From $bye = by$ follows that $e$ does nothing: undo $b$ and $y$ on both sides, and $e$ is left on one side, and nothing on the other. The letter $e$ is silent, always and everywhere. From $lead = led$, the metal and what the guide did, it follows that $a$ is silent.

:::piece homophones
:::

*Press a pair.* If only one letter is left on the two sides together, it is silent from now on, and it disappears from all the other pairs.

:::try allsilent
How many letters survive? Say what the result means for *every* group in which one chooses $26$ elements so that words that sound alike are equal.
+++ Ours
None. Taken in the order of the list, each pair silences one letter. (For $knight = night$ it is $k$, for $queue = cue$ it is $q$, after $u$ and $e$ are gone.) So the best solution consists of the neutral element alone.

A translation sends the neutral element to the neutral element. So in every other solution the $26$ letters are neutral too. There is no clever choice. However large the group, if words that sound alike are to be equal, every letter has to do nothing.
:::

Jean-François Mestre, René Schoof, Lawrence Washington and Don Zagier published this theorem in 1993, with proofs for English and for French. The proof for English is written in French, and the proof for French in English.

From *one* calculation one knows something about all groups. The best solution is a scout: what happens to it happens to everybody. But here it went to the bottom, and that was easy to see. How does one know that a best solution is *not* smaller than one thinks? Equations have consequences, and nobody sees them all at once.

Take two letters $x$ and $y$ and demand
$$xx = 1, \quad yy = 1, \quad xyxyxy = 1 ,$$
where $1$ is the empty word.

:::try six
Show that every word is equal to one of $1, x, y, xy, yx, xyx$. So the best solution has at most six elements.
+++ A hint
Because of the first two rules only words with alternating letters matter. What do the rules say about $xyx$ and $yxy$?
+++ Ours
As $xx = 1$ and $yy = 1$, two equal neighbours can be deleted, and each letter is undone by itself. So only the words with alternating letters remain. From $xyxyxy = 1$ we get, by undoing the last three letters one after the other, $xyx = yxy$. An alternating word with four letters or more begins with $xyxy$ or $yxyx$. The first is $(xyx)y = (yxy)y = yx$, and the second is $(yxy)x = (xyx)x = xy$. So it can be made shorter, until at most three letters are left: $1, x, y, xy, yx, xyx$ and $yxy$, and the last two are equal.
:::

Perhaps there is another trick, and in truth $xy$ is equal to $1$ or to $yx$? One could search for ever without finding one, and still not know.

:::try triangle
Prove that the six are different. You need no calculation with words, only one example.
+++ A hint
Look for six different motions of some figure, two of which play the parts of $x$ and $y$.
+++ Ours
Take an equilateral triangle, and for $x$ and $y$ the reflections in two of its three axes. Each reflection, done twice, does nothing. One after the other they give a turn by a third of a full turn, or by two thirds, and this, done three times, does nothing. So the three demands hold, and there is a translation from the best solution to the motions of the triangle.

The six words go to: nothing, two reflections, two turns in opposite directions, and the third reflection. These are six different motions. What is equal in the best solution is equal everywhere. As the images are different, the six words are different.
:::

:::law From two sides
What one can derive from the rules shows that a best solution is *at most* so large. A single example that obeys the rules shows that it is *at least* so large.
:::

Where the two meet, it is known. The words come from below, one step after the other, as the fire did. The examples come from the side of all solutions, as the quiet sets did. To show that something does *not* follow from the rules, no search among the consequences will help. One needs a world in which the rules hold and it does not.

:::try squares
Now demand that *every* word, written twice, is $1$. How many elements does the best solution have if there are two letters? And with $m$ letters?
+++ A hint
Write the demand for the word $xy$, and undo something.
+++ Another hint
For the other side use lamps, and switches that change them.
+++ Ours
From $xyxy = 1$ follows, by undoing, $xy = yx$, because each letter is undone by itself. The same holds for any two letters. So the letters of a word can be sorted, and equal ones cancel in pairs. What remains is a choice among the letters. So there are at most $4$ elements for two letters, and at most $2^m$ for $m$.

Take $m$ lamps, and let each letter be the switch of its own lamp. A word changes some of the lamps, and done twice it changes nothing. For each choice among the letters other lamps are changed, so the $2^m$ are different.
:::

It is not always so easy. Pyotr Novikov showed in 1955 that [there are finite lists](A:grp.undecidable.novikov-boone) of letters and rules for which no procedure at all can decide, for every pair of words, whether they are equal in the best solution. It is there, it is unique, and for some questions about it there is no way to work out the answer that never fails.

# Side by side
@ When must there be a best solution, and when can there be none?

How can one be certain that something exists that nobody can calculate? One does not build it from below. One goes to all solutions at once and asks what they have in common, as with the quiet sets.

For groups this looks as follows. Let there be two letters and some rules. A solution is a group with two marked elements that obey the rules. Now take *all* solutions, and put them side by side. A place in the large world is a choice of one element from each of them, and one calculates in each separately. Mark in it the choice $x$ that consists of all the first marks, and the choice $y$ of all the second ones. (All solutions together are too many to form a set. But it is enough to take one copy of each solution that is generated by its two marks, and these can be counted among the ways to call words equal.)

:::law When solutions can be combined
Let certain groups be called good, and let every copy of a good group be good. Suppose that the groups inside a good group are good, and that any number of good groups side by side form a good group. Then for any letters and any rules there is a best solution among the good groups.
:::

:::try sidebyside
Prove it for two letters.
+++ A hint
The large world may contain superfluous things. What do you take out of it?
+++ Another hint
From the large world one can go to each of its members by looking only at this one.
+++ Ours
Let $P$ be the large world, all good solutions that are generated by their marks side by side, with the marks $x$ and $y$. (There is at least one: the group with one element. "Any number" includes none, and no groups side by side give one place.) Let $B$ be the group inside $P$ that $x$ and $y$ generate, everything that can be written as a word in $x$, $y$ and their inverses. It is good, by the two assumptions. The rules hold in $B$, because they hold in each member.

*At least one.* Let $W$ be a good solution with the marks $u$ and $v$. They generate a group $W'$ inside $W$. It is good, and it is a solution, so a copy of it stands somewhere in the row. To look only at this member is a translation from $B$ to $W'$, and so to $W$, and $x$ goes to $u$ and $y$ to $v$.

*At most one.* A translation knows where $x$ and $y$ go, so it knows where each word goes, and $B$ consists of words.
:::

So best solutions exist wherever solutions can be combined and cut down. For the quiet sets, to combine was to take what they have in common. For the stable plans it was that everybody chooses. Equations never stand in the way: an equation that holds in each member of a row holds in the row, and an equation that holds in a group holds in each part of it.

And now it is also clear what stands in the way.

:::try finite
Ask for the best *finite* group with one marked element, without any rules. Show that there is none. Which assumption fails?
+++ A hint
Let somebody bring a finite group with a marked element $x$. Show them a clock.
+++ Ours
In a finite group the powers $x, xx, xxx, \dots$ cannot all be different, so $x$ repeated $m$ times is $1$ for some $m \ge 1$. In every group to which there is a translation the mark, repeated $m$ times, is $1$ too. Now take a clock with $m + 1$ hours and mark the hour $1$. After $m$ steps it is not back at $0$. So there is no translation.

Groups inside finite groups are finite. But infinitely many clocks side by side are not finite.
:::

Each clock is beaten by a larger one. If finite is not demanded, the best solution is the row of whole numbers with the mark $1$. It is all clocks at once. "Finite" is not an equation. Neither is "one of the two is $0$", nor "different from $0$". We have met this before, as the little word *or*.

:::try domain
Call a world of numbers with $1 \ne 0$ *decided* if a product is $0$ only when one of its factors is $0$. Show that there is no best decided world with two marked numbers $x$ and $y$ whose product is $0$.
+++ A hint
In a decided world with $xy = 0$ it has already been decided which one is $0$.
+++ Ours
In a candidate $x = 0$ or $y = 0$. Suppose that $x = 0$. Then in each world to which there is a translation the first mark is $0$. Now take the whole numbers with the marks $1$ and $0$. Their product is $0$, the world is decided, and the first mark is not $0$. So there is no translation. If $y = 0$, take the marks $0$ and $1$.
:::

It is the "or" once more, as with the lamps.

## Four problems

:::try sand
**Sand.** Some places are joined by roads, and on each place lies a heap of grains. A place that has at least as many grains as roads may give way: it sends one grain along each of its roads. Suppose that somebody finds numbers $u(p) \ge 0$ such that, if every place $p$ gives way $u(p)$ times, allowed or not, every place has fewer grains than roads. Show that then the sand comes to rest however one lets it give way, and that no place ever gives way more than $u(p)$ times.
+++ A hint
Suppose that a place exceeds its number, and look at the first time.
+++ Another hint
At that moment $p$ has given way $u(p)$ times and all others at most $u(q)$ times. Compare the grains on $p$ now with the grains that it would have after $u$.
+++ Ours
Let only allowed steps be made, and suppose that at some time a place gives way more often than its number. Look at the first time, and let $p$ be the place. Just before, $p$ has given way exactly $u(p)$ times, and every other place $q$ at most $u(q)$ times. So $p$ has given away as many grains as in $u$, and it has received at most as many. So it has at most as many grains as after $u$, fewer than it has roads. But then it may not give way. That is a contradiction.

So no place exceeds its number, and as there are finitely many places, the sand comes to rest. Let $v(p)$ count how often $p$ gave way in one such run. Then $v$ is itself a list of numbers after which all is calm. So in any other run each place gives way at most $v(p)$ times, and by symmetry exactly $v(p)$ times. The end does not depend on the order, and it is reached with the smallest numbers that are possible.
:::

:::try space
**Fire in space.** A cube consists of $n^3$ small cubes. A small cube catches fire if at least three of its neighbours burn. (Neighbours share a face.) Show that at least $n^2$ matches are needed to burn the whole cube. Do nine suffice for $n = 3$?
+++ A hint
What takes the place of the border?
+++ Another hint
For $n = 3$ number the small cubes in each direction with $0, 1, 2$, and light those for which the sum of the three numbers is a multiple of $3$.
+++ Ours
Count the faces that have fire on exactly one side. When a small cube catches fire, at least three such faces disappear, and at most three arise. So the surface never grows. At the end it is $6n^2$, and $k$ matches give at most $6k$. So $k \ge n^2$.

For $n = 3$ light the nine small cubes whose sum is $0$, $3$ or $6$. In $(0, 1, 1)$ each of the three numbers can be raised by $1$, and each time one comes to a burning cube with the sum $3$. So it catches fire, and $(1, 0, 1)$ and $(1, 1, 0)$ as well. Next, $(1, 0, 0)$ has the neighbours $(0, 0, 0)$, $(1, 1, 0)$ and $(1, 0, 1)$, and all three burn. In the same way $(0, 1, 0)$ and $(0, 0, 1)$ catch fire. Then $(2, 0, 0)$ has $(1, 0, 0)$, $(2, 1, 0)$ and $(2, 0, 1)$. The last two have the sum $3$, and they burn. The same goes for $(0, 2, 0)$ and $(0, 0, 2)$. So all cubes with the sum $1$ and $2$ burn. Exchange each number $k$ for $2 - k$: this exchanges the sums $1$ and $5$, and $2$ and $4$, and the lit cubes remain the lit cubes. So the rest burns as well.
:::

:::try inverse
**An inverse from a false calculation.** In a world where the order of factors matters, let $1 - ab$ have an inverse $c$, so that $c(1 - ab) = (1 - ab)c = 1$. Show that $1 - ba$ has an inverse too, and find it.
+++ A hint
Calculate as if $c = 1 + ab + abab + ababab + \cdots$ made sense. What would the inverse of $1 - ba$ be?
+++ Another hint
$1 + ba + baba + \cdots = 1 + b\,(1 + ab + \cdots)\,a$. Now forget where this came from, and test it.
+++ Ours
The false calculation suggests $1 + bca$. Now we test it honestly. From $(1 - ab)c = 1$ follows $abc = c - 1$. Multiplied out, $(1 - ba)(1 + bca)$ is $1 - ba + bca - b(abc)a$. The last term is $b(c - 1)a = bca - ba$, and what remains is $1$. In the same way $cab = c - 1$ gives $(1 + bca)(1 - ba) = 1$.

The false calculation is correct in one world, that of the endless sums of words in $a$ and $b$. It was a scout.
:::

:::try half
**A world with one half.** On a clock with $12$ hours there is no number $h$ with $2h = 1$. Find the best world of numbers that receives a translation from this clock and in which $2$ has a half. Is it larger than the clock?
+++ A hint
In such a world $12 = 0$ and $2h = 1$. Multiply by $h$, more than once.
+++ Ours
It is smaller. From $12 = 0$ follows $3 = 3 \cdot (2h)(2h) = 12\,h^2 = 0$. So in every such world $3 = 0$. On the clock with $3$ hours $2 \cdot 2 = 4 = 1$, so there $2$ has a half, namely $2$.

And it is the best. Let $W$ be any world of this kind. As $3 = 0$ in it, there is exactly one translation from the clock with $3$ hours to $W$: the hour $k$ goes to $1 + \cdots + 1$ with $k$ terms. It fits with the translation from the clock with $12$ hours, which has no choice either. Who asks for a half on this clock loses nine of the twelve hours.
:::

## Still open

**Five times.** Two letters, and the demand that every word, written $n$ times, is $1$. For $n = 2$ the best solution has four elements. For [$n = 3$](A:grp.geometric.exponent-three) and [$n = 4$](A:grp.geometric.exponent-four) it is finite as well. For $n = 6$ [Marshall Hall proved the same](https://en.wikipedia.org/wiki/Burnside_problem) in 1957. For $n = 5$ nobody knows. William Burnside asked in 1902. Pyotr Novikov and Sergei Adian showed in 1968 that for large odd $n$ the best solution is infinite, although each of its elements returns to $1$ after $n$ steps. For $n = 5$ we know that there is a best solution, that there is only one, and how it is related to every group of this kind. We do not know whether it can be written down in full.

**How many kinds of rules.** With one lamp there are two collections of allowed sets as in our law, with two lamps seven, and with three lamps $61$. For six lamps there are $75{,}973{,}751{,}474$. For seven it was counted in 2010, and the number has twenty digits. For eight lamps we have found no count.

:::answer 3
**What does it mean to be the best solution?** Answer for the last time. A good answer says what "best" compares, why there cannot be two, and when there is none.
:::

:::ours
**Our answer.** A task has many solutions, and there are translations between them, maps that respect what the task is about. A solution is best if there is exactly one translation from it to every solution. That there is at least one means that it obeys no rule that was not demanded. That there is at most one means that it contains nothing that was not asked for. So it is not the largest or the most beautiful one. It is the one that adds nothing of its own.

From this follows that there is only one, up to a dictionary that is itself unique. One need not know what it is made of. It can be reached from below, by doing only what the rules force, and then the order of the steps does not matter. Or it can be reached from the side of all solutions, by taking them together and keeping what is needed. A single example can show that something does not follow from the rules, and a single calculation in the best solution shows something for all.

It exists when solutions can be put together and cut down to a new solution. Equations and rules with "if" and "then" allow this. With words like "or", "finite" and "different" it can fail, and then there may be several answers of which none comes from the other, or an endless row of better ones. And best is always meant for a task. The plan that is best for all students is the worst for all hospitals.
:::

:::found
- Why a fire burns the same fields in every order, and why seven matches are not enough
- How to see from two solutions whether there is a smallest one
- A plan that everybody would choose, and who pays for it
- What the numbers are: a beginning, a next, and nothing else
- How to prove an equation for all worlds by proving it for whole numbers
- Two colours that know all that can be observed in a game
- How to be certain that something does not follow from the rules
:::
