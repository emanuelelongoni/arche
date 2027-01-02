title: Mixed solutions
question: What does a puzzle betray when one mixes its solutions?
design: varieties
needs: sets and functions; calculating with 0 and 1 modulo 2; proof by induction
colour: #6b3a00
form: chapters

# Three solutions
@ Can one make a new solution from old ones?

Six lamps stand in a row, and beside them lies a pile of cards. Each card speaks of one, two or three lamps and wants something: that $a$ or $b$ burns, that $c$ and $d$ differ, that of $a, b, c$ an even number burn. We switch the lamps on and off until every card is content. Then we have a **solution** of the puzzle. (A card that no row can please would spoil every puzzle. So there are no such cards, as long as a card names different lamps.)

Somebody has done the work already and shows us three solutions. Can we make a fourth one from them, without looking at the cards?

:::piece mix
:::

*Lay down which numbers of burning lamps make a burning lamp.* For each lamp the three solutions are compared: it burns in none, in one, in two or in all three of them. Your rule says in which of these cases the new row has a burning lamp. A card that is not content with the new row turns red. Try all four piles, and test each rule on other solutions too.

For three of the piles there is a rule that never fails, and for each it is another one. Let us see where this comes from.

:::try pairs
In the first pile every card speaks of at most two lamps. Take the **vote**: a lamp burns if it burns in at least two of the three rows. Show that every card about two lamps is content with it: if three rows please it, then so does the row that the vote makes of them. It does not matter what stands on the card.
+++ A hint
Look only at the two lamps of the card. How many of the three rows have the value of the vote at the first of them?
+++ Ours
At the first lamp at least two of the three rows have the value that wins. At the second lamp again at least two. Two and two are more than three, so one of the rows has the winning value at both lamps. This row pleases the card. The new row looks the same at these two lamps, so it pleases the card too.
:::

:::try odd
In the second pile some cards want an even number of burning lamps among certain lamps, and others an odd number. Which single rule that only counts keeps all of them content, the even ones and the odd ones, and why?
+++ A hint
Write $1$ for a burning lamp and $0$ for one that is off. Then add.
+++ Another hint
What is $x + y + z$ modulo $2$, if none, one, two or three of the values are $1$?
+++ Ours
The rule: a lamp burns if it burns in exactly one or in all three rows. The new value is $x + y + z$, calculated modulo $2$. Add the values of the lamps on the card. For the new row one gets the sum of the three old sums. If each of these is even, so is the new one. If each is odd, the sum of three odd numbers is odd.
:::

:::try nothing
A card says: of $a, b, c$ *exactly one* burns. The fourth pile consists of such cards. Show that no rule that makes a new row from three rows, and only counts in how many of them a lamp burns, is content with it.
+++ A hint
Which rows please the card? Take all of them.
+++ Ours
Three rows please the card: $100$, $010$ and $001$. If we take these three, each of the lamps $a, b, c$ burns in exactly one of them. So a rule that only counts treats the three lamps alike. The new row is $000$ or $111$, and neither pleases the card.
:::

So a card about two lamps, a card about even and odd, and a card "exactly one" behave quite differently, long before one has solved a puzzle. Let us put this more exactly.

A row gives each lamp one of the values $0$ and $1$. A **rule** with $k$ places, where $k$ is one of the numbers $1, 2, 3, \dots$, assigns to any $k$ values one value. It is applied lamp by lamp: from $k$ rows it makes a new one. A rule **keeps** a card if the following holds: whenever $k$ rows please the card, so does the row that the rule makes of them. The $k$ rows need not be different.

:::law Mixing
If a rule keeps every card of a puzzle, it makes a solution from any solutions of the puzzle.
:::

There is nothing to prove, but there is something to win. The rule does not know the puzzle. It only knows which *kinds* of cards occur in it. Two cards are of the same kind if they say the same about different lamps, such as "$a$ or $b$ burns" and "$c$ or $d$ burns". A **box** holds certain kinds, and each of its cards may be used as often as one likes, for any lamps. A card may also name a lamp twice, and then it can happen that no row pleases it any more, as with "$a$ and $a$ differ". So test the rule on one card of each kind that names different lamps, one for each place. If the rule keeps these, it keeps every card of these kinds, also one that names a lamp twice. For from equal columns the rule makes equal values. Then it works for every puzzle from the box, with six lamps or with a million.

Now let some of the lamps stand behind a curtain. We see only the others. Which rows can one see when all cards are content? This is a condition on the lamps in front, and it may be one that stands on no card. We say that it can be **made** from the kinds of cards that were used. For example, take the lamps $a$, $x$, $b$, with $x$ behind the curtain, and the cards "$a$ and $x$ differ" and "$x$ and $b$ differ". In front one sees: $a$ and $b$ are alike.

:::try curtain
A rule keeps every kind of card in a box. Show that it also keeps each condition that can be made from this box.
+++ A hint
A row in front of the curtain pleases the condition. What does this mean for the lamps behind it?
+++ Ours
Let $k$ rows in front please the condition. Each of them can be completed behind the curtain to a solution of the whole puzzle. Apply the rule to these $k$ solutions. The result is a solution. What one sees of it in front is just the row that the rule makes from the $k$ rows in front. So it can be completed, and it pleases the condition.
:::

:::try impossible
A box has only cards that say "if this lamp burns, then that one". Can one make from them the condition "$a$ or $b$ burns", with as many lamps behind the curtain as one likes?
+++ A hint
Look for a rule that keeps all cards of the box, but not the condition.
+++ Another hint
Two rows are enough: $10$ and $01$.
+++ Ours
No. Take the rule with two places by which a lamp burns in the new row if it burns in *both* rows, and is off otherwise. It keeps "if $x$ burns, then $y$": if $x$ burns in the new row, it burned in both rows, so $y$ burned in both, and burns in the new one. By the last task it keeps everything that can be made from such cards. But from $10$ and $01$, which please the condition, it makes $00$, and there neither $a$ nor $b$ burns.
:::

One rule and two rows show that something is impossible, for *any* number of hidden lamps. We did not have to go through any attempts, and we did not have to know how many hidden lamps might be needed.

:::answer 0
**What does a puzzle betray when one mixes its solutions?** So far a rule tells us what cannot be made. What else might it be good for? Write down what you suspect.
:::

# The lamps that must burn
@ What if one may always choose the darker way?

Let us keep to one rule at a time. The first one is the rule **both**: from two rows it makes a new one, and there a lamp burns if it burns in both rows, and is off otherwise. Some cards that are kept by it:

- $a$ burns.
- If $a$ and $b$ burn, then $c$ burns too. (There may be any number of lamps before the "then", also only one.)
- $a$, $b$ and $c$ do not all burn. (Here too the number may be any.)

Such cards are everywhere. *Whoever has flour, water and fire can have bread. From two sides and the angle between them one can calculate the third side. Whoever wants to take this course must have passed those two.*

:::piece force
:::

*Switch lamps on until every card is content, and as few as possible.* An unhappy card is marked. A lamp that has once been switched on stays on, unless you begin again.

:::try least
All cards of a puzzle are kept by the rule "both", and the puzzle has a solution. Show that one solution is the darkest of all: every lamp that burns in it burns in every solution.
+++ A hint
There are only finitely many solutions. Mix them all.
+++ Ours
Apply the rule to the first two solutions, then to the result and the third one, and so on through all of them. In the end one has a solution in which exactly those lamps burn that burn in all solutions.
:::

So the lamps that *must* burn, perhaps none at all, are already a solution by themselves. How does one find them without knowing all solutions?

Let a box with finitely many kinds of cards be given. We call a method for the puzzles from this box **fast** if the number of its steps is at most a fixed power of the number of lamps and cards, up to a constant factor. The power and the factor may depend on the box. To try all $2^n$ rows is not fast.

:::try method
As in the last task, let the rule "both" keep all cards of the box. But now a puzzle may have no solution. Find a fast method that calculates the darkest solution, or says that there is none. For a card $C$ and a row $r$ you may ask: which rows please $C$ and burn wherever $r$ burns?
+++ A hint
Begin with all lamps off. If a card is not content, what can you conclude about the darkest solution?
+++ Another hint
Suppose that up to now you have switched on only lamps that must burn. Look at the rows that please the card and burn at least where yours does. What do you know if there are none? If there are some, one of them is the darkest.
+++ Ours
Begin with the row $r$ in which all lamps are off. We always keep to this: *in $r$ only such lamps burn as burn in every solution.*

If all cards are content, $r$ is a solution, and it is the darkest.

If a card $C$ is not content, look at the rows of its lamps that please it and in which at least those lamps burn that burn in $r$. Every solution shows such a row. If there is none, the puzzle has no solution. Otherwise the rule "both" makes a darkest one $s$ from them, for the new row pleases $C$ and still burns where $r$ does. Every lamp that burns in $s$ burns in every solution. So switch on the lamps of $s$. At least one is new, because $C$ was not content with $r$.

For $n$ lamps this happens at most $n$ times, and each time one looks through the cards at most once.
:::

:::law Both
If the rule "both" keeps all cards of a puzzle, one finds its darkest solution, or sees that there is none, by switching on only what must burn. Nothing is ever taken back.
:::

You have used this method whenever you have drawn conclusions: what is given burns, and each card is a rule for concluding. The method ends when nothing new follows. In a finite group one finds the smallest subgroup that contains some given elements in the same way.

We have found the method for cards of which we know only that the rule keeps them. Are there others than those in the list at the beginning?

:::try shape
A card with finitely many lamps is kept by the rule "both". Show that one can replace it by several cards of the two forms "if all lamps of $A$ burn, then $b$ burns" and "the lamps of $A$ do not all burn", where $A$ is a set of lamps and may also be empty.
+++ A hint
For each row $r$ that does *not* please the card you need one of the new cards which $r$ does not please either, and which excludes no row that pleases the card.
+++ Another hint
Let $A$ be the set of the lamps that burn in $r$. Which rows that please the card burn on all of $A$?
+++ Ours
Let $r$ be a row that does not please the card, and let $A$ be the set of the lamps that burn in it.

*First case.* No row that pleases the card burns on all of $A$. Then the new card "the lamps of $A$ do not all burn" excludes no row that pleased the old one, and it does exclude $r$.

*Second case.* There are such rows. The rule makes from them a darkest one $s$, and $s$ pleases the card. In $s$ all lamps of $A$ burn. As $s$ is not $r$, another lamp $b$ burns in $s$, and it burns in all these rows. So "if all lamps of $A$ burn, then $b$ burns" excludes no row that pleased the old card. It does exclude $r$, for $b$ is not in $A$.

Take these new cards for all rows $r$ that do not please the old card. Together they say the same as it does. (If a card names a lamp twice, count this lamp only once: a row gives one value to each of the different lamps on the card. If some row pleases the card, the second form does not occur with an empty $A$, and the first form with an empty $A$ says that $b$ burns. If no row pleases the card, take a lamp $b$ on it and the two new cards "$b$ burns" and "$b$ does not burn".)
:::

And "both" does keep these two forms. If all lamps of $A$ burn in the new row, they burn in both old ones, so $b$ burns in both, or it cannot happen. So the rule knows its cards: "both" keeps exactly those that draw conclusions. And there is a mirror image. If one exchanges on and off everywhere, "both" becomes the rule **either**: a lamp burns if it burns in at least one of the two rows. Then one begins with all lamps on, and switches off what must be off.

# Nothing to regret
@ What does a vote buy?

Five friends want to phone each other on Saturday, each at a certain hour. There are wishes: Ben at least $2$ hours after Ada, Cleo at most $5$ hours after Ben (or before him), and so on. Each wish speaks of two people. It says that the difference of their hours is not smaller than some number, or not larger, or both.

Now there are not two values but many. If all three hours are different, none of them has a majority. But one can take the *middle* one of three hours. If at least two of them are equal, it is their common value.

:::try median
Let $a_1 - b_1 \le d$, $a_2 - b_2 \le d$ and $a_3 - b_3 \le d$. Show that the middle one of $a_1, a_2, a_3$ minus the middle one of $b_1, b_2, b_3$ is at most $d$ too. What follows for the wishes?
+++ A hint
At least two of the three $b_i$ are at most as large as their middle one.
+++ Ours
Let $b$ be the middle one of the $b_i$. At least two of the $b_i$ are at most $b$. For these two $i$ we have $a_i \le b_i + d \le b + d$. So at least two of the three $a_i$ are at most $b + d$, and hence also the middle one.

A wish consists of one or two sentences of the form $a - b \le d$ or $b - a \le e$. So the rule "the middle one" keeps each wish.
:::

From now on we allow quantities with any finite number of values. A **vote** is a rule $m$ with three places such that $m(x, x, y)$, $m(x, y, x)$ and $m(y, x, x)$ are always $x$. What it does with three different values is left open here. But whether a vote keeps a card can depend on it, so one has to test the vote that one has chosen. On two values there is only one vote, and "the middle one" is a vote for numbers.

:::piece regret
:::

*Give each of the five an hour, one after another.* An hour is white if no wish forbids it, as far as one looks only at the people who already have one. First look at the wishes alone. How often do you get stuck? Then choose "All conclusions about two people", and begin again.

With all conclusions one never gets stuck, in whatever order one goes. This needs a reason. Let there be at least two quantities, and let each card speak of one or two of them. For each two quantities $i$ and $j$ let $P_{ij}$ be the set of the pairs of values that are still allowed.

- At the beginning it holds those pairs that please all cards that speak of no other quantities than $i$ and $j$.
- Now take a third quantity $k$. A pair $(u, v)$ in $P_{ij}$ has a *partner* in $k$ if there is a value $w$ with $(u, w)$ in $P_{ik}$ and $(v, w)$ in $P_{jk}$. Strike out all pairs of $P_{ij}$ that have no partner in $k$, all at once.
- Go on, with all $i$, $j$ and $k$, until nothing can be struck out any more.

No solution is lost in this way, for a pair without a partner occurs in no solution. And one comes to an end, since there are only finitely many pairs. If some $P_{ij}$ has become empty, there is no solution.

:::try kept
Let $m$ be a vote that keeps all cards. Show that $m$ keeps the sets $P_{ij}$ too, at the beginning and after each striking out.
+++ A hint
What does one see of the quantities $i$ and $j$, if $k$ stands behind a curtain?
+++ Ours
At the beginning $P_{ij}$ is given by cards, and $m$ keeps each of them. Suppose that $m$ keeps the sets up to now, and that we strike out in $P_{ij}$ with the help of $k$. What is left are the pairs $(u, v)$ in $P_{ij}$ for which there is a $w$ with $(u, w)$ in $P_{ik}$ and $(v, w)$ in $P_{jk}$. That is what one sees of $i$ and $j$ if $k$ stands behind the curtain. So $m$ keeps it.
:::

:::try three
As before, let a vote $m$ keep all cards. Now nothing more is left to strike out, and no $P_{ij}$ is empty. Three quantities have already got values $a_1, a_2, a_3$, and each two of these are allowed together. Show that there is a value for a fourth quantity that is allowed with all three.
+++ A hint
For two of the three there is always a common value. That makes three candidates.
+++ Ours
Let $w_{12}$ be allowed with $a_1$ and $a_2$, $w_{13}$ with $a_1$ and $a_3$, and $w_{23}$ with $a_2$ and $a_3$. They exist, because otherwise a pair would have to be struck out. Let $w = m(w_{12}, w_{13}, w_{23})$.

Is $w$ allowed with $a_1$? The pairs $(a_1, w_{12})$ and $(a_1, w_{13})$ are allowed. For $w_{23}$ there is some value $b$ of the first quantity such that $(b, w_{23})$ is allowed, for otherwise $(a_2, w_{23})$ would have to be struck out. The rule makes an allowed pair from these three, and this is

$$\bigl( m(a_1, a_1, b), \; m(w_{12}, w_{13}, w_{23}) \bigr) = (a_1, w) .$$

In the same way $w$ is allowed with $a_2$ and with $a_3$. In each case one of the three candidates may have a fault, and the other two outvote it.
:::

So one gets from three quantities to four. The first value may be any that occurs in an allowed pair, the second one exists because of this pair, or because this pair has a partner, and the third one because the pair of the first two has a partner. And from four to five? For each three of the four values we have just found a candidate that is allowed with these three. Take three of these candidates. Each of them has a fault with at most one of the four values, and no two with the same. So for each of the four at least two of the three candidates are right, and the vote is right for all four. So it goes on, from any number to the next. ([A sentence about sets](A:alg.corners.common-point) says the same: take finitely many sets, at least two, and let a rule make from any three points one that lies in each of the sets that contains two of them. If any two of the sets meet, then all of them meet.)

:::law Nothing to regret
Let a puzzle have at least two quantities, let each card speak of at most two of them, and let a vote keep all cards. Strike out pairs until nothing more can be struck out. If no set of pairs has become empty, one can choose the values one after another, in any order, each allowed with those before it, and one never has to take anything back.
:::

(The first value is to occur in some allowed pair.) This is a fast method if the number $q$ of values is fixed. With $n$ quantities there are at most $n^2q^2$ pairs to strike out, and to find the next one takes at most about $n^3q^3$ steps.

What about cards with more than two different quantities? If no row pleases such a card, the puzzle has no solution. If some row pleases it and a vote keeps it, it can be [replaced by cards about two](A:alg.corners.pairs) of its quantities each: a pair of values is allowed if it occurs in a row that pleases the card. For let a row be given, and for any two places let some row please the card and agree with the given one there. We show the same for any $r$ places, first for $r = 3$, then for $4$, and so on. Choose three of the $r$ places, and leave out one of them each time. For the $r - 1$ others the step before gives a row that pleases the card and agrees with the given one there. At each of the $r$ places at least two of these three rows are right. So their vote pleases the card and agrees with the given row at all $r$ places. If these are all places of the card, the vote is the given row. So the law covers these cards too.

:::try ways
What does striking out mean for the wishes? The hours are whole numbers, and so are the bounds. Let $d_{ij}$ be the bound in $t_j - t_i \le d_{ij}$. Which new bound follows from $d_{ik}$ and $d_{kj}$? Think of $d_{ij}$ as the length of a road from $i$ to $j$.
+++ A hint
Add two inequalities.
+++ Another hint
Let $i$ have the hour $u$ and $j$ the hour $v$. Between which numbers must the hour of $k$ lie, because of $u$, because of $v$, and because of the day?
+++ Ours
From $t_k - t_i \le d_{ik}$ and $t_j - t_k \le d_{kj}$ follows $t_j - t_i \le d_{ik} + d_{kj}$. So one replaces $d_{ij}$ by $d_{ik} + d_{kj}$ if this is smaller. If the $d_{ij}$ are lengths of roads, one asks whether the way over $k$ is shorter.

*This is striking out.* The day has a beginning and an end. For them the beginning of the day counts as one more person, with roads to and from all the others. Let $i$ have the hour $u$ and $j$ the hour $v$. A partner $w$ in $k$ must lie between $u - d_{ki}$ and $u + d_{ik}$, between $v - d_{kj}$ and $v + d_{jk}$, and within the bounds of the day for $k$. Such a whole number exists exactly if none of the three lower ends is greater than one of the three upper ends. The ends that belong to $u$ and $v$ give the new bounds $v - u \le d_{ik} + d_{kj}$ and $u - v \le d_{jk} + d_{ki}$. An end that belongs to $u$ or $v$ and one that belongs to the day give new bounds between $i$ or $j$ and the beginning of the day.

*When it ends.* If a way that leads back to its beginning has a negative length, there is no solution, for then some $t_i - t_i$ would have to be negative. Suppose that there is no such way. Each bound that arises is the length of some way. If one leaves out the closed pieces of a way, it does not become longer, so no bound becomes smaller than the length of the shortest way. As all are whole numbers, one comes to an end. Then $d_{ij} \le d_{ik} + d_{kj}$ holds always. So $d_{ij}$ is at most the length of every way from $i$ to $j$, one road after another. Hence $d_{ij}$ is now *the length of the shortest way from $i$ to $j$*.

*And there is a timetable.* Take a fixed $i$ and let $t_j = d_{ij}$ for all $j$. Then $t_j - t_k = d_{ij} - d_{ik} \le d_{kj}$, so all wishes are fulfilled. If one moves all times by the same number, the beginning of the day gets its hour. In this timetable $t_j - t_i$ is exactly $d_{ij}$, so no bound can be improved.

So a timetable and a road map are the same puzzle.
:::

:::read R:dev.alg.corners.vote.middle-one | When is it enough to check two at a time?
What a vote means for all algebras that obey the same laws, if it is written as a term. And why no class of groups has such a term, unless all its groups have only one element.
:::

# The one that stands alone
@ How many solutions does one need to know them all?

The third rule was: a lamp burns if it burns in one or in three of the rows. As a formula it is $x + y + z$ modulo $2$. If two of the three rows are equal, they cancel, and *the third one wins*. That is the opposite of a vote.

Again somebody has a secret pile of cards, and all we know is that this rule keeps each of them.

:::piece secret
:::

*Find out which rows are solutions, and ask as seldom as possible.* Set a row and ask. The piece writes down every solution that one gets by mixing those you know. If you ask for a row that cannot be a solution because of an earlier no, it often tells you so.

Each new solution doubles what we know. Let us see why. From a list of rows, at least one, one gets others by adding up an *odd* number of rows of the list, lamp by lamp modulo $2$. Call these the **odd sums** of the list. They arise by applying the rule again and again.

:::try double
Let $M$ be the set of the odd sums of a list, and let $r$ be a row that is not in $M$. If $r$ is added to the list, how many odd sums are there?
+++ A hint
Which odd sums use $r$, and which do not?
+++ Another hint
Take a fixed $m_0$ in $M$. The sum of $r$ and an *even* number of rows of the list can be written as $r + m_0 + m$ with $m$ in $M$.
+++ Ours
Twice as many. An odd sum without $r$ is in $M$. An odd sum with $r$ has the form $r + e$, where $e$ is a sum of an even number of rows of the list. With a fixed $m_0$ in $M$ we have $e = m_0 + (m_0 + e)$, and $m_0 + e$ is an odd sum, so an element of $M$. (Equal rows cancel in pairs, so the number remains odd.) Conversely $r + m_0 + m$ is always of this kind. So there are as many of the second sort as $M$ has elements.

No row is of both sorts. If $r + m_0 + m = m'$, then $r = m' + m_0 + m$, and this would be an odd sum of odd sums, so $r$ would be in $M$.
:::

:::law A short list
Let the rule $x + y + z$ keep all cards of a puzzle with $n$ lamps, and let there be a solution. Then the number of solutions is $2^d$ with some $d \le n$, and there is a list of $d + 1$ solutions whose odd sums are all of them.
:::

For begin with a list of one solution. As long as some solution is not an odd sum of the list, add it. The number of odd sums doubles each time, and there are at most $2^n$ rows.

So a puzzle with $1000$ lamps may have more solutions than there are atoms in the world, and yet at most $1001$ of them tell the whole story. How does one find such a list if one has only the cards?

:::try card
All cards say that among certain lamps an even or an odd number burn. You have a list of solutions for the cards up to now, at least one, and every solution for these cards is an odd sum of the list. Now one more card is added. Make from the old list one for the longer pile.
+++ A hint
Sort the list: the rows $p_1, \dots, p_s$ please the new card, and the rows $q_1, \dots, q_t$ do not. When does an odd sum please it?
+++ Another hint
An odd sum pleases the card exactly if it uses an even number of the $q_j$. So use the $q_j$ in pairs.
+++ Ours
Say the card wants an even number. The rows $p_i$ have an even number of burning lamps on the card, the $q_j$ an odd one. So a sum pleases the card exactly if it uses an even number of the $q_j$. If the card wants an odd number, it is the same: an odd sum with an even number of $q_j$ uses an odd number of $p_i$, and the total is odd. With an odd number of $q_j$ it uses an even number of $p_i$, and the total is even.

If there is no $p_i$, no odd sum uses an even number of the $q_j$. So there is no solution. If there is no $q_j$, the list remains.

Otherwise the new list is $p_1, \dots, p_s$ together with the rows $p_1 + q_1 + q_j$ for $j = 2, \dots, t$. These please the card. And every odd sum with an even number of $q_j$ is an odd sum of the new list: take the $q_j$ that it uses in pairs, and write $q_j + q_k = (p_1 + q_1 + q_j) + (p_1 + q_1 + q_k)$. For $j = 1$ write $q_1 + q_k = p_1 + (p_1 + q_1 + q_k)$. In both cases two rows are replaced by two.
:::

At the beginning, without cards, all $2^n$ rows are solutions. For them a list with $n + 1$ rows is enough: the one with all lamps off, and those in which a single lamp burns. With each card the list becomes shorter by one, or it remains, or everything is over. So this too is a fast method. It does not guess, and it takes nothing back.

You know it perhaps in another dress: these cards are linear equations modulo $2$. Every card that is kept by $x + y + z$ can be replaced by such equations. For a card about at least two lamps that some row pleases, [this is a known law](A:alg.corners.eg-two-values). A card about one lamp that some row pleases says that the lamp burns, or that it is off, or nothing. And if no row pleases a card, one takes the two equations "$a$ burns" and "$a$ is off".

The rule has a relative in every group: $p(x, y, z) = xy^{-1}z$. For it $p(x, y, y) = x$ and $p(x, x, y) = y$, so the one that stands alone wins if it stands at an end. (In the middle it need not: on the clock $3$ with addition, $1 - 0 + 1 = 2$.)

:::read R:dev.alg.corners.fourth.missing-corner | If three corners always force the fourth, must one formula compute it?
What the two laws $p(x, y, y) = x$ and $p(x, x, y) = y$ mean for a whole class of algebras.
:::

:::answer 1
"Both" finds the lamps that must burn. A vote saves one from regret. The rule $x + y + z$ makes a short list, or shows that there is no solution. Each time one rule gave a fast method for the puzzles from each box that it keeps, if the box has finitely many kinds of cards. **What does a puzzle betray when one mixes its solutions?**
:::

# The puzzle of the rules
@ Which conditions can one make from a box?

Let a box hold certain kinds of cards. If a rule keeps the box and does not keep a condition, then the condition cannot be made from the box. Now turn it round. *Suppose that every rule that keeps the box also keeps the condition. Can one then make it?*

It would be surprising. We would have to build a puzzle, perhaps with many hidden lamps, and all we have is a sentence about rules.

First let us see what a rule is. With three places it must say what it makes of $000$, of $001$, of $010$, and so on. These are eight decisions between $0$ and $1$. *So a rule with three places is a row of eight lamps.*

:::piece rules
:::

*Build a rule, and choose which cards it is to keep.* Each corner of the cube is a lamp. It says what the rule makes of the three values that stand in it, and an edge joins two corners that differ in one value. If the rule does not keep a card, you see three rows that please the card and what becomes of them.

:::try table
A rule with three places is to keep the card "if $x$ burns, then $y$". Express this by cards for the eight lamps of the rule. Lay one card for each choice of three rows that please the card, in order, where a row may be chosen several times. Lay it also if it says nothing. How many cards of which kind are these?
+++ A hint
Three rows please the card: $00$, $01$ and $11$. Choose three of them and write them under one another.
+++ Another hint
From $01$, $11$, $00$ the rule sees $0, 1, 0$ at the lamp $x$ and $1, 1, 0$ at the lamp $y$.
+++ Ours
There are $3 \cdot 3 \cdot 3 = 27$ ways to choose three rows, in order, from $00$, $01$ and $11$. Written under one another they have two columns, $u$ at the lamp $x$ and $v$ at the lamp $y$. The new row pleases the card if the value of the rule at $u$ is $1$ only if that at $v$ is. So each choice gives one card: "if the lamp $u$ burns, then the lamp $v$". Here $v$ arises from $u$ by turning some zeros into ones, or none. (If only $00$ and $11$ are chosen, $u$ and $v$ are the same lamp. These $8$ cards say nothing.)

So the rules with three places that keep the card "if … then" are the solutions of a puzzle whose cards all say "if … then". It has $20$ solutions.
:::

This is so for every box: *the rules that keep the box are the solutions of a puzzle with cards from the box itself.* For rules with $k$ places it has $2^k$ lamps, one for each column of $k$ values. For each card of the box and each choice of $k$ rows that please it, one lays a card on the lamps that belong to its columns. (It can happen that two columns are equal. Then a card speaks twice of the same lamp. We allow that. And if the box holds infinitely many kinds of cards, finitely many cards are enough: there are only finitely many rules with $k$ places, and for each of them that does not keep the box one lays a card that shows it.)

:::try small
The box holds only the card "exactly one of $a, b, c$ burns". Write down the puzzle of its rules with *two* places. It has four lamps: $00$, $01$, $10$, $11$. Which solutions has it? What does one see if only the lamps $01$ and $10$ stand in front of the curtain?
+++ A hint
Two rows that please the card may be equal or different. Take $100$ twice, and then $100$ and $010$.
+++ Ours
The row $100$ twice gives the columns $11$, $00$, $00$. So the card says: exactly one of the lamps $11, 00, 00$ burns. Hence $11$ burns and $00$ is off.

The rows $100$ and $010$ give the columns $10$, $01$, $00$. As $00$ is off, exactly one of $10$ and $01$ burns. The other choices of two rows say the same again.

So there are two solutions, the rules "take the first value" and "take the second value". In front one sees $01$ or $10$: *the two lamps differ*. So we have made the condition "$a$ and $b$ differ" from the card "exactly one", and we did not have to look for a way. And the two columns $01$ and $10$ are nothing but the two rows of the condition, written under one another.
:::

What has happened here by itself always works.

:::try converse
Let $R$ be a condition on $n$ lamps, and let $r_1, \dots, r_k$ be all rows that please it, with $k \ge 1$. Suppose that every rule that keeps the box keeps $R$ too. Read off $n$ lamps in the puzzle of the rules with $k$ places, so that one sees exactly the rows of $R$. You may read off the same lamp more than once.
+++ A hint
Write the $k$ rows under one another. What are the columns?
+++ Another hint
A solution of the puzzle is a rule $f$. What does one see of it at the $n$ lamps that belong to the columns?
+++ Ours
Write $r_1, \dots, r_k$ under one another. There are $n$ columns with $k$ values each, and each column is a lamp of the puzzle. Leave these lamps in front, and put all others behind the curtain.

A solution of the puzzle is a rule $f$ that keeps the box. At the lamp of the $i$-th column stands the value that $f$ makes of it. So in front one sees *the row that $f$ makes of $r_1, \dots, r_k$*.

By assumption $f$ keeps $R$, so this row pleases $R$. Thus one sees only rows of $R$.

And one sees all of them. For the rule "take the $j$-th value and forget the others" keeps every card. It is a solution, and it shows $r_j$.
:::

One case needs a word. If two lamps of $R$ are alike in every row, their columns are equal, and in the puzzle they are one and the same lamp. For $R$ we need two, so we need the card "$a$ and $b$ are alike". We always allow it. It costs nothing, for in a puzzle one can take one lamp in the place of two that are to be alike.

:::law Made or prevented
Let $R$ be a condition on finitely many lamps that at least one row pleases, and take a box of cards. If "alike" is allowed, exactly one of two things is true. Either $R$ can be made from the box, or there is a rule that keeps the box and does not keep $R$.
:::

So if the box holds finitely many kinds of cards, each question of this kind has a finite proof, whatever the answer is: a puzzle, or a rule and some rows. (Whether a rule keeps the box can then be tested on finitely many rows.) In algebra the same thought is at work in [the free algebra](R:dev.alg.laws.free-unique.nothing-equal-without-reason). Its elements are the terms, and two count as one if the laws make them equal. Here the solutions are the rules. *The rules know everything about what a box can do.* The more rules keep it, the less one can make from it.

The law leaves out the condition that no row pleases. Here only the rules "always off" and "always on" count. If one of them keeps the box, all lamps off or all lamps on solve every puzzle from it, so there is no puzzle without a solution. If neither does, some card with $r$ places forbids that all its lamps are off, and some card with $s$ places forbids that all are on. Take $r + s - 1$ lamps. Lay the first card on any $r$ of them and the second on any $s$. In each row at least $r$ lamps are off or at least $s$ are on. So no row pleases all these cards.

:::try tools
The box holds only the card "exactly one of $a, b, c$ burns", and a card may name the same lamp twice. Make from it: "$a$ is off", "$a$ and $b$ differ", "$a$ or $b$ is off".
+++ A hint
What does the card say if it names $a, a, x$?
+++ Ours
*$a$ is off:* exactly one of $a, a, x$ burns. If $a$ burned, two would burn. So $a$ is off, and $x$ burns.

*$a$ and $b$ differ:* exactly one of $a, b, y$ burns, and $y$ is off.

*$a$ or $b$ is off:* exactly one of $a, b, x$ burns, with $x$ behind the curtain. If both $a$ and $b$ are off, let $x$ burn. If one of them burns, let $x$ be off. If both burn, nothing helps.
:::

Can one go on like this and make everything from this one card? By the law this is a question about its rules. We know of only one sort of rule that keeps it: "take the $j$-th value and forget the others". Are there more?

# An election
@ Can a country follow a rule?

Three people stand for election: Ada, Ben and Cleo. Each voter puts them in an order. For the whole country one wants an order too. So one asks three questions:

- Is Ada before Ben?
- Is Ben before Cleo?
- Is Cleo before Ada?

An order answers them with yes or no. It never answers three times yes, for then they would stand in a circle, and never three times no. Every other row belongs to exactly one order. *So a voter is a row that pleases the card "not all alike".*

:::piece election
:::

*Give each of the three voters an order.* Press a name to put it one place further to the front. The first one goes to the end. For each question the majority decides. Can you bring it about that the country has no order?

In 1785 the Marquis de Condorcet noticed that this can happen. Is it the fault of the majority? Perhaps another rule would do. It may be different for each question. It may give more weight to some voters than to others. We ask only for three things:

- The answer of the country to a question depends only on the answers of the voters to *this* question.
- If all voters agree on a question, the country agrees with them.
- The country always has an order.

So we look for three rules $f, g, h$ with one place for each voter. If each voter gives a row that is not all alike, then the row of the three results must not be all alike either. For a set $A$ of voters let us write $f(A)$ for the result if exactly the voters in $A$ say yes. So $f(\varnothing) = 0$ and $f(\text{all}) = 1$, and likewise for $g$ and $h$.

:::try same
Let $A$ be a set of voters and $A'$ the set of the others. Show that $f(A) \ne g(A')$. Conclude that $f$, $g$ and $h$ are the same rule, and that $f(A) \ne f(A')$.
+++ A hint
Let those in $A$ say yes to the first question and no to the second, and the others the other way round. Which answers may they give to the third question?
+++ Another hint
The third question is still free. Use it to exclude that $f(A)$ and $g(A')$ are equal.
+++ Ours
Those in $A$ answer $1, 0$ to the first two questions, the others $0, 1$. Then every answer to the third is allowed. If all say no, the country gets $f(A), g(A'), 0$, so $f(A)$ and $g(A')$ are not both $0$. If all say yes, it gets $f(A), g(A'), 1$, so they are not both $1$. Hence $f(A) \ne g(A')$.

The three questions play the same part. So for any two of the three rules the value of the one at $A$ is different from the value of the other at $A'$. Now $g(A)$ and $h(A)$ are both different from $f(A')$. There are only two values, so $g(A) = h(A)$. In the same way $f(A) = g(A)$, for both are different from $h(A')$. As $A$ was any set, $f = g = h$, and $f(A) \ne g(A') = f(A')$.
:::

So the country treats all questions alike. Call a set $A$ of voters **strong** if $f(A) = 1$: if they all want something, they get it, even against all others. Of $A$ and $A'$ exactly one is strong.

:::try split
Divide the voters into three groups $A$, $B$ and $C$, some of which may be empty. Show that exactly one of the three is strong.
+++ A hint
At least one: let $A$ say yes to the first question only, $B$ to the second only, $C$ to the third only.
+++ Another hint
Not two: let $A$ say yes to the first question, $B$ to the second, and everybody to the third.
+++ Ours
*At least one.* Let the voters in $A$ answer $1, 0, 0$, those in $B$ answer $0, 1, 0$, and those in $C$ answer $0, 0, 1$. The country gets $f(A), f(B), f(C)$, and that must not be $0, 0, 0$.

*Not two.* Suppose that $A$ and $B$ are strong. Let those in $A$ answer $1, 0, 1$, those in $B$ answer $0, 1, 1$, and all others $0, 0, 1$. No row is all alike. But the country gets $f(A), f(B), f(\text{all})$, that is $1, 1, 1$. This must not be. The same holds for any other two of the groups.
:::

:::try one
Let there be finitely many voters. Show that there is one voter whose answers are always the answers of the country.
+++ A hint
The set of all voters is strong. Divide a strong set into two groups. The third group consists of all others. Which of the three is strong?
+++ Ours
The set of all voters is strong. Let $A$ be a strong set with more than one voter, and divide it into two nonempty groups $B$ and $C$. The third group is $A'$, and it is not strong. So exactly one of $B$ and $C$ is strong. It is smaller than $A$. Go on in this way. The sets become smaller each time, and there are only finitely many voters. So in the end a set with a single voter $v$ is strong. (The empty set is never strong.)

Now let $D$ be any set of voters that contains $v$. The groups $\{v\}$, $D'$ and the rest are three groups, and the first is strong. So $D'$ is not, and hence $D$ is. If $D$ does not contain $v$, then $D'$ does, so $D'$ is strong and $D$ is not. So $D$ is strong exactly if $v$ belongs to it. The country says yes exactly if $v$ says yes.
:::

:::law One voter decides
(Kenneth Arrow, 1951) Let three rules for the three questions satisfy the three demands, with finitely many voters. Then there is one voter whose order is always the order of the country.
:::

[For more than three candidates](A:comb.choices.arrow) the same is true. There are several well-known proofs. For us it is a sentence about a card.

:::try nae
Which rules, with any finite number of places, keep the card "$a, b, c$ are not all alike"?
+++ A hint
In the election the rules had to agree with the voters if these were unanimous. What if a rule does not?
+++ Ours
Those that take the $j$-th value and forget the others, and those that take the $j$-th value and *swap* it, $0$ for $1$ and $1$ for $0$.

Both keep the card. Now let $f$ keep it. Take rows $001$ for every place. The result $f(\varnothing), f(\varnothing), f(\text{all})$ is not all alike, so $f(\varnothing) \ne f(\text{all})$. If $f(\varnothing) = 0$, the rule satisfies all demands, with $g = h = f$, and one place decides. If $f(\varnothing) = 1$, swap the value of $f$ at the end. The new rule keeps the card too, because a row is not all alike exactly if the swapped one is not. So the new rule takes the value of one place, and $f$ is this one swapped.
:::

:::try exactly
Show that a rule that keeps the card "of $a, b, c$ exactly one burns" takes the $j$-th value and forgets the others. What can one make from this card?
+++ A hint
Divide the places into three groups. What does the card say directly?
+++ Ours
Let $f$ keep the card. If one divides the places into three groups $A, B, C$, then exactly one of $f(A), f(B), f(C)$ is $1$. For in each place one has the row in which only the lamp of its group burns. This is the statement of the task about three groups. With $A$ the set of all places and two empty groups it gives $f(\varnothing) = 0$ and $f(\text{all}) = 1$, for otherwise the number of ones would be $0$, $2$ or $3$. With $A$, $A'$ and the empty set it gives that exactly one of $A$ and $A'$ is strong. The last proof used nothing else. So one place decides.

Such a rule keeps *every* condition. By the law "Made or prevented" one can make every condition that some row pleases from this card alone. One can also make the condition that no row pleases. Lay the card on any three of four lamps. These are four cards, and they demand $4$ burning lamps in all, if one counts card by card. But each burning lamp is counted three times, and $4$ is not divisible by $3$.
:::

A single card, "exactly one of three", contains all others. A rule that keeps this card only gives back one of the solutions that one had already. And for the same reason *every* puzzle about lamps can be turned into one of these: replace each card by a small puzzle that makes it.

:::answer 2
**What does a puzzle betray when one mixes its solutions?** Some puzzles know a rule, and others know only the voter who decides alone. What does this say about them?
:::

# Nothing between
@ What if no rule helps?

We have met boxes with a rule that helps and boxes with none. Is there anything in between? Put together a box of your own.

:::piece sort
:::

*Take cards out of the box or put them in, and watch the six rules.* A rule goes out if a card of the box is not kept by it. For which boxes do all six go out?

Besides the four rules that we know there are two that ask nobody: **always on** and **always off**. If "always off" keeps all cards, then all lamps off is a solution of every puzzle from the box. Such a box is easy in a rather dull way. We call these six the **good rules**: always on, always off, both, either, the vote, and $x + y + z$. Are there still others that might help?

:::try groups
Let $f$ be a rule with $f(\varnothing) = 0$ and $f(\text{all}) = 1$ that keeps a box. Suppose that there is a set $A$ of places such that $A$ and $A'$ are both strong, or neither is. Show that "both" or "either" keeps the box.
+++ A hint
From $f$ make a rule with two places: put $x$ into all places of $A$ and $y$ into all others.
+++ Ours
Let $g(x, y)$ be what $f$ makes if $x$ stands at the places of $A$ and $y$ at the others. This rule keeps the box: from two rows it makes what $f$ makes if the first row is used for all places in $A$ and the second for the others. We have $g(0, 0) = 0$ and $g(1, 1) = 1$. Furthermore $g(1, 0) = f(A)$ and $g(0, 1) = f(A')$. If both are $0$, then $g$ is the rule "both". If both are $1$, it is "either".
:::

:::try triples
Let $f$ be as before, but now of $A$ and $A'$ always exactly one is strong. Suppose that there are three groups $A, B, C$ into which the places are divided and of which not exactly one is strong. Show that the vote or $x + y + z$ keeps the box.
+++ A hint
Put $x$ into the places of $A$, $y$ into those of $B$ and $z$ into those of $C$. How many of $A, B, C$ can be strong?
+++ Another hint
If two are strong, one has a rule $p$ with $p(1, 0, 0) = 1$, $p(0, 1, 0) = 1$ and $p(0, 0, 1) = 0$. Try $p\bigl(x, y, p(x, y, z)\bigr)$.
+++ Ours
Let $p(x, y, z)$ be what $f$ makes if one puts $x$, $y$, $z$ into the places of $A$, $B$, $C$. As before, $p$ keeps the box. If one swaps all three values, the result is swapped, since of a set and the set of the others exactly one is strong. So $p$ is known if one knows which of $A, B, C$ are strong.

*None is strong.* Then $p$ is $0$ if one of the three values is $1$, and $1$ if two are. That is the vote.

*All three are strong.* Then $p$ is $1$ if one of the values is $1$, and $0$ if two are. And $p(1, 1, 1) = 1$. That is $x + y + z$.

*Exactly two are strong*, say $A$ and $B$. Then $p(1, 0, 0) = p(0, 1, 0) = 1$ and $p(0, 0, 1) = 0$. Take the rule
$$m(x, y, z) = p\bigl(x, \, y, \, p(x, y, z)\bigr) .$$
It keeps the box, for it applies $p$ twice to rows that please the card. If one of the values is $1$, we get
$$\begin{aligned} m(1, 0, 0) &= p(1, 0, 1) = 0 , \\ m(0, 1, 0) &= p(0, 1, 1) = 0 , \\ m(0, 0, 1) &= p(0, 0, 0) = 0 . \end{aligned}$$
In the first line $p(1, 0, 1)$ is $p(0, 1, 0) = 1$ swapped, in the second $p(0, 1, 1)$ is $p(1, 0, 0) = 1$ swapped. If two values are $1$, the result is swapped too, so it is $1$. Hence $m$ is the vote.
:::

If always exactly one of three groups is strong, then one place decides. That was the end of the proof about the election. So we have it all in hand.

:::law Two kinds of boxes
For each box of cards about lamps exactly one of two things is true. Either one of the six good rules keeps it. Or each rule that keeps it takes the value of a single place, or this value swapped.
:::

For let $f$ keep the box. Put the same $x$ into all places of $f$. This gives a rule with one place that keeps the box. If $f(\varnothing) = f(\text{all})$, it is "always off" or "always on", and thus a good rule. If $f(\varnothing) = 1$ and $f(\text{all}) = 0$, it is swapping. Then swap the result of $f$, and go on with this rule. It keeps the box as well, and now $f(\varnothing) = 0$ and $f(\text{all}) = 1$. If there is no good rule, then by the last two tasks always exactly one of three groups is strong. So one place decides.

Now for the boxes of the second kind. If swapping does not keep the box, only the rules "take the $j$-th value" are left. They keep everything, so one can make every condition that some row pleases.

:::try swap
Let swapping keep a box of the second kind, as with "not all alike". Then one can make only conditions that are pleased by a row and its swapped row alike. Show that every puzzle about lamps can nevertheless be translated into a puzzle from this box, so that the one has a solution exactly if the other has.
+++ A hint
Invent one more lamp $s$. It says how the others are to be read.
+++ Ours
For each card of the puzzle let $R$ be what its kind wants of different lamps. Some row pleases it, as always. Invent the condition $R^*$ on these lamps and $s$: if $s$ is off, the row is to please $R$, and if $s$ burns, the swapped row is to please $R$. If one swaps all lamps, also $s$, then $R^*$ is pleased as before. So every rule that keeps the box keeps $R^*$, and some row pleases it. By the law "Made or prevented" one can make $R^*$ from the box.

Replace each card of a puzzle by $R^*$ with the lamps that the card names, also if it names one twice, and always with the same lamp $s$. If the old puzzle has a solution, take it and leave $s$ off. If the new one has a solution in which $s$ is off, the other lamps show a solution of the old one. If $s$ burns, swap all lamps. So the one has a solution exactly if the other has.
:::

:::law Easy, or everything
(Thomas Schaefer, 1978) Take a box with finitely many kinds of cards about lamps. If one of the six good rules keeps it, there is a fast method for all puzzles from the box. If none does, every puzzle whose cards have at most three places each can be translated by a fast method into one from this box: the one has a solution exactly if the other has. (The places of a card are counted before names are put in. A lamp that is named twice stands at two places.)
:::

For "always off" and "always on" one only looks whether the cards are content with this one row. For the other four rules we found the methods. In the second case there are only finitely many kinds of cards with at most three places. For each kind $R$ one prepares once a small puzzle that makes $R$, or one that makes $R^*$ if swapping keeps the box. Then each single card is replaced by a copy of it. Each copy gets hidden lamps of its own, but the lamp $s$ is the same one in all copies. So the law is proved. Three lamps are no real limit. A card about more lamps says the same as several cards that exclude one row each: "at least one lamp is different from this row". And such a card can be [cut into cards with three places](A:logic.complexity.three-sat), with further lamps behind the curtain.

If there were a fast method for a single box of the second kind, there would be one for all puzzles whose cards have at most three places, and [for thousands of other problems](A:logic.complexity.np-facts) that seem to have nothing to do with lamps. Nobody has found one, and nobody has proved that there is none.

It might have been quite different. There are infinitely many boxes, and there might have been one hundred steps between easy and hard. But six rules are enough to divide them, and in between there is nothing.

# Rock, paper, scissors
@ What if there are more than two values?

Rock beats scissors, scissors beat paper, paper beats rock. That is a rule with two places: from two moves it makes the one that wins, and from two equal moves the same one again.

$$\begin{array}{c|ccc} & R & P & S \\ \hline R & R & P & R \\ P & P & P & S \\ S & R & S & S \end{array}$$

Four quantities have one of the values $R$, $P$, $S$ each. We know three solutions of a puzzle, and this rule keeps all its cards.

:::piece winner
:::

*Mix two rows at a time, and make the row that is wanted.* What you have made you may use again.

One has to think about the order, for here brackets matter: $(RP)S = PS = S$, but $R(PS) = RS = R$. So "mix all solutions" makes no sense, and the way to the darkest solution is blocked. The rule seems weak. And yet for each box with finitely many kinds of cards that it keeps there is [a fast method](https://arxiv.org/abs/1104.4993). Andrei Bulatov found it.

With three colours it is different. A map is to be coloured so that neighbouring countries differ. This is a puzzle with three values and with a single kind of card, "$x$ and $y$ are different". One lays such a card for any two neighbouring countries.

:::try colours
There are three colours. Show that no rule $w$ with $w(x, y) = w(y, x)$ keeps the card "different", and no vote does.
+++ A hint
For $w$ the rows $12$ and $21$ are enough. For the vote ask what it makes of $1, 2, 3$.
+++ Another hint
If the vote makes $1$ of $1, 2, 3$, look for three colours, each different from the one above it, of which two are $1$.
+++ Ours
The rows $12$ and $21$ please the card. The rule makes $w(1, 2)$ and $w(2, 1)$ from them, and these are equal. So the new row does not please it.

Let $m$ be a vote, and let $c = m(1, 2, 3)$. The colour $c$ occurs once among $1, 2, 3$. Write $c$ under the other two, and some other colour under $c$ itself. Then in each place the upper and the lower colour differ, so we have three rows that please the card. Above $m$ makes $c$, and below it makes $c$ too, since $c$ stands there twice. So the new row is $cc$, and it does not please the card.
:::

What have the rules that helped us in common? "Both" and the winner do not care about the order of the two. The vote gives $x$ if one of three disagrees, and $x + y + z$ gives $y$. But they all agree in one thing: *it does not matter where the lone one stands*. Let us call a rule $w$ with $k \ge 2$ places **impartial** if always $w(x, \dots, x) = x$ and

$$w(y, x, \dots, x) = w(x, y, x, \dots, x) = \cdots = w(x, \dots, x, y) .$$

:::try impartial
Take a box of cards about lamps that contains also the cards "$a$ burns" and "$a$ is off". Show that some impartial rule keeps it exactly if "both", "either", the vote or $x + y + z$ does.
+++ A hint
Can a rule that takes the value of one place be impartial?
+++ Ours
The four rules are impartial: "both" gives $0$ and "either" gives $1$ if one of two values is different, the vote gives $x$, and $x + x + y$ gives $y$, wherever the $y$ stands. And from equal values each makes the same value again.

Conversely let $w$ be impartial and keep the box. If $w$ took the value of the $j$-th place, then for $x \ne y$ it would give $y$ if the lone $y$ stands at the $j$-th place, and $x$ otherwise. As there are at least two places, it would not be impartial. And if it swapped the value, $w(x, \dots, x)$ would not be $x$. So the box is not of the second kind, and one of the six good rules keeps it. "Always on" does not keep the card "$a$ is off", and "always off" does not keep "$a$ burns". So it is one of the four.
:::

:::try lone
Back to the three colours. Show that no impartial rule $w$ at all keeps the card "different", with however many places.
+++ A hint
Two rows that differ at every place must give different results. First compare a row with one in which a single colour stands everywhere.
+++ Another hint
Among all rows take one in which the result occurs as seldom as possible. Show that it occurs only once.
+++ Another hint
Now let one $d$ stand among nothing but $c$. What is the result?
+++ Ours
Suppose that $w$ keeps the card. Then two rows that differ at every place have different results.

*The result occurs in the row.* If the result were a colour $c$ that does not occur, compare with the row in which $c$ stands everywhere. The two differ at every place, and both give $c$.

*In some row the result occurs only once.* Take a row in which the result $c$ occurs as seldom as possible, and suppose that it occurs at least twice. Make a new row: where $c$ stood, write the two other colours, each at least once. Everywhere else write $c$. The new row differs from the old one at every place, so its result is not $c$. It is one of the two other colours, and each of them occurs there less often than $c$ did in the old row. That cannot be.

*The lone one wins.* So there is a row with the result $c$ in which $c$ stands at one place only. Let $d$ be any other colour. Write $d$ at this place and $c$ at all others. This row differs from the old one at every place, so its result is not $c$, and hence it is $d$. As $w$ is impartial, a lone $d$ among nothing but $c$ wins at whatever place it stands. This is so for both other colours. In particular we have a row with the result $d$ in which $d$ stands only once. The same argument with $d$ in the place of $c$ shows that a lone colour wins among nothing but $d$ too.

*Two rows.* Let $e$ be the third colour. Take $e, c, c, \dots, c$ and $d, e, d, \dots, d$. They differ at every place, and both give $e$. So there is no such rule.
:::

For lamps this is only another way to say what we know. But the sentence makes sense for any number of values. Tomás Feder and Moshe Vardi conjectured that also there nothing is in between, and algebraists found out where the border should lie: at the impartial rules. *Take a box with finitely many kinds of cards about quantities with finitely many values, and let it contain for each value $v$ the card "this quantity has the value $v$". If an impartial rule keeps the box, there is a fast method for all its puzzles. If none does, every puzzle about lamps whose cards have at most three places can be translated into one of its puzzles by a fast method.* The second half was known for some time. The first half was proved in 2017 by [Andrei Bulatov](https://arxiv.org/abs/1703.03021) and [Dmitriy Zhuk](https://arxiv.org/abs/1704.01914), independently of each other. We do not use this theorem, and its proof is long.

Look at what decides. No picture, no size, no clever trick for the single case, but the question whether certain equations have a solution, and the unknown is an operation. *Equations divide the boxes: on the one side each box has a fast method, and on the other side a fast method for a single box would give one for every question for which a "yes" has a short text that can be checked quickly.* [These questions](A:logic.complexity.np-facts) are called NP.

Two things the rules do not know. They speak of a box and not of a single puzzle. A map can be easy to colour, although the card "different" with three colours is kept by no impartial rule at all. And the border that was described here is for finitely many values. With infinitely many one can still mix solutions, but there are boxes with finitely many kinds of cards for which there is no method at all. With the whole numbers and the cards "$x + y = z$", "$xy = z$" and "$x = 1$" one can write down every equation between polynomials with whole coefficients whose solutions are to be whole numbers, and [for these there is no method](A:logic.diagonal.mrdp), neither a fast one nor a slow one.

:::read R:dev.alg.laws.derivation.rock-scissors-paper | Does whatever holds everywhere follow by calculation?
The same game as a table that shows that a law cannot be derived.
:::

# Your turn
@ Which rule is hidden there?

:::try two
A card says: of $a, b, c, d$ *exactly two* burn. Is a box with this card alone of the first or of the second kind? Make from it, with one lamp behind the curtain, the card "$a, b, c$ are not all alike".
+++ A hint
Try the six good rules one after another on rows such as $1100$, $1010$, $0110$, $0011$.
+++ Ours
None of the six keeps it. $0000$ and $1111$ do not please it. From $1100$ and $0011$ "both" makes $0000$ and "either" makes $1111$. From $1100$, $1010$ and $0110$ the vote makes $1110$, and $x + y + z$ makes $0000$. So it is of the second kind.

Put $d$ behind the curtain. If one of $a, b, c$ burns, let $d$ burn, and if two burn, let $d$ be off. If none or all three burn, $d$ cannot help. So in front one sees exactly the rows that are not all alike.
:::

:::try twice
A box is kept by the vote *and* by $x + y + z$. Show that each of its cards that some row pleases can be replaced by cards of these four kinds: "$a$ burns", "$a$ is off", "$a$ and $b$ are alike", "$a$ and $b$ differ". What does this say about the number of solutions?
+++ A hint
The vote lets you look at two lamps at a time. Which sets of pairs are kept by $x + y + z$?
+++ Ours
As the vote keeps the card, it can be replaced by conditions on two lamps each: that at these two lamps one sees a pair that occurs in some row of the card. These sets of pairs are kept by $x + y + z$ too. So each has $1$, $2$ or $4$ elements. With $4$ there is no condition. With $1$ both lamps are fixed. A set with two pairs is $\{00, 01\}$, $\{10, 11\}$, $\{00, 10\}$, $\{01, 11\}$, where one lamp is fixed, or $\{00, 11\}$, where they are alike, or $\{01, 10\}$, where they differ. (If the card speaks of one lamp only, it fixes it or says nothing.)

So the lamps fall into groups that are tied together by "alike" and "differ". In a group one lamp determines all others. If there is a solution, the number of solutions is $2^g$, where $g$ is the number of groups in which no lamp is fixed. For there are at most two possibilities in such a group and one in each other group. And all of them occur: begin with one solution, and swap all lamps in any of the $g$ groups. Then "alike" and "differ" remain fulfilled, and no fixed lamp changes.
:::

:::try line
An odd number of voters put Ada, Ben and Cleo in an order. Nobody puts Ben last. Show that then the majority always gives an order.
+++ A hint
Which answers to the three questions cannot occur together, if Ben is not last?
+++ Another hint
Take any two questions. Is there a voter who answers both of them like the majority?
+++ Ours
Take two questions. On each of them more than half of the voters agree with the majority. Two groups of more than half each have a common member. So *for any two questions there is a voter who answers both like the country.*

Who says no to "Is Ben before Cleo?" and to "Is Cleo before Ada?" has the order Ada, Cleo, Ben. Who says yes to "Is Ada before Ben?" and to "Is Cleo before Ada?" has the order Cleo, Ada, Ben. In both Ben is last, so there is no such voter. Hence the country does not answer the second and the third question both with no, and not the first and the third both with yes. So its row is neither $000$ nor $111$, and it has an order. In this order Ben is not last either.

So if the number of voters is odd, and all agree on one of three candidates who is certainly not the worst, the majority does not go in a circle. Duncan Black found this in 1948, for candidates who stand on a line from left to right, and for voters who each have a favourite point on this line and who, of two candidates on the same side of it, prefer the nearer one. Then the one in the middle is nobody's last choice.
:::

:::try endless
Now let there be infinitely many voters, and a rule for which exactly one of any three groups into which one divides them is strong. Suppose that no single voter is strong. Show that no finite group is strong, and that the result does not change if finitely many voters change their minds.
+++ A hint
How did one get from a strong group to a strong voter?
+++ Another hint
Let $D$ be strong, and let $E$ differ from $D$ only by finitely many voters. Divide all voters into $D'$, the part of $D$ outside $E$, and the part inside.
+++ Ours
A strong finite group with more than one voter can be divided into two parts, one of which is strong. If one goes on, one arrives at a strong single voter. There is none, so no finite group is strong. (Nor is the empty one: with two empty groups two would be strong.)

Let $D$ be strong. The groups $D'$, $D \setminus E$ and $D \cap E$ are three groups into which all voters are divided. $D'$ is not strong, since $D$ is, and $D \setminus E$ is finite. So $D \cap E$ is strong. Now divide all voters into $D \cap E$, $E'$ and the rest. As the first is strong, $E'$ is not, so $E$ is. In the same way, if $E$ is strong, so is $D$.

So nobody's vote counts for anything, and still the votes decide. Such rules exist, if one accepts the axiom of choice. For take all groups to which all voters but finitely many belong. Any finitely many of these groups have a common member. So [there is a collection $U$ of groups](A:top.compact.ultrafilter) that contains all of these and has four properties: the empty group is not in $U$, with two groups their common part is in $U$, with a group each larger one is, and of $A$ and $A'$ always one is. Call the groups in $U$ strong. No finite group is strong, for the others are, and the common part of the two is empty. If one divides the voters into three groups, two of them cannot be strong, since their common part is empty. And if $A$ and $B$ are not strong, then $A'$ and $B'$ are, so their common part is strong, and this is the third group.
:::

## Still open

**Fast or not?** Is there a fast method for puzzles with the card "exactly one of three burns"? Then there would be one for each box with finitely many kinds of cards about lamps, and for every question in NP. The other way round, whether a given row solves a puzzle can be checked quickly. So if P equals NP, a fast method tells whether there is a solution, also if some lamps are fixed. Then one fixes one lamp after another, each time so that there is still a solution, and finds one. So this is the question whether P equals NP.

**Six colours.** Somebody promises that a map of countries and borders, not necessarily a flat one, can be coloured with three colours. But they do not say how. You may use more colours. With $5$ colours it is still hard. [Libor Barto, Jakub Bulín, Andrei Krokhin and Jakub Opršal](https://arxiv.org/abs/1811.00970) proved: if a fast method could tell the maps that can be coloured with three colours from those that cannot be coloured even with five, there would be a fast method for each box with finitely many kinds of cards about lamps too. And whoever could always find the five colours in time could tell these maps apart: let the method run as long as it may, and look whether what it gives is a colouring. The proof looks at the rules that lead from colourings with three colours to colourings with five. For $6$ colours the same was [not known in February 2026](https://arxiv.org/abs/2602.05904), if one assumes only that P is not NP. [A manuscript of September 2026](https://github.com/openai/math/blob/main/lean/docs/106.md) claims it for every fixed number of colours, with its main theorem checked in Lean; in December 2026 we knew of no other confirmation.

:::answer 3
**What does a puzzle betray when one mixes its solutions?** Answer for the last time. What do the rules say about a box, what do they buy, and what does it mean if none of the six good ones keeps it?
:::

:::ours
**Our answer.** If a mix of solutions is no solution, the rule does not keep some card. If every mix is a solution again, the rule keeps the set of all solutions, though perhaps not each single card. So for a box one tests the rules on each kind of card by itself, and the rules know everything that can be made from the box. If neither "always off" nor "always on" keeps it, one can make a puzzle without a solution. If a condition that some row pleases cannot be made from the cards, a rule shows it, with a few rows. If no rule shows it, one can make it, by the puzzle whose solutions are the rules themselves.

Rules are also methods. If "both" keeps the cards, one switches on what must burn. If a vote does, one never regrets anything. If $x + y + z$ does, one sees that there is no solution, or gets a short list whose odd sums are exactly the solutions. For lamps, if any rule helps, then one of these does, or the mirror image of "both", or one of the two that ask nobody. Otherwise each rule that keeps the box gives back the value of a single place, or this value swapped. Then every puzzle whose cards have at most three places can be translated into one from this box, and nobody knows a fast method.

The proof that with finitely many voters a rule for the country that satisfies our three demands only follows one voter, and the proof that mixing does not help with "exactly one of three", are the same proof: divide the voters into three groups, and exactly one of them is strong.
:::

:::found
- One rule and two rows that show: this cannot be made, with any number of hidden lamps
- What must burn, and why it is enough
- Why a timetable and a road map are the same puzzle
- A list of $1001$ rows that knows all solutions
- The puzzle whose solutions are the rules
- Kenneth Arrow's theorem, from the card "not all alike"
- Six rules that divide all boxes, and nothing between
- Impartial rules, and a fact found in 2017
:::
