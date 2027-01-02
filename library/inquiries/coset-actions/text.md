title: Five days
question: What does a group look like through its action on the cosets of a subgroup?
design: coset-actions
needs: permutations and their cycles, simple counting, the words group and subgroup
colour: #7a2e4d
form: chapters

# Six teams
@ In how many ways can six teams arrange their matches?

Six teams want to play, each against each. On one day all six can play, in three matches. There are $15$ matches, so five days are enough, if one arranges them well.

:::piece days
:::

*Press two teams, and they play. Press them again to take the match away, as long as no match of a later day has been set.* Fill five days, so that every match takes place once. The piece keeps the schedules that you have found. The order of the days does not matter.

A **day** is a way to divide the six teams into three matches. A **schedule** consists of five days in which each of the $15$ matches occurs exactly once. If you begin at random, you will find that there is not much freedom.

:::try six
Show that there are $15$ days and exactly *six* schedules.
+++ A hint
Let one day be $12 \mid 34 \mid 56$. On which days can $1$ play against $3$? How many of them fit?
+++ Another hint
Choose one of them. Then look for the days on which $1$ plays against $4$, $5$ and $6$.
+++ Ours
Team $1$ has five possible opponents, and the other four teams can then be paired in three ways. That makes $15$ days.

Let a schedule contain the day $12 \mid 34 \mid 56$. The days with the match $13$ are $13 \mid 24 \mid 56$, $13 \mid 25 \mid 46$ and $13 \mid 26 \mid 45$. The first one repeats the match $56$. The other two are possible. Take $13 \mid 25 \mid 46$. Then for the match $14$ there are left $14 \mid 23 \mid 56$, $14 \mid 25 \mid 36$ and $14 \mid 26 \mid 35$, and only the last one repeats nothing. In the same way one finds $15 \mid 24 \mid 36$ and $16 \mid 23 \mid 45$. These five days are a schedule. With $13 \mid 26 \mid 45$ it is similar.

So two days without a common match lie in exactly one schedule. (We can choose the names of the teams so that they are the two days we have used, or the first and the other one.) And each day lies in exactly two schedules. So the number of schedules is $15 \cdot 2 : 5 = 6$.
:::

Six teams and six schedules. Is that an accident? One can say more.

:::try share
Show that any two different schedules have exactly one day in common.
+++ A hint
Can they have two days in common? Then count the pairs of schedules.
+++ Ours
Two different schedules cannot have two days in common, because two days without a common match lie in only one schedule. There are $\frac{6 \cdot 5}{2} = 15$ pairs of schedules. Each of the $15$ days lies in two schedules, so it belongs to one pair, and different days belong to different pairs. So each pair has its day.
:::

Now the two sixes are in perfect balance. A *match* is a pair of teams. A *day* is, as we see now, a pair of schedules. A day consists of three matches that together contain all six teams. And if one looks for the days on which $1$ plays against $2$, one finds three days, and these are three pairs of schedules that together contain all six schedules. For in each schedule $1$ plays against $2$ exactly once. One could exchange the words *team* and *schedule*, and *match* and *day*, and every sentence would remain true.

If two teams exchange their names, the schedules change too. How?

:::try swap
Teams $1$ and $2$ exchange their names. Show that then *none* of the six schedules remains what it was.
+++ A hint
Take a day of the schedule on which $1$ and $2$ do not play against each other.
+++ Ours
On such a day let $1$ play against $a$ and $2$ against $b$, and let the third match be $cd$. After the exchange $1$ plays against $b$, $2$ against $a$, and $c$ against $d$. If the schedule were the same as before, it would have to contain this day as well as the old one. But then the match $cd$ would occur twice.
:::

So the smallest change of the teams, which leaves four of them alone, moves every schedule. There are $720$ ways to exchange the places of the teams, and we call them *moves*. If $g$ and $h$ are two of them, $gh$ means first $h$, then $g$. The moves of the teams also move six other things, and they do it quite differently.

:::answer 0
**What does a group look like through its action on the cosets of a subgroup?** The question uses words that will be explained soon. For now: the same $720$ moves have been seen on two different sets of six things. What would you call "the same" and what "different" here?
:::

:::found
- $15$ matches, $15$ days, $6$ schedules
- Two schedules have one day in common
- An exchange of two teams moves all schedules
:::

# Twelve cards
@ What do the cards remember?

Take twelve cards. Cut them into two halves of six, and let the halves fall into each other exactly, one card from here and one from there. This is a perfect shuffle, and there are two of them. Either the top card remains on top, or it becomes the second one.

:::piece cards
:::

*Shuffle.* The cards had the numbers $1$ to $12$ from top to bottom. Each line below names three pairs of places, and says which couples of cards are there now. A couple has the number of its smaller card. Do the lines change?

Twelve cards can lie in $479\,001\,600$ orders. How many of them can one reach with the two shuffles? One might expect half of them, or all. There are $7680$, one in $62\,370$. The cards must remember something.

The first thing is easy to see. The top card and the last one are the first and the last of the two halves. Two cards that lie opposite, as far from the top as from the bottom, lie opposite after a shuffle too. So the cards remain in six couples: $1$ and $12$, $2$ and $11$, and so on. Let the couples be our six teams. A couple has a place, given by its distance from the border: the couple on the outside has the place $1$, the innermost one the place $6$.

:::try couples
Follow the couples. Show that the first shuffle leaves the place $1$ alone and moves the others round in one cycle, and that the second moves all six places round in one cycle.
+++ A hint
In the first shuffle the card at the place number $i$ comes to $2i - 1$, for $i \leq 6$. If this is larger than $6$, look at the opposite card.
+++ Ours
With the first shuffle the cards from the places $1, 2, 3, 4, 5, 6$ come to $1, 3, 5, 7, 9, 11$. The place $7$ is opposite to $6$, the place $9$ to $4$, and $11$ to $2$. So the couples move like this: $1$ stays, and $2 \to 3 \to 5 \to 4 \to 6 \to 2$.

With the second shuffle the cards come to $2, 4, 6, 8, 10, 12$. That gives $1 \to 2 \to 4 \to 5 \to 3 \to 6 \to 1$.
:::

Six couples could still be moved in $720$ ways. But they are not. Take this schedule:
$$12 \mid 36 \mid 45 \qquad 13 \mid 25 \mid 46 \qquad 14 \mid 23 \mid 56 \qquad 15 \mid 26 \mid 34 \qquad 16 \mid 24 \mid 35$$

:::try memory
Show that both shuffles lead this schedule to itself. What do they do with its five days?
+++ Ours
Give the days the names $A, B, C, D, E$ in the given order. The first shuffle makes $13 \mid 52 \mid 64$ from $A$, that is $B$. In the same way it makes $15 \mid 34 \mid 26 = D$ from $B$. From $D$ it makes $14 \mid 32 \mid 56 = C$, from $C$ it makes $16 \mid 35 \mid 42 = E$, and from $E$ again $12 \mid 36 \mid 54 = A$. So the days go round: $A \to B \to D \to C \to E \to A$.

The second shuffle makes $24 \mid 61 \mid 53 = E$ from $A$ and $21 \mid 45 \mid 63 = A$ from $E$. It exchanges $A$ and $E$. And $B \to 26 \mid 43 \mid 51 = D \to 23 \mid 41 \mid 65 = C \to 25 \mid 46 \mid 31 = B$. So the other three go round.
:::

The cards know nothing about sports. But whoever shuffles them perfectly keeps this schedule, for ever. Now we can count.

:::try hundred
Show that the two shuffles can bring the six couples into exactly $120$ orders.
+++ A hint
For "at most": how many of the $720$ moves leave a schedule alone, if all six schedules can be moved into one another?
+++ Another hint
For "at least": do the second shuffle three times. What happens to the five days?
+++ Ours
*At most.* All schedules are of one kind: one can give the teams such names that two of its days become two given ones, and these two decide everything. So the $720$ moves lead a schedule to $6$ schedules, each equally often, and $720 : 6 = 120$ moves leave it alone.

*At least.* If one does the second shuffle three times, the three days $B, C, D$ are back at their place and $A$ and $E$ are exchanged. The first shuffle moves the days in one round of five. Do it $k$ times, then exchange $A$ and $E$, then undo it. This exchanges the two days that go to $A$ and $E$ in $k$ steps. In the round $A \to B \to D \to C \to E \to A$ the days $E$ and $A$ are neighbours. So one gets all exchanges of neighbours in the round, and with them one can bring five things into any order. So all $120$ moves of the days occur.
:::

So the group of the couples moves *six* places in $120$ ways, and at the same time *five* days in all ways that there are. In the hand of a card player there is a group that belongs to five things, and it appears as moves of six.

(Within the couples the two cards can be exchanged as well. There are $64$ ways to do this, and we have let a machine check that all occur, with every one of the $120$ orders. That gives $64 \cdot 120 = 7680$.)

## Things and lots

It is time to look at what we do all the time. A group $G$ moves things of *one kind*: there is at least one thing, and each can be led to each. We choose one thing $x$. The moves that leave $x$ alone form a subgroup $H$. And for each $g$ all the moves $gh$ with $h$ in $H$ lead $x$ to the same place $gx$. They form the **lot** $gH$. (The usual word is *coset*.)

:::law Known by what leaves it alone
Let a group $G$ move things of one kind, and let $H$ be the subgroup of the moves that leave the thing $x$ alone. Then $gH \mapsto gx$ is a perfect dictionary between the lots of $H$ and the things. A move $k$ takes the lot $gH$ to the lot $kgH$, and the thing $gx$ to the thing $kgx$.
:::

:::try dictionary
Prove it. Which subgroup leaves the thing $gx$ alone?
+++ Ours
$gx = g'x$ means that $g^{-1}g'$ leaves $x$ alone, that is, that it is in $H$, that is, $gH = g'H$. So lots and things correspond to each other one to one, and all things occur, since they are of one kind. The rule for $k$ can be read off.

$k$ leaves $gx$ alone exactly if $g^{-1}kg$ leaves $x$ alone. So the subgroup is $gHg^{-1}$, which consists of all $ghg^{-1}$ with $h$ in $H$. It is called a **look** of $H$.
:::

So one can throw the things away. Everything about how $G$ moves them can be read from $H$, inside the group. The teams are the lots of the subgroup $H_1$ of the $120$ moves that leave team $1$ alone. The schedules are the lots of the subgroup $H_2$ of the $120$ moves that leave one schedule alone. If one looks from another team or another schedule, the subgroup is replaced by one of its looks. [Only that can happen](A:grp.actions.coset-actions-isomorphic-iff-conjugate): two sets of one kind are the same for $G$, up to the names of the things, exactly if the subgroup that leaves a thing of the one alone is a look of the subgroup that leaves a thing of the other alone.

:::try nolook
Show that $H_2$ is not a look of $H_1$.
+++ Ours
Each look of $H_1$ consists of moves that leave some team alone. But the couples can reach every place with the two shuffles. So no team is left alone by all of $H_2$.
:::

:::read R:dev.grp.actions.coset-spaces.kernel-is-the-core | What does the action on cosets forget?
Some moves of $G$ may leave all things alone. Then one does not see the whole group, and there one learns what is missing.
:::

:::found
- Perfect shuffles of twelve cards keep a schedule
- $120$ moves of six couples, which are all the moves of five days
- Things of one kind are lots of a subgroup
:::

# Only six
@ Do seven teams also have a second picture?

With six things there are six other things, moved by the same $720$ moves, in quite another way. Is there something like this for $5$, $7$ or $100$?

Let $n \ge 5$, and let all $n!$ moves of $n$ things be given. (We write $n!$ for $1 \cdot 2 \cdots n$.) Suppose that the same group also moves a second set of $n$ things, which are of one kind. We call them *stars*. What can we know about them?

First, different moves of the things give different moves of the stars. The moves that leave all stars alone are a normal subgroup, that is, one that is equal to all its looks. [For five or more things](A:grp.permutations.normal-subgroups-of-sn) such a subgroup is $\{1\}$, or it contains all even moves. In the second case the stars could be moved in at most two ways, and that is too little for $n \geq 5$ stars of one kind. So all $n!$ moves of the stars occur, each once. We have a dictionary between the moves of the things and the moves of the stars, and it respects "one after the other".

The simplest moves are the **swaps**, which exchange two things and leave the others alone. What do the stars do then?

:::try swaps
Show that for a certain $k \geq 1$ every swap of two things exchanges the stars in exactly $k$ separate couples and leaves all other stars alone. Show conversely that each move of the stars that exchanges $k$ separate couples and leaves all others alone comes from a swap.
+++ A hint
A swap done twice is $1$. And any two swaps $s$ and $s'$ are looks of each other: $s' = gsg^{-1}$.
+++ Ours
A swap $s$ is not $1$, and $ss = 1$. This also holds for the stars. So the stars move in couples, say $k \ge 1$ of them, and the rest stays. For another swap $s' = gsg^{-1}$ the couples of the stars are those of $s$, moved by $g$. So their number is the same.

Now let a move $u$ of the stars be given that exchanges $k$ couples and leaves all others alone. The swap $s$ does the same with its own $k$ couples. So one can move the stars in such a way that the couples of $s$ come to the places of the couples of $u$, and the other stars to the places of the others. All moves of the stars occur, so this is the move of some $g$. The couples of $gsg^{-1}$ are those of $s$, moved by $g$, and these are the couples of $u$. So $u$ belongs to $gsg^{-1}$, and that is a swap.
:::

So there are exactly as many swaps as there are moves of the stars that exchange $k$ couples and leave the others alone. That can be counted.

:::try count
There are $\frac{n(n-1)}{2}$ swaps, and there are
$$\frac{n!}{2^k\, k!\,(n - 2k)!}$$
moves of $n$ stars that exchange $k$ couples and leave the others alone. Show that the two numbers are equal only for $k = 1$, or for $k = 3$ and $n = 6$. Here $n \geq 5$ and $2k \leq n$.
+++ A hint
Divide both sides by $\frac{n(n-1)}2$.
+++ Another hint
For $k \ge 2$ one gets $(n-2)(n-3)\cdots(n - 2k + 1) = 2^{k-1}k!$. The left side becomes larger with $n$.
+++ Ours
For $k \geq 2$ the equation becomes $(n-2)(n-3)\cdots(n-2k+1) = 2^{k-1} \cdot k!$, with $2k - 2$ factors on the left.

$k = 2$: $(n-2)(n-3) = 4$. But $3 \cdot 2 = 6$ is too large already for $n = 5$.

$k = 3$: $(n-2)(n-3)(n-4)(n-5) = 24$. That is right for $n = 6$, and for larger $n$ the left side is larger.

$k \ge 4$: since $n \geq 2k$, the left side is at least $(2k-2)!$. For $k = 4$ this is $720$, and the right side is $8 \cdot 24 = 192$. From $k$ to $k + 1$ the number $(2k-2)!$ is multiplied by $(2k-1) \cdot 2k$ and the right side by $2(k+1)$, which is less. So the left side remains larger.
:::

For six things and $k = 3$ we know what happens: there are $15$ swaps and $15$ moves of the schedules with three couples. In all other cases a swap of things is a swap of stars. From this it follows that the stars are only the things under another name.

:::try names
Let $n \geq 5$, and let every swap of two things exchange exactly two stars. Show that each thing $i$ has a star $i'$, so that a move that leads $i$ to $j$ also leads $i'$ to $j'$.
+++ A hint
Look at the swaps of the thing $1$ with $2$, with $3$, with $4$, and so on. How do two of them differ from two swaps that have nothing in common?
+++ Another hint
Three couples of stars, of which any two have a star in common: either all have the same star in common, or they form a triangle.
+++ Ours
Let $s_j$ be the swap of $1$ and $j$. For $i \ne j$ the moves $s_is_j$ and $s_js_i$ are different. If two swaps have nothing in common, the order does not matter. So the couples of stars for $s_i$ and $s_j$ have a star in common, and exactly one, for they are different.

Could the couples of $s_2, s_3, s_4$ form a triangle? In a triangle the third swap is made of the other two: if $u$ exchanges the stars $a, b$ and $v$ exchanges $a, c$, then $uvu$ exchanges $b, c$. But $s_2s_3s_2$ exchanges the things $2$ and $3$, and this is not $s_4$. So any three of the couples have one star in common, and this is then the same star for all. Call it $1'$, and call $j'$ the other star of $s_j$.

Now $s_j$ exchanges $1'$ and $j'$, as it exchanges $1$ and $j$. Every move is made of such swaps. So the rule holds for every move.
:::

:::law Only six
Let $n \geq 5$ and $n \neq 6$. If the group of all moves of $n$ things moves a second set of $n$ things, which are of one kind, the second set is the first one with other names. For $n = 6$ there is another one: the six schedules.
:::

:::try subgroup
Say the same with subgroups: which subgroups of index $n$, that is, with $n$ lots, does the group of all moves of $n$ things have?
+++ Ours
A subgroup $H$ of index $n$ has $n$ lots, and they are moved as things of one kind. So for $n \geq 5$, $n \ne 6$, they are the $n$ things with other names, and $H$, which leaves the lot $H$ alone, is the subgroup of all moves that leave a certain thing alone. For $n = 6$ there are besides these the subgroups that leave a schedule alone. [There are six of them, and no others.](A:grp.permutations.index-n-subgroups)
:::

A fact about the number $6$, then, which rests on one equation: $4 \cdot 3 \cdot 2 \cdot 1 = 2^2 \cdot 3!$. James Joseph Sylvester found the six schedules in 1844, and he gave the days and the schedules names, *synthemes* and *totals*.

:::answer 1
**What does a group look like through its action on the cosets of a subgroup?** What does one know about $G$ if one sees how it moves the lots of $H$? When do two subgroups give the same picture?
:::

:::found
- A swap of two of six teams exchanges the schedules in three couples
- For $n \geq 5$ other than $6$ there is no second picture with $n$ things of one kind
- $24 = 24$, and nowhere else
:::

# A rule without preference
@ When can a vote be fair and decide?

Five people want to choose one of three proposals. Each writes down in which order they like them. Then there shall be a rule that names the winner. The rule shall be *fair* in two ways. It shall treat all voters alike: it only sees how many voters have written which order. And it shall treat all proposals alike: if in all lists two proposals change their names, the winner changes the name too. And there shall be exactly one winner, in every case, without a throw of dice.

Is there such a rule?

:::try circle
Show that there is no fair rule for three voters and three proposals.
+++ A hint
Let everyone have another favourite.
+++ Ours
Let the three lists be $abc$, $bca$ and $cab$. Replace everywhere $a$ by $b$, $b$ by $c$ and $c$ by $a$. Then the three lists are $bca$, $cab$ and $abc$, so the same lists as before. The rule sees the same, so it names the same winner. But the winner should have changed the name. No proposal can win.
:::

This is a question about groups. The moves are the $m!$ ways to exchange the names of $m$ proposals. They move two kinds of things: the *situations*, that is, what the rule sees, and the *proposals*. A fair rule is a map from the situations to the proposals which goes along with every move.

:::law Rules
Let a group $G$ move the things of a set $A$ and the things of a set $B$. Let $A$ be of one kind and $a$ one thing in it. The maps $f$ from $A$ to $B$ with $f(ga) = gf(a)$ for all $g$ correspond one to one to the $b$ in $B$ that are left alone by every move that leaves $a$ alone.
:::

:::try rules
Prove it. Then: is there a rule that gives each of six teams a schedule, without any preference? And one that gives each of six teams another team?
+++ A hint
If $ga = a$, what follows for $f(a)$?
+++ Ours
If $ga = a$, then $gf(a) = f(ga) = f(a)$. So $f(a)$ is such a $b$. Conversely let $b$ be left alone by every move that leaves $a$ alone. Every thing in $A$ is $ga$ for some $g$, and we put $f(ga) = gb$. That is well said: if $ga = g'a$, then $g^{-1}g'$ leaves $a$ alone, so also $b$, and $gb = g'b$. And $f$ is decided by $f(a) = b$.

For the teams we need a schedule that is left alone by all moves that leave team $1$ alone. But already the exchange of teams $2$ and $3$ moves every schedule. So there is no such rule. Nor is there one for "another team", for the moves that leave team $1$ alone lead every other team to every other. The only rule from teams to teams is: each team gets itself.
:::

The situations need not be of one kind. But one can apply the law to each kind by itself. So there is a fair rule exactly if in *every* situation there is a proposal that is left alone by all moves that do not change the situation.

:::piece vote
:::

*Choose the number of proposals and of voters.* If there is no fair rule, the piece shows lists that no fair rule can decide. Collect the numbers for which there is one. What do you see?

:::law A fair rule
Let there be $m \ge 1$ proposals and $n \ge 1$ voters. There is a fair rule with exactly one winner in each case if and only if $m$ is *not* a sum of divisors of $n$ that are larger than $1$, where a divisor may be used several times.
:::

With three proposals and five voters there is one, for the only divisor of $5$ except $1$ is $5$. With five proposals and six voters there is none, because $5 = 2 + 3$. This was found by Hervé Moulin. (In a well-known survey it was first reported wrongly, and [then corrected](https://staff.fnwi.uva.nl/u.endriss/pubs/errata/BrandtEtAlMAS2013-errata.txt).)

:::try undecided
Let $m = d_1 + \dots + d_r$, where every $d_i > 1$ divides $n$. Find lists of $n$ voters that no fair rule can decide.
+++ A hint
Divide the proposals into groups with $d_1, d_2, \dots$ members, and let each group go round in a circle.
+++ Another hint
How often does one have to do this until everything is as before?
+++ Ours
Let $z$ be the move that turns each group round by one step. Let $l$ be the least common multiple of the $d_i$. After $l$ times, and not before, everything is as it was, and $l$ divides $n$. Take any list and the lists that arise from it by $z$, $z^2$, ..., $z^{l-1}$. These are $l$ different lists. Let $\frac nl$ voters write each of them. The move $z$ only exchanges the lists among each other, so the situation is the same. But $z$ leaves no proposal alone, for each $d_i$ is larger than $1$. So nobody can win.
:::

:::try decided
Now suppose that in some situation with $n$ voters no proposal is left alone by all the moves that do not change the situation. Show that $m$ is a sum of divisors of $n$ that are larger than $1$.
+++ A hint
Let $K$ be the group of these moves. How does $K$ move the lists?
+++ Another hint
A move that leaves a list alone is $1$. So how many lists are there in each kind? And how many voters have written them?
+++ Ours
Let $K$ have $q$ elements. A list names all proposals in an order, so only the move $1$ leaves it alone. So $K$ leads each list to $q$ different ones. As the situation does not change, each of these has the same number of voters. So the voters can be divided into groups whose sizes are multiples of $q$, and $q$ divides $n$.

Now look at the proposals. $K$ divides them into kinds. The size of a kind is the index of a subgroup of $K$, so it divides $q$, and so it divides $n$. No kind has only one member, for it would be left alone by $K$. So $m$, the sum of the sizes, is a sum of divisors of $n$ larger than $1$.
:::

So whether one can decide without preference is a question about remainders and sums. It does not depend on how clever the rule is.

## Fair, and yet strange

For three proposals and two voters there is a fair rule, since $3$ is not a sum of twos. How does it look?

:::try last
Two voters write $abc$ and $bac$. Whom must a fair rule choose?
+++ Ours
If $a$ and $b$ exchange their names, the lists become $bac$ and $abc$. The situation is the same. So neither $a$ nor $b$ can win, for the winner would have to change. There remains only $c$, the proposal that both voters have put last!
:::

So "fair" in our sense is not enough to be reasonable. If one also demands that nobody wins of whom all voters think less than of some other proposal, the condition becomes stricter: then $n$ must have no prime divisor that is at most $m$. That this is necessary you can see with our methods.

:::try prime
Let $p$ be a prime number that divides $n$, with $p \le m$. Find lists of $n$ voters in which every fair rule must choose a proposal that all voters put behind some other one.
+++ Ours
Take a circle of $p$ proposals and let all others keep their place. Let the first voter put these $p$ on top, and then the others. The lists that arise by turning the circle are $p$ different ones. Let each be written by $\frac np$ voters. A fair rule cannot choose one of the $p$. If $m = p$, it cannot choose at all. Otherwise it chooses one of the others, and all voters have put it behind each of the $p$.
:::

:::found
- On things of one kind, a rule without preference is known by one value
- A fair vote can decide if and only if $m$ is not a sum of divisors of $n$ larger than $1$
- A fair rule may have to choose what nobody wants
:::

# Two drums
@ Can two different pictures look the same everywhere?

A tile has the shape of a triangle, with one side of the colour $a$, one of the colour $b$ and one of the colour $c$. Seven tiles are put together, always side against side of the same colour. Here are two figures that arise in this way.

:::piece drums
:::

*Press a colour.* In both figures you walk through the side of this colour into the next tile. If there is no next tile, you stay where you are. The words count how many of the seven tiles would bring you back to where you began, if you walked the same way from them.

A walk is a word like $abcab$. In each figure a word moves the seven tiles: everybody walks at the same time. So we have a group that is made of three moves $a$, $b$ and $c$, and it moves two sets with seven things.

:::try differ
Convince yourself that the two figures are really different: there is no way to give the tiles of the first figure to the tiles of the second so that all colours fit.
+++ A hint
In each figure there is exactly one tile that has a neighbour on all three sides. Go from there.
+++ Ours
In the first figure the tile $7$ has three neighbours: $6$ through $a$, $5$ through $b$ and $2$ through $c$. Behind $6$ and $5$ there is nothing more. Behind $2$ the figure goes on, with three more tiles. So the long arm begins with $c$.

In the second figure the tile $3$ has three neighbours: $1$ through $a$, $2$ through $b$ and $4$ through $c$. Here the figure goes on behind $1$. So the long arm begins with $a$.
:::

And yet the two numbers in the piece are the same for every word.

:::try lines
Consider these seven triples of tiles of the *first* figure:
$$246 \quad 145 \quad 347 \quad 123 \quad 257 \quad 167 \quad 356$$
Any two tiles lie together in exactly one of them, and any two triples have exactly one tile in common. Give the triples the numbers $1$ to $7$ in this order. Show that the moves $a$, $b$, $c$ lead triples to triples, and that they move them as the tiles of the *second* figure are moved.
+++ A hint
In the first figure $a$ exchanges the tiles $2, 3$ and $6, 7$. In the second it exchanges $1, 3$ and $5, 7$.
+++ Ours
In the first figure $a$ exchanges $2, 3$ and $6, 7$. So $246$ becomes $347$, and $347$ becomes $246$. $257$ becomes $356$ and the other way round. And $145$, $123$, $167$ stay what they are. So the triples $1, 3$ and $5, 7$ change places, as in the second figure.

$b$ exchanges $1, 3$ and $5, 7$. So $145$ and $347$ change places, and $167$ and $356$. These are the triples $2, 3$ and $6, 7$. In the second figure $b$ exchanges exactly these.

$c$ exchanges $1, 4$ and $2, 7$. So $246$ and $167$ change places, and $347$ and $123$. These are the triples $1, 6$ and $3, 4$, as it should be.
:::

So the tiles of the second figure are the lines of a small geometry whose points are the tiles of the first.

:::try same
Let $g$ be any move of seven points that leads the seven triples to triples. Show that $g$ leaves as many triples alone as points.
+++ A hint
Count the pairs of a point $x$ and a triple $L$ for which both $x$ and $gx$ lie in $L$. Count them twice.
+++ Ours
Let $g$ leave $p$ points and $l$ triples alone. If $gx = x$, we count the triples that contain $x$, and there are three. If $gx \ne x$, there is exactly one triple that contains both. That makes $3p + (7 - p) = 7 + 2p$ pairs.

Now triple by triple. For the triple $L$ we count the points $x$ in $L$ with $gx$ in $L$. If $gL = L$, there are three. Otherwise $gL$ and $L$ are different triples with one point in common, so there is exactly one such $x$. That makes $3l + (7 - l) = 7 + 2l$. So $p = l$.

(Each point lies in three triples: the other six points lie with it in triples, two in each.)
:::

:::law Same numbers, different pictures
There is a finite group that moves two sets of seven things, each of one kind, so that each of its elements leaves equally many things alone in both sets. But the two sets are not the same up to names.
:::

If one knows only how many things each move leaves alone, one has not yet seen the picture. Such pairs of pictures are not frequent. But when they occur, they have consequences where one does not expect them.

## Hearing

Mark Kac asked in 1966: *Can one hear the shape of a drum?* A drum is a bounded connected piece of the plane, taken without its border, with a skin that is fixed at the border. It has a list of tones. A tone stands in the list as many times as there are independent vibrations with this tone. If two drums have the same list, which we call having the same tones, do they have the same shape? For a long time nobody knew. In 1992 Carolyn Gordon, David Webb and Scott Wolpert found two drums with [different shapes and the same tones](A:geo.drums.false-hear). They are the two figures of our seven tiles.

The reason is our table of triples. A vibration of the first drum consists of seven pieces, one on each tile. For a tile of the second drum one takes the three pieces on the tiles of its triple, lays them on top of one another, and adds or subtracts them. With the right signs [the sums fit together](A:geo.drums.transplant) along the sides, and they are $0$ on the border. So from a vibration of the first drum one gets one of the second with the same tone.

:::try glue
Here is the simplest part of it. On each tile of the first drum let there be a constant number, $u_1, \dots, u_7$, which may be different from tile to tile. For each tile of the second drum add the three numbers of its triple. Show that if the numbers in the first drum are equal on both sides of every inner side of the colour $a$, the same is true for the second drum.
+++ A hint
Then $u_2 = u_3$ and $u_6 = u_7$.
+++ Ours
In the second drum the tiles $1, 3$ and the tiles $5, 7$ meet along $a$. The sums are $u_2 + u_4 + u_6$ and $u_3 + u_4 + u_7$ for $1$ and $3$, and these are equal, since $u_2 = u_3$ and $u_6 = u_7$. For $5$ and $7$ they are $u_2 + u_5 + u_7$ and $u_3 + u_5 + u_6$, equal for the same reason. In general: if the numbers do not change under the move $a$, nor do the sums over triples, because $a$ moves triples to triples.
:::

:::answer 2
**What does a group look like through its action on the cosets of a subgroup?** Two subgroups can give pictures that agree in every number of things left alone, and are different all the same. What would you have to know about a picture to be sure that it is another one?
:::

:::found
- Two figures from seven tiles, points and lines
- Every walk comes home from equally many tiles in both
- Two drums that sound the same
:::

# How large is it?
@ How does one count a group that nobody can write down?

Take twelve cards again, but shuffle in another way. Before the halves fall into each other, turn the lower half round, so that its last card comes first. The second move is to turn round the whole pack. How many orders can one reach? One would have to try them all. For a pack of $52$ cards, or for a cube with coloured faces, that is hopeless.

But the lots help. Let $G$ be a group that moves $n$ things, where different elements move them differently. Let $G_1$ be the subgroup of the moves that leave thing $1$ alone, $G_2$ the subgroup of those that leave $1$ and $2$ alone, and so on. The number of elements of $G$ is the number of places which $1$ can reach, times the number of elements of $G_1$. So one goes on.

:::try chain
Let $r_1$ be the number of places that $1$ can reach with $G$, $r_2$ the number of places that $2$ can reach with $G_1$, $r_3$ the number for $3$ with $G_2$, and so on. Show that $G$ has $r_1 r_2 \cdots r_n$ elements. Check this for the six couples of cards.
+++ Ours
The places that $1$ can reach are the lots of $G_1$ in $G$, and all lots have as many elements as $G_1$. So $G$ has $r_1$ times as many elements as $G_1$. This has $r_2$ times as many as $G_2$, and so on, until only the move $1$ is left.

For the six couples we know the result, $120$. The first couple can reach all six places. The first shuffle leaves it alone and moves the other five in a round, so $r_2 = 5$. Then $120 : 30 = 4$ elements leave the first two couples alone. In fact $r_3 = 4$, and after this everything is decided.
:::

:::piece sift
:::

*Choose a pack and its moves.* The bars show how many places the first card can reach, how many the second if the first is held, and so on. The product is the number of orders.

The turned shuffle gives $12 \cdot 11 \cdot 10 \cdot 9 \cdot 8 = 95\,040$ orders. One can bring five cards to any five places that one likes, and then the other seven have no choice. This group is famous. Émile Mathieu found it in 1861, and it is one of the few finite simple groups that belong to no family.

But how does one find $G_1$? One knows $G$ only through a few moves, for example two shuffles. Which moves leave the card $1$ alone?

:::law Moves that leave one alone
Let $G$ be made of finitely many moves $s$, their inverses included. For each place $p$ that the thing $1$ can reach choose a move $t_p$ of $G$ that leads $1$ to $p$, with $t_1 = 1$. Then the subgroup of all moves of $G$ that leave $1$ alone is made of the moves
$$t_{q}^{-1}\, s\, t_p \qquad\text{with } q = s(p) .$$
:::

:::try home
Prove it.
+++ A hint
Follow the thing $1$ along a product $s_r \cdots s_2s_1$ that leaves it alone at the end. At each place $p$ insert $t_p t_p^{-1}$.
+++ Ours
$t_p$ leads $1$ to $p$, $s$ leads $p$ to $q$, and $t_q^{-1}$ leads $q$ to $1$. So these moves leave $1$ alone.

Let $g = s_r \cdots s_1$ leave $1$ alone, and let $p_0 = 1, p_1, \dots, p_r = 1$ be the places where the thing $1$ is after $0, 1, \dots, r$ steps. Then
$$g = (t_{p_r}^{-1}s_rt_{p_{r-1}}) \cdots (t_{p_2}^{-1}s_2t_{p_1})(t_{p_1}^{-1}s_1t_{p_0}),$$
since between two brackets $t_p$ and $t_p^{-1}$ cancel, and at the ends there stands $t_1 = 1$. Each bracket is one of our moves.
:::

So from two moves of twelve cards one gets up to $24$ for $G_1$, or $48$ with the inverses, from these up to eleven times as many for $G_2$, and so on. That would become too many. But most of them are superfluous.

:::try sieve
Let a list of moves of $n$ things be given. One may replace a move $h$ by $g^{-1}h$ if $g$ stands at another place of the list, and one may strike out a move that is $1$. The group that is made of the moves remains the same. Show that in this way one can always come to a list with at most $\frac{n(n-1)}{2}$ moves.
+++ A hint
For a move $g \neq 1$ let $i$ be the first thing that it does not leave alone, and $j$ the place to which it leads $i$.
+++ Another hint
What can one do if two moves have the same $i$ and the same $j$?
+++ Ours
Strike out every $1$. For a move $g \ne 1$ call $(i, j)$ the mark of $g$. As the things before $i$ stay, $j > i$. So there are at most $\frac{n(n-1)}2$ marks. If $g$ and $h$ have the same mark, replace $h$ by $g^{-1}h$. This leaves the things before $i$ alone, and also $i$, because $h$ leads $i$ to $j$ and $g^{-1}$ leads $j$ to $i$. So it is $1$ and is struck out, or its first moved thing comes later than $i$. This can happen only finitely often, for the first moved thing moves on each time. In the end all marks are different.
:::

With this one can calculate from step to step without the list of generators ever becoming long: if each new one is sieved at once, there are never more than $\frac{n(n-1)}2$ in it. For twelve cards that is $66$. Charles Sims used it in 1970, and [the whole method](A:grp.permutation-groups.schreier-sims) is named after him and Otto Schreier. A computer needs only moments to find that the coloured cube of Ernő Rubik has $43\,252\,003\,274\,489\,856\,000$ positions.

:::try member
A friend gives you a pack of twelve cards in some order. How can one decide with the chain whether it can be reached by the allowed moves, without trying?
+++ A hint
Where is card $1$? Bring it back by a move that you know.
+++ Ours
Let $g$ be the move that leads to this order. It leads $1$ to some place $p$. If the group cannot lead $1$ to $p$, the answer is no. Otherwise $t_p^{-1}g$ leaves $1$ alone, and $g$ is in $G$ exactly if $t_p^{-1}g$ is in $G_1$. Then the same question for card $2$ and $G_1$, and so on. After at most $n$ steps one has either found a place that cannot be reached, or the move $1$, and then the answer is yes. As a present one gets a way to undo the order.
:::

:::found
- The size of a group as a product of small numbers
- The moves that leave one thing alone, made from the moves one knows
- $95\,040$ orders of twelve cards, given by the places of five
:::

# Your turn
@ Four problems, and what nobody knows.

## Four problems

:::try three
**Three things, six things.** The six moves of three things shall also move a set of six stars, which need not be of one kind. In how many different ways is this possible, if the names of the stars do not matter?
+++ A hint
How many different pictures of *one* kind are there, and with how many stars?
+++ Ours
One kind of stars belongs to a subgroup, up to looks. The group with six elements has four subgroups up to looks: everything, the three turns, a swap with $1$, and $\{1\}$. They have $1$, $2$, $3$ and $6$ lots. So we have to write $6$ as a sum of parts $1, 2, 3, 6$. The sums are $6$, $3 + 3$, $3 + 2 + 1$, $3 + 1 + 1 + 1$, $2 + 2 + 2$, $2 + 2 + 1 + 1$, $2 + 1 + 1 + 1 + 1$ and six ones. There are $8$ ways.
:::

:::try commute
**When the order does not matter.** A finite group $G$ moves $n \geq 1$ things of one kind, different elements move them differently, and $gh = hg$ for all $g$ and $h$. How many elements has $G$?
+++ A hint
Let $g$ leave one thing alone. What does it do to the others?
+++ Ours
Let $gx = x$. Each other thing is $hx$ for some $h$, and $g(hx) = hgx = hx$. So $g$ leaves everything alone, and $g = 1$. So the subgroup that leaves $x$ alone is $\{1\}$, and the things are its lots. $G$ has exactly $n$ elements.
:::

:::try both
**Two pictures at once.** A finite group moves $m$ things of one kind and $n$ stars of one kind, and $m$ and $n$ have no common divisor except $1$. Show that each pair of a thing and a star can be led to every other pair.
+++ A hint
How many pairs can one reach from one pair? Which numbers divide this number?
+++ Ours
Let $G$ have $N$ elements, let $H$ leave the thing $x$ alone, and let $K$ leave the star $y$ alone. The pairs that one reaches from $(x, y)$ are the lots of the subgroup of the elements that lie in $H$ and in $K$. Let $k$ be their number. The number of elements of this subgroup divides that of $H$, so $k$ is a multiple of the index $m$ of $H$. In the same way it is a multiple of $n$. As $m$ and $n$ have no common divisor except $1$, $k$ is a multiple of $mn$. But there are only $mn$ pairs.
:::

:::try rounds
**Three teams go round.** The teams $1 \to 2 \to 3 \to 1$ change their names in a circle, and $4$, $5$, $6$ keep theirs. What happens to the six schedules?
+++ A hint
Suppose that a schedule remains what it was. On which day do $4$ and $5$ play against each other?
+++ Ours
Suppose that a schedule stays. On the day on which $4$ plays against $5$, the team $6$ plays against one of the first three, say $x$. After the change $4$ still plays against $5$. The match $45$ occurs on only one day of the schedule, so the day is the same as before. But now $6$ plays against the next one after $x$. That is a contradiction.

So no schedule stays. If one makes the change three times, everything is as before. So each schedule returns after one or three steps, and one step is excluded. So the schedules go round in two circles of three.
:::

## Still open

**A drum with a smooth border.** The two drums have corners. Are there two bounded connected drums with a *smooth* border that have different shapes and the same tones? [This is not known.](https://cordis.europa.eu/project/id/885707) Nor do the known pairs made of tiles help, for they have corners. And corners can be heard, at least in this sense. Take the bounded drums without holes whose border consists of finitely many smooth arcs that meet in corners, but not in cusps. Such a drum with a corner [never has the same tones](https://arxiv.org/abs/2012.06465) as one whose whole border is smooth.

**Two groups, one picture?** Two groups are given, each by a few moves of $n$ things. Can one give the things of the first other names, so that it becomes the second? The method of Schreier and Sims tells quickly how large the two groups are. But for this question the best way that we have found described [needs a number of steps that grows exponentially with $n$](https://arxiv.org/abs/1904.10454). Whether there is a much faster one is not known.

:::answer 3
**What does a group look like through its action on the cosets of a subgroup?** Give your answer for the last time. What can one read from the subgroup, what does not depend on the choice, and which numbers are not enough?
:::

:::ours
**Our answer.** A group that moves things of one kind can be seen completely from inside: the things are the lots of the subgroup $H$ that leaves one of them alone. If one starts from another thing, one gets a look of $H$. So a picture of the group with things of one kind is the same as a subgroup up to looks.

Different subgroups can be equally large and give quite different pictures. All moves of six teams also move six schedules, and there a swap of teams leaves nothing alone. For five, seven or more things there is no second picture of this sort. Two pictures can even agree in the number of things that each move leaves alone, and still be different, as the two drums are.

The subgroup answers questions about the picture. On things of one kind, a rule that goes along with all moves is known by one value, and this value has to be left alone by $H$. So one can say when a vote can be fair and decide. And the size of a group is the number of things times the size of $H$. If one goes on in this way, one can count even a group that is too large to be written down.

What leaves all things alone cannot be seen in the picture.
:::

:::found
- $8$ ways to move six stars with three things
- If the order does not matter, the things are of one kind and different elements move them differently, there are as many elements as things
- Three teams in a circle move the schedules in two circles
- Two questions, on smooth drums and on pictures up to names, that are open
:::
