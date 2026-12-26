<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Probability

A coin, tossed again and again; everything else is what one asks about it.

## Finite chance

What a chance is, expectation, variance and independence.

<a id="chance-means"></a>

### What is a chance?

A chance is a share of one unit of weight that lies on the possible outcomes. Symmetries can force how it lies there, and they do so completely exactly when they carry each outcome to every other. A random variable carries the weight from the outcomes to its values, and an expectation is the point where the weight on the line balances. As long as the outcomes can be listed, the weights of single outcomes say everything. A coin that is tossed for ever has no such weights. There every single result has the chance zero, and still the same symmetry determines the chances of all events that finitely many tosses can describe, and of all events made from these.

*What belongs here.* A reading belongs if it asks where a chance comes from, what a map does to it, or what may be calculated from it for one random variable. What one event says about another, and what is gained by adding many variables, belongs to independence. How far a value lies from its expectation belongs to averages that settle.

1. **When are cases equally likely?** 1 atoms.
   - *Answer:* When symmetries that change no chance carry each case to every other. If the cases fall into several orbits, the symmetries only say that the chance of an orbit is shared equally among its members. How much each orbit gets is left open.
   - *Opening:* Three dice are thrown. The sum $9$ can be written in six ways, from $1+2+6$ to $3+3+3$. The sum $10$ can be written in six ways too. Whoever bets on $10$ wins a little more often in the long run. Both lists are complete. Why does counting them mislead?
   - *Afterwards the reader can* list the symmetries of an experiment, find their orbits on the outcomes, and write down all chances that they allow
   - *Afterwards the reader can* find the outcomes behind a list of results, and calculate the chance of a sum of dice
   - *Afterwards the reader can* say in a dispute about chances which symmetry each side assumes
   - *Needs* [When can a map be undone?](logic.md#maps): A symmetry is a map of the outcomes to themselves that can be undone.
   - *Helped by* [How do you count orbits when the stabilisers differ?](groups.md#orbit-counting): Groups, their actions, and orbits of different sizes, for readers who come from there.
   - *Helped by* [In how many ways can one choose?](combinatorics.md#counting-means): How often a list with repetitions occurs among all ordered lists.
   - *Leads to* [Can one draw a whole number, all with the same chance?](#chance-means): The proof divides $1$ by the number of outcomes. The shifts of the integers carry each integer to every other, and there this step has nothing to divide by.
   - *Leads to* [Why are the fibres of an orbit map cosets?](groups.md#fibres): In a finite group chosen uniformly, the images $gx$ of a point $x$ are uniform on its orbit, because all fibres of the orbit map have the same size. So a random symmetry makes outcomes equally likely, which is a theorem about cosets.
   - *For the writer:* Say in the margin what a group of symmetries and an orbit are, so that the page needs no course on groups. Of the definition in prob.finite.space only outcomes, weights and events belong here. The wrong turn is to give the $56$ unordered lists of three numbers equal weight. It breaks when a die is turned, since one cannot say what this does to the list $1,4,4$ if nobody knows which number is on that die. The picture is the unit of weight as sand, first on $216$ places and then swept together into $56$ heaps of $6$, $3$ or $1$ grains. It returns on every page of the inquiry. Say plainly that a symmetry is an assumption about the world, and the theorem says what follows from it. Close with x.prob.chance.box. Its last part, a box that is fair without a symmetry, is the point of the page.
2. **What does a random variable forget?** 1 atoms.
   - *Answer:* It forgets how outcomes with the same value differ, and its law also forgets which outcomes have which value. The variable carries the weight of each outcome to its value, and where weights meet they are added. What arrives is its law. The law determines every average of a function of this one variable. It does not say how the variable moves together with another one.
   - *Opening:* Throw a die a hundred times. You write down the numbers on the top, and a friend writes down the numbers on the bottom. Can a stranger who sees only one of the two pages tell whose it is? And what does the stranger see if the pages lie side by side?
   - *Afterwards the reader can* calculate the law of a function of a random variable from the law of the variable, without going back to the outcomes
   - *Afterwards the reader can* find two variables with the same law that are never equal
   - *Afterwards the reader can* decide whether a question about two variables can be answered from their two laws alone
   - *Needs* [When are cases equally likely?](#chance-means): Outcomes, weights and events.
   - *Needs* [What does a map do to the subsets of a set?](logic.md#maps): The inverse image of a set, from which one sees that $g(X(\omega))\in C$ means the same as $X(\omega)\in g^{-1}(C)$.
   - *Helped by* [What does a map forget?](logic.md#maps): What a map forgets is told by its fibres. Here the fibres also have weights.
   - *Leads to* [What happens to objects when their series are multiplied?](combinatorics.md#series-memory): There are two dice with other numbers whose sum has the same law as the sum of two ordinary dice. This is a theorem, [[comb.genfun.sicherman]], and it is proved by factoring a polynomial that contains the law as its coefficients.
   - *Leads to* [Whose average is it?](#chance-means): The law of a variable is enough to calculate its average. But is it clear which law is meant when somebody says "on average"?
   - *For the writer:* The wrong turn is that two variables with one law may replace each other, since no page of results can tell them apart. Let the reader add the number on the top to both. The numbers $2X$ and $7$ show the mistake. The proof that teaches most collects a sum by fibres. It is the only idea of the page, and it returns with every expectation. The picture is the sand of the first page, sliding along arrows from the outcomes to the values. Close with x.prob.chance.three-dice-in-a-circle, three dice of which none is the best. All $36$ pairs of sides are equally likely there by a symmetry of the first page.
3. **Whose average is it?** 2 atoms.
   - *Answer:* An average belongs to a choice of weights. On finitely many outcomes each choice gives an averaging rule that respects sums, multiples, order and the constant one, and conversely each rule with these properties comes from exactly one choice of weights. If groups are asked through their members, large groups get more weight, and the average grows by the variance divided by the old average. This is zero only if all groups have the same size.
   - *Opening:* One bus carries $10$ children, another one $90$. The company reports $50$ children in a bus on average. We ask all the children how many are on their bus and take the average of the answers. It is $82$. Who has made a mistake?
   - *Afterwards the reader can* name the weights behind a given average, and calculate the average for other weights
   - *Afterwards the reader can* recover the weights from an averaging rule
   - *Afterwards the reader can* calculate from the two averages of the opening how unequal the groups are
   - *Afterwards the reader can* explain why friends have on average at least as many friends, and why this need not be so for most people
   - *Needs* [What does a random variable forget?](#chance-means): Random variables, and an average calculated from the law.
   - *Helped by* [What may a linear map do on a basis?](linear.md#basis): A linear map is known from its values on a basis, here on the functions that are one at a single outcome. The page shows this case in a line.
   - *Helped by* [What lies between two points, and between many?](geometry.md#positive-weights): Points with weights and their centre. An expectation is such a centre on the line.
   - *Leads to* [What does positivity do?](analysis.md#operator-algebras): A state of a commutative or noncommutative algebra is defined by two of the properties found here, positive and one at $1$. On the algebra of functions on a finite set the states are exactly the expectations. So a state is a chance for which there need not be any outcomes.
   - *Leads to* [Are there enough continuous linear measurements?](analysis.md#banach): For continuous functions on a compact metric space a theorem of Riesz, which the library does not hold yet, says the same, with a measure in place of the weights. The proof here does not carry over, since the function that is one at a single point is in general not continuous.
   - *Leads to* [Why may expectations always be added?](#independence): That expectations can be added is half a line here. There it solves problems that look hopeless.
   - *For the writer:* The two buses carry both theorems. The averaging rule comes first, and then the change of weights. Do not define the variance before it appears, as the difference of the two averages times the old average. Then it has a purpose. The wrong turn is that one of the two parties must have calculated badly. It breaks when the reader writes both averages as sums over the same two buses. The proof that teaches most is step 2 of prob.chance.functional.proof, where the rule is asked about one outcome at a time. The picture is a beam with the buses at $10$ and $90$. With the weights $\frac12,\frac12$ it balances at $50$, and with $\frac1{10},\frac9{10}$ at $82$. Close with x.prob.chance.friends. Its first part is the two buses again, and its last part keeps the reader from concluding too much. It uses that the numbers of friends add up to twice the number of friendships, [[comb.count.handshake]], which the page says in a line.
4. **Can one draw a whole number, all with the same chance?** 1 atoms.
   - *Answer:* No, if chances may be added along a sequence of events that exclude one another. Equal weights on infinitely many outcomes are all zero, and then they have the sum zero, or positive, and then finitely many of them exceed one. Unequal weights are possible. The number of tosses until the first head has the weights $\frac12,\frac14,\frac18,\dots$
   - *Opening:* You and I each write down a positive whole number, drawn so that all numbers have the same chance. I look at mine. Only finitely many numbers are smaller, and infinitely many are larger, so I am sure that yours is larger. You look at yours. Who is right?
   - *Afterwards the reader can* decide whether given numbers can be the weights of infinitely many outcomes
   - *Afterwards the reader can* show that a group all of whose orbits are infinite leaves no chances unchanged on a countable set
   - *Afterwards the reader can* calculate with the share of a set of whole numbers, and say which rule of chances it breaks
   - *Needs* [When are cases equally likely?](#chance-means): Symmetries that carry each outcome to every other force equal weights.
   - *Needs* [May one add infinitely many numbers in any order?](analysis.md#exchange): Sums of numbers from zero upwards may be taken in groups and in any order.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): What it means that an infinite sum has a value, and the geometric series.
   - *Helped by* [What fits into a list?](logic.md#sizes): Countable sets, to say in general what is meant by outcomes that can be listed.
   - *Leads to* [Are there enough continuous linear measurements?](analysis.md#banach): If one asks only for sums of finitely many events, there is a chance on the positive integers that shifts do not change. It comes from a limit in the sense of Banach, [[ana.duality.banach-limit]], applied to sequences of zeros and ones, and it cannot be written down explicitly by that proof.
   - *Leads to* [Can infinitely many fair bets make an unfair game?](#chance-means): With infinitely many outcomes an expectation is an infinite sum. Which rules of finite sums does it keep?
   - *For the writer:* The wrong turn is the share of a set among the first $n$ numbers. It gives the even numbers one half, as everybody expects, and it is right for finitely many sets. It breaks at the sets with one element, all of share zero, whose union has the share one. Show where the limit passes through an infinite sum. Of prob.chance.discrete only the space and the first head belong here, and the expectation waits for the next page. The proof is three lines long and is best found by the reader. The picture shows two ways to lay out the sand along the numbers: heaps that halve, and an equal layer that grows thinner without end and leaves nothing. Close with x.prob.chance.first-digit, where even the intersection of two sets loses its share. The opening has to be taken up at the end: neither is right, because there is no such draw if chances add along sequences of events.
5. **Can infinitely many fair bets make an unfair game?** 1 atoms.
   - *Answer:* Yes. Finitely many fair bets always make a fair game, but a player who doubles the stake until the first win always ends with one coin more. The step that fails is the exchange of two infinite sums. It is allowed if no term is negative, and this gives the mean of a waiting time. It is also allowed if the average total of all wins and losses, counted without sign, is finite. Without this the two orders may give different results.
   - *Opening:* Bet one coin on heads. If you lose, bet two, then four, and stop when you win. Each single bet is fair. The chance that you are still waiting after $n$ tosses shrinks to zero. When you win, you get back all you lost, and one coin more. So have you found a way to earn money with fair bets?
   - *Afterwards the reader can* calculate the mean of a waiting time from the chances of a long wait
   - *Afterwards the reader can* recognise an infinite mean, and find what it becomes if the bank has an end
   - *Afterwards the reader can* find the exchange of two sums in an argument about infinitely many bets, and test whether it is allowed
   - *Needs* [Can one draw a whole number, all with the same chance?](#chance-means): Weights on countably many outcomes, and the first head.
   - *Needs* [Whose average is it?](#chance-means): The expectation for finitely many outcomes, with its rules. That sums of finitely many variables with expectations behave in the same way for countably many outcomes takes one line, from absolute convergence.
   - *Needs* [May the terms of an infinite sum be moved?](analysis.md#series): Why a sum over outcomes must converge absolutely if the outcomes have no order.
   - *Needs* [May one add infinitely many numbers in any order?](analysis.md#exchange): Two infinite sums may be exchanged if the absolute values have a finite sum. The written page also says why no condition is needed if no term is negative, and it has the staircase with the mean $2$ of the first head.
   - *Leads to* [What is a martingale?](#fair-games): The player who doubles the stake needs an unlimited loan. With a last round fixed in advance, no rule for stopping beats a fair game, by [[prob.finite.optional-stopping]]. What lies between these two cases is the subject there.
   - *Leads to* [Does it matter which limit is taken first?](analysis.md#exchange): The sums over the first $n$ bets and the first $m$ outcomes have two different limits, one for each order of the two steps. Nothing in this is special to chance.
   - *Leads to* [Does the walker on the line come home?](#walks): A walk that surely comes back may have an infinite mean time until it does so. The mean of a waiting time is again a sum of chances.
   - *For the writer:* The doubling player leads the page. The wrong turn is $E(S)=0+0+0+\cdots=0$, and yet $S=1$ always. The reader writes the table with a row for each bet and a column for each outcome $j$. The entry is $\frac12$ for $j=n$, it is $-2^{n-1-j}$ for $j>n$, and $0$ for $j<n$. The rows have the sum $0$, and the column $j$ has the sum $2^{-j}$. Then the player gets a limit of $k$ bets and wins $1$ with the chance $1-2^{-k}$ and loses $2^k-1$ with the chance $2^{-k}$, so the game is fair again. What did the player without a limit need? A credit of $2^N-1$ coins, if every stake has to be covered, and its mean is infinite. This is the game of [[prob.chance.eg-petersburg]] in another dress, with the bank of limited wealth. Last comes the exchange that is allowed, the mean of a waiting time. Recall the staircase and the mean $2$ from the page on sums in any order in the margin, and do not prove them again as if they were new. The condition with the absolute values is enough and not necessary: put after each bet the opposite one. This is a drill. Close with x.prob.chance.bad-luck. Part (a) there is the symmetry of the first page once more.
6. **Can one fair coin imitate every chance?** *(tangent)* 2 atoms.
   - *Answer:* Yes, and two tosses are enough on average, whatever the chance is. Compare the tosses with the binary digits of the wanted number and stop at the first difference. With a number of tosses that is bounded in advance one gets only fractions whose denominator is a power of two. Even a coin of unknown bias can be made fair, if both sides can occur and the tosses do not influence one another.
   - *Opening:* Three friends have one coin and want to choose one of them, each with the same chance. How many tosses must they agree on in advance?
   - *Afterwards the reader can* make an event of any given chance with a fair coin, and calculate the mean number of tosses
   - *Afterwards the reader can* prove that a given chance cannot be reached with a bounded number of tosses
   - *Afterwards the reader can* make fair tosses from a coin whose bias nobody knows, and say what is assumed about its tosses
   - *Needs* [Can one draw a whole number, all with the same chance?](#chance-means): Countably many ways to end, with weights whose sum is one.
   - *Needs* [Can infinitely many fair bets make an unfair game?](#chance-means): The mean of a waiting time as a sum of chances.
   - *Helped by* [What is missing between the fractions?](analysis.md#line-gaps): Nested intervals. Halving an interval again and again gives the binary digits of a number.
   - *Leads to* [What does an average guarantee?](combinatorics.md#chance-exists): The words of tosses at which a procedure stops form a code in which no word begins another one. For finitely many words [[prob.finite.source-coding]] compares the average length of such a code with the entropy. Here a word of length $l$ has the chance $2^{-l}$, so for finitely many words the mean number of tosses is equal to their entropy.
   - *Leads to* [How can something happen that has the chance zero?](#chance-means): The procedure always stops, except for one endless sequence of tosses. What is the chance of this sequence?
   - *For the writer:* The answer to the opening is that no number of tosses is enough, because $3$ does not divide a power of $2$. The wrong turn is to go on from there to "so one coin cannot do it". The word that breaks is "in advance". Let the reader first find the clumsy way for three friends, two tosses with a repetition if both are tails, and then the comparison with $\frac13=0.010101\dots$ in binary form. The proof that teaches most is the count of the words at which the procedure stops, one for each length. The picture is the line from $0$ to $1$ with the point $p$. Each toss halves the interval that is left, and one stops when $p$ is outside. For $p=\frac12$ and its like one has to say to which half the middle belongs, and this fits the choice between the two expansions. For the unfair coin the page has to say what is assumed, that a word with $h$ heads and $t$ tails has the weight $p^hq^t$. Independence is the name for this and comes in the next inquiry. Close with x.prob.chance.die-from-coin. Its part (a) repeats the opening, so its weight lies on (b) and (c).
7. **How can something happen that has the chance zero?** 1 atoms.
   - *Answer:* If a coin is tossed for ever, each single sequence has the chance zero, and one of them is the result. This is no contradiction, since chances are added along sequences of events, and the endless sequences of tosses cannot be listed. So the weights of single outcomes say nothing here. The chances of events are given instead. The symmetries that turn over one toss, one for each place, still determine them all.
   - *Opening:* Imagine that a fair coin is tossed for ever. The chance of the first ten results, whatever they are, is less than one in a thousand. For the first twenty it is less than one in a million, and for the whole sequence it is zero. Yet whatever comes, some sequence comes. What has gone wrong?
   - *Afterwards the reader can* calculate the chance of an event that concerns all tosses by estimating it with beginnings
   - *Afterwards the reader can* explain why infinitely many outcomes of chance zero can have the chance one together, and when they cannot
   - *Afterwards the reader can* show that a set of sequences has the chance zero, also if the set is not countable
   - *Afterwards the reader can* say why the events have to be given together with the outcomes
   - *Needs* [When are cases equally likely?](#chance-means): Symmetries that carry each word of one length to every other give these words the same chance.
   - *Needs* [Can one draw a whole number, all with the same chance?](#chance-means): Chances that add along sequences of events, and why weights suffice for countably many outcomes.
   - *Helped by* [What is length for a complicated set?](analysis.md#measure): The two facts that the page quotes are proved there, the length of Borel sets on the line, and that two finite measures are equal if they agree on a system of sets that contains the whole space, is closed under intersections and generates all others.
   - *Helped by* [What is missing between the fractions?](analysis.md#line-gaps): Nested intervals, from which halving gives the binary digits of a number.
   - *Leads to* [Which sets have no length?](analysis.md#measure): Why are the events not simply all sets of sequences? With the axiom of choice there are sets of numbers without a length. The same argument, with the changes of finitely many places in place of the rational shifts, shows that no probability on all sets of sequences is unchanged by every such change.
   - *Leads to* [What makes a single sequence random?](logic.md#degrees): Each sequence has the chance zero, and still one would like to call some of them random and others not. This is possible with tests that a machine can carry out. It is a second notion, built on the same chances.
   - *Leads to* [Why does the average of coins converge?](#averages-settle): Now one can ask about the whole sequence of tosses at once, for example whether the share of heads has a limit.
   - *Leads to* [Which digits are typical?](dynamics.md#ergodic): Endless tosses and the binary digits of a random point of the line are the same thing up to a set of chance zero. This is how the proof here finds its probability.
   - *For the writer:* The one idea is that chances add only along lists. First the reader proves that the sequences that end in tails for ever have the chance zero together, since they can be listed. The wrong turn is to say the same about all sequences. It is a correct proof for each countable set, so the reader looks for the list and does not find it. State early and visibly that chances with this symmetry exist and that there is only one such system. Prove on the page the chances of beginnings. Quote [[ana.measure.generator]] for the uniqueness and [[ana.lebesgue.existence]] for the existence, and fold the rest of both proofs. The worked example is prob.chance.eg-equal-pairs, where estimates with longer and longer beginnings give the chance zero for a set that cannot be listed. The picture is the sand running down a binary tree. At each fork it divides equally, and no single branch keeps any. From ana.measure.probability only the space, events and "almost surely" are needed. For events that overlap, take from each one the earlier ones away before adding. Independence comes in the next inquiry. Close with x.prob.chance.every-word, where the sequences without two heads in a row have the chance zero and cannot be listed.

<a id="independence"></a>

### What does it mean that two events know nothing of each other?

Lay the unit of weight on a rectangle, with a column for each result of the first observation and a row for each result of the second. News about the first observation cuts out columns and enlarges what is left to one unit again. The two observations know nothing of each other if every column that carries weight is divided in the same proportions. Then the weight of a pair is the product of the weights of its two parts. This is a property of the weights, and not of causes. It holds for some pairs that come from one and the same throw. For more than two observations it has to be asked of all of them together.

*What belongs here.* A reading belongs if it asks what one observation says about another, or what may be calculated when it says nothing. What a single variable knows belongs to chances and their weights. What happens to averages of more and more independent variables belongs to averages that settle, and games without a last round belong to fair games.

1. **What does new information do to a chance?** 2 atoms.
   - *Answer:* It removes the outcomes that would not have produced this news, and enlarges the weights of all others by the same factor. If it was partly chance which news one would hear, this chance belongs to the outcomes too. So two pieces of news can say the same about the world and still change chances differently, because they come about in different ways.
   - *Opening:* A prize lies behind one of three doors, each with the same chance. You choose door 1. The host opens door 3, which is empty, and lets you change to door 2. Yesterday's host knew where the prize was and always opened an empty one of the two other doors, tossing a coin if both were empty. Today's host tossed a coin between the two other doors, wherever the prize was. The door that was opened happened to be empty. You see the same empty room on both days. Is the chance that the prize is behind your door the same on both days?
   - *Afterwards the reader can* list the outcomes behind a piece of news, including the choices of the person who tells it, and calculate the new chances
   - *Afterwards the reader can* calculate the chance of a cause from the chances of its effects
   - *Afterwards the reader can* find out why a comparison turns round when groups are put together, and say which question each of the two tables answers
   - *Needs* [When are cases equally likely?](#chance-means): Outcomes, their weights, and events.
   - *Needs* [Whose average is it?](#chance-means): The expectation. The average over all children is an average of the averages in the buses, weighted by the numbers of children. Averages over cases are put together in the same way here.
   - *Leads to* [What should one believe after seeing the data?](#statistics): There the causes are the possible laws of a sample, and the sample is the news. The formula is the same. If the possible laws form a continuous family, an integral takes the place of the sum over the causes.
   - *Leads to* [When does one observation say nothing about another?](#independence): News can leave a chance as it was. When does this happen for every question that one can ask about a second observation?
   - *For the writer:* The host leads the page. The wrong turn is to take "door 3 is empty" as the news on both days. This gives $\frac12$ for each door on both days. It breaks when the reader lists the outcomes as pairs, the place of the prize and the door that is opened. The news is "the host opened door 3, and it was empty". The first host opens door 3 with the chance $\frac12$ if the prize is behind door 1, and with the chance $1$ if it is behind door 2, so door 2 gets $\frac23$. For the second host both chances are $\frac12$, and the doors 1 and 2 stay equal. Work this out with x.prob.finite.three-doors after the theorem, and not before. The proof that teaches most is part (a) of prob.independence.conditioning.proof: the formula for conditional chances is not a convention, it is the only way to keep the proportions among the outcomes that are left. Of the definition only conditional chances and expectations belong here, and independence waits for the next page. The picture is a rectangle with a column for each place of the prize and a row for each door that is opened. The news keeps the cells of the row "door 3" in which that door is empty, and enlarges them to weight one together. For yesterday's host the third cell of this row has the weight zero. For today's host it has weight, and it is cut out. In the table of the two treatments use the weighted mean of part (b) and ask who chose the weights. Do not say that the total table is always the wrong one. Close with x.prob.independence.two-children, where three ways of learning about a girl give $\frac12$, $\frac13$ and $\frac12$.
2. **When does one observation say nothing about another?** 2 atoms.
   - *Answer:* When all columns of the rectangle that carry weight are divided in the same proportions. This is the same as saying that the weight of each pair is the product of two weights, and also that the average of a product is the product of the averages, for all bounded functions of the two observations. It does not mean that they have no common cause, and events that exclude each other are the opposite of independent, unless one of them has the chance zero.
   - *Opening:* A red and a white die, both fair, are thrown independently of each other. A friend looks at both and tells you that the sum is $6$. Now you know something about the red die, since it does not show $6$. Next time the friend says that the sum is $7$. Which numbers of the red die have become more likely now, and which less?
   - *Afterwards the reader can* decide from a table of weights whether two observations are independent, with each of the four tests
   - *Afterwards the reader can* find independent events that come from the same throw, and dependent ones that have nothing to do with each other at first sight
   - *Afterwards the reader can* explain why events that exclude each other are independent only if one of them has the chance zero
   - *Afterwards the reader can* decide for two subgroups of a finite group whether membership in one says something about membership in the other
   - *Needs* [What does new information do to a chance?](#independence): Conditional chances, as a column that is cut out and enlarged.
   - *Needs* [What does a random variable forget?](#chance-means): The law of a variable, and why two laws do not determine the law of the pair.
   - *Helped by* [Why can a number not be factored in two ways?](numbers.md#division): A prime that divides a product divides one of the factors. The closing problem uses this, and the page recalls it.
   - *Helped by* [How large is a product of two subgroups?](groups.md#fibres): How many products $hk$ there are, for readers who know groups. The page recalls the formula in the margin where it uses it.
   - *Leads to* [Why is the row rank the column rank?](linear.md#rank): If the two observations have finitely many values, their weights form a matrix, and the observations are independent exactly if this matrix has rank one. This is a theorem, since condition (c) says that all minors with two rows vanish.
   - *Leads to* [How large is a product of two subgroups?](groups.md#fibres): For two subgroups $H$ and $K$ of a finite group, independence means that every element is a product $hk$. So a question about chances is a question about the size of $HK$.
   - *Leads to* [What is a variety?](geometry.md#varieties-dict): The equations $W(s,t)W(s',t')=W(s,t')W(s',t)$ also describe the pairs of points of two projective spaces inside a larger one, by a theorem of Segre. The independent laws on a finite rectangle are the points of this variety over the complex numbers whose coordinates can be chosen real and not negative.
   - *For the writer:* The wrong turn is that the red die helped to make the sum, so the sum must know something of it. It is right for the sum $6$ and breaks for the sum $7$, where each number on the red die is completed by exactly one number on the white one. The reader finds the reason by asking what happens if a die is loaded: it is enough that the white one is fair. The proof that teaches most is (c) to (a) in prob.independence.product.proof, one sum over a rectangle. The four conditions belong to four habits: weights, columns, corners of a small rectangle, averages. The picture is the rectangle itself, once with columns divided alike, so that horizontal lines go through, and once with steps. For false-disjoint draw two events that exclude each other in the rectangle and ask where the second one is in the columns of the first. The subgroups are the second example and not a new idea. Say in the margin what a subgroup is, and that readers without groups can take the numbers $0,\ldots,n-1$ with addition modulo $n$ and the multiples of two divisors $a$ and $b$ of $n$. They are independent exactly if $a$ and $b$ have no common divisor except $1$. Close with x.prob.independence.prime-many. On a fair die with a prime number of sides, two events are independent only if one of them is impossible or certain. Of the subgroups prove part (a) on the page. For part (b) work out the multiples of $a$ and $b$ and quote the general case, which needs a rule about indices of subgroups.
3. **Why may expectations always be added?** 4 atoms.
   - *Answer:* Because a sum is taken outcome by outcome. Each variable is averaged for itself, and nobody asks how the two are laid on the rectangle together. Among functions of two variables with finitely many values this holds only for those of the form $a(x)+b(y)$. For a product one needs to know more, and independence is enough.
   - *Opening:* Ten guests leave their hats at the door, and at the end the hats are handed out at random, all orders being equally likely. Some may get their own. Now let there be ten million guests. How many of them get their own hat on average?
   - *Afterwards the reader can* find an expected number by counting with variables that are $0$ or $1$, also if these depend on each other
   - *Afterwards the reader can* decide whether an average can be calculated from the laws of the single variables alone, and give two joint laws that show that it cannot
   - *Afterwards the reader can* calculate the variance of a sum from the single variances, and say which independence is enough for this
   - *Needs* [Whose average is it?](#chance-means): The expectation on finitely many outcomes, as a sum over the outcomes.
   - *Needs* [When does one observation say nothing about another?](#independence): Independence, and why the average of a product is then the product of the averages.
   - *Helped by* [Can infinitely many fair bets make an unfair game?](#chance-means): The mean of a waiting time as a sum of chances, for collecting pictures. The page recalls it in a line.
   - *Leads to* [How many cycles has a permutation on average?](groups.md#cycles): The number of cycles is also a sum over the points, each counted by one divided by the length of its cycle. Its average is $1+\frac12+\cdots+\frac1n$, as for the records in the closing problem.
   - *Leads to* [How do you count orbits when the stabilisers differ?](groups.md#orbit-counting): Let a finite group act on a finite set, and draw one of its elements uniformly. The average number of points that it fixes is the number of orbits. This theorem explains the hats, because the permutations of the guests have one orbit.
   - *Leads to* [What does an average guarantee?](combinatorics.md#chance-exists): If the average of a number is $m$, then some outcome gives at least $m$. So an average that was calculated by adding proves that an object exists, without showing it.
   - *For the writer:* The wrong turn is that the chances $\frac1n$ may not be added, because the hats know of each other: if all guests but one have their own hat, the last one has it too. The observation is true. It breaks as an objection when the reader writes the table for three guests, with a row for each of the six orders and a column for each guest, and adds it once by rows and once by columns. This table is the picture, and the reader has met counting in two ways before. The proof that teaches most is the one of prob.independence.only-sums, where moving a little weight round the four corners of a small rectangle leaves both laws as they were. It says why the rule for sums is a rule for nothing else. The product of two variables is the first example that needs more. The variance of the number of right hats is $1$ too for $n\ge2$, although the hats are not independent; do it by the pairs. The coupons may be folded. Their proof adds up, for each number of kinds, how long one has this number on average. It is the same idea in time: a long wait is a sum of waits, and each is averaged for itself. Close with x.prob.independence.records. Records are independent and neighbouring peaks are not, and the averages do not care.
4. **Is it enough to look at pairs?** 2 atoms.
   - *Answer:* For variances it is, and for most other questions it is not. Two tosses of a fair coin and the question whether they agree are independent in pairs, but any two of them determine the third. Full independence of $n$ variables, none of which takes one value with the chance one, needs at least $2^n$ outcomes. Independence in pairs needs at least $n+1$, and this many are enough whenever $n+1$ is a power of two.
   - *Opening:* Toss two fair coins. A lamp lights if they show the same side. The first coin tells you nothing about the lamp, and neither does the second. What do both together tell you? Now toss ten fair coins. How many questions with the answers yes and no can you ask about them, each with the chance one half for yes, so that no answer says anything about any other single answer? More than ten?
   - *Afterwards the reader can* build many variables that are independent in pairs from a few tosses
   - *Afterwards the reader can* show that a family is not independent although all its pairs are
   - *Afterwards the reader can* prove independence step by step, by adding one variable at a time
   - *Afterwards the reader can* recognise arguments that use pairs only, and those that need all variables together
   - *Needs* [When does one observation say nothing about another?](#independence): The four tests for two variables.
   - *Needs* [Why may expectations always be added?](#independence): The average of a product of independent variables, and the variance of a sum.
   - *Helped by* [How is one basis exchanged for another?](linear.md#dimension): In a space spanned by $m$ vectors no more than $m$ are linearly independent. The page recalls this for lists of $m$ numbers, and says that the word independent has another meaning there.
   - *Leads to* [What does an average guarantee?](combinatorics.md#chance-exists): To cut a graph with $n$ points so that at least half of its edges are cut, it is enough that each point takes either side with the chance one half, and that the sides are independent in pairs. So by the construction here one has to try at most $2n$ ways to cut, and one of them is good enough. This is a proof that turns chance into a list.
   - *Leads to* [What does a variance promise?](#averages-settle): The variance of an average of $n$ variables with the same variance is divided by $n$, already if they are independent in pairs. What does this promise about the average itself?
   - *For the writer:* The wrong turn is "no two of them say anything about each other, so none of them says anything". It breaks at the lamp of the opening. For ten coins the answer is $1023$, one question for each nonempty set of coins: is the number of heads in this set odd? For the independence of two such questions the page needs only one sentence. Turn over a coin that belongs to one of the two sets and not to the other. This pairs the outcomes, changes one answer and leaves the other alone. So many questions can be asked although ten tosses contain little, because pairs do not see it. The $1024$ outcomes are just enough for (b) and far too few for (a), which would need $2^{1023}$. The proof that teaches most is part (b) in prob.independence.room.proof, where variables that are independent in pairs become vectors at right angles after the mean is subtracted from each, and the constant one is at right angles to them too. Say what the inner product is, the average of the product, and recall in the margin why vectors at right angles, none of which has the length zero, are linearly independent. The picture is a cube for three variables. All its eight corners carry weight if the three are independent, and four corners, no two of them joined by an edge, are enough for the pairs. Beside it put the table with four rows and four columns of signs, for the constant and the three parities of two tosses, and let the reader check that its rows are at right angles. The test in prob.independence.blocks is shown as the safe way to full independence, one variable at a time. Its example is the parity of the first coin, of the first two, of the first three, and so on. Each contains a new coin, so all of them together are independent, in contrast to all $1023$. Fold the proof of its part (a). Part (b) is shown here, since the closing problem and the last page use it. For sorting arguments ask of each of three results whether pairs are enough: the variance of a sum, the chance that all variables are zero, the number of outcomes that are needed. Keep the letters $k$ for tosses, $n$ for variables and $m$ for outcomes, and rename those of the closing problem. Close with x.prob.independence.shared-birthdays, where all pairs are independent, three of them are not, and the average is $0.69$. For the bound in its last part it is enough that a count is at least $1$ wherever it is not zero.
5. **Can all primes ignore each other?** 2 atoms.
   - *Answer:* Yes, for a draw in which small numbers are more likely. Give $n$ a weight proportional to $n^{-s}$, with some $s>1$. Then the exponents of the different primes in $n$ are independent, and $p$ divides $n$ with the chance $p^{-s}$. That every number is a product of primes in exactly one way becomes a formula for the constant that makes the weights add up to one, which is Euler's product.
   - *Opening:* Draw one of the numbers from $1$ to $30$, all equally likely. Whether it is divisible by $2$, by $3$ and by $5$ are three independent events. But from $1$ to $4$ the events for $2$ and $3$ are not independent, since each of them can happen, but not both. Now let the numbers have different chances. Is there a draw from all positive whole numbers, in which every number can come up, and in which divisibility by one prime never says anything about the others?
   - *Afterwards the reader can* test independence of divisibility for the numbers from $1$ to $N$
   - *Afterwards the reader can* calculate the chance of an event about divisors for the weights $n^{-s}$ by multiplying over primes
   - *Afterwards the reader can* translate a statement about the zeta function for $s>1$ into one about a random number, and back
   - *Needs* [Can one draw a whole number, all with the same chance?](#chance-means): Weights on all positive whole numbers, and why they cannot be equal.
   - *Needs* [Is it enough to look at pairs?](#independence): Independence of many variables together. Infinitely many variables are independent if any finitely many of them are.
   - *Needs* [Why can a number not be factored in two ways?](numbers.md#division): Each number is given by the exponents of its primes, and in only one way. Whether $d$ divides $n$ is seen from them.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): The sum of $n^{-s}$ is finite for $s>1$ and infinite for $s=1$, and the sum of a geometric series. The page recalls both in a line.
   - *Needs* [May one add infinitely many numbers in any order?](analysis.md#exchange): A limit may be taken term by term if all terms stay below the terms of one finite sum. The closing problem uses this for $s\to1$.
   - *Helped by* [What can one still do when only remainders are kept?](numbers.md#division): For coprime $a$ and $b$, a number from $1$ to $ab$ is known from its remainders for $a$ and $b$, and each pair of remainders occurs once. So for a uniform draw the two remainders are independent.
   - *Leads to* [What does the zeta function know?](numbers.md#pnt): The function given by this series is studied there for complex $s$, also beyond the region where the series converges. Its behaviour near $s=1$ and on the line with real part $1$ leads to the prime number theorem. For such $s$ the terms are no longer weights, so the picture of a random number stops here.
   - *Leads to* [Which events of the far future are certain?](#averages-settle): Here infinitely many events are independent. Which statements about all of them at once have a chance strictly between zero and one?
   - *For the writer:* The wrong turn is to want the chance $\frac1p$ for each prime $p$, as from $1$ to $N$ for every multiple $N$ of $p$. It breaks at the number $1$, by part (b) of prob.independence.prime-chances: the chance that none of the primes up to $x$ divides the number is the product of the numbers $1-\frac1p$, and this tends to zero. The same calculation shows that there are infinitely many primes, since a product of finitely many of these numbers is not zero, and the page needs this fact. The proof that teaches most is part (b) of prob.independence.zeta.proof, which uses (a): news that $d$ divides $n$ leaves for $\frac nd$ the law that $n$ had. The picture is the rectangle once more, with the powers of $2$ along one side and the odd numbers along the other. Each positive whole number has exactly one place in it, and all columns are divided alike. These weights are not the only ones that work. By prob.independence.prime-chances any chances $c_p$ with $0\le c_p<1$ and a finite sum can be had, and no others below one. The draw constructed there gives every number a positive weight exactly if all $c_p$ are positive. For $c_p=p^{-s}$ with $s>1$ it is the draw with weights proportional to $n^{-s}$. Other draws can have the same $c_p$, since these do not fix the laws of the exponents. Of the refuted claim show the numbers from $1$ to $4$, and let the reader test $1$ to $8$, where the two events are independent although $6$ does not divide $8$. That no $N\ge3$ works for all primes up to $N$ rests on a theorem of Bertrand and Chebyshev, which is quoted in the margin. Write $X$ for the number that is drawn and $n$ for its values. Draw the picture for $s=\frac32$, where the columns have about the weights $0.65$, $0.23$ and $0.08$, and put the rest into one strip. State that $s$ is real here. Close with x.prob.independence.coprime. It gives $\frac6{\pi^2}$ as a limit, and says carefully of what. The value $\zeta(2)=\frac{\pi^2}6$ is given there and not proved.
6. **When may a gambler stop?** *(tangent)* 3 atoms.
   - *Answer:* At any time, if the decision uses only what has happened so far. With a last round fixed in advance, and with rounds that all have the same mean and do not depend on the past, the average total is this mean times the average number of rounds. So a choice of when to stop changes how long one plays, and never what a round is worth on average.
   - *Opening:* A gambler who leaves after the first win hopes to end ahead. Here is the same trick with children. In a country each child is a girl or a boy with the same chance, whatever came before. Each couple has children until the first girl, but at most ten. So no family has more than one girl, and some have nine boys. Are there more boys than girls on average?
   - *Afterwards the reader can* decide whether a rule for stopping uses the future
   - *Afterwards the reader can* calculate the average total of a game that is stopped at random, and the chance of reaching a goal before losing everything
   - *Afterwards the reader can* explain why the average share in a family differs from the share in the country
   - *Needs* [Why may expectations always be added?](#independence): A sum over the rounds, with a variable that says whether the round is played.
   - *Needs* [Is it enough to look at pairs?](#independence): What is decided by the first rounds is independent of the next one, if the rounds are independent.
   - *Needs* [Whose average is it?](#chance-means): An average over families and an average over children use different weights.
   - *Helped by* [Can infinitely many fair bets make an unfair game?](#chance-means): The player who doubles the stake and has no last round. The page recalls the result in a line.
   - *Leads to* [What is a martingale?](#fair-games): The rounds may depend on the past, as long as each is fair, given the past. This is a martingale, and the same proof works. What is left when there is no last round?
   - *Leads to* [What does it look like backwards?](#chains): In a fair game the chance of reaching the goal $N$ from $a$ coins, for $0<a<N$, is the mean of the chances from $a-1$ and from $a+1$. A function with this property is called harmonic, and its values at the two ends determine it. On a network of wires the voltage has the same property at each point that is not joined to the battery, with a weighted mean.
   - *For the writer:* The wrong turn is that the families with nine boys and one girl must tip the balance. It breaks when the reader counts by rounds in place of families: in the row of all first children there are as many girls as boys on average, and also in the row of all second children, and so on. This is the whole proof, and the picture is the table with a row for each round and a column for each family, in which a family leaves the table when it stops. Then the reader finds what was used: whether round $t$ is played is decided before round $t$. Of prob.finite.martingale take only the stopping time first, and name the martingale at the end, when the proof has been seen to need less than independence. The ruin takes three lines for a fair game. Stop after $n$ rounds at the latest. By the theorem of the page with $\mu=0$ the average fortune stays $a$. The chance that the game lasts longer than $n$ rounds tends to zero, by part (a) of prob.finite.ruin, and the fortune never exceeds $N$. So in the limit $N$ times the chance of reaching $N$ is $a$. Quote part (a) and the unfair case. State prob.finite.optional-stopping after this as the general theorem, and fold its proof, which is the same sum over rounds. The page says plainly that the share of boys in a family is less than a third on average, and why this is no contradiction. The numbers of the model are not data about real families. Close with x.prob.independence.before-the-six, where one rule stops with the six and another just before it.

<a id="averages-settle"></a>

### When do averages settle down?

1. **What does a variance promise?** 3 atoms.
   - *Needs, traced:* [Why may expectations always be added?](#independence) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [What is length for a complicated set?](analysis.md#measure)
2. **Why does the average of coins converge?** 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [What if one cuts the values and not the domain?](analysis.md#limit-integral)
3. **Which events of the far future are certain?** 2 atoms.
   - *Needs, traced:* [How few sets decide a measure?](analysis.md#measure)
Repeat an experiment independently, always with the same chances, and draw the average after each repetition. All possible histories form a fan of paths. If a single result has a finite mean, counted without sign, almost every path finally stays as close to the mean as one likes. If it has none, almost every path of averages is unbounded. The typical size of the total error does not shrink. For a fair coin it grows like the square root of the number of repetitions, and only the division makes it small.

*What belongs here.* A reading belongs if it asks what happens to an average, or to an event about all repetitions, when their number grows without end. How the error is distributed around the mean belongs to the bell curve, how unlikely a large error is belongs to rare events, and what a single variable or finitely many independent ones do comes before.

1. **What does a variance promise?** 2 atoms.
   - *Answer:* That little weight lies far from the mean. The weight at a distance of at least $a$ is at most the variance divided by $a^2$. If one averages $n$ variables with the same variance that are independent in pairs, the variance is divided by $n$. So for each width that is allowed around the mean, the weight outside tends to zero. For the two sides together it promises no more.
   - *Opening:* A fair coin shows exactly $50$ heads in $100$ tosses with a chance of about $8\%$. It shows exactly $5000$ heads in $10\,000$ tosses with a chance of only $0.8\%$. So perfect balance becomes rarer and rarer. In which sense does the share of heads settle at one half, then?
   - *Afterwards the reader can* bound the chance of a large error from a mean or from a variance
   - *Afterwards the reader can* find how many repetitions make an error of a given size unlikely enough
   - *Afterwards the reader can* show with an example that the bound is nearly reached, and with another one that it can be far too large
   - *Afterwards the reader can* prove that a count is probably not zero, from its mean and its variance
   - *Needs* [Why may expectations always be added?](#independence): Expectations of sums, and variances of sums of variables that are independent in pairs.
   - *Needs* [Is it enough to look at pairs?](#independence): The many parities of a few tosses, which are independent in pairs. They are the example in which the bound is nearly reached.
   - *Leads to* [Can polynomials imitate every function?](analysis.md#function-limits): Toss a coin with the chance $x$ for heads $n$ times. The mean value of a continuous function at the share of heads is a polynomial in $x$, and the variance is at most $\frac1{4n}$ for every $x$ at once. Together with the uniform continuity of the function this proves the theorem of Weierstrass, by [[ana.integral.weierstrass.proof-by-coin-tosses]].
   - *Leads to* [Does luck even out?](#averages-settle): The error of the share becomes small. What becomes of the difference between the numbers of heads and tails?
   - *For the writer:* The wrong turn is that to settle means to hit one half exactly. It breaks at the two numbers of the opening. A width has to be allowed, and then the reader can ask how much weight lies outside. The proof that teaches most is the first line of prob.finite.markov-chebyshev.proof, where the weight at the values $X\ge a$ is compared with the mean of a variable $X\ge0$. Chebyshev's inequality is this line for the square of the distance. The atom states the law of averages for independent variables. For pairs take the inequality together with prob.finite.expectation (c). The picture is the fan of the shares of heads for many paths, cut at three times, with the weight in each cut drawn beside it. It gathers in a strip around one half. The first inequality of the theorem on second moments is the case where the distance is the mean itself. The second one needs the inequality of Cauchy and Schwarz and says something also when the variance is large. Fold it. Recall in a line what a variance is, and say for whom the bound is good: for the parities at the end, and not for independent tosses. Say that the variables live on finitely many outcomes here. The page on endless repetitions repeats the one line with integrals. Close with x.prob.averages.few-coins, where a single outcome carries nearly the whole variance.
2. **Does luck even out?** 1 atoms.
   - *Answer:* The share does, and the lead typically does not. After $n$ fair tosses the numbers of heads and tails differ typically by about the square root of $n$. After ten heads in a row the average lead stays ten, however long one goes on. The share of heads comes close to one half because the lead typically grows only like $\sqrt n$ and is divided by $n$.
   - *Opening:* A fair coin has shown heads ten times in a row. Its later tosses do not depend on this. After a thousand more tosses the share of heads is very probably close to one half. So are the later tosses likely to bring more tails than heads, to make up for the ten? And is the lead of heads after these tosses, counted without sign, probably smaller than ten, or larger?
   - *Afterwards the reader can* keep apart what happens to a sum and what happens to an average
   - *Afterwards the reader can* bound the chance that the numbers of heads and tails differ by little, and the chance that they differ by much
   - *Afterwards the reader can* find the mistake in an argument that a result is overdue
   - *Needs* [What does a variance promise?](#averages-settle): Chebyshev's inequality, for the lead and for the share.
   - *Needs* [When does one observation say nothing about another?](#independence): The later tosses are independent of the first ten.
   - *Helped by* [In how many ways can one choose?](combinatorics.md#counting-means): Binomial coefficients. The page recalls that the middle one is the largest.
   - *Leads to* [How many sets are possible if none contains another?](combinatorics.md#orders-first): Let the steps have different sizes $a_1,\ldots,a_n$, each at least $1$, and choose the signs at random. A sum still lies in a given half-open interval of length $2$ with a chance of at most $2^{-n}\binom n{\lfloor n/2\rfloor}$. This is a theorem, [[comb.order.littlewood-offord]], and it is proved by a theorem on families of sets of which none contains another.
   - *Leads to* [Does it depend on the dimension?](#walks): The lead is a walk on the line with steps of length one. It moves away like $\sqrt n$, and yet it comes back to zero again and again. What happens in the plane and in space?
   - *Leads to* [Why does the average of coins converge?](#averages-settle): At each late time the share is probably close to one half. Does one path stay there?
   - *For the writer:* The wrong turn is that the share tends to one half, so the difference must tend to zero. It breaks when the reader multiplies by $n$: the share is $\frac12+\frac{D_n}{2n}$, and $D_n$ may grow as long as it grows more slowly than $n$. The proof that teaches most is part (b) of the lead, where the square of a product of fractions is seen to be small by moving the factors. Fold the case of an odd $n$. The picture is the fan of the first page before the division, the paths of $D_n$ with the two curves $\pm\sqrt n$ drawn in, outside of which about a third of the paths are at any late time, and beside it the same paths after the division. They are the same data. Say what "typically about $\sqrt n$" means: the chance to be below $\delta\sqrt n$ is at most a little more than $\delta$, and the chance to be above $C\sqrt n$ is at most $\frac1{C^2}$. Close with x.prob.averages.after-ten-heads, which answers the opening: on average the later tosses bring as many heads as tails. The lead is the number of heads minus the number of tails, and this has to be said at once. All of this is about the typical size at one time. A single path does come back to zero, as the last page shows, so do not write that a lead is never paid back. That the lead is divided by $n$ is only half of the reason: with an unfair coin the lead is divided by $n$ too, but it grows like $n$.
3. **Why does the average of coins converge?** 4 atoms.
   - *Answer:* Because the chances of a large error at the times $1,4,9,\dots$ have a finite sum, so that almost surely only finitely many of these errors happen, and because between two such times an average of bounded numbers can hardly move. It is not enough that the chance of an error tends to zero. Then errors can become rare and still never stop.
   - *Opening:* A lamp flashes in minute $n$ with the chance $\frac1n$, for $n=1,2,3,\dots$, and the minutes are independent of each other. In each late minute it is probably dark. Will it stay dark from some minute on? And a fair coin that is tossed for ever: at each late time the share of heads is probably close to one half. Will it stay close from some time on?
   - *Afterwards the reader can* say the difference between a statement about each late time and a statement about all late times together
   - *Afterwards the reader can* decide with sums of chances whether independent events happen infinitely often
   - *Afterwards the reader can* prove that averages converge almost surely by looking at a sparse sequence of times first
   - *Afterwards the reader can* give independent variables with the mean zero whose averages are probably small at each late time and almost surely do not converge
   - *Needs* [What does a variance promise?](#averages-settle): The bound for the error of an average. For the first $n$ tosses the space is finite, so the bound holds as it was proved there.
   - *Needs* [How can something happen that has the chance zero?](#chance-means): The chances of endless tosses, what "almost surely" means, and that countably many events of chance zero have the chance zero together. Also that the chance of a union is at most the sum of the chances, if from each event one takes the earlier ones away.
   - *Needs* [Is it enough to look at pairs?](#independence): Independence of whole families of events, and independence in pairs. The page adds in a line that the complements of independent events are independent.
   - *Needs* [Can one fair coin imitate every chance?](#chance-means): An event of any given chance can be made from tosses of a fair coin. So the lamp can be made from endless tosses that are split into rows, with one row for each minute.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): The sum of $\frac1n$ is infinite and the sum of $\frac1{k^2}$ is finite.
   - *Helped by* [What are the three theorems?](analysis.md#limit-integral): An expectation on a general space is an integral. The folded second proof uses that a sum of nonnegative variables may be integrated term by term.
   - *Helped by* [How close is almost everywhere to everywhere?](analysis.md#limit-integral): The theorem of Borel and Cantelli for measures. The page proves both halves for chances.
   - *Leads to* [Which digits are typical?](dynamics.md#ergodic): The binary digits of a number chosen uniformly between $0$ and $1$ are fair tosses. So for almost every number the shares of the zeros and of the ones tend to one half. By [[prob.limits.normal-numbers]] almost every number has in each base $b$ each block of $m$ digits with the share $b^{-m}$ in the limit, for all blocks and bases at once.
   - *Leads to* [Can averages refuse to settle?](#averages-settle): The coin has only two results. What if a single result can be as large as one likes?
   - *For the writer:* The lamp comes first and alone. The reader finds its law without a theorem: the chance that it is dark from minute $n>1$ to minute $m$ is $\frac{n-1}n\cdot\frac n{n+1}\cdots\frac{m-1}m=\frac{n-1}m$, and this tends to zero for $m\to\infty$. So almost surely it flashes again after every minute. With $\frac1{n^2}$ in place of $\frac1n$ it almost surely stays dark from some minute on, since the chance of any flash after minute $n$ is at most a tail of a finite sum. Then come both halves of the theorem of Borel and Cantelli. The second one replaces the collapsing product by $1-p\le e^{-p}$. The refuted claim with the intervals from $0$ to $\frac1n$ is a pause of four lines on the question where independence was used. Draw a table with a row for each history and a column for each minute, so that "infinitely often" and "from some time on" can be seen. Only now comes the coin. The wrong turn is to add up Chebyshev's bounds $\frac1{4n\varepsilon^2}$ over all $n$ and to conclude from the infinite sum that the errors go on. These are only upper bounds. The chances themselves have a finite sum, as the folded proof with fourth powers shows. And even an infinite sum of chances would decide nothing here, because errors at different times are not independent. So the proof broke and not the claim. Ask at which times the sum would be finite. The proof that teaches most is the one of prob.averages.bounded, squares first and then the gaps. Give it for the coin, and ask afterwards what was used: a common bound, equal means, independence in pairs. The answer is the theorem. A step that slips away easily is the passage from one $\varepsilon$ to all of them, through $1,\frac12,\frac13,\dots$ and countably many events of chance zero. The picture shows whole paths in a funnel with gates at the square numbers, drawn with equal distances in $\sqrt n$ and up to at least $400$, since after the gate at $k^2$ the share of heads can still move by about $\frac1k$. The counterexample is the lamp again: at the time $2^k$, with the chance $\frac1k$, one wins or loses $2^k$. That independent variables with given laws exist is quoted from prob.averages.many-from-one with its one idea, the rows. Quote only the first paragraph of ana.measure.strong-law with its folded proof, because the second paragraph gives away the next page. The proof bounds the mean of the fourth power, and Markov's inequality then bounds the chance of an error. Close with x.prob.averages.no-bound, where the gaps have to be filled in another way. x.ana.measure.digits is a second problem, and for it prob.averages.bounded is enough.
4. **Can averages refuse to settle?** 2 atoms.
   - *Answer:* Yes. If a single result has no finite mean, counted without sign, then in independent repetitions one result after another is so large that it disturbs the average alone, and almost surely the averages are unbounded. If the mean is finite in this sense, the averages converge to it almost surely. So for independent repetitions of one experiment the mean decides everything, and a variance is not needed.
   - *Opening:* You had to wait for the bus, and now you ask friends, one after the other, until one had to wait longer. All waiting times are independent, follow the same law, and never agree exactly. The chance that you have to ask at least $n$ friends is $\frac1n$. Play this again every evening, independently, and write down the average number of friends that you had to ask. For every $n$ the chance is more than $9\%$ that on at least one of the first $n$ evenings you had to ask at least $10n$ friends. That evening alone lifts the average to ten or more. Will the average settle if you go on long enough?
   - *Afterwards the reader can* decide from the law of one result whether the averages of independent repetitions converge
   - *Afterwards the reader can* show that a single result can disturb an average infinitely often
   - *Afterwards the reader can* prove statements about variables without a bound by cutting them off
   - *Afterwards the reader can* explain why the convergence of all shares does not give the convergence of the average
   - *Needs* [Why does the average of coins converge?](#averages-settle): Averages of bounded variables, and both halves of the theorem of Borel and Cantelli, which are proved there.
   - *Needs* [Can infinitely many fair bets make an unfair game?](#chance-means): The mean of a waiting time as a sum of chances, and the law of the opening, which has an infinite mean.
   - *Helped by* [What are the three theorems?](analysis.md#limit-integral): The expectation of a sum of infinitely many nonnegative variables is the sum of the expectations.
   - *Leads to* [Which digits are typical?](dynamics.md#ergodic): The digits of the continued fraction of almost every number behave alike. The share of each digit settles, and the averages of the digits tend to infinity, by [[ana.ergodic.digits]]. Those digits are not independent, so another theorem gives the averages of bounded functions there. The cut at a height that grows afterwards is the same as in [[x.prob.averages.shares-settle]].
   - *Leads to* [What is a martingale?](#fair-games): The strong law has a second proof, in which one looks at the averages backwards in time. Then they form a fair game that is read backwards, and such a game always converges, by [[prob.martingales.reverse]].
   - *For the writer:* The wrong turn is to give each result a sign by a toss of a coin and to hope that symmetry makes the averages settle at zero. It breaks at a single result. If the averages converged, the last result divided by $n$ would tend to zero, since it is the difference of two sums. But infinitely often it is larger than $1$ in size. This shows that the averages do not converge. The same step with $Kn$ in place of $n$, for every $K$, shows that they are unbounded. That is the proof of prob.averages.no-mean, and the one that teaches most. For the $9\%$ calculate $1-(1-\frac1{10n})^n$, which is larger than $1-e^{-1/10}>0.095$ for every $n\ge1$. An infinite sum of chances $1+\frac12+\frac13+\cdots$ is not yet a proof that the average grows without bound, and the page should say what is missing. The picture is a fan whose paths jump up again and again, and sink back slowly after each jump. Large jumps never stop. For the strong law show the cut of the variables at the height $i$ and quote the rest, or fold it. State that the results are independent and have the same law. Without the same law the mean alone is not enough, as the refuted claim of the page before shows. Without independence neither: let all results be copies of the first one. Close with x.prob.averages.shares-settle, where the law of the opening makes every share settle and the average grow without bound.
5. **Which events of the far future are certain?** 3 atoms.
   - *Answer:* In a sequence of independent experiments every event that does not change if finitely many of them are changed has the chance zero or one. So the far future holds no even chances. The theorem does not say which of the two it is. For this one needs another argument, often a symmetry or a sum of chances.
   - *Opening:* Toss a fair coin for each of the numbers $1,\frac12,\frac13,\frac14,\dots$ to choose its sign, and add them up: $\pm1\pm\frac12\pm\frac13\pm\cdots$. With all signs plus the sum is infinite, and with alternating signs the series converges. Somebody says: "It converges with the chance one half, that is only fair." Can this be?
   - *Afterwards the reader can* decide whether an event depends on the beginning, on the far future only, or on the beginning as well as on the far future
   - *Afterwards the reader can* prove that an event has the chance zero or one, and find out which with a second argument
   - *Afterwards the reader can* show that a series with random signs converges almost surely if the squares have a finite sum
   - *Afterwards the reader can* show that in endless fair tossing the lead changes infinitely often
   - *Needs* [Why does the average of coins converge?](#averages-settle): The theorem of Borel and Cantelli, and independence on a general probability space.
   - *Needs* [Does luck even out?](#averages-settle): The lead of heads over tails.
   - *Needs* [How can something happen that has the chance zero?](#chance-means): The events of endless tossing, that the chances are the only ones that no turning over of a single toss changes, and that every finite word almost surely occurs, [[x.prob.chance.every-word]].
   - *Helped by* [How close is almost everywhere to everywhere?](analysis.md#limit-integral): Statements that hold almost everywhere.
   - *Helped by* [What does a power series do at its border?](analysis.md#series): The radius of convergence of a power series, for the closing problem. It is best taken as the supremum of the numbers $r\ge0$ for which the terms $|X_n|r^n$ are bounded. Then one sees that the first terms do not matter.
   - *Leads to* [What does a power series do at its border?](analysis.md#series): Take independent coefficients for a power series. Its radius of convergence does not depend on the first coefficients, so almost surely it is one fixed number, although the series is random.
   - *Leads to* [When must it converge?](#fair-games): The series with random signs is a game with fair bets whose squares have a finite sum. Its convergence is a case of a theorem about such games. That the bets shrink is not enough: with $\frac1{\sqrt n}$ in place of $\frac1n$ the series almost surely does not converge, which the library does not prove yet.
   - *For the writer:* That an average converges is an event of the far future too, so its chance is zero or one. With this sentence the page joins the two before it. The wrong turn is that every event about infinitely many tosses belongs to the far future. It breaks at the event that the sum of the series is positive. This makes sense only after the convergence is proved, so it comes late on the page. If all signs are turned over, the sum changes its sign, so the sum is positive and negative with the same chance. This chance is not zero, because the sum is not almost surely zero: the first sign alone changes it by $2$. A finer trap is the event that heads and tails are level infinitely often. It is almost certain, but it is no event of the far future, since another first toss turns HTHT... into a path that is never level again. So its proof goes through two events that are, that the lead has no upper bound and that it has no lower bound. The proof that teaches most is the one of the theorem, where an event is independent of itself, so that its chance $p$ satisfies $p=p^2$. The reader has met this equation with the die that has a prime number of sides. The picture is the fan with its beginning cut off. An event of the far future does not notice the cut. Quote [[ana.measure.generator]] for the step from beginnings to all events. Close with x.prob.limits.radius. The first ability needs a bridge that no atom gives: if an event does not change when the first $n$ tosses are changed, put fixed results in their place, and it is described by the later tosses alone. The opening is answered in two steps, and the page says so at its end. The theorem excludes one half, and the finite sum of the squares decides that the chance is one. For the random signs show the first step, where one stops at the first large sum, and fold the second. The proof about the lead also uses that the tosses are independent.

<a id="bell"></a>

### Why does the bell curve appear?

1. **What does convergence of laws mean?** 3 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral)
2. **How many proofs has the central limit theorem?** 4 atoms.
   - *Needs, traced:* [What does convergence of laws mean?](#bell) · [What are the three theorems?](analysis.md#limit-integral)
3. **How large is the error, and when does it fail?** 4 atoms.
   - *Needs, traced:* [How many proofs has the central limit theorem?](#bell) · [What does convergence of laws mean?](#bell) · [What are the three theorems?](analysis.md#limit-integral)

<a id="rare"></a>

### How rare is a rare event?

1. **How fast do the chances of a coin decay?** 6 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral)
2. **What does a rare event look like?** 4 atoms.
   - *Needs, traced:* [How is uncertainty measured?](#entropy) · [What is a typical message?](#entropy)
3. **How does the rate move through a map?** 3 atoms.
   - *Needs, traced:* [What does the sign of a slope say?](analysis.md#derivative-first) · [How fast do the chances of a coin decay?](#rare)

## Processes

Chance in time.

<a id="walks"></a>

### Does a random walk return?

Mark each moment at which the walker is home. At every mark the walk begins again, so either there are almost surely infinitely many marks, or their number is finite and its mean is one divided by the chance that a mark is the last. This mean is also the sum of the chances to be home at the single times. On the line and in the square grid the sum is infinite, and the walker surely comes back. In space it is finite. Closing streets cannot make a certain return uncertain. The number of streets at home times the chance never to come back is a limit of least values of sums of squares, and closing streets only takes terms away.

*What belongs here.* A reading belongs if it asks when a walk is back at its start: for the first time, for the last time, how often, or in which places at all. How a walk on finitely many places forgets its start belongs to chains, what can be gained by stopping it belongs to fair games, and what it looks like from far away belongs to Brownian motion.

1. **Does the walker on the line come home?** 3 atoms.
   - *Answer:* Yes, almost surely, and so again and again. The chance of still waiting after $2n$ steps equals the chance of being home after $2n$ steps, and this is about $\frac1{\sqrt{\pi n}}$. It tends to zero, but so slowly that the mean waiting time is infinite.
   - *Opening:* Heads is a step to the right and tails a step to the left, and the walker is home when heads and tails are level. Toss a fair coin twenty times. The chance that heads and tails are level at the end is $17.6\%$. The chance that they have not been level even once since the start is also $17.6\%$, and not only roughly: both are $184756$ out of $1048576$. One number speaks of a walker who is at home, the other of a walker who has not been home since the start. Is this an accident? If it is not, then it becomes as rare not to have come home yet as it is to be home, and the question of the title is nearly answered.
   - *Afterwards the reader can* calculate the chance that a fair game is level for the first time at a given moment
   - *Afterwards the reader can* count the paths that avoid a line by reflecting those that meet it
   - *Afterwards the reader can* keep apart what happens almost surely and what happens after a finite time on average
   - *Needs* [Does luck even out?](#averages-settle): The lead of heads over tails, and that it is typically of the size $\sqrt n$.
   - *Needs* [Can infinitely many fair bets make an unfair game?](#chance-means): The mean of a waiting time as the sum of the chances of waiting longer, and that it can be infinite.
   - *Needs* [In how many ways can one choose?](combinatorics.md#counting-means): Binomial coefficients, which count the paths with a given end.
   - *Helped by* [How often is the winner ahead all the time?](combinatorics.md#count-first): The paths that never go below zero, counted by turning a circle. Here they are counted by a reflection.
   - *Helped by* [Which events of the far future are certain?](#averages-settle): A proof without counting that the lead comes back to zero again and again. It does not tell how long this takes.
   - *Helped by* [How is a sum compared with an integral?](analysis.md#riemann-integral): The product of Wallis, from which the $\pi$ comes.
   - *Leads to* [Why does almost every point come back, although nobody has told us the rule?](dynamics.md#return): If a map keeps a finite total weight unchanged, almost every point of a set comes back to it, by [[ana.measure.recurrence]]. On all whole numbers a walk has no finite weight that it keeps, so that theorem says nothing here. The two results are only alike. The walker returns for another reason.
   - *Leads to* [How often does the walker come home?](#walks): The walker comes home once, almost surely. Does this go on for ever, and what if the coin is a little unfair?
   - *Leads to* [When is a long game level for the last time?](#walks): The first mark is known now. Where is the last one before a deadline?
   - *For the writer:* The wrong turn comes from the page on luck: the lead grows like $\sqrt n$, so one day the walker is gone for good. It breaks at the word "so". To be typically far off at each late time says nothing about all late times together. A second wrong turn waits after the theorem: a return is certain, so the mean waiting time is some number. Stop the game after $100$ tosses at the latest, and its mean length is $15.9$. With $10\,000$ it is $159.6$. The formula $4Na_N$ shows that it never settles. The proof that teaches most is the one of prob.finite.no-return. Tell it for four steps, where $6$ of the $16$ paths end at home and $6$ others never come home, and then in general: reflect the part before the first visit to zero, and watch the sum over all ends collapse to a single binomial coefficient. The picture shows these $16$ paths in groups, with one reflected path. Of prob.walks.at-home show the quotient and the sum in part (c), and quote the constant from Wallis. For the certain return the bound $a_n\le\frac1{\sqrt{2n+1}}$ from the page on luck is enough. Say in a line what a return is, that the walk is at zero again at some later time, and what certain means here: it has the chance one. The game with heads only is never level again, and it has the chance zero. Close with the question how a wait can be over almost surely and still last for ever on average, answered with the table of the mean lengths.
2. **How often does the walker come home?** 3 atoms.
   - *Answer:* At each return the walk begins afresh. So at least $k$ returns have the chance $F^k$, where $F$ is the chance of one. If $F=1$, there is almost surely no last visit. If $F<1$, there is one, and the mean number of visits, with the start included, is $\frac1{1-F}$. The same number is the sum of the chances to be home at the single times. So a return is certain exactly if this sum is infinite.
   - *Opening:* Bend a coin a little, so that it shows heads with the chance $51\%$. In the long run the lead of heads almost surely grows beyond every bound, so heads and tails are level for a last time. How often are they level in all? On average fifty times, with the start included. For $60\%$ it is five times, and for the fair coin there is almost surely no last time. Where do these simple numbers come from, and what makes the fair coin different?
   - *Afterwards the reader can* pass from the chances to be home at single times to the chance of a return, and back
   - *Afterwards the reader can* calculate how often an unfair game is level on average, and the chance that a walker in a tree comes home
   - *Afterwards the reader can* say why an infinite sum of chances alone does not show that something happens infinitely often
   - *Needs* [Does the walker on the line come home?](#walks): The chances of the first return, and that a fair walk surely returns.
   - *Needs* [When may a gambler stop?](#independence): The gambler's ruin, the chance to reach one height before another. That page proves it for a fair game and quotes the unfair case, so this page proves the unfair case by looking one step ahead.
   - *Needs* [Why does the average of coins converge?](#averages-settle): The theorem of Borel and Cantelli. It gives the wrong turn of this page, since its second half needs independent events and visits home are not independent.
   - *Needs* [When does one observation say nothing about another?](#independence): The steps after a return are independent of the steps before it, so the walk begins afresh there.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): The geometric series, and sums that are infinite.
   - *Helped by* [What are the three theorems?](analysis.md#limit-integral): The mean of an infinite sum of nonnegative variables is the sum of the means.
   - *Leads to* [What happens to objects when their series are multiplied?](combinatorics.md#series-memory): Cutting at the first return gives $u_n=f_1u_{n-1}+\cdots+f_nu_0$. For the power series $u(x)=\sum u_nx^n$ and $f(x)=\sum f_nx^n$ this is the equation $u=1+fu$, by the rule for products. This page goes the other way: it finds $\sum\binom{2n}nx^n=\frac1{\sqrt{1-4x}}$ for $0\le x<\frac14$ by counting visits.
   - *Leads to* [What does a random walk know about amenability?](groups.md#amenable): The tree with four streets at each corner is the picture of a free group with two generators. There the chances to be home shrink exponentially, by [[x.grp.amenable.return]]. For steps chosen with equal chances from a finite generating set that contains the inverse of each of its elements, this separates the groups without an invariant mean from those with one, by [[grp.amenable.kesten]]. A finite sum of the chances is a weaker property.
   - *Leads to* [Does it depend on the dimension?](#walks): The question of a return is now a question about a sum. What does the sum say in the plane and in space?
   - *For the writer:* The wrong turn: the chances to be home have an infinite sum, so by Borel and Cantelli the walker is home infinitely often. The conclusion is right and the reason is not. The second half of that theorem needs independent events, and to be home after two steps and after four steps are not independent. The reader has a counterexample at hand. Let $N$ be the first head in tossing a fair coin and $X=2^N$. The events $X>1$, $X>2$, $X>3$, ... have an infinite sum of chances, and still only finitely many of them happen. What repairs the argument is the new beginning at each return. The proof that teaches most is step 3 of prob.walks.visits.proof, where one number is counted by times and by visits. The picture is a time line with marks and arcs between them: a row that never ends for a fair coin, and for the bent coin a row whose last arc is open. State the theorem for whole-number vectors and say in a line that it holds in every countable group, since the page only uses that steps can be multiplied and that the steps up to a return have the product $e$. Then give the bent coin. The chance of a return is $2\min(p,q)$, and so $\frac1{1-F}=\frac1{|p-q|}$ explains the opening. The walk in a tree follows in a line, since only the distance matters: with three streets at each corner the walker comes home with the chance $\frac12$. The ruin with an unfair coin takes three lines, since $h(x+1)-h(x)=\frac qp(h(x)-h(x-1))$ for the chance $h(x)$ to reach the goal. Name here that the chances of growing events tend to the chance of their union, which the page on closed streets uses again. The count by times and by visits can be done up to a time $N$ with finite sums, if the reader does not know the theorem on infinite sums. Fold part (c) of prob.walks.tilted if the page grows long, and keep the tree, which the page on closed streets needs. Close with x.prob.walks.one-visit: between two visits home a fair walker visits the height one million on average exactly once, and every other height too.
3. **Does it depend on the dimension?** 2 atoms.
   - *Answer:* Yes. For a walk to one of the neighbours in a grid a return is certain on the line and in the plane, and not in space. The chance to be home after $2n$ steps is of the size $n^{-1/2}$ on the line, of the size $n^{-1}$ in the plane, and at most of the size $n^{-3/2}$ in space. Only the last of these has a finite sum. On the line and in the plane one sees this with coins that are tossed at the same moments. Three coins show the same change, but they are another walk in space, and the walk to the six neighbours needs an estimate of its own.
   - *Opening:* Three friends toss a fair coin each, all at the same moments, for ever. Each of the three coins is level infinitely often. Any two of them are level at the same moment infinitely often too. And all three together? After the start this happens on average less than once, and almost surely there is a last time. Three coins are a walker in space who moves along all three axes at once. How can the third dimension change everything?
   - *Afterwards the reader can* decide from the size of the chances to be home whether a walk surely returns
   - *Afterwards the reader can* recognise a walk that consists of independent walks on the line
   - *Afterwards the reader can* bound the chance of a return with a few terms and an integral
   - *Needs* [How often does the walker come home?](#walks): A return is certain exactly if the chances to be home at the single times have an infinite sum.
   - *Needs* [Does the walker on the line come home?](#walks): The chance $a_n$ that one coin is level after $2n$ tosses, and its size.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): The sums of $\frac1{\sqrt n}$ and of $\frac1n$ are infinite, and the sum of $n^{-3/2}$ is finite.
   - *Helped by* [How is a sum compared with an integral?](analysis.md#riemann-integral): Stirling's formula, for the last step in space, which the page folds.
   - *Leads to* [What does it know about harmonic functions?](#brownian): Brownian motion has its border between the plane and space too. In the plane it comes back to every disc and to no single point given in advance, and in space it goes to infinity, by [[prob.brownian.recurrence]]. The proof there uses a harmonic function and not the chances to be home at the single times, so the two results are alike and neither is used for the other.
   - *Leads to* [Can one lose a walker by closing streets?](#walks): What is it about the plane that makes a return certain? Must one know all chances again if a few streets are closed?
   - *For the writer:* The wrong turn: each coordinate comes back to zero infinitely often, so sometimes all of them do so together. This breaks exactly between two and three. Infinitely many zeros in each of three rows need not meet. The chances are multiplied, and $a_n^2\ge\frac1{4n}$ has an infinite sum, while $a_n^3\le(2n+1)^{-3/2}$ has a finite one. The coins come first, since there the chance is a product. Then the walk to one of the four neighbours in the plane: turned by $45^\circ$ it is two coins, and this is the proof that teaches most, because it counts nothing. In space the trick is lost, since there are six directions and not eight. Show the formula of prob.finite.polya.proof, step 4, as $a_n$ times a sum of squares, and fold the estimate with Stirling's formula. Part (a) of that atom is the theorem of the page before. The picture has the grid with its diagonals, and below it three rows of marks, the zeros of three coins, with the common marks joined. The exact number of the opening is about $0.39$, a numerical sum, and the page proves less than $\frac58$. A certain return can be invisible: in the plane the mean number of visits within a million steps is about $5.2$, the start included. Say in the margin that a drunk man finds his way home and a drunk bird may not. Close with x.prob.walks.two-walkers: two independent walkers in the plane meet again and again, on the line three do so all together, and four do not.
4. **Can one lose a walker by closing streets?** 3 atoms.
   - *Answer:* Not in the plane. If a return is certain on a network, it is certain on every connected part that contains home and at least one street. The chance of a return alone may rise or fall when streets are closed. But the number of streets at home times the chance never to come back cannot become larger. For a border at some distance from home, take the chance to reach the border before coming home in place of the chance never to come back. Then the product is the least value of a sum of squares over the streets, and closing streets only takes terms away. After that the border is moved farther and farther out.
   - *Opening:* An endless city has streets like squared paper. A mayor who wants to lose a walker closes streets, as many as he likes, infinitely many too, by any plan, but all of them before the walker sets out and never all four at home. He may build long corridors and mazes that open outwards. The walker chooses at each corner among the open streets with equal chances. Can the mayor arrange it so that the walker perhaps never comes home?
   - *Afterwards the reader can* show that a return is certain on a network by giving functions of small energy
   - *Afterwards the reader can* compare two networks although no chance on them can be calculated
   - *Afterwards the reader can* say what an upper bound for the energy cannot show
   - *Needs* [How often does the walker come home?](#walks): The chance of a return, and the walk in a tree.
   - *Needs* [Does it depend on the dimension?](#walks): In space a return is not certain, which bounds of the kind used here cannot show.
   - *Needs* [Does the walker on the line come home?](#walks): What it means that a return has the chance one.
   - *Helped by* [What does it look like backwards?](#chains): Functions that are the mean of their values at the neighbours are treated there. The page proves what it needs of them: the chance to be home before the border is such a function, and the walker almost surely reaches home or the border.
   - *Helped by* [When can one get from every point to every other?](combinatorics.md#graph-means): Connected graphs and the distance in a graph. The page says in the margin what they are.
   - *Leads to* [What does electricity know about spanning trees?](combinatorics.md#spectra): Regard each street as a wire of resistance one. The function of this page is the voltage. If the border is a single vertex $b$, the least energy is one divided by the resistance between $a$ and $b$, by [[comb.spectra.rayleigh]], and closing streets never lowers the resistance, as long as the network stays connected. So a walker and a current solve the same problem, and this is a theorem.
   - *Leads to* [What is a chain?](#chains): On a finite network a return is always certain. There the question is how long it takes, and what is left of the start after a long time.
   - *For the writer:* The first thought is to close the streets that lead home. Try it by hand with a border at the distance $2$, and let $e$ be the chance to reach the border before coming home. With all streets open $e=\frac34$. Close the three outer streets at one neighbour of home, and $e=\frac9{16}$. Close the street from home to it as well, and $e=\frac34$ again. So closing streets moves the chance in both directions, and nothing can be read from it. Multiply by the number of streets at home: $3$, $\frac94$, $\frac94$. This product did not grow. The refuted claim shows the same without a border. In the tree with three streets at each corner the chance of a return is $\frac12$, with one more blind alley at home it is $\frac58$, and the product is $\frac32$ both times. A new street that does not end at home can only lower the chance of a return, and this is the theorem. Two facts have to be proved here, since no earlier page has them. Let $h(x)$ be the chance to be home before the border. Looking one step ahead, $h(x)$ is the mean of its values at the neighbours. And the walker almost surely reaches home or the border: from each of the finitely many corners inside this happens within $L$ steps with a chance of at least some $\varepsilon>0$, so it fails $k$ times in a row with a chance of at most $(1-\varepsilon)^k$. The proof that teaches most is step 2 of prob.walks.escape.proof, where the mixed term vanishes. Say its lesson aloud: chances on two networks cannot be compared directly, but least values can, because every function on the large network is also one on the small one. Then push the border away. The least values fall towards the number of streets at home times the chance never to come back. For the endless city this is a greatest lower bound and in general no least value. Now one function of small energy decides the plane, and here is the second wrong turn: let it fall evenly to zero at the distance $N$. Between the distances $n-1$ and $n$ there are $8n-4$ streets, together $4N^2$ up to $N$, so the energy is $4$ for every $N$, and nothing is gained. Let it fall slowly where many streets lead on, by amounts proportional to $\frac1{8n-4}$. Then the energy tends to zero. This proves once more, without any count of paths, that a return is certain in the plane. It also shows how slow this is: the bound for the chance to get away first reaches $\frac14$ at the distance $419$. In space the same bound never falls below $0.69$. This proves nothing, since it is a bound from above, and the page on the dimension is needed. A mayor who may react while the walker walks can lose him easily, and this belongs in the margin. Fold the walk that reaches the border, the limit and the count of the streets, if the page grows long. The picture is a maze cut out of squared paper within the distance $10$, coloured by $h$, with its product beside that of the open city, and small drawings of the three cities with a border at the distance $2$. Close with x.prob.walks.blind-alleys. Its part (a) is a drill. In (b) the test fails, and a better function still decides.
5. **When is a long game level for the last time?** 2 atoms.
   - *Answer:* Most probably near its beginning or near its end, and least probably in the middle. The chance that the last tie of $2n$ tosses comes after $2k$ of them is the product of two chances from the first page, one for the part before the tie and one for the part after it. For long games the share of the time until the last tie follows a fixed law, the arcsine law.
   - *Opening:* Two equal players toss a fair coin every second for a year, and each toss gives one of them a point. How likely is it that after the middle of the year they are never level again, so that one of them leads through the whole second half? Most people guess a tiny number. The chance is one half, up to a few parts in a hundred million.
   - *Afterwards the reader can* find the law of the last tie in a fair game of any length
   - *Afterwards the reader can* say why a long lead alone is no good evidence of skill
   - *Afterwards the reader can* find identities for binomial coefficients from chances whose sum is one
   - *Needs* [Does the walker on the line come home?](#walks): The chance of not coming back within an even number of steps equals the chance of being home then.
   - *Needs* [When does one observation say nothing about another?](#independence): The later tosses are independent of the earlier ones, so chances are multiplied.
   - *Helped by* [Why are area and slope inverse to each other?](analysis.md#riemann-integral): An area lies between lower and upper sums, and an antiderivative gives its value. For the limit of long games a sum is read as such an area.
   - *Helped by* [Two players end level. How long was one of them behind?](combinatorics.md#count-first): The same question for games that must end level. There all possible times behind are equally likely.
   - *Leads to* [Two players end level. How long was one of them behind?](combinatorics.md#count-first): If the game has to end level, all $n+1$ possible times behind are equally likely. If it may end anywhere, the extremes are the most probable ones. This page ends with the second law. One condition on the end changes the whole law.
   - *Leads to* [What happens when it starts again?](#brownian): The last zero of Brownian motion before the time $1$ has exactly the limit law of this page, by [[prob.brownian.arcsine]]. There the arcsine is an angle in the plane, and no sum occurs. Nothing on this page proves that the two laws must agree.
   - *For the writer:* The wrong turn: the players are level again and again for ever, so the last tie before the end must be a recent one. It breaks at four tosses, where the last tie comes after $0$, $2$, $4$ tosses in $6$, $4$, $6$ of the $16$ games. "Again and again" is a statement without a deadline, and the first page has shown that a single wait can be longer than any deadline. The proof that teaches most is the first one: one cut, two factors, and both are known. The opening follows from the symmetry $p_k=p_{n-k}$ alone. The exact chance is a little more than one half, by half the chance of a last tie exactly in the middle, about $2\cdot10^{-8}$ for a year of seconds. The picture is a bath with high ends: eleven bars for twenty tosses, from $0.176$ over $0.061$ in the middle back to $0.176$, with the limit density $\frac1{\pi\sqrt{t(1-t)}}$ drawn as an outline, and above it a few long paths with their last zero marked. Say that in about one year out of ten the last tie comes in the first nine days, since $\frac2\pi\arcsin\sqrt{9/365}\approx0.100$. The limit theorem may be folded after its first step, but tell its trick, that the two ends of the bath have the same weight, so that one need not look into them. Close with x.prob.walks.time-ahead, where the time ahead has the same law as the last tie, and with its last part: in ten tosses at least eight belong to one player with a chance of $76.6\%$.

<a id="chains"></a>

### When does a random walk forget where it began?

1. **What is a chain?** 7 atoms.
2. **What does it look like backwards?** 4 atoms.
   - *Needs, traced:* [What is a chain?](#chains) · [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
3. **How long does it take?** 7 atoms.
   - *Needs, traced:* [What does it look like backwards?](#chains)
4. **How can one sample from what one cannot count?** 6 atoms.
   - *Needs, traced:* [How long does it take?](#chains) · [What does it look like backwards?](#chains)

<a id="fair-games"></a>

### Can a fair game be beaten?

1. **What is a martingale?** 4 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [May one integrate in either order?](analysis.md#limit-integral)
2. **When must it converge?** 4 atoms.
   - *Needs, traced:* [What is a martingale?](#fair-games) · [What if one cuts the values and not the domain?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
3. **When does a family die out?** 3 atoms.
   - *Needs, traced:* [When must it converge?](#fair-games)

<a id="brownian"></a>

### What does a random walk look like from far away?

1. **Does such a motion exist?** 5 atoms.
   - *Needs, traced:* [How close is almost everywhere to everywhere?](analysis.md#limit-integral)
2. **What happens when it starts again?** 6 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian) · [What are the three theorems?](analysis.md#limit-integral)
3. **What does it know about harmonic functions?** 3 atoms.
   - *Needs, traced:* [What happens when it starts again?](#brownian) · [What does the boundary know about the inside?](analysis.md#heat-wave) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
4. **What is an integral along it?** 3 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian) · [What is a martingale?](#fair-games) · [What fills the gaps between functions?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
5. **Why do all walks have the same limit?** 0 atoms.
   - *Missing, statement:* Donsker's theorem: rescaled random walks converge to Brownian motion. The question of the inquiry is this theorem.

<a id="jumps"></a>

### What if chance waits before it acts?

1. **What are independent increments?** 4 atoms.
   - *Needs, traced:* [Can averages refuse to settle?](#averages-settle) · [How is a linear law of change solved?](linear.md#exponential) · [What are the three theorems?](analysis.md#limit-integral)
2. **How long is a queue?** *(tangent)* 1 atoms.
   - *Needs, traced:* [What are independent increments?](#jumps)

## Many small chances

Order from large numbers.

<a id="gaussian-vectors"></a>

### What is a Gaussian vector?

1. **What characterises it?** 4 atoms.
   - *Needs, traced:* [Why does the average of coins converge?](#averages-settle) · [What does convergence of laws mean?](#bell) · [Does such a motion exist?](#brownian) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [What is the square root of a positive operator?](linear.md#spectral)
2. **How are two of them compared?** 2 atoms.
   - *Needs, traced:* [What characterises it?](#gaussian-vectors) · [What are the three theorems?](analysis.md#limit-integral)
3. **What do its moments count?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does a large random matrix look like?](#concentration) · [Why does the count not depend on the cutting?](topology.md#euler) · [What characterises it?](#gaussian-vectors) · [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)

<a id="concentration"></a>

### Why is a function of many chances almost constant?

1. **How are single changes bounded?** 4 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [What is a martingale?](#fair-games) · [Why may expectations always be added?](#independence) · [May one integrate in either order?](analysis.md#limit-integral)
2. **What is special about the Gaussian case?** 6 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral)
3. **What does a large random matrix look like?** 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [How are single changes bounded?](#concentration) · [Can polynomials imitate every function?](analysis.md#function-limits) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)

<a id="thresholds"></a>

### When does a small local chance change the whole?

1. **When does a random graph hold together?** 5 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle)
2. **When does water get through?** 6 atoms.
3. **How is the critical point found?** 3 atoms.
   - *Needs, traced:* [When must it converge?](#fair-games) · [How few sets decide a measure?](analysis.md#measure)
4. **How regular is a random graph?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [How are single changes bounded?](#concentration)

<a id="spins"></a>

### Why does a small change of temperature change everything?

1. **What does a spin model describe?** 4 atoms.
   - *Needs, traced:* [What does a closed interval give?](analysis.md#continuity) · [Which triangles can be reached?](linear.md#invariant) · [How few sets decide a measure?](analysis.md#measure) · [What is length for a complicated set?](analysis.md#measure) · [Which inequalities order the spins?](#spins) · [Why is there a transition in the plane?](#spins)
2. **Why is there a transition in the plane?** 6 atoms.
   - *Needs, traced:* [Which inequalities order the spins?](#spins) · [When does water get through?](#thresholds)
3. **Which inequalities order the spins?** 3 atoms.
4. **Where are the zeros of the partition function?** *(tangent)* 2 atoms.

## Information and evidence

What data can say.

<a id="entropy"></a>

### How far can a message be squeezed?

1. **How is uncertainty measured?** 5 atoms.
2. **What is a typical message?** 5 atoms.
3. **How does entropy count?** 4 atoms.
   - *Needs, traced:* [How is uncertainty measured?](#entropy) · [What does Shannon promise?](#noisy)

<a id="noisy"></a>

### How can a message survive errors?

1. **What limits a code?** 6 atoms.
2. **What does Shannon promise?** 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [How is uncertainty measured?](#entropy) · [What limits a code?](#noisy)
3. **When is a secret perfect?** *(tangent)* 1 atoms.

<a id="statistics"></a>

### What does a sample say about the law it came from?

1. **How well can a parameter be estimated?** 5 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral) · [When does evidence count against a hypothesis?](#statistics)
2. **When does evidence count against a hypothesis?** 4 atoms.
   - *Needs, traced:* [Why does the average of coins converge?](#averages-settle) · [What if one cuts the values and not the domain?](analysis.md#limit-integral) · [What is length for a complicated set?](analysis.md#measure)
3. **What should one believe after seeing the data?** 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [What is the Gamma function?](analysis.md#continuation) · [May one integrate in either order?](analysis.md#limit-integral) · [What fills the gaps between functions?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [When does evidence count against a hypothesis?](#statistics)
4. **Can three unrelated guesses help each other?** *(tangent)* 2 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral)

<a id="learning"></a>

### When does an example teach a rule?

1. **What does a class of finite dimension allow?** 6 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [May one integrate in either order?](analysis.md#limit-integral)
2. **How are weak rules made strong?** 4 atoms.
   - *Needs, traced:* [How are single changes bounded?](#concentration) · [What does the sign of a slope say?](analysis.md#derivative-first) · [Why may expectations always be added?](#independence) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [May one integrate in either order?](analysis.md#limit-integral) · [What is $e$?](analysis.md#series)

<a id="sparse"></a>

### How few measurements determine a sparse signal?

1. **When is the sparse solution the only one?** 5 atoms.
2. **Why do random measurements work?** 4 atoms.
   - *Needs, traced:* [What does a large random matrix look like?](#concentration) · [What is special about the Gaussian case?](#concentration) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [When is the sparse solution the only one?](#sparse) · [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)

## Models drawn from data

A line, a chance, a price and a noisy motion, each with the question how far it can be trusted.

<a id="straight-line"></a>

### How sure is a line through a cloud of points?

1. **Why squares?** 1 atoms.
   - *Needs, traced:* [What is the adjoint of an operator?](linear.md#spectral)
   - *Missing, statement:* The theorem of Gauss and Markov: among the linear unbiased estimators, least squares has the least variance if the errors are uncorrelated with mean zero and equal variance. It says what the method of least squares is best at.
2. **How does one measure the noise with the same data?** 1 atoms.
   - *Needs, traced:* [What is the square root of a positive operator?](linear.md#spectral)
   - *Missing, statement:* For independent normal errors, the fitted values and the residual sum of squares are independent, and the latter divided by the variance has a chi-squared law. The theorem behind Student's t and Fisher's F.
3. **Which terms of the model are needed?** 0 atoms.
   - *Missing, statement:* Under the smaller of two nested normal linear models the quotient of mean squares has an F law. Analysis of variance as the theorem of Pythagoras.

<a id="chance-as-answer"></a>

### What if the answer is a chance and not a number?

1. **What have the common laws in common?** 2 atoms.
   - *Needs, traced:* [When does evidence count against a hypothesis?](#statistics)
   - *Missing, statement:* In a regular exponential family the derivatives of the logarithm of the normalising sum are the mean and the variance of the statistic, and the equation of maximum likelihood says that the observed mean equals the expected one. Exponential families unite the binomial, Poisson and normal laws.
2. **How can a line predict a chance?** 1 atoms.
   - *Missing, statement:* The logarithm of the likelihood of logistic regression is concave, and it has a maximum exactly if no linear predictor puts all the answers weakly on the right side and one of them strictly. It says when the most used model of all has an answer.

<a id="fair-price"></a>

### What is a promise worth today?

1. **What does it force that nobody wins for nothing?** 1 atoms.
   - *Needs, traced:* [What certifies that there is none?](linear.md#inequalities)
   - *Missing, statement:* In a one-period market with finitely many states there is no arbitrage exactly if there is a law with positive weights under which discounted prices are fair. The separation of convex sets, read as a statement about prices.
2. **Why does the growth of the share not matter?** 1 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian)
   - *Missing, statement:* The price of a European call in the model of Black and Scholes, as the expectation under the fair law and as the solution of a heat equation. It needs the change of measure and shows what it is for.

<a id="driven-by-noise"></a>

### What does a law of motion mean if noise pushes at every moment?

1. **How can one add up along a path without a slope?** 3 atoms.
   - *Needs, traced:* [What is a martingale?](#fair-games) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [What fills the gaps between functions?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
2. **Does the noise fix the path?** 1 atoms.
   - *Needs, traced:* [What is a martingale?](#fair-games) · [What fills the gaps between functions?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
   - *Missing, statement:* A stochastic differential equation with Lipschitz coefficients of at most linear growth has one strong solution, up to events of probability zero. The contraction theorem on a space of processes.
3. **Why is a solution of an equation an average over paths?** 1 atoms.
   - *Needs, traced:* [What happens when it starts again?](#brownian) · [What does the boundary know about the inside?](analysis.md#heat-wave) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
   - *Missing, statement:* The formula of Feynman and Kac for the heat equation with a bounded continuous potential. It lets chance solve equations and equations find chances.
