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
   - *Leads to* [Does it depend on the dimension?](#walks): A walk that surely comes back may have an infinite mean time until it does so. The mean of a waiting time is again a sum of chances.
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
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [What are the three theorems?](analysis.md#limit-integral)
3. **Which events of the far future are certain?** 2 atoms.
   - *Needs, traced:* [What is length for a complicated set?](analysis.md#measure)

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

1. **Does it depend on the dimension?** 2 atoms.
   - *Needs, traced:* [How is a sum compared with an integral?](analysis.md#riemann-integral)
2. **What does the last zero know?** 2 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian) · [What happens when it starts again?](#brownian)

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
   - *Needs, traced:* [What is a martingale?](#fair-games) · [What are the three theorems?](analysis.md#limit-integral)
3. **When does a family die out?** 3 atoms.
   - *Needs, traced:* [When must it converge?](#fair-games)

<a id="brownian"></a>

### What does a random walk look like from far away?

1. **Does such a motion exist?** 5 atoms.
   - *Needs, traced:* [How close is almost everywhere to everywhere?](analysis.md#limit-integral)
2. **What happens when it starts again?** 5 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian) · [What are the three theorems?](analysis.md#limit-integral)
3. **What does it know about harmonic functions?** 3 atoms.
   - *Needs, traced:* [What happens when it starts again?](#brownian) · [What does the boundary know about the inside?](analysis.md#heat-wave) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
4. **What is an integral along it?** 3 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian) · [What is a martingale?](#fair-games) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
5. **Why do all walks have the same limit?** 0 atoms.
   - *Missing, statement:* Donsker's theorem: rescaled random walks converge to Brownian motion. The question of the inquiry is this theorem.

<a id="jumps"></a>

### What if chance waits before it acts?

1. **What are independent increments?** 4 atoms.
   - *Needs, traced:* [Why does the average of coins converge?](#averages-settle) · [How is a linear law of change solved?](linear.md#exponential) · [What are the three theorems?](analysis.md#limit-integral)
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
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [How are single changes bounded?](#concentration) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)

<a id="thresholds"></a>

### When does a small local chance change the whole?

1. **When does a random graph hold together?** 5 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle)
2. **When does water get through?** 6 atoms.
3. **How is the critical point found?** 3 atoms.
   - *Needs, traced:* [When must it converge?](#fair-games) · [What is length for a complicated set?](analysis.md#measure)
4. **How regular is a random graph?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [How are single changes bounded?](#concentration)

<a id="spins"></a>

### Why does a small change of temperature change everything?

1. **What does a spin model describe?** 4 atoms.
   - *Needs, traced:* [What does a closed interval give?](analysis.md#continuity) · [Which triangles can be reached?](linear.md#invariant) · [What is length for a complicated set?](analysis.md#measure) · [Which inequalities order the spins?](#spins) · [Why is there a transition in the plane?](#spins)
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

Several laws could have produced it, and it favours some of them more than others. A rule that turns data into an answer is judged by how it would do under each of these laws, before the data are seen. So the chances of statistics are chances of the method. A chance for the law itself, given the data, can be had too, but only if one puts chances on the laws beforehand. If observations are added without end, both ways lead to the truth in the cases treated here, and one number, the information, says how fast.

*What belongs here.* A reading belongs if it judges a rule that turns data into a statement about an unknown law. The special case in which the unknown means lie in a subspace belongs to a line through a cloud of points. Models that answer with a chance belong to the inquiry on chances as answers. Choosing among very many rules by examples belongs to learning.

1. **How well can a parameter be estimated?** **Exists:** `dev.prob.statistics.rao-blackwell.largest-ticket`. 3 atoms.
   - *Answer:* Two different rules can both be right on average and still be very differently good. What counts is the average square of the error, and it is the variance plus the square of the bias. One improves a rule by averaging it over all samples that say the same about the unknown law. If the chances change smoothly with the parameter, there is a limit for unbiased rules, and it is the reciprocal of the information.
   - *Opening:* A box contains tickets with the numbers $1,2,3,\ldots$ up to a last number $N$, one of each. You draw four of them at random without putting any back, and get $1$, $2$, $3$ and $30$. How large is $N$? The mean of all numbers in the box is $\frac{N+1}2$, and the mean of yours is $9$. So a reasonable person says $17$. But you hold the ticket with the number $30$ in your hand.
   - *Afterwards the reader can* calculate the bias, the variance and the mean square error of a simple estimator, and compare two estimators for all parameters at once
   - *Afterwards the reader can* find out which part of the data can be thrown away, and improve an estimator by averaging over it
   - *Afterwards the reader can* find the information of a model with one parameter, and say when the bound of Cramér and Rao does not apply
   - *Needs* [Whose average is it?](#chance-means): Expectation and variance on countably many outcomes.
   - *Needs* [What does new information do to a chance?](#independence): Conditional chances, for averaging over all samples with the same largest number.
   - *Needs* [When does one observation say nothing about another?](#independence): The mean of a product of independent variables. It makes the information of several observations a sum.
   - *Helped by* [How is the shadow of a vector computed?](linear.md#nearest): The averaged estimator is the shadow of the old one, and the error splits by Pythagoras.
   - *Leads to* [How is the shadow of a vector computed?](linear.md#nearest): Random variables with finite variance form a space with an inner product, the mean of the product. The functions of the summary form a subspace, and averaging is the projection onto it. So the theorem of Rao and Blackwell is an instance of the theorem on nearest points, for a subspace that may have infinite dimension.
   - *Leads to* [Why squares?](#straight-line): If the unknown means lie in a subspace, the best rule among the linear ones can be drawn, and for normal errors it is the best of all unbiased ones.
   - *For the writer:* The box leads through this page and the next three. The wrong turn is the average, doubled. It is right on average, for every $N$, and it breaks on the sample in the opening, where it says something impossible. For $N=40$ this happens in about one of six draws. Let the reader ask which tickets still matter once the largest is known. Given $M=30$, the other three are a random choice from $1,\ldots,29$, whatever $N$ is. This is the meaning of sufficient. Do x.prob.evidence.numbered-tickets in the text, and state Rao and Blackwell after it. The information comes second and with a coin. The score of one toss has the mean zero, and the bound is the inequality of Cauchy and Schwarz. Give the tickets back at the end: there no such bound holds, because one ticket can exclude a value of $N$ with certainty. The uniform laws on $[0,\theta]$ show the same in a model with densities, with a variance of the order $\frac1{n^2}$. The refuted claim on unbiased estimators comes last, as a warning against the word unbiased. The picture is a row of numbered tickets with the gaps marked.
2. **When does evidence count against a hypothesis?** **Exists:** `dev.prob.evidence.p-value.seven-in-a-thousand`. 3 atoms.
   - *Answer:* When it would be much less surprising if something else were true. For two given laws the best test compares the chances that they give to the data. A p-value looks at one law only and asks how rare a result at least as extreme would be. It is no chance that the hypothesis is true, and it keeps its promise only if the plan was fixed before the data came. A quotient of likelihoods may be watched as long as one likes.
   - *Opening:* Somebody claims that the box holds $100$ tickets. You have drawn four, and the largest is $30$. If the claim is true, this or a still smaller largest number comes up in seven of a thousand draws. So is the claim true with the chance $0.007$?
   - *Afterwards the reader can* calculate the size and the power of a test, and find the best test between two laws
   - *Afterwards the reader can* calculate a p-value, and name three things that it does not say
   - *Afterwards the reader can* find the share of false alarms among the discoveries from the size, the power and the share of true hypotheses
   - *Afterwards the reader can* explain why a test may not be repeated until it succeeds, and give a kind of evidence for which this does no harm
   - *Needs* [How well can a parameter be estimated?](#statistics): Models, and rules that are judged under each law.
   - *Needs* [What does new information do to a chance?](#independence): The rule of Bayes, for the share of true hypotheses among those rejected.
   - *Helped by* [Which events of the far future are certain?](#averages-settle): A statement about the far future of independent observations has the chance zero or one. The page quotes this.
   - *Leads to* [What is a martingale?](#fair-games): If the hypothesis is true, the quotient of the likelihoods is the fortune in a fair game. That it rarely becomes large is a theorem about all fair games in which one cannot get into debt.
   - *For the writer:* The wrong turn is the last sentence of the opening. It breaks with the thousand questions of prob.evidence.false-p-value, which the reader fills into a table with two rows and two columns before any formula. The proof that teaches most is step one of Neyman and Pearson: a product of two factors with equal signs. Draw it as shopping with a limited budget. Every possible observation has a price, its chance under the hypothesis, and a worth, its chance under the rival. One buys what is worth most for its price. For p-values prove the case of a discrete law, and remark that equality needs a law without jumps. For looking again and again show part (b) in full, since it is five lines, and quote for (a) the central limit theorem and the law of zero or one. Give a drill with the coin of x.prob.evidence.two-plans, and x.prob.evidence.twenty-questions as the closing problem. Say plainly that the numbers $0.05$ and $1.96$ are habits.
3. **What does ninety-five per cent refer to?** **Exists:** `dev.prob.evidence.duality.behind-a-curtain`. 1 atoms.
   - *Answer:* To the method, before the data are seen. A confidence set is the list of all parameters that a test would not reject. Whatever the true parameter is, this list contains it with at least the promised chance. Once the data are there, the list contains the truth or it does not, and it can even be plain from the data that the promised chance is not the one that fits.
   - *Opening:* Two coins are tossed for you behind a curtain. To a number that you do not know each of them adds $1$ for heads and subtracts $1$ for tails, and you are told the two results. If they are $7$ and $9$, the number is $8$. If they are $9$ and $9$, it is $8$ or $10$, and you guess $8$. This way to answer is right in three of four cases, whatever the number is. You have just heard $7$ and $9$. How sure are you?
   - *Afterwards the reader can* make a confidence set from a family of tests, and a test from a confidence set
   - *Afterwards the reader can* find an upper bound for the chance of an event that was never observed
   - *Afterwards the reader can* decide for a sentence about an interval whether it follows from the level
   - *Needs* [When does evidence count against a hypothesis?](#statistics): Tests and p-values. A confidence set collects the parameters that are not rejected.
   - *Leads to* [What does every closed family of sets share?](logic.md#order-laws): A relation between observations and parameters can be read by rows or by columns. The same step, from a relation to two maps between subsets, gives a Galois connection, and there it is asked which sets come back. Here only the single rows and columns are used.
   - *Leads to* [How does one measure the noise with the same data?](#straight-line): For a line through points the interval can be calculated although the size of the noise is not known.
   - *For the writer:* The page has one picture, the table of the box with $N$ upwards and the largest ticket to the right. For each $N$ a row of allowed results is marked, and for the observed $30$ one reads the column. With the level $0.95$ it holds the numbers $N$ from $30$ to $61$, since for $N=62$ a largest number of at most $30$ has a chance below $0.05$. The wrong turn is that the true $N$ now lies between $30$ and $61$ with the chance $0.95$. The opening breaks it before it is made, and the reader meets it again here. Do not call the sentence meaningless. It is a claim about a chance for $N$, and the model has none. The next page but one gives it one. The hundred trials without a failure come after the table, as a rule for the head. Drills: six sentences of a newspaper kind, of which the reader picks those that follow from the level. The coins behind the curtain are the example of Berger and Wolpert in the form of the atom.
4. **What do very many observations tell?** **Exists:** `dev.prob.statistics.glivenko.staircase`. 6 atoms.
   - *Answer:* In the end everything that a single observation could reveal. The proportions in the sample converge to the chances, for all thresholds at once. Among finitely many laws the wrong ones lose their duel with the true one exponentially fast. In a smooth family the best explanation of the data misses the truth by about one divided by the square root of the information. The data even contain a picture of their own error, since one can draw again from them.
   - *Opening:* Draw a staircase from your data: at each number $t$ let its height be the share of the observations that are at most $t$. With ten observations it is coarse. With ten thousand it can hardly be told from the true curve, at any place. But for a single place $t$ this is the law of large numbers, and there are infinitely many places. Why does none of them lag behind?
   - *Afterwards the reader can* explain why countably many places are enough for the whole curve, and find a family of sets for which this fails
   - *Afterwards the reader can* bound the chance that a wrong law explains the data better than the true one
   - *Afterwards the reader can* write down an approximate interval from the likelihood, and check the conditions
   - *Afterwards the reader can* say what a bootstrap can do for a mean, and why it fails for a largest value
   - *Needs* [How well can a parameter be estimated?](#statistics): The information, and likelihoods.
   - *Needs* [Why does the average of coins converge?](#averages-settle): The law of large numbers.
   - *Needs* [How many proofs has the central limit theorem?](#bell): The central limit theorem.
   - *Leads to* [What does a class of finite dimension allow?](#learning): For which families of sets do the proportions converge for all sets at once? Rays do, all Borel sets do not. A number that counts how richly a family can cut finite sets gives a sufficient condition.
   - *Leads to* [How well does a polynomial follow a function?](analysis.md#derivative-first): The error of the estimator is found from Taylor's formula for the derivative of the likelihood. The linear part decides, and the rest has to be bounded.
   - *For the writer:* The page has three parts, for all laws, for finitely many laws and for smooth families, and a writer may make two pages of it. The staircase is the picture. The wrong turn is that the law of large numbers holds for each of infinitely many places and therefore for all at once. It breaks on the set of the observations itself, prob.statistics.false-all-sets. Then countably many well chosen places are enough, because the staircase only climbs. Of the affinity show the trick with the square root. For the smooth family show the picture of a line that is almost straight near the truth, with a sure slope and a height that trembles, and fold the estimates. State that the theorem does not promise that the root is found or that there is only one. Of the bootstrap show what it means and the failure for the largest value, which is the box with the tickets once more, now with a continuous scale. Fold its proof.
5. **What should one believe after seeing the data?** **Exists:** `dev.prob.statistics.bayes.weighed-boxes`. 3 atoms.
   - *Answer:* What one believed before, with each possible law weighed again by how well it explains the data. This is the rule of Bayes. It gives true chances for the parameter, at the price of weights that were there before. With finitely many different laws every start that does not exclude the truth ends at the truth. And if one only believes that the order of the observations tells nothing, then one already believes in a hidden coin with weights on its chances.
   - *Opening:* Once more four tickets, the largest is $30$. Suppose you know that a printer makes boxes with $30$ up to $100$ tickets, and that all these sizes are equally common. Now the question that was forbidden has an answer: how likely is it that $N$ lies between $30$ and $61$? And how does the answer change if small boxes are more common?
   - *Afterwards the reader can* calculate the posterior for finitely many laws, and for a coin with a Beta law as the prior
   - *Afterwards the reader can* say what in a posterior comes from the data and what from the prior, and how the share changes with more data
   - *Afterwards the reader can* find out whether two plans of an experiment lead to the same posterior or the same p-value
   - *Afterwards the reader can* explain what the theorem of de Finetti says about somebody who does not believe in unknown parameters
   - *Needs* [What does new information do to a chance?](#independence): The rule of Bayes for events.
   - *Needs* [How well can a parameter be estimated?](#statistics): The likelihood of the box and of the coin.
   - *Helped by* [What does ninety-five per cent refer to?](#statistics): The other meaning of ninety-five per cent, to compare with.
   - *Helped by* [How can something happen that has the chance zero?](#chance-means): Weights that are spread over an interval, for priors with a density.
   - *Leads to* [How is uncertainty measured?](#entropy): Each wrong law loses the duel with the true one. How fast it loses can be measured by a kind of distance between laws, the divergence, which is the expected logarithm of the quotient of the chances.
   - *Leads to* [Can one learn a chance from a sample with the wrong proportions?](#chance-as-answer): If the possible laws are two classes, the posterior is a curve in the shape of an S, and for many common laws one knows its form in advance.
   - *For the writer:* The wrong turn is that a flat prior means that nothing is assumed. It breaks when one asks for $N^2$ in place of $N$, or lets the sizes run to $1000$: with sizes from $30$ to $100$ the mean of the posterior is $41$, and with sizes from $30$ to $1000$ it is $43.5$. For all sizes from $30$ on there is no flat prior at all, as the reader knows from chances for whole numbers. With the prior of the opening the chance that $N\le61$ has to be calculated by the reader; it is not $0.95$, and it need not be. The proof that teaches most is the duel of each wrong law with the true one. The proof by frequencies shows de Finetti's theorem as a discovery: the hidden chance is the limit of the proportions. Say that it needs an infinite sequence, and show the urn with two balls. Close with x.prob.evidence.two-plans.
6. **Can three unrelated guesses help each other?** *(tangent)* **Exists:** `dev.prob.statistics.stein-paradox.cat-bridge-book`. 2 atoms.
   - *Answer:* Yes, if one judges them together. For three or more normal means with the same known variance, pulling all observations towards a common point, by an amount that the data themselves determine, gives a smaller total square error than leaving them as they are, whatever the true means are. For each single mean this is no longer true for all parameters. The reason is geometry in three or more dimensions: the vector of the observations is too long on average.
   - *Opening:* Three numbers have nothing to do with each other: the weight of a cat, the length of a bridge and the price of a book. Each is measured once, in units in which the error has the variance $1$. Surely the best that one can do is to report the three measurements.
   - *Afterwards the reader can* calculate the mean squared length of a vector of observations, and say why it is too long
   - *Afterwards the reader can* explain for which kind of judgement the shrunken estimate is better, and for which it is not
   - *Afterwards the reader can* use the integration by parts for normal variables to find an expectation that contains the unknown mean
   - *Needs* [How well can a parameter be estimated?](#statistics): The mean square error, and that a bias can be worth its price.
   - *Needs* [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first): Partial derivatives are found by the rules for one variable. The page needs the derivative of $\frac{x_1}{x_1^2+\cdots+x_d^2}$ for $x_1$.
   - *Leads to* [Does it depend on the dimension?](#walks): Three is also the first dimension in which a simple walk on a grid may never return. The two facts are related by a theorem of Lawrence Brown, which the page only mentions.
   - *Leads to* [Which terms of the model are needed?](#straight-line): Leaving out a true term of a model is another way to win by being a little wrong.
   - *For the writer:* It leaves the spine after the first page and returns to it at the page on terms of a model. The wrong turn is the opening. It breaks with a small calculation: the squared length of the observations is on average larger than that of the true means, by the number of dimensions. The reader should object that the units are arbitrary, and the page should answer that this is right, and that the total error in these units has no meaning for a cat and a bridge. The theorem is true all the same. The case $d=2$ is a good drill: where does the proof use $d\ge3$?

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

The data are one point in a space with many dimensions, and the model is a subspace. Every estimate is a weighted sum of the data, and if the errors are equal and uncorrelated, its uncertainty is the length of its list of weights. So the surest estimate has the shortest weights, and these lie in the subspace of the model. What sticks out of the subspace is pure noise, so the same data also show how large the noise is. And to ask whether a term of the model is needed is to compare two sides of a right-angled triangle.

*What belongs here.* A reading belongs if the unknown means lie in a subspace and the question is answered by a right angle. How the nearest point of a subspace is found belongs to the inquiry on nearest points. Rules for tests and confidence sets of every kind belong to the law behind the sample. Models whose answer is a chance have an inquiry of their own.

1. **Why squares?** **Exists:** `dev.prob.line.gauss-markov.two-stones`. 2 atoms.
   - *Answer:* Because the uncertainty of a weighted sum is the length of its weights. All unbiased ways to estimate a quantity from the data lie on one plane, and the shortest is the foot of the perpendicular. This is the way of least squares. It is the best of all linear unbiased ways for errors of equal size that are uncorrelated. If the errors are normal, it is the best of all unbiased ways, and for other errors it need not be.
   - *Opening:* You have a balance with two pans and two stones. The balance shows by how much the left pan is heavier, with an error whose size does not depend on the load. There is time for two weighings. You could weigh one stone and then the other. Is there a better way to use the two weighings?
   - *Afterwards the reader can* write an experiment as a matrix, and read the variance of any estimate as a squared length
   - *Afterwards the reader can* prove the theorem of Gauss and Markov by dropping one perpendicular
   - *Afterwards the reader can* choose the places of the measurements so that a slope or a height becomes as sure as possible
   - *Afterwards the reader can* name an unbiased rule that beats least squares, and say which hypothesis is missing
   - *Needs* [Which solution is best when none exists?](linear.md#nearest): The best solution of a system without a solution, and why a right angle finds it.
   - *Needs* [How is the shadow of a vector computed?](linear.md#nearest): The orthogonal projection onto a subspace.
   - *Needs* [Why may expectations always be added?](#independence): Means may be added, and variances too if the variables are uncorrelated.
   - *Helped by* [How well can a parameter be estimated?](#statistics): What it means that a rule is unbiased, and the bound of Cramér and Rao for the last part.
   - *Leads to* [When may a design exist?](combinatorics.md#designs): Good plans of weighing are matrices of signs whose columns are perpendicular. When they exist is a question of counting, and it is not settled for all sizes.
   - *Leads to* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): The covariances of the estimates form a symmetric matrix, and its eigenvectors show which combinations of the unknowns are known best and worst.
   - *For the writer:* The two stones carry the page. The wrong turn is to weigh them one after the other. It breaks when the reader calculates the variance for the sum and the difference: it is halved, although no weighing has become more precise. Ask why before the theorem is stated. The weights $(1,0)$ have become $(\frac12,\frac12)$, and these are shorter. Then a third weighing is allowed, and there are many unbiased ways to use the data. All of them lie on one line, and this is the picture: a line in space, the plane of the model, and the shortest of all vectors that end on the line. The proof is this picture. The straight line through points comes after the theorem, as its use. The places decide how sure the line is before any height has been measured. Keep the refuted claim for the end. Three measurements with sharp ends are enough, and the calculation may be folded. Do not prove the theorem for normal errors; say what it adds. Close with x.prob.line.four-weighings, and use x.prob.line.unequal-instruments as a drill or a second problem.
2. **How does one measure the noise with the same data?** **Exists:** `dev.prob.line.residual.three-angles`. 3 atoms.
   - *Answer:* Look at the part of the data that is perpendicular to the model. The unknown means do not reach it, so it contains only noise, and its squared length divided by its number of dimensions is right on average. If the errors are normal, a rotation shows that this part is independent of the estimate. So the quotient of the error of the estimate and its measured size has a law without any unknown. One can put it in a table.
   - *Opening:* Somebody measures the three angles of a triangle and finds $61$, $52$ and $70$ degrees. Together they are $183$. Nobody knows the true angles, and nothing was measured twice. And yet these three numbers say something about how good the instrument is.
   - *Afterwards the reader can* find the residual and its number of degrees of freedom, and estimate the variance of the errors
   - *Afterwards the reader can* explain why one divides by $n-1$ for a plain average, and by which number in other models
   - *Afterwards the reader can* calculate an interval for a slope, a height or a difference, and say what is assumed
   - *Afterwards the reader can* say what goes wrong with the independence for errors that are not normal
   - *Needs* [Why squares?](#straight-line): Weights as vectors, and their lengths as uncertainties.
   - *Needs* [What does an orthogonal map look like?](linear.md#spectral): An orthogonal matrix keeps lengths. This is why a rotated normal vector has the same law.
   - *Needs* [What does ninety-five per cent refer to?](#statistics): What an interval with a level promises.
   - *Needs* [When does one observation say nothing about another?](#independence): Independence. The page needs it for variables with densities, and recalls that the joint density is then a product.
   - *Helped by* [What characterises it?](#gaussian-vectors): That only normal laws are independent in all directions. The page quotes it.
   - *Leads to* [What characterises it?](#gaussian-vectors): The step of this page works because the normal law looks the same in all directions and has independent coordinates. Among laws with the mean zero, only the normal ones do both.
   - *Leads to* [What does one equation tell about an operator?](linear.md#annihilate): A projection satisfies $M^2=M$, so its eigenvalues are $0$ and $1$ and its trace is its rank. This is where the number of degrees of freedom comes from.
   - *For the writer:* The triangle is the opening, since there the model is a plane and the residual one number. It is $3$ degrees, shared equally as $1,1,1$, and the squared length $3$ is spread over one dimension. So the estimate of $\sigma^2$ is $3$. The model here is a plane that does not go through the origin; subtract $60$ from each angle and it does. Say in the margin that plane triangles are meant. The wrong turn is to divide the residual sum of squares by the number of observations. It breaks for two measurements of one length, where the reader calculates the mean over four equally likely cases. The proof that teaches most is prob.line.split.proof: the density knows only the length, so choose axes that suit the question. The $t$ law is defined as the law of a quotient, before its density is mentioned. Fold the density, and show why the tails are heavier by the concave function. Data for the inquiry: at the places $-2,-1,0,1,2$ the heights $1,3,2,5,4$, invented. The line has the slope $0.8$ and the height $3$ in the middle, the residual sum of squares is $3.6$, $s^2=1.2$, and the interval for the slope with the level $0.95$ is $0.8\pm1.1$. So the slope could be zero, although the points seem to rise. The next page uses the same numbers.
3. **Which terms of the model are needed?** **Exists:** `dev.prob.line.nested.five-points`. 2 atoms.
   - *Answer:* Every further term brings the model closer to the data, whether it is needed or not. The gain is the side of a right-angled triangle, and for a useless term it is on average just the noise of one dimension. So one compares the gain for each dimension with the noise for each dimension. To ask whether a term is really there is one question. To ask whether predictions become better with it is another one, and the answers can differ.
   - *Opening:* Through five points with different first coordinates there is always a curve $y=c_0+c_1x+c_2x^2+c_3x^3+c_4x^4$ that meets all of them. Its errors are zero. Why would anybody prefer a straight line that misses all five?
   - *Afterwards the reader can* split a sum of squares into perpendicular parts, and count the dimensions of each part
   - *Afterwards the reader can* compare two nested models, and see that for one further term this is the test with the interval once more
   - *Afterwards the reader can* compare several groups by the scatter between them and within them
   - *Afterwards the reader can* calculate how much larger the error on new data is than on the old ones, and decide when a true term should be left out
   - *Needs* [How does one measure the noise with the same data?](#straight-line): Independent perpendicular parts, and degrees of freedom.
   - *Needs* [When does evidence count against a hypothesis?](#statistics): What it means to reject a hypothesis.
   - *Helped by* [Can three unrelated guesses help each other?](#statistics): Another case in which a rule that is a little wrong is better on average.
   - *Leads to* [What does a class of finite dimension allow?](#learning): There too a rich class fits the old examples better and may do worse on new ones. The number of dimensions is replaced by the size of the finite sets that the class can cut in all ways, and the errors no longer split at right angles.
   - *Leads to* [How many cycles has a permutation on average?](groups.md#cycles): If the heights had nothing to do with the places, every order of the five heights would be equally likely. So one can test the slope by counting permutations, without any normal law.
   - *For the writer:* Begin with the five points of the page before. The curve through all of them has no residual, so it leaves nothing by which the noise could be measured. The picture is the triangle with the corners $Y$, $PY$ and $P_0Y$. For the horizontal line against the sloping one the squared sides are $10=6.4+3.6$, with one and three dimensions, and the quotient is $5.33$, the square of $2.31$. The wrong turn is that a term should be kept if it is really there. It breaks with prob.line.false-more-terms, and the reader should first decide by feeling. The proof that teaches most is prob.line.new-data.proof, where the same noise $P\varepsilon$ is subtracted once and added once. Close with x.prob.line.two-groups, and with a problem on the permutations: of the $120$ orders of the heights $1,\ldots,5$ a certain number has a slope of at least $0.8$. Say that the analysis of variance is about means.

<a id="chance-as-answer"></a>

### What if the answer is a chance and not a number?

Then the model says how the chance depends on what is known. The common laws can be written so that data and parameter meet only in one product in an exponent. In this form the best parameter is the one that makes the expected summary equal to the observed one, and there are no other hills on which one could get lost. If two classes have such laws, the chance of belonging to one of them follows a curve in the shape of an S, and only its height depends on how the sample was chosen. But there need not be a best curve. If the data can be divided too well, every curve can be made better.

*What belongs here.* A reading belongs if a law from an exponential family is fitted to data, or if the fitted thing is itself a chance. Estimators, tests and priors in general belong to the law behind the sample, and normal errors around a subspace to weights at right angles. How the maximum is calculated in steps belongs to analysis and to numerical mathematics.

1. **What have the common laws in common?** **Exists:** `dev.prob.families.derivatives.slope-is-the-mean`. 1 atoms.
   - *Answer:* Their densities are the exponential of a product of parameter and summary, up to a factor that makes the total mass one. The logarithm of this factor knows everything: its slope is the mean, and its curvature is the variance. So it is convex, and the likelihood of any data has one hill at most. At the top the expected summary is the observed one.
   - *Opening:* A coin shows seven heads in ten tosses. A telephone rings $3$, $0$, $4$ and $1$ times in four hours. Three lamps burn for $5$, $1$ and $6$ months. In each case write down the chance of the data for an unknown parameter, and look for the parameter that makes it greatest. Three different calculations give the same answer: choose the parameter for which the mean is what you have seen. Can this be an accident?
   - *Afterwards the reader can* bring a law into the form of an exponential family, and read off its natural parameter
   - *Afterwards the reader can* find mean and variance by differentiating one function
   - *Afterwards the reader can* solve a likelihood equation by comparing means, and say when it has no solution
   - *Afterwards the reader can* recognise a family that is not exponential
   - *Needs* [How well can a parameter be estimated?](#statistics): Likelihoods, and summaries that are sufficient.
   - *Needs* [What does the sign of a slope say?](analysis.md#derivative-first): A function with a slope that decreases has at most one hill.
   - *Helped by* [What do very many observations tell?](#statistics): How far the best parameter is from the truth.
   - *Leads to* [How is uncertainty measured?](#entropy): On a finite set, among all laws with a given mean of the summary, the member of the family with this mean has the greatest entropy, by a theorem of Gibbs. So the family makes no assumption beyond the mean, in the sense of entropy.
   - *Leads to* [What does a spin model describe?](#spins): In physics the summary is the energy, the natural parameter is the negative inverse temperature, and the normalising sum is called the partition function. That its logarithm yields mean and variance is the same theorem.
   - *For the writer:* The three small calculations are the opening, and the reader does them. The number of lamps is small so that all have failed; if some still burn, the law is another one, and x.prob.families.lamps closes the page with this. The wrong turn is that a maximum always exists. For ten heads in ten tosses there is none inside, and the natural parameter runs away to infinity. This prepares the last page of the inquiry. Prove the derivatives first for finitely many values, where nothing has to be justified, and fold the bound for integrals. The picture is the graph of $A$ for the coin, $\ln(1+e^\eta)$, with a tangent whose slope is the observed share. Name the uniform laws as a family that does not belong. The word natural means only that the exponent is linear in this parameter.
2. **Can one learn a chance from a sample with the wrong proportions?** **Exists:** `dev.prob.families.two-classes.half-are-ill`. 1 atoms.
   - *Answer:* One part of it. If two classes have laws from one exponential family, the logarithm of the odds is a constant plus a linear function of the summary. The linear part compares the two laws, and it is the same in every study that chooses its members only by class. The constant contains how common the classes are, and a study that was free to choose this cannot find it.
   - *Opening:* An illness strikes one person in ten thousand. To find out whether an exposure plays a part, one would have to follow a million people to see a hundred cases. Instead somebody asks the hundred known patients and a hundred healthy persons about their past. In this group half are ill. So every chance of being ill that one reads off from it is absurdly large. What can such a study possibly show?
   - *Afterwards the reader can* turn chances into odds and back, and use the rule of Bayes as a product
   - *Afterwards the reader can* derive the curve in the shape of an S from two classes with laws of one family
   - *Afterwards the reader can* say which numbers of a study with chosen proportions carry over to everybody, and what is assumed
   - *Needs* [What have the common laws in common?](#chance-as-answer): Exponential families.
   - *Needs* [What should one believe after seeing the data?](#statistics): Posterior weights.
   - *Needs* [What does new information do to a chance?](#independence): Selection changes chances, and it matters how the news came about.
   - *Leads to* [How is uncertainty measured?](#entropy): The mean of the logarithm of the odds, taken over one of the two classes, is a divergence between the two laws, up to the constant. It measures how much one observation tells about the class on average.
   - *For the writer:* The wrong turn is that the study is worthless because half of its members are ill. It breaks when the reader writes odds in place of chances. The patients were chosen ten thousand times more often than the healthy, and this is one factor in front of everything. Taking logarithms turns the factor into a shift of the curve to the side. The picture is this: two curves of the same shape, one shifted. Give the discrete case first, with an exposure that is present or not. The quotient of odds is then the number that the study finds. Show with a table that the quotient of the chances does not carry over, while that of the odds does. Use invented numbers and say so. Name the assumption with an example in which it fails: patients remember an exposure better than healthy persons do. And say that going together is not being a cause.
3. **How can a line predict a chance?** **Exists:** `dev.prob.families.logistic.no-best-curve`. 1 atoms.
   - *Answer:* By a curve that turns every number into one between zero and one. The likelihood then has only one hill, but the hill may have no top. There is a best curve exactly if no plane has all answers yes on one side and all answers no on the other, where points on the plane itself are allowed but not all of them. So data that look clearest are the ones that leave the model without an answer.
   - *Opening:* Pupils have learnt for one, two, three or four hours. Those with one or two hours failed, those with three or four passed. The numbers are invented. A program is asked for the best curve in the shape of an S through these answers. It runs for a long time and reports a slope of $47$. Another program reports $212$. Which of them is right?
   - *Afterwards the reader can* write the likelihood of answers yes and no, and its equation
   - *Afterwards the reader can* decide for given data whether a best curve exists, and whether it is the only one
   - *Afterwards the reader can* solve the equation for a table with two rows and two columns
   - *Afterwards the reader can* say what one gives up if one forces an answer by a prior or a penalty
   - *Needs* [What have the common laws in common?](#chance-as-answer): The likelihood equation, and why there is one hill at most.
   - *Needs* [Why squares?](#straight-line): A matrix whose rows are the known data of each observation, and what it means that a combination cannot be estimated.
   - *Helped by* [Can one learn a chance from a sample with the wrong proportions?](#chance-as-answer): Where the curve comes from.
   - *Helped by* [What does a closed interval give?](analysis.md#continuity): A continuous function has a least value on a closed bounded set. The page recalls it.
   - *Leads to* [How are weak rules made strong?](#learning): Data that a plane separates are the bad case here. For the perceptron they are the good one, since its proof needs a plane with some space on both sides.
   - *Leads to* [What does it force that nobody wins for nothing?](#fair-price): A market without a free lunch is one in which no portfolio never loses and sometimes wins. The condition here is the same in form, with observations in place of the states of the market. Both are theorems about finitely many inequalities, and which one of two systems can be solved.
   - *For the writer:* Both programs are wrong, since there is no best slope. The reader finds this by making the curve steeper, and should then think that this is a strange exception. It is not. The page asks for the exact border. The proof that teaches most is step three: go out along each direction. Either the function falls without end, or it is constant, or the direction separates the data. That finitely many observations make one constant $c$ work for all directions is compactness. The picture shows points of two colours in the plane with a line that separates them, once strictly and once with points of both colours on the line. The hidden plane goes through the origin in one dimension more, because the first entry of each $x_i$ is $1$. Draw it for one variable. Unique answers need another condition, that the vectors span the space, which the reader knows from least squares. Close with x.prob.families.four-numbers. In the leads the comparison with prices is only one of form unless the writer proves both from the same lemma.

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
   - *Needs, traced:* [What is a martingale?](#fair-games) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
2. **Does the noise fix the path?** 1 atoms.
   - *Needs, traced:* [What is a martingale?](#fair-games) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
   - *Missing, statement:* A stochastic differential equation with Lipschitz coefficients of at most linear growth has one strong solution, up to events of probability zero. The contraction theorem on a space of processes.
3. **Why is a solution of an equation an average over paths?** 1 atoms.
   - *Needs, traced:* [What happens when it starts again?](#brownian) · [What does the boundary know about the inside?](analysis.md#heat-wave) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [What does the last zero know?](#walks)
   - *Missing, statement:* The formula of Feynman and Kac for the heat equation with a bounded continuous potential. It lets chance solve equations and equations find chances.
