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

1. **What does new information do to a chance?** 3 atoms.
   - *Needs, traced:* [What is the Gamma function?](analysis.md#continuation) · [May one integrate in either order?](analysis.md#limit-integral)
2. **Why may expectations always be added?** 4 atoms.
3. **When may a gambler stop?** *(tangent)* 2 atoms.

<a id="averages-settle"></a>

### When do averages settle down?

1. **What does a variance promise?** 3 atoms.
   - *Needs, traced:* [Why may expectations always be added?](#independence) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [What is length for a complicated set?](analysis.md#measure)
2. **Why does the average of coins converge?** 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [What if one cuts the values and not the domain?](analysis.md#limit-integral)
3. **Which events of the far future are certain?** 2 atoms.
   - *Needs, traced:* [How few sets decide a measure?](analysis.md#measure)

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
   - *Needs, traced:* [What does it look like backwards?](#chains) · [Why may expectations always be added?](#independence)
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
2. **What happens when it starts again?** 5 atoms.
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
   - *Needs, traced:* [What is a martingale?](#fair-games) · [Why may expectations always be added?](#independence) · [May one integrate in either order?](analysis.md#limit-integral)
2. **What is special about the Gaussian case?** 6 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral)
3. **What does a large random matrix look like?** 3 atoms.
   - *Needs, traced:* [How are single changes bounded?](#concentration) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [Why may expectations always be added?](#independence) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)

<a id="thresholds"></a>

### When does a small local chance change the whole?

1. **When does a random graph hold together?** 5 atoms.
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
   - *Needs, traced:* [How is uncertainty measured?](#entropy) · [Why may expectations always be added?](#independence) · [What limits a code?](#noisy)
3. **When is a secret perfect?** *(tangent)* 1 atoms.

<a id="statistics"></a>

### What does a sample say about the law it came from?

1. **How well can a parameter be estimated?** 5 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral) · [When does evidence count against a hypothesis?](#statistics)
2. **When does evidence count against a hypothesis?** 4 atoms.
   - *Needs, traced:* [Why does the average of coins converge?](#averages-settle) · [What if one cuts the values and not the domain?](analysis.md#limit-integral) · [What is length for a complicated set?](analysis.md#measure)
3. **What should one believe after seeing the data?** 3 atoms.
   - *Needs, traced:* [What is the Gamma function?](analysis.md#continuation) · [Why may expectations always be added?](#independence) · [May one integrate in either order?](analysis.md#limit-integral) · [What fills the gaps between functions?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [When does evidence count against a hypothesis?](#statistics)
4. **Can three unrelated guesses help each other?** *(tangent)* 2 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral)

<a id="learning"></a>

### When does an example teach a rule?

1. **What does a class of finite dimension allow?** 6 atoms.
   - *Needs, traced:* [Why may expectations always be added?](#independence) · [May one integrate in either order?](analysis.md#limit-integral)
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
   - *Needs, traced:* [What happens when it starts again?](#brownian) · [What does the boundary know about the inside?](analysis.md#heat-wave) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [What does the last zero know?](#walks)
   - *Missing, statement:* The formula of Feynman and Kac for the heat equation with a bounded continuous potential. It lets chance solve equations and equations find chances.
