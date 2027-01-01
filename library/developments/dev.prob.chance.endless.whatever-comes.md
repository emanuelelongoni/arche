---
id: dev.prob.chance.endless.whatever-comes
title: How can something happen that has the chance zero?
status: draft
commission: the reading "how-can-chance-zero-happen" of the inquiry "chance-means" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.chance.endless.whatever-comes/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.symmetry.nine-or-ten, dev.prob.chance.no-equal-weights.mine-or-yours]
---

Toss a fair coin ten times and write down what comes, say $HTTHTHHHTT$. Before the first toss, the chance of exactly this word was $\frac1{1024}$, less than one in a thousand. After twenty tosses you have a word whose chance was less than one in a million.

Now imagine that the coin is tossed for ever. Whatever comes, the chance of exactly this endless sequence is smaller than $\frac1{1024}$, smaller than one in a million, and smaller than every positive number. So it is zero.

And yet *some* sequence comes. Something has happened that had the chance zero. And whatever had come in its place, the same would be true.

:::write guess line | Your guess
Has something gone wrong here? Or can something with the chance zero happen?
:::

## A proof that works, and one that doesn't

Let us be careful, and begin with a set of sequences that is not too large. How likely is it that heads stops coming at some time, so that from then on there are only tails for ever?

:::pause
Look at all sequences that end in tails for ever. Can you put them in a list, one after the other? What does this say about the chance that one of them comes?
+++
Such a sequence is known from the word up to its last heads. First take the sequence without any heads, then the one with its last heads at the first place, then the two with the last heads at the second place, then four, and so on. This is a list, and each sequence of this kind has its place in it.

Each single one has the chance $0$, and [chances add along a sequence of events that exclude one another](/read/dev.prob.chance.no-equal-weights.mine-or-yours). So the chance is $0 + 0 + 0 + \cdots = 0$.
:::

So heads never stops coming, as surely as one can wish. We have used only one thing about these sequences, that they form a list. *Every set of sequences that can be listed has the chance zero.* For example, take all sequences in which from some place on one word is repeated for ever. Each is given by two finite words, the beginning and the word that is repeated. One can list all such pairs by their total length, and leave out what has come before. So these sequences have the chance zero too.

Then let us go one step further. *All* sequences together consist of single sequences. Each has the chance zero. So all together have the chance $0$.

:::pause
But it is certain that some sequence comes, so the chance must be $1$. Which property of the earlier set did we use, and is it missing here?
+++
That it can be listed. We may add along a sequence of events, first, second, third, and so on. For this all endless sequences of heads and tails would have to stand in a list.
:::

If there were such a list, we would get $1 = 0$. So there is none. We were looking for a mistake about chances, and we have found a theorem about sets: [*all endless sequences together cannot be listed.*][^cantor] Their zeros cannot be added along a list, and nothing forbids that together they have the chance one.

[^cantor]: *Cantor's theorem, by way of a coin.* The usual proof takes any list and builds a sequence that differs from the first one at the first place, from the second at the second place, and so on. So it finds one sequence that is missing. The coin finds that nearly everything is missing. But it relies on more: that fair endless tossing has chances at all.

Look what a coin can do. Give me any list of endless sequences, as clever and as long as you like. I toss, and with the chance $1$ the sequence that comes is not in your list. Now take as your list all sequences that a computer program can print by itself, without any input and without chance. There are only as many programs as finite texts, and these can be listed. *So a coin that is tossed for ever writes, with the chance $1$, something that no program can print.*

:::atom prob.chance.false-zero | Zero is not never
*It is false* that all outcomes of chance zero together have the chance zero. In endless tossing of a fair coin each single sequence has the chance $0$, and together they have the chance $1$.

It is true if the outcomes can be listed.
:::

## If not weights, what then?

For finitely many outcomes, and also for a list, [the weights of the single outcomes say everything](/read/dev.prob.chance.no-equal-weights.mine-or-yours). Here all of them are zero, and they say nothing. So how can one speak about chances at all?

By asking questions that can be answered. *Are the first three tosses equal?* For this one needs only three tosses, and the answer is yes with the chance $\frac14$. So we give chances to *events*. A single outcome is an event too. But now the chances of the single outcomes no longer determine the others. We begin with those that a finite number of tosses decides.

Let $C$ be the set of all endless sequences of zeros and ones, with $1$ for heads. For a finite word $w$, let $[w]$ be the event that the sequence *begins* with $w$.

:::pause
We trust this symmetry: to turn the coin over before the toss number $k$, for any single $k$, changes no chance. Why does it follow that $[w]$ has the chance $\frac1{2^n}$, if $w$ has $n$ letters?
+++
Turning the coin over before the toss number $k$ exchanges $0$ and $1$ at this place. With such changes at the first $n$ places one comes from $w$ to every other word with $n$ letters. So the $2^n$ events $[w]$ all have the same chance. They exclude one another, and one of them must happen. So each has the chance $\frac1{2^n}$.
:::

It is [the same thought that gave all sides of a die the same chance](/read/dev.prob.chance.symmetry.nine-or-ten). Look at it as sand that [runs down a tree][^tree]. At each fork it divides into two equal halves. At every height the whole unit of sand is there. But if you follow one single way down for ever, the sand on it tends to zero.

[^tree]: ![tree]
  The width of a branch is the sand that runs through it. At each height the widths have the sum $1$. Every single way down gets thinner and thinner, and its limit is $0$. (The thinnest branches are drawn a little too wide, so that one can see them.)

From the beginnings one comes to nearly all other questions that one would like to ask. *Does heads come infinitely often? Does the share of heads tend to one half?* Such an event is made from beginnings, by "not" and by "or" along a sequence, as often as one likes. For example, "heads comes after toss $N$" is an "or" over the places $N + 1, N + 2, \dots$ And heads comes infinitely often if it is *not* so that this fails for $N = 1$, *or* for $N = 2$, and so on. [The share of heads][^share] takes a few more such steps. We take all sets that can be made like this, and call them events. With "not", and with "or" along a sequence, one never gets out of this collection. A collection of sets with this property that is not empty is called a *$\sigma$-algebra*.

:::atom prob.chance.endless | The chances of endless tossing
Let $C$ be the set of all sequences of zeros and ones, and let the events be all sets in the smallest collection that contains the sets $[w]$ for all finite words $w$ and that is closed under complements and under unions of sequences of sets.

There is exactly one probability on these events, additive for sequences, that does not change if one exchanges $0$ and $1$ at any one place. For a word $w$ with $n$ letters it gives $P([w]) = \frac1{2^n}$.

Every set of sequences that can be listed is an event and has the chance $0$.
:::

Read what this says. A trust in the coin, toss by toss, fixes the chances of *all* events, also of those that no finite number of tosses can decide.

That $P([w]) = \frac1{2^n}$ we have proved. The rest needs two facts. The first is about [length](/read/dev.ana.length.dust.half-a-stick), the second is a general theorem about measures. Here is what they do.

*There is such a probability.* Choose a point of the stick from $0$ to $1$, so that each piece has its length as its chance. Write the point in binary digits, and if there are two ways, take the one that ends in zeros. Apart from the point $1$, the digits begin with $w$ exactly if the point lies in a certain piece of length $\frac1{2^n}$, taken without its right end. So the digits of the point behave like tosses of a coin. [Elsewhere a coin throws a dart at the stick](/read/dev.prob.chance.one-coin.three-friends). Here we go the other way, from the dart to the tosses. This uses that one can speak of the length of every set that is made from intervals in the way described.

*There is only one.* Two probabilities that agree on all sets $[w]$ agree on all events. This is so because two sets $[w]$ and $[w']$ have no common element, or one contains the other, and a general theorem says that this is enough.

Why do we not simply give a chance to every set of sequences? For finite and for listed sets we did. [Here it can't be done, if the symmetry is to hold and one accepts the axiom of choice][^all], and so one always has to say which sets are the events.

[^share]: It tends to one half if for each $r = 1, 2, 3, \dots$ there is an $N$ such that for every $n \ge N$ the share among the first $n$ tosses differs from $\frac12$ by less than $\frac1r$. Each single comparison is decided by $n$ tosses. "There is" is an "or" along a sequence, and "for every" is "*not* for some one *not*".

[^all]: Then there are sets of sequences for which no chance fits. One calls two sequences alike if they differ at only finitely many places, and chooses one sequence from each class. Changing finitely many places then carries the chosen set to an endless list of sets that do not meet and fill $C$. They would all have the same chance, and an endless list of equal numbers does not have the sum $1$.

::drills beginnings

## Large and without weight

Can a set have the chance zero although it can't be listed? Toss the coin for ever and look at the results in pairs, first with second, third with fourth, and so on. Let $A$ be the event that *each* pair agrees.

:::pause
How likely is it that the first $m$ pairs agree? What does this say about $A$? And how many sequences are in $A$?
+++
Of the $4^m$ words with $2m$ letters $2^m$ have only equal pairs. So the chance is $\frac{2^m}{4^m} = \frac1{2^m}$. The event $A$ is contained in each of these events, so $P(A) \le \frac1{2^m}$ for every $m$. This leaves only $P(A) = 0$.

But write any sequence with each letter doubled, $x_1, x_1, x_2, x_2, \dots$, and you have an element of $A$, and each element of $A$ comes from exactly one sequence like this. So $A$ is as large as the set $C$ of all sequences.
:::

This shows the way in which such chances are calculated. *Look at the beginnings, find a bound for each length, and let the length grow.* This works if the event asks for something that must hold at every stage. Then it is contained in each event that asks only for the first $n$ stages. An event like "from some place on there are only tails" has to be cut first into a list of such events, one for each place.

Now make a rule of your own. Each beginning is drawn as a piece of the stick from $0$ to $1$, tails as the left half and heads as the right half, and what the rule forbids is cut out. The pale rows show what comes later. Cut the tosses into pairs, and say which pairs are allowed. Then change to the longer blocks. There one cuts the tosses into blocks of the lengths $2, 3, 4, 5, \dots$, and only a block of nothing but heads is forbidden.

::live prob-chance/own-dust

Four allowed pairs forbid nothing. One allowed pair leaves a single sequence. With two or three the set can't be listed, and it is still without weight. It is a [dust like Cantor's](/read/dev.ana.length.dust.half-a-stick), a set of points that contains no whole interval and still cannot be listed.

With the longer blocks something is forbidden for ever, too, and every remaining piece is cut again and again. But this set has a chance of more than one half. *It does not matter how often something is taken away. It matters how much.* The last problem makes this exact. And [every number from $0$ to $1$][^any] is the chance of some event that cannot be listed.

[^any]: For $t > 0$ take all sequences $x$ with $\frac{x_1}2 + \frac{x_2}4 + \cdots < t$. This is the dart that lands to the left of $t$, and so the chance is $t$. It is an event: it is made of the sets $[w]$ whose pieces end before $t$, and there are only as many words as one can list. As its chance is not $0$, it cannot be listed. For $t = 0$ take the equal pairs.

::drills zero

## So can it happen?

An event of chance $1$ is said to happen *almost surely*. The word "almost" is there for a reason. That heads comes infinitely often happens almost surely, but the sequence without any heads is one of the outcomes. Nothing in it breaks the rules. One can only say that it has no weight.

:::pause no
Before the coin is tossed for ever, you and a friend each write down a guess of the whole sequence. You write "tails for ever". Your friend takes care to write something that looks really wild. Is your friend more likely to be right?
+++
No. Both have the chance $0$, and already for the first ten tosses both have the chance $\frac1{1024}$. It is true that the coin will almost surely write something that no program can print by itself. But whether your friend's guess is of this kind or not, it is one single sequence, just like yours.
:::

Then what does the chance zero forbid? Write down one endless sequence today, by any rule you like, and let the coin be tossed tomorrow. The chance that they agree is zero. If you write down a list of endless sequences, one for each day of all time, it is still zero.

After the tosses, somebody points to the sequence that has come and says: "*This* had the chance zero!" That is right. But the target was painted around the arrow after the shot. [If one names a sequence before the tosses][^before], the chance is zero that it will be the one. If one waits and then names the one that has come, one is right for certain.

[^before]: In a finite draw, too, it matters if one names the result before or after. Only the chance of a right guess is then not zero. Shuffle a pack of $52$ cards so that all orders are equally likely. The order that you see had the chance $\frac1{52!}$, less than one in $10^{67}$. You need not be surprised. You would be, if you had written it down before.

*The chance zero does not say that something cannot happen. It says that nobody can point to it in advance and hope to be right.*

:::recall guess
Nothing has gone wrong. Each sequence has the chance zero, and one of them comes. If this looked like a contradiction, you had added up zeros without a list. You wrote:
:::

:::write whole-proof proof | A list weighs nothing
Endless tossing of a fair coin has chances that add along sequences of events that exclude one another, and an event that asks for given results at the first $n$ places has the chance $\frac1{2^n}$. Show without looking back:

(a) Each single sequence has the chance $0$.

(b) Each set of sequences that can be listed has the chance $0$.

(c) The set of all sequences cannot be listed.
+++ hint
(a) The event that exactly the sequence $x$ comes is contained in many events whose chance you know.
+++
(a) Let $x = (x_1, x_2, \dots)$. If $x$ comes, then the first $n$ results are $x_1, \dots, x_n$. This has the chance $\frac1{2^n}$. So $P(\{x\}) \le \frac1{2^n}$ for every $n$, and a number $\ge 0$ with this property is $0$. The set $\{x\}$ is an event, because it is what all these beginnings have in common.

(b) Leave out repetitions. The set is then the union of single sequences $x^{(1)}, x^{(2)}, \dots$, finitely many or a sequence of them. These events exclude one another, so the chance is a sum of zeros, and it is $0$.

(c) The set of all sequences has the chance $1$. By (b) it would have the chance $0$ if it could be listed.
:::

Now we can ask about endless tossing itself, and not only about the first $n$ tosses. [What do very many tosses together tell?](/read/dev.prob.statistics.glivenko.staircase)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Chances add along lists of events that exclude one another. If a set cannot be listed, the chances of its single elements may all be zero, and if it is an event, its own chance may still be any number from $0$ to $1$.
- If single outcomes weigh nothing, begin with the events that finitely many steps decide.
- If an event asks for something that must hold at every stage, its chance is at most the chance that it holds for the first $n$ stages. Let $n$ grow.
- The chance zero does not mean "impossible", and the chance one does not mean "without exception". But an event of chance zero, named before, is one on which nobody should bet.
:::

## Problems

::problem x.prob.chance.every-word

:::write dust-with-weight proof | A dust that weighs more than a half
Toss a fair coin for ever, and cut the tosses into blocks of the lengths $2, 3, 4, 5, \dots$ Let $A$ be the event that none of the blocks consists of heads only.

(a) Show that $A$ contains no set $[w]$. So no finite number of tosses can ever tell you that $A$ will happen.

(b) Show that $A$ is an event, and that $P(A) > \frac12$.

(c) With the tool above, forbidding just one of the four pairs in every place made the chance zero. Now cut the tosses into blocks in any way you like. In the block number $k$ some words are forbidden, and one of them comes with the chance $p_k$. Let $p_1 + p_2 + \cdots < 1$. Show in the same way that with a positive chance nothing forbidden ever comes. Why does this not apply to the pairs?
+++ hint
(b) How likely is it that at least one of the blocks consists of heads only? If events overlap, take from each the earlier ones away before you add.
+++
(a) Take any finite word $w$. Some whole block lies behind its last letter. Among the sequences that begin with $w$ there is one with heads only in this block. It is not in $A$.

(b) Let $B_k$ be the event that the block of length $k$ shows heads only, for $k = 2, 3, \dots$ It depends on finitely many tosses, and $P(B_k) = \frac1{2^k}$. The union $B$ of all $B_k$ is an event, and so is $A$, its complement. Let $B_k'$ consist of the sequences in $B_k$ that are in none of the earlier ones. The $B_k'$ exclude one another and have the same union, so $P(B) = \sum_k P(B_k') \le \sum_k P(B_k) = \frac14 + \frac18 + \frac1{16} + \cdots = \frac12$. And the events $B_2$ and $B_3$ overlap: both happen if the first five tosses are heads, with the chance $\frac1{32}$, so $P(B_3')$ is smaller than $P(B_3)$ by $\frac1{32}$. Hence $P(B) \le \frac12 - \frac1{32}$ and $P(A) > \frac12$.

(c) As in (b), the chance that something forbidden comes is at most $p_1 + p_2 + \cdots < 1$. For the pairs each $p_k$ is $\frac14$, and the sum is infinite. After $m$ pairs $\left(\frac34\right)^m$ is left, and this tends to $0$. *What gets a new chance again and again, however often it has failed, and always the same positive one, happens almost surely. If the chances shrink so fast that their sum is below $1$, it may fail to happen, for ever, and with a positive chance.*
:::
