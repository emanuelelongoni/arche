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
Write down all sequences that end in tails for ever. Can you put them in a list, one after the other? What does this say about the chance that one of them comes?
+++
Such a sequence is known from the word up to its last heads. First take the sequence without any heads, then the one with its last heads at the first place, then the two with the last heads at the second place, then four, and so on. This is a list, and each sequence of this kind has its place in it.

Each single one has the chance $0$, and [chances add along a sequence of events that exclude one another](/read/dev.prob.chance.no-equal-weights.mine-or-yours). So the chance is $0 + 0 + 0 + \cdots = 0$.
:::

So heads never stops coming, as surely as one can wish. We have used only one thing about these sequences, that they form a list. *Every set of sequences that can be listed has the chance zero.*

Then let us go one step further. *All* sequences together consist of single sequences. Each has the chance zero. So all together have the chance $0$.

:::pause
But it is certain that some sequence comes, so the chance must be $1$. Which word in the proof does not work for all sequences?
+++
The word "list". We may add along a sequence of events, first, second, third, and so on. For this all endless sequences of heads and tails would have to stand in a list.
:::

If there were such a list, we would get $1 = 0$. So there is none. We were looking for a mistake about chances, and we have found a theorem about sets: [*all endless sequences together cannot be listed.*][^cantor] Their zeros cannot be added along a list, and nothing forbids that together they have the chance one.

[^cantor]: *Cantor's theorem, by way of a coin.* The usual proof takes any list and builds a sequence that differs from the first one at the first place, from the second at the second place, and so on. So it finds one sequence that is missing. The coin finds that nearly everything is missing. But it relies on more: that fair endless tossing has chances at all.

Look what a coin can do. Give me any list of endless sequences, as clever and as long as you like. I toss, and with the chance $1$ the sequence that comes is not in your list. Now take as your list all sequences that a computer program can print. There are only as many programs as finite texts, and these can be listed. *So a coin that is tossed for ever writes, with the chance $1$, something that no program can print.*

:::atom prob.chance.false-zero | Zero is not never
*It is false* that all outcomes of chance zero together have the chance zero. In endless tossing of a fair coin each single sequence has the chance $0$, and together they have the chance $1$.

It is true if the outcomes can be listed.
:::

## If not weights, what then?

For finitely many outcomes, and also for a list, [the weights of the single outcomes say everything](/read/dev.prob.chance.no-equal-weights.mine-or-yours). Here all of them are zero, and they say nothing. So how can one speak about chances at all?

By asking questions that can be answered. *Are the first three tosses equal?* For this one needs only three tosses, and the answer is yes with the chance $\frac14$. So we give chances to *events*, and not to single outcomes. We begin with those that a finite number of tosses decides.

Let $C$ be the set of all endless sequences of zeros and ones, with $1$ for heads. For a finite word $w$, let $[w]$ be the event that the sequence *begins* with $w$.

:::pause
We trust this symmetry: to turn the coin over before the toss number $k$, for any single $k$, changes no chance. Why does it follow that $[w]$ has the chance $\frac1{2^n}$, if $w$ has $n$ letters?
+++
Turning the coin over before the toss number $k$ exchanges $0$ and $1$ at this place. With such changes at the first $n$ places one comes from $w$ to every other word with $n$ letters. So the $2^n$ events $[w]$ all have the same chance. They exclude one another, and one of them must happen. So each has the chance $\frac1{2^n}$.
:::

It is [the thought with which one makes a die fair](/read/dev.prob.chance.symmetry.nine-or-ten). Look at it as sand that [runs down a tree][^tree]. At each fork it divides into two equal halves. At every height the whole unit of sand is there, but no single branch keeps any of it on the way down for ever.

[^tree]: ![tree]
  The width of a branch is the sand that runs through it. At each height the widths have the sum $1$. Every single way down gets thinner and thinner, and its limit is $0$.

From the beginnings one comes to all other questions that one would like to ask. *Does heads come infinitely often? Does the share of heads tend to one half?* Such an event is made from beginnings, by "not" and by "or" along a sequence, as often as one likes. We take all sets that can be made like this, and call them events.

:::atom prob.chance.endless | The chances of endless tossing
Let $C$ be the set of all sequences of zeros and ones, and let the events be all sets in the smallest collection that contains the sets $[w]$ for all finite words $w$ and that is closed under complements and under unions of sequences of sets.

There is exactly one probability on these events, additive for sequences, that does not change if one exchanges $0$ and $1$ at any one place. For a word $w$ with $n$ letters it gives $P([w]) = \frac1{2^n}$.

Every set of sequences that can be listed is an event and has the chance $0$.
:::

Read what this says. A trust in the coin, toss by toss, fixes the chances of *all* events, also of those that no finite number of tosses can decide.

That $P([w]) = \frac1{2^n}$ we have proved. The rest needs two facts about [length and measure](/read/dev.ana.length.dust.half-a-stick), and here is what they do.

*There is such a probability.* Choose a point of the stick from $0$ to $1$, so that each piece has its length as its chance. Write the point in binary digits. The digits begin with $w$ exactly if the point lies in a certain piece of length $\frac1{2^n}$. So the digits of the point behave like tosses of a coin. This is [the dart that a coin can throw](/read/dev.prob.chance.one-coin.three-friends), read backwards. This uses that one can speak of the length of every set that is made from intervals in the way described.

*There is only one.* Two probabilities that agree on all sets $[w]$ agree on all events. This is so because two sets $[w]$ and $[w']$ meet in one of them or not at all, and a general theorem says that this is enough.

Why do we not simply give a chance to every set of sequences? For finite and for listed sets we did. [Here it can't be done][^all], and so one always has to say which sets are the events.

[^all]: If one accepts the axiom of choice, there are sets of sequences for which no chance fits. One calls two sequences alike if they differ at only finitely many places, and chooses one sequence from each class. Changing finitely many places then carries the chosen set to a list of sets that do not meet and fill $C$. They would all have the same chance, and a list of equal numbers does not have the sum $1$.

::drills beginnings

## Large and without weight

Can a set have the chance zero although it can't be listed? Toss the coin for ever and look at the results in pairs, first with second, third with fourth, and so on. Let $A$ be the event that *each* pair agrees.

:::pause
How likely is it that the first $m$ pairs agree? What does this say about $A$? And how many sequences are in $A$?
+++
Of the $4^m$ words with $2m$ letters $2^m$ have only equal pairs. So the chance is $\frac{2^m}{4^m} = \frac1{2^m}$. The event $A$ is contained in each of these events, so $P(A) \le \frac1{2^m}$ for every $m$. This leaves only $P(A) = 0$.

But write any sequence with each letter doubled, $x_1, x_1, x_2, x_2, \dots$, and you have an element of $A$, and each element of $A$ comes from exactly one sequence like this. So $A$ is as large as the set $C$ of all sequences.
:::

This shows the way in which such chances are calculated. *Look at the beginnings, find a bound for each length, and let the length grow.* An event that asks something of all tosses is contained in the events that ask it only of the first ones.

Now make a rule of your own. Cut the tosses into pairs, and say which pairs are allowed. Then change to the longer blocks. There one cuts the tosses into blocks of the lengths $2, 3, 4, 5, \dots$, and only a block of nothing but heads is forbidden.

::live prob-chance/own-dust

Four allowed pairs forbid nothing. One allowed pair leaves a single sequence. With two or three the set can't be listed, and it is still without weight. It is a [dust like Cantor's](/read/dev.ana.length.dust.half-a-stick).

With the longer blocks something is forbidden for ever, too, and every remaining piece is cut again and again. But this set has a chance of more than one half. *It does not matter how often something is taken away. It matters how much.* The last problem makes this exact.

::drills zero

## So can it happen?

An event of chance $1$ is said to happen *almost surely*. The word "almost" is there for a reason. That heads comes infinitely often happens almost surely, but the sequence without any heads is one of the outcomes. Nothing in it breaks the rules. One can only say that it has no weight.

Then what does the chance zero forbid? Write down one endless sequence today, by any rule you like, and let the coin be tossed tomorrow. The chance that they agree is zero. If you write down a list of endless sequences, one for each day of all time, it is still zero.

:::pause no
You write down "tails for ever". A friend takes care to write down a sequence that looks really wild. Is your friend more likely to be right?
+++
No. Both have the chance $0$, and already for the first ten tosses both have the chance $\frac1{1024}$. It is true that the coin will almost surely look wild. But very many sequences look wild, and your friend has chosen only one of them.
:::

After the tosses, somebody points to the sequence that has come and says: "*This* had the chance zero!" That is right. But nobody had named it before. The target was painted around the arrow after the shot. [Before the tosses][^before] one could only say "one of the sequences will come", and this has the chance one.

[^before]: The same is true of a finite draw. Shuffle a pack of $52$ cards well. The order that you see had the chance $\frac1{52!}$, less than one in $10^{67}$. You need not be surprised. You would be, if you had written it down before.

*The chance zero does not say that something cannot happen. It says that nobody can point to it in advance and hope to be right.*

:::recall guess
Nothing has gone wrong. Each sequence has the chance zero, and one of them comes. If this looked like a contradiction, you had added up zeros without a list. You wrote:
:::

:::write whole-proof proof | A list weighs nothing
Endless tossing of a fair coin has chances that add along sequences of events, and an event that asks for given results at the first $n$ places has the chance $\frac1{2^n}$. Show without looking back:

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

With this the question changes for good. We need no longer stop tossing before we ask. [What do very many tosses together tell?](/read/dev.prob.statistics.glivenko.staircase)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Chances add along lists. If a set cannot be listed, the chances of its single elements may all be zero, and its own chance may still be anything from $0$ to $1$.
- If single outcomes weigh nothing, give chances to events. Begin with those that finitely many steps decide.
- To find the chance of an event about all tosses, bound it by its beginnings.
- The chance zero does not mean "impossible", and the chance one does not mean "without exception". But an event of chance zero, named before, is one on which nobody should bet.
:::

## Problems

::problem x.prob.chance.every-word

:::write dust-with-weight proof | A dust that weighs a half
Toss a fair coin for ever, and cut the tosses into blocks of the lengths $2, 3, 4, 5, \dots$ Let $A$ be the event that none of the blocks consists of heads only.

(a) Show that $A$ contains no set $[w]$. So no finite number of tosses can ever tell you that $A$ will happen.

(b) Show that $A$ is an event, and that $P(A) \ge \frac12$.

(c) With the tool above, forbidding just one of the four pairs in every place made the chance zero. Here something is forbidden infinitely often, too. What is the difference?
+++ hint
(b) How likely is it that at least one of the blocks consists of heads only? If events overlap, take from each the earlier ones away before you add.
+++
(a) Take any finite word $w$. Some whole block lies behind its last letter. Among the sequences that begin with $w$ there is one with heads only in this block. It is not in $A$.

(b) Let $B_k$ be the event that the block of length $k$ shows heads only, for $k = 2, 3, \dots$ It depends on finitely many tosses, and $P(B_k) = \frac1{2^k}$. The union $B$ of all $B_k$ is an event, and so is $A$, its complement. Let $B_k'$ consist of the sequences in $B_k$ that are in none of the earlier ones. The $B_k'$ exclude one another and have the same union, so $P(B) = \sum_k P(B_k') \le \sum_k P(B_k) = \frac14 + \frac18 + \frac1{16} + \cdots = \frac12$. Hence $P(A) \ge \frac12$.

(c) If one of the four pairs is forbidden everywhere, each new pair takes away the same part, a quarter of what is left. After $m$ pairs $\left(\frac34\right)^m$ is left, and this tends to $0$. In the blocks the forbidden parts become small so fast that their sum is only $\frac12$. *What gets a new chance again and again, however often it has failed, and always the same positive one, happens almost surely. If the chances shrink fast enough, it may fail to happen, for ever, and with a positive chance.*
:::
