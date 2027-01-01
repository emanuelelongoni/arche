---
id: dev.prob.chance.one-coin.three-friends
title: Can one fair coin imitate every chance?
status: draft
commission: the reading "what-can-one-coin-imitate" of the inquiry "chance-means" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.chance.one-coin.three-friends/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.no-equal-weights.mine-or-yours, dev.prob.chance.tail-sum.double-until-you-win]
---

Three friends have one piece of cake and one fair coin. They want to choose one of them, each with the same chance. Its tosses are independent of each other, heads and tails are equally likely each time, and nothing else is left to chance. It is late, so before the first toss they want to agree on how many tosses there will be.

:::write guess line | Your guess
What is the smallest number of tosses with which it can be done?
:::

## In advance

Two tosses have four results, $HH$, $HT$, $TH$, $TT$. They cannot be shared out equally among three people. Three tosses have eight results, four have sixteen.

:::pause
Is there any number $n$ of tosses that works?
+++
No. There are $2^n$ words of $n$ tosses, all equally likely. If the first friend is chosen for $a$ of these words, their chance is $\frac a{2^n}$. For $\frac a{2^n} = \frac13$ one would need $3a = 2^n$. But $3$ does not divide a power of $2$.
:::

This also covers a plan that sometimes stops early, as long as it never takes more than $n$ tosses. One goes on tossing up to $n$ without looking, and nothing changes.

So one coin cannot choose among three friends. Is this the end? One word did all the work: "in advance".

:::pause
Drop the wish to know the number of tosses beforehand. Find a way for the three friends.
+++
Toss twice. $HH$ is for the first friend, $HT$ for the second and $TH$ for the third. If $TT$ comes, begin again.
:::

In every round each friend has the same chance $\frac14$. And nothing is left over for playing for ever, since $m$ rounds fail with the chance $\frac1{4^m}$, which falls below every bound. So each has $\frac13$.

In passing, the friends have added up an endless sum without any calculation. The first friend is chosen in the first round, or in the second, or in the third, and so on. So $\frac14 + \frac1{16} + \frac1{64} + \cdots = \frac13$.

How long does it take? The first round takes place for certain, the second one with the chance $\frac14$, the third with $\frac1{16}$. [The mean of a waiting time is the sum of the chances that one gets so far](/read/dev.prob.chance.tail-sum.double-until-you-win). So there are $1 + \frac14 + \frac1{16} + \cdots = \frac43$ rounds on average, and $\frac83$ tosses. *The number of tosses has no bound, and still it is less than three on average.*

## Any chance you like

Now somebody asks for more. You are to say yes with the chance $p$ and no otherwise, where $p$ is any number from $0$ to $1$, say $p = \frac1\pi$. You have only the coin. The way of the three friends doesn't help here. They chose some of several equally likely results, and this only gives fractions, which $\frac1\pi$ is not.

Here is a thought from another side. If you could throw a dart at the stick from $0$ to $1$, with the same chance for all pieces of the same length, you would say yes if it lands to the left of $p$. Let the coin throw the dart. [The first toss says in which half it lands, the second in which half of this half, and so on.][^halves] (A dart exactly on the border of two pieces might be counted to either of them. This has the chance $0$, as we shall see, and we leave it aside.)

[^halves]: ![halves]
  The stick and the mark at $p = \frac13$. Heads takes the right half of what is left, tails the left one. As soon as $p$ is not in the piece, one can stop.

To know the place of the dart exactly, one would have to toss for ever. *But nobody asked where the dart is. The question is only on which side of $p$ it is.*

:::pause
When can you stop?
+++
As soon as the piece in which the dart lies does not contain $p$ any more. If the piece is to the left of $p$, say yes, and if it is to the right, say no. Let the middle of a piece belong to its right half, and let $p < 1$. Then after each toss exactly one of the two halves contains $p$. So each toss ends the matter with the chance $\frac12$. (For $p = 1$ always say yes.)
:::

So for $p < 1$ you need two tosses on average, and it doesn't matter which $p$ you were given. You need not even know $\frac1\pi$. Each toss asks for one more of its binary digits, and on average two are enough.

::live prob-chance/own-dart

To write this down, use binary digits. Every $p$ from $0$ to $1$ is a sum

$$p = \frac{b_1}2 + \frac{b_2}4 + \frac{b_3}8 + \cdots \qquad \text{with digits } b_k = 0 \text{ or } 1 .$$

For $\frac13$ the digits are $0, 1, 0, 1, 0, 1, \dots$, and it was the friends who showed us this, with their sum $\frac14 + \frac1{16} + \frac1{64} + \cdots$. Every $p$ has such digits. For $p < 1$ halve the stick again and again, and write $0$ if $p$ lies in the left half of the piece and $1$ if it lies in the right one, where the middle belongs to the right half. After $n$ steps the left end of the piece is $\frac{b_1}2 + \dots + \frac{b_n}{2^n}$, and $p$ is less than $\frac1{2^n}$ away from it. So the sum is $p$. For $p = 1$ take only ones. The digits say where $p$ lies, and the tosses say where the dart lies. *Stop at the first place where the two differ.*

:::atom prob.chance.one-coin | One coin is enough
Let $p$ be a number from $0$ to $1$, with binary digits $b_1, b_2, b_3, \dots$ Toss a fair coin, and write $1$ for heads and $0$ for tails. Stop at the first toss that differs from the digit at its place. If this digit is $1$, say yes, and if it is $0$, say no.

Then you say yes with the chance $p$, and you need two tosses on average, whatever $p$ is.

But if at most $n$ tosses are allowed, the chance of yes is always a fraction $\frac a{2^n}$ with a whole number $a$.
:::

This is the dart again. Let it lie at $\frac{c_1}2 + \frac{c_2}4 + \cdots$, where $c_k$ is the toss number $k$, written as $1$ or $0$. If the first difference is a digit $1$ and a toss $0$, the dart does not lie to the right of $p$, and the answer is yes. If it is a digit $0$ and a toss $1$, the dart does not lie to the left of $p$, and the answer is no. (That it lies exactly at $p$ has the chance $0$. For if two different rows of tosses lead to the same place, then after the first difference the smaller one has only heads and the larger one only tails. So at most two rows lead to $p$. And a single row has at most the chance $\frac1{2^n}$ for every $n$, so it has the chance $0$.)

:::pause
Prove it by counting words. For how many words of $k$ tosses does one stop exactly at toss $k$? What is the sum of the chances of all words that end with yes?
+++
For exactly one word: the digits $b_1, \dots, b_{k-1}$, followed by the wrong one in the place $k$. It is one of $2^k$ equally likely words. So one stops at toss $k$ with the chance $\frac1{2^k}$. The sum of all these is $1$, so nothing is left for playing for ever.

The word that ends at toss $k$ means yes exactly if $b_k = 1$. So the chance of yes is the sum of $\frac1{2^k}$ over all $k$ with $b_k = 1$. This is $\frac{b_1}2 + \frac{b_2}4 + \cdots = p$.

At least $k$ tosses are needed if the first $k - 1$ all agreed with the digits. The chance is $\frac1{2^{k-1}}$, and $1 + \frac12 + \frac14 + \cdots = 2$.
:::

*For each length there is exactly one word that stops. The digits of $p$ decide which word it is, and whether it means yes.*

If $p$ is a fraction like $\frac12$ or $\frac38$, there are [two rows of digits][^twice] for it, and either will do.

[^twice]: $\frac12$ is $0.1000\ldots$ and also $0.0111\ldots$ in binary form. One toss would be enough here. The recipe does not notice this, and still says yes with the chance $\frac12$.

[One endless row of tosses never stops][^never], the one that agrees with $p$ at every place.

[^never]: Its chance is $0$, and still it is one of the possible rows. [How can this be?](/read/dev.prob.chance.endless.whatever-comes)

::drills imitate

## The same rounds again

The friends needed $\frac83$ tosses on average. The dart needs only two, but it answers only yes or no. Where do the other two thirds of a toss go?

:::pause
Let yes mean "the first friend", and throw the dart with $p = \frac13$, so with the digits $0, 1, 0, 1, \dots$ Write down the first few words at which you stop, and what they say. Do you recognise the rounds?
+++
$H$ says no, $TT$ says yes, $THH$ says no, $THTT$ says yes, and so on. So $TH$ means "begin again", and $TT$ chooses the first friend. And if a round begins with $H$, the answer is no at once.
:::

These are the friends' rounds, with other names for the words, and one difference. If a round begins with $H$, the first friend is out, and *a second toss would only tell which of the other two gets the cake. Nobody asked for that.* This saves a toss if the last round begins with $H$, so with the chance $\frac23$. And $\frac83 - \frac23 = 2$.

Can one save still more? No, if $p$ is not of the form $\frac a{2^n}$. The reason is the very one that stopped the friends at the beginning. Take any procedure that says yes with the chance $p$ and no otherwise. After $n$ tosses there are $2^n$ words. Let $a$ of them already mean yes, and $b$ of them no. Then $\frac a{2^n} \le p$ and $\frac b{2^n} \le 1 - p$. Equality is impossible, for $p$ is not such a fraction. So $a + b < 2^n$, and *at least one word is still open*. More than $n$ tosses are needed with at least the chance $\frac1{2^n}$, for every $n = 0, 1, 2, \dots$ The mean is at least $1 + \frac12 + \frac14 + \cdots = 2$.

*What was impossible in advance has become a price, and the price is two tosses.*

## A coin that nobody trusts

Now the friends find out that their coin is bent. It shows heads with some chance $p$, and nobody knows $p$. They only trust that both sides can come up, $0 < p < 1$, that the chance of heads is the same at each toss, and that the tosses do not influence one another, which is called *independence*. With $q = 1 - p$, a word with $h$ heads and $t$ tails then has the chance $p^hq^t$.

Can one make a fair toss from it?

:::pause
Look for two words that are equally likely, whatever $p$ is.
+++
$HT$ has the chance $pq$, and $TH$ has the chance $qp$. These are equal.
:::

So toss twice. If $HT$ comes, call it heads, and if $TH$ comes, call it tails. If both tosses agree, forget them and [begin again][^tree]. John von Neumann published this trick in 1951. *One does not have to know how unfair the coin is. It is enough to know a symmetry of its words, the exchange of the two tosses.*

[^tree]: ![rounds]
  A round with $p = \frac7{10}$, as a square. The two shaded pieces $HT$ and $TH$ have the same area. After one of the other two one begins again.

:::atom prob.chance.fair-from-unfair | Fair tosses from a bent coin
A coin shows heads with an unknown chance $p$, where $0 < p < 1$, and its tosses are independent. Let $q = 1 - p$. Toss in rounds of two, and stop after the first round with two different results. Then $HT$ and $TH$ are this round with the chance $\frac12$ each, and one needs $\frac1{pq}$ tosses on average.
:::

:::pause
Prove it. With which chance does a round end the matter? What is the average for $p = \frac12$, and what for $p = \frac1{10}$?
+++
A round gives two equal results with the chance $r = p^2 + q^2$, and two different ones with $2pq = 1 - r > 0$. The procedure ends in round $m$ with $HT$ exactly if the first $m - 1$ rounds failed and round $m$ is $HT$. The chance is $r^{m-1}pq$, and for $TH$ it is the same. The sum over all $m$ is $\frac{pq}{1 - r} = \frac12$ for each.

Round $m$ takes place with the chance $r^{m-1}$. So there are $1 + r + r^2 + \cdots = \frac1{1 - r} = \frac1{2pq}$ rounds on average, each with two tosses.

For $p = \frac12$ this is $4$, and for $p = \frac1{10}$ it is $\frac{100}9$, about $11$. Unfair coins are slow, but never wrong.
:::

For the next fair toss begin anew with tosses that have not been used. Whatever has come so far, they are independent of it. So the next result is again $HT$ or $TH$ with the chance $\frac12$ each, whatever the results before were, and all words of $k$ results are equally likely. So a bent coin makes independent fair tosses, and fair tosses make every chance. *A coin that nobody knows can say yes with the chance $\frac1\pi$ exactly.*

For a fair result it is enough that in each round $HT$ and $TH$ are equally likely, whatever came in the rounds before, and that a round with two different results comes at last with the chance $1$. A coin whose tosses influence one another can break this.

:::pause no
A machine tosses. Heads and tails are equally frequent in the long run. But each result has the chance $\frac9{10}$ to be the same as the one before, whatever came earlier, and the first result is heads. Is the trick still fair if one uses the results in pairs, first with second, third with fourth?
+++
No. The first pair begins with $H$, so it can never be $TH$. And after $HH$ the next pair most probably begins with $H$ again. Let $x$ be the chance that the trick ends with $HT$ if the next pair begins with $H$, and $y$ the same if it begins with $T$. If it begins with $H$, it is $HT$ with the chance $\frac1{10}$. Otherwise it is $HH$, and the pair after it begins with $H$ or $T$ with the chances $\frac9{10}$ and $\frac1{10}$. In the same way one goes on from $T$. So
$$x = \tfrac1{10} + \tfrac{81}{100}x + \tfrac9{100}y , \qquad y = \tfrac9{100}x + \tfrac{81}{100}y .$$
The second equation gives $y = \frac9{19}x$, and then the first one gives $x = \frac{19}{28}$, about two thirds.
:::

Is the machine useless, then? No. There is a bent coin in it, in another place.

:::pause
Write $S$ if a result is the same as the one before, and $D$ if it is different. How likely is a word of these letters?
+++
Each letter is $S$ with the chance $\frac9{10}$, whatever came earlier. So a word with $s$ letters $S$ and $d$ letters $D$ has the chance $\left(\frac9{10}\right)^s\left(\frac1{10}\right)^d$. These are independent tosses of a bent coin, and $SD$ and $DS$ are equally likely.
:::

The results influence one another. The *changes* do not, so the trick works on them.

::drills bent

:::write whole-proof proof | Every chance from one coin
Let $p = \sum_{k \ge 1} \frac{b_k}{2^k}$ with $b_k \in \{0, 1\}$. Describe a procedure with a fair coin that says yes with the chance $p$ and needs two tosses on average. Prove both claims without looking back.
+++ hint
At which toss do you stop, and for how many words of this length?
+++
Write $1$ for heads and $0$ for tails. Stop at the first toss $c_k \ne b_k$, and say yes if $b_k = 1$.

One stops at toss $k$ exactly for the word $b_1, \dots, b_{k-1}, 1 - b_k$. This is one of $2^k$ equally likely words, so the chance is $\frac1{2^k}$. The sum over all $k$ is $1$, so one stops with the chance $1$.

The answer is yes if one stops at a place with $b_k = 1$. So its chance is $\sum_k \frac{b_k}{2^k} = p$.

At least $k$ tosses are needed with the chance $\frac1{2^{k-1}}$, and the sum of these chances is the mean, $1 + \frac12 + \frac14 + \cdots = 2$.
:::

:::recall guess
No number that is fixed in advance is enough. Without this wish the friends need less than three tosses on average. You wrote:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- With at most $n$ tosses of a fair coin one gets only chances of the form $\frac a{2^n}$. If one may go on as long as needed, one gets every chance, with two tosses on average.
- Do not find out more than you need. Ask on which side of $p$ the dart lies, and not where.
- If something is impossible, look for the word in the wish that makes it so. Here it was "in advance". Without it, the same proof tells the price.
- From an unfair source take two results that are equally likely in each round, whatever the rounds before have shown, and throw the rest away. One of the two must come at last with the chance $1$. If the tosses influence one another, look for something in them that does not.
:::

## Problems

::problem x.prob.chance.die-from-coin

:::write no-faster proof | No faster way for three friends
The three friends need $\frac83$ tosses on average with their rounds of two tosses. Show that no way with a fair coin is faster, if it ends with the chance $1$ and gives each of them the chance $\frac13$. For yes and no we counted the words that are still open. Here are three answers in place of two.

(a) Let $r_n$ be the chance that nothing is decided after $n$ tosses, for $n = 0, 1, 2, \dots$ Express the average number of tosses by these numbers.

(b) After $n$ tosses, let the first friend be already chosen with the chance $d_n$. Why is $d_n \le \frac13$, and why is $2^nd_n$ a whole number? What is the largest value that $d_n$ can have, for even and for odd $n$?

(c) Conclude.
+++ hint
(b) $2^n - 1$ is divisible by $3$ for even $n$, and $2^n - 2$ for odd $n$.
+++
(a) At least $n + 1$ tosses are needed exactly if nothing is decided after $n$. So the average is $r_0 + r_1 + r_2 + \cdots$, as for every waiting time.

(b) Whoever is chosen stays chosen, so $d_n \le \frac13$. Whether the first friend is already chosen depends only on the first $n$ tosses, and $2^nd_n$ counts the words for which it is so. This whole number is at most $\frac{2^n}3$. The powers $1, 2, 4, 8, \dots$ have the remainders $1, 2, 1, 2, \dots$ after division by $3$. So $2^nd_n \le \frac{2^n - 1}3$ for even $n$, and $2^nd_n \le \frac{2^n - 2}3$ for odd $n$. The rounds of two tosses reach both bounds. After $2m$ tosses, and also after $2m + 1$, exactly $m$ rounds are over, and $d_{2m} = d_{2m+1} = \frac13\left(1 - \frac1{4^m}\right)$. So the largest values are $\frac13\left(1 - \frac1{2^n}\right)$ for even $n$ and $\frac13\left(1 - \frac2{2^n}\right)$ for odd $n$.

(c) The same holds for the other two friends. So $r_n \ge 1 - 3 \cdot \frac{2^n - 1}{3 \cdot 2^n} = \frac1{2^n}$ for even $n$, and $r_n \ge \frac2{2^n}$ for odd $n$. The average is at least
$$\left(1 + \tfrac14 + \tfrac1{16} + \cdots\right) + \left(\tfrac22 + \tfrac28 + \tfrac2{32} + \cdots\right) = \tfrac43 + \tfrac43 = \tfrac83 .$$

*The same count works for a die. The remainders of $1, 2, 4, 8, 16, \dots$ after division by $6$ are $1, 2, 4, 2, 4, \dots$ They give $1 + 1 + 1 + \frac14 + \frac14 + \frac1{16} + \frac1{16} + \cdots = \frac{11}3$. So the clever way in the first problem cannot be improved either. That one can always reach such a bound was shown by Donald Knuth and Andrew Yao in 1976.*
:::
