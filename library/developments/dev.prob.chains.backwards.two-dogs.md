---
id: dev.prob.chains.backwards.two-dogs
title: Can one see whether the film runs backwards?
status: draft
commission: the reading "what-look-like-backwards" of the inquiry "chains" in docs/proposals/levels (issue 3234)
mathematics: dev.prob.chains.backwards.two-dogs/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.prob.chains.share.knight-in-the-corner]
---

A hundred fleas sit on one dog, and beside it sleeps a second dog without any. In each second one of the hundred fleas is chosen, each with the same chance and independently of what happened before, and jumps to the other dog. After a hundred jumps there are on average about $43$ fleas on the second dog.

Somebody has filmed this. Now run the film backwards. Fleas from two dogs gather on one of them, until the other one is free. Nobody would believe it.

Now a second film. Before it begins, each flea chooses its dog by the toss of a fair coin of its own, independently of the others. Then they jump by the same rule.

*Can you see whether this film runs backwards?*

:::write guess line | Write your guess
Is there a way to tell the second film from its reversal? If not, where was the direction of time in the first one?
:::

## One step and the step back

We only count the fleas on the first dog. If there are $j$, the next jump leads to $j - 1$ with the chance $\frac j{100}$ and to $j + 1$ with the chance $\frac{100 - j}{100}$. This is a chain with the states $0, \ldots, 100$.

We ask for films of every length that look the same backwards, in the sense that every course has the same chance as the reversed one. Already in a film with a single step the first and the last state must then have the same distribution. So let the start be drawn from a stationary distribution $\pi$. Then at every time the walker is at $x$ with the chance $\pi_x$.

:::pause
What is the chance to see $x$ first and $y$ in the next moment? What is it in the film that runs backwards?
+++
In the film one sees $x$, then $y$ with the chance $\pi_xp_{xy}$. In the reversed film one sees $x$, then $y$ if in the original $y$ came first and then $x$. This has the chance $\pi_yp_{yx}$.
:::

So if one cannot tell the films apart, it must be true that $\pi_xp_{xy} = \pi_yp_{yx}$ for all $x$ and $y$. *Between any two states as much goes one way as the other.* This is called *detailed balance*, and a chain with it is called *reversible*.

:::pause
Is this enough for longer films? Look at three moments $x, y, z$ with the chance $\pi_xp_{xy}p_{yz}$, and use the balance twice.
+++
First $\pi_xp_{xy} = p_{yx}\pi_y$, so the chance is $p_{yx}\,\pi_yp_{yz}$. Then $\pi_yp_{yz} = p_{zy}\pi_z$, and we get $\pi_zp_{zy}p_{yx}$. This is the chance to see $z, y, x$. *The weight $\pi$ is pushed through the product from the left end to the right one.*
:::

:::atom prob.chains.backwards | The film run backwards
Let a chain begin with a stationary distribution $\pi$. If and only if $\pi_xp_{xy} = \pi_yp_{yx}$ for all $x, y$, every course of states has the same chance as the reversed course. Then no event that one can see in the film changes its chance when the film is run backwards.
:::

And balance helps us to find $\pi$. For if any distribution is in balance, then it is stationary at once: what comes into $y$ is $\sum_x\pi_xp_{xy} = \sum_x\pi_yp_{yx} = \pi_y$.

## The fleas

Now we look for a distribution of the fleas that is in balance. Between $j$ and $j + 1$ fleas we need
$$\pi_j\cdot\tfrac{100 - j}{100} = \pi_{j+1}\cdot\tfrac{j + 1}{100} .$$

:::pause
So $\pi_{j+1}$ is $\frac{100 - j}{j + 1}$ times $\pi_j$. Begin with $\pi_0 = c$ and go on. Do you know these numbers?
+++
$\pi_1 = 100\,c$, $\pi_2 = \frac{100 \cdot 99}2c$, and so on: $\pi_j = \binom{100}jc$. The sum of all binomial coefficients is $2^{100}$, so $\pi_j = 2^{-100}\binom{100}j$. *This is exactly the distribution that arises if each flea tosses a fair coin of its own.*
:::

So for the second film every step is as frequent as the step back. No test can find out in which direction it runs, neither with one film nor with a million.

"Then one only has to wait for a long time, and the first film becomes like the second." This is nearly true, but not quite. Each jump changes the number of fleas on the first dog by one. So this number is even after an even number of jumps and odd after an odd number. [Even and odd are never forgotten](/read/dev.prob.chains.forget.six-starts).

And where was the direction of time in the first film? The rule of the jumps is the same in both. *Only the beginning is different.* A film in which all fleas are on one dog begins with something that is very rare in balance, and it very probably does not end with it. For all $100$ fleas to be together after the last jump, there must be a single flea on one of the dogs before it, and just this one must jump. This has a chance of at most $\frac1{100}$. If at one end of the film all fleas are together and at the other end they are not, we know its direction. In at least $99$ of $100$ such films we can see it.

:::note
*Paul and Tatiana Ehrenfest* invented the dogs in 1907. They wanted to explain why heat flows only one way, although the laws for the single particles look the same backwards.
:::

::drills balance

## Equal heaps and a whirl

Is every chain in balance that has settled? One is tempted to say: if the heaps do not change any more, nothing has a direction.

A walker goes round on three places $0, 1, 2$. In each step they go forward with the chance $\frac34$ and backward with the chance $\frac14$.

:::pause no
Into each place come $\frac34$ of the walkers from one neighbour and $\frac14$ of those from the other one. So the distribution $\left(\frac13, \frac13, \frac13\right)$ is stationary. Does the film look the same backwards?
+++
No. A round $0, 1, 2, 0$ has the chance $\frac13 \cdot \left(\frac34\right)^3$, and the round $0, 2, 1, 0$ has only $\frac13\cdot\left(\frac14\right)^3$. *One way round is $27$ times as frequent as the other.* The heaps are equal, and something flows in a circle all the time.
:::

:::figure whirl
How much goes from place to place in each step, if the walk begins with the stationary distribution. On the left four fleas: always in equal pairs. On the right the walker on three places: a whirl.
:::

"Stationary" says that for each place as much comes in as goes out. "In balance" says this for each *pair* of places. A whirl satisfies the first and not the second.

## Round trips decide

Must one know $\pi$ to see whether there is a whirl? One can go through the states as we did with the fleas. Suppose that every step can also be made in the other direction, and that one can get everywhere. In balance
$$\frac{\pi_y}{\pi_x} = \frac{p_{xy}}{p_{yx}} .$$
So give one state the weight $1$ and calculate from neighbour to neighbour, along the steps that are possible, as one finds the height of each village from the differences of height along the roads.

:::pause
What can go wrong?
+++
Two ways can lead to the same state and give two different values. Then no $\pi$ is in balance. *If all ways agree, all weights are positive, and divided by their sum they are $\pi$.*
:::

Whether [differences come from heights](/read/dev.comb.heights.loops.which-sign-is-wrong) one sees on the round trips. Here quotients take the place of differences, and products take the place of sums.

:::atom prob.chains.round-trips | Kolmogorov's test
Let a chain on finitely many states be irreducible, and let $p_{xy} > 0$ whenever $p_{yx} > 0$. It is in balance with its stationary distribution exactly if for each round trip the product of the chances is the same in both directions.
:::

It is enough to look at the round trips in which no state occurs twice, except that the end is the beginning. For any other round trip can be cut at a repeated state into shorter ones, and a step there and back has the same product in both directions. If the states lie in a row and each step leads at most to a neighbour, there are no round trips of this kind with three or more states, and nothing has to be tested. *So the fleas had no choice.*

::live prob-chains/own-whirl

::drills whirl

## When will the dog be free again?

If the fleas jump for ever, then one day all of them are on the first dog again. This has the chance $1$, because one can get from every state to every state. [The time of the way back](/read/dev.prob.chains.share.knight-in-the-corner) is on average $\frac1{\pi_{100}} = 2^{100}$ jumps, and this is more than $10^{30}$.

With one jump in each second this is more than a million million times the age of the universe. So the film in which the fleas gather on one dog is not impossible. And it need not take so long: with the chance $\frac1{100}$ the second jump already brings the first flea back. But suppose that now $50$ fleas are on each dog. In balance the way from $50$ to $100$ in $t$ jumps is as frequent as the way back, so $\pi_{50}$ times the chance of the first is $\pi_{100}$ times the chance of the second. So for each later second the chance that all are on the first dog is at most $\frac{\pi_{100}}{\pi_{50}} = 1 / \binom{100}{50}$. Add this up over the next $10^{10}$ seconds, more than $300$ years. The chance to see it at all in this time is less than $10^{-18}$. *Everything comes back, and hardly anybody will see it.*

:::write whole-proof proof | Three states
A chain has the states $1, 2, 3$, and all $p_{xy}$ with $x \ne y$ are positive. Show that there is a distribution $\pi$ with $\pi_xp_{xy} = \pi_yp_{yx}$ for all $x, y$ exactly if
$$p_{12}\,p_{23}\,p_{31} = p_{13}\,p_{32}\,p_{21} .$$
+++ hint
For one direction multiply three equations. For the other one begin with $\pi_1$ and calculate the rest.
+++
Suppose that $\pi$ is in balance. No $\pi_x$ is $0$. For if one were $0$, the equations would make the others $0$ as well, and the sum would not be $1$. Multiply the equations $\pi_1p_{12} = \pi_2p_{21}$, $\pi_2p_{23} = \pi_3p_{32}$ and $\pi_3p_{31} = \pi_1p_{13}$, and divide by $\pi_1\pi_2\pi_3$. This gives $p_{12}p_{23}p_{31} = p_{21}p_{32}p_{13}$.

Suppose now that the products are equal. Let $h_1 = 1$, $h_2 = \frac{p_{12}}{p_{21}}$ and $h_3 = \frac{p_{13}}{p_{31}}$. Then the pairs $1, 2$ and $1, 3$ are in balance. For the pair $2, 3$ we need $h_2p_{23} = h_3p_{32}$, that is
$$\frac{p_{12}\,p_{23}}{p_{21}} = \frac{p_{13}\,p_{32}}{p_{31}} ,$$
and this is the assumption. Divide $h$ by its sum. For $x = y$ there is nothing to show.
:::

:::recall guess
The second film and its reversal cannot be told apart, by no test at all. The direction of the first film did not lie in the rule of the jumps, but in its unusual beginning. If you said that chance itself has a direction, then the walker on three places shows what is right about it: a rule can have a direction, too, but only if it has a round trip on which the products are different. This was your guess:
:::

This can also be turned round. One may wish for a distribution first, and then build a chain that is in balance with it. In this way one can [draw from a set that nobody can list](/read/dev.prob.chains.sample.hundred-cells).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find what stays, first look for balance between every two states. It is only one equation for each pair.
- Heaps that do not change can hide a whirl.
- If one can get everywhere and each step is also possible backwards, a whirl shows itself on round trips, and one need not know the stationary distribution to find it.
- A rule can be the same in both directions of time, and still a film can have a direction, because of its beginning.
:::

## Problems

:::write reversed proof | The reversed film is a chain, too
Let $\pi$ be the stationary distribution of an irreducible chain on finitely many states. Then all $\pi_x$ are positive. Let $\hat p_{xy} = \frac{\pi_yp_{yx}}{\pi_x}$.

(a) Show that the numbers $\hat p_{xy}$ are the chances of a chain and that $\pi$ is stationary for it, too.

(b) Let both chains begin with $\pi$. Show that for each length the films of the first chain, run backwards, have the same chances as the films of the second chain. What is it for the walker on three places?
+++ hint
For (b) push the weight $\pi$ through the product, as in the text.
+++
(a) The numbers are not negative, and $\sum_y\hat p_{xy} = \frac1{\pi_x}\sum_y\pi_yp_{yx} = \frac{\pi_x}{\pi_x} = 1$. And $\sum_x\pi_x\hat p_{xy} = \sum_x\pi_yp_{yx} = \pi_y$.

(b) The course $x_k, \ldots, x_1, x_0$ of the reversed film has the chance $\pi_{x_0}p_{x_0x_1}\cdots p_{x_{k-1}x_k}$. As $\pi_xp_{xy} = \pi_y\hat p_{yx}$, this is $\pi_{x_k}\hat p_{x_kx_{k-1}}\cdots\hat p_{x_1x_0}$, step by step as in the text. For the walker on three places $\pi$ is the same everywhere, so $\hat p_{xy} = p_{yx}$. The reversed walker goes backward with the chance $\frac34$. *Every film that begins with $\pi$ also follows a rule when it is run backwards. Only for chains in balance it is the same rule.*
:::

:::write cut proof | Nothing gets lost at a border
Divide the states of a chain with a stationary distribution $\pi$ into two parts $A$ and $B$. Show that in each step as much goes from $A$ to $B$ as from $B$ to $A$:
$$\sum_{x \in A,\,y \in B}\pi_xp_{xy} = \sum_{x \in B,\,y \in A}\pi_xp_{xy} .$$
Conclude that a chain is in balance if its states lie in a row and each step leads at most to a neighbour.
+++ hint
How much is in $A$ before and after the step?
+++
Before the step $A$ has the weight $\sum_{x \in A}\pi_x$, and after it the same, since $\pi$ is stationary. What stays in $A$ is the same in both accounts. So what goes out of $A$ is equal to what comes in, and this is the claim.

In a row cut between $j$ and $j + 1$. Only the steps between these two states cross the border. So $\pi_jp_{j,j+1} = \pi_{j+1}p_{j+1,j}$. For two different states that are not neighbours both sides are $0$, and for $x = y$ they are the same number.
:::

:::write mean proof | Where the number 43 comes from
Let $m_t$ be the average number of fleas on the first dog after $t$ jumps, for $100$ fleas. Show that $m_{t+1} - 50 = 0.98\,(m_t - 50)$. How many fleas are on average on the second dog after $100$ jumps, if all begin on the first one?
+++ hint
If there are $j$ fleas, what is the average after the next jump?
+++
From $j$ fleas the average after the jump is $j - \frac j{100} + \frac{100 - j}{100} = j + 1 - \frac j{50}$. This is $0.98\,j + 1$, a number times $j$ plus a constant. If we take the mean over all $j$ with their chances, the factor and the constant can be taken out: $m_{t+1} = 0.98\,m_t + 1$. As $50 = 0.98\cdot50 + 1$, the difference is $m_{t+1} - 50 = 0.98\,(m_t - 50)$.

With $m_0 = 100$ we get $m_{100} = 50 + 50\cdot0.98^{100} \approx 56.6$. So about $43.4$ fleas are on the second dog. *The average settles, although the number itself is even and odd in turn.*
:::
