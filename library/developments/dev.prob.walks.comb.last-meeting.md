---
id: dev.prob.walks.comb.last-meeting
title: Do two walkers meet again and again?
status: draft
commission: the reading "do-two-walkers-meet-again" of the inquiry "walks" in docs/proposals/levels (docs/commissions/trust-2026-12/10-chance-and-nets.md)
mathematics: dev.prob.walks.comb.last-meeting/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

George Pólya liked to walk in the woods, and once he kept running into the same young couple. It happened so often that he was embarrassed: it must have looked as if he were following them. He was not. How likely was it, he asked himself, that people who wander about without a plan meet again and again by accident?

Let two walkers wander through a town whose streets form endless squared paper. Both start at the same corner. Every minute each of them goes to one of the four neighbouring corners, each with the chance $\tfrac14$, and neither cares about the other. They *meet* when both are at the same corner at the same moment.

For a single walker the matter is known: surely, that is with the chance $1$, he comes home, and then again, and so on [without end][^home]. What about two?

[^home]: Pólya's theorem. It holds on the line and on squared paper, and it fails in space, where a walker comes home for a last time.

## Watching the difference

Do not look at the two walkers. Look at the arrow from one to the other. At the start it has length zero, and at each moment it changes by the step of the second walker minus the step of the first. All these changes are independent, and all have the same law. So the arrow is itself a walker, with a larger choice of steps, and "the two meet" means "the arrow is home".

Is the arrow surely home again and again? A step backwards is as likely as a step forwards. So the first walker's steps, turned round, are steps of the same kind, and the arrow after $n$ minutes has the same law as *one* walker after $2n$ minutes. If one walker is at home often enough, so is the arrow. On squared paper two walkers surely meet infinitely often.

The argument needs a town in which "the difference of two places" makes sense. Every corner must look like every other one. Now let us close some streets.

:::figure comb
The comb. All streets from east to west are closed, except those on one avenue. Two walkers have left the same corner of the avenue and made three hundred steps each. The large points are the corners where they met.
:::

What is left is a *comb*. Its teeth are the streets from north to south, and they hang together only at the avenue. Whoever is in a tooth has two neighbouring corners, and whoever is on the avenue has four. The *height* of a corner is its distance from the avenue.

A single walker still surely comes home, again and again: [closing streets][^closing] cannot destroy a certain return.

[^closing]: This is a theorem of its own, [Closing streets does not help to lose a walker](/atom/prob.walks.fewer-streets). It compares least values of sums of squares, and closed streets only take terms away.

:::write guess line
Two walkers start together on the comb. Will they surely meet again and again, as on squared paper? Guess in one line, and say what makes you think so.
:::

## How often on average?

The difference of two places has lost its sense here: a step to the east is possible only on the avenue. But one can still compute how often they meet on average, counting the start as the first meeting. Add up, for all moments, the chance that they are together.

The chance that both are at the corner $z$ after $n$ steps is the square of the chance that one of them is there. On the comb a way there and the same way back have chances that [differ by a factor of at most two][^back]. So the square is, up to this factor, the chance to go from home to $z$ in $n$ steps and back in $n$ more. Adding over all $z$, one finds: the chance to meet after $n$ steps is at least half the chance that one walker is home after $2n$ steps.

[^back]: A way from $a$ to $z$ has the chance $\tfrac1{d(a)}\cdots$, one factor for each corner that is left. On the way back the corner $a$ is not left, but $z$ is. The other factors are the same. The numbers $d$ of streets are $2$ or $4$.

A walker who surely comes home again and again is home infinitely often on average. So half of that is infinite, too. *On average the two walkers meet infinitely often.*

:::pause no
Does this settle the question? Must something that happens infinitely often on average surely happen infinitely often?
+++
No. Toss a coin until it shows heads for the first time. If this takes $k$ tosses, you get $2^k$ presents. This has the chance $\tfrac1{2^k}$, so each $k$ contributes one present to the average, and the average is infinite. But the chance that heads comes up at some time is $1$, and then you get only finitely many presents.
:::

::drills mean

So an infinite average may come from few very lucky cases. Watch the average grow. After a hundred steps it is $3.3$, after a thousand $5.4$, after [ten thousand][^growth] $8.9$. It grows without bound, but who contributes to it?

[^growth]: ![growth]
  The average number of meetings, start included, after $10$, $100$, $1000$ and $10\,000$ steps (full points). The hollow points show an average weight, which will be explained soon.

## Meetings come in crowds

Suppose the two have just met far up in a tooth, at the height $h$. What happens next? For a long time neither of them notices that there is an avenue. They walk up and down on a line, and two fair walkers on a line meet often. A walk of $m$ steps leads typically about $\sqrt m$ away from its start. So they have about $h^2$ steps before one of them may reach the avenue, and in this time they [meet about $h$ times][^root].

[^root]: ![crowd]
  Two walkers who have met at the height $10$, followed for a hundred steps, with their meetings. After $m$ steps the two are together with a chance of about $\tfrac{0.56}{\sqrt m}$. Add this up for $m = 1, \dots, h^2$, and you get about $1.1\,h$. The avenue takes a little away.

So two walkers who meet at the height $100$ meet, on average, about a hundred times more, all in the same tooth and before either of them sees the avenue. Such crowds are rare, but they are large, and the average counts every single meeting. This is how it can become infinite although nothing is certain.

## Count a crowd as one

We should count crowds and not meetings. But where does one crowd end and the next begin? There is a way around this question. Give each meeting a *weight*: a meeting at the height $h$ gets the weight $\tfrac1h$, and a meeting on the avenue gets the weight $1$. Then a crowd at the height $h$, with about $h$ meetings, has a total weight of about $1$. It does not matter how high up it is.

::live prob-walks/meeting-crowd

This can be made exact. If the two are together at any corner, the weights of this meeting and of all later ones add up, on average, to at least some fixed number $c > 0$. One can [take $c = \tfrac1{23}$][^fixed], which is far from the best.

[^fixed]: Let the two be at the height $h$. For $m \le \tfrac18h^2$ they are together after $m$ steps, with neither having come to the avenue or to the height $2h$, with a chance of at least $\tfrac1{4\sqrt m}$. Each such meeting weighs more than $\tfrac1{2h}$. Add all this up.

Why is that useful? Suppose that we could show that the *average total weight* of all meetings is finite. Let $r_N$ be the average weight of all meetings after the moment $N$. Then $r_N$ is as small as we like, if $N$ is large. Now wait until the two meet for the first time after $N$. If this happens, then from there on a weight of at least $c$ is to be expected. Therefore

$$c \cdot P(\text{they meet after } N) \;\le\; r_N .$$

The right side tends to zero, and so does the left one. If they met infinitely often, they would meet after every $N$. So this has the chance zero.

:::pause
Try the same with the number of meetings in place of the weight. Which half of the argument is still true, and which one breaks down?
+++
A meeting promises at least one meeting, namely itself. So the first half holds with $c = 1$. But the average number of meetings after $N$ is infinite for every $N$, and the inequality says nothing. The weights are chosen so that both halves hold: large enough for a promise, and small enough for a finite sum.
:::

::drills weights

## Through a gate

It remains to show that the average total weight is finite. For this we need the chance that the two meet after $n$ steps at the height $h$. Three things must agree: the height of the first walker must be $h$, the height of the second must be $h$, and they must be in the same tooth.

How does the height of one walker move? In a tooth it goes up or down by one, with equal chances. On the avenue half of the streets lead along it, and the height stays $0$. The other half lead into a tooth, up or down, and the height becomes $1$. So it is not quite a fair walk. But it can be made from one.

Take a fair walk on the whole numbers, and [put a gate][^gate] between $0$ and $1$. The height is the number of steps that one is away from the gate: $0$ at the places $0$ and $1$, then $1$ at the places $-1$ and $2$, and so on. From a place beside the gate one step leads away from it, and the other leads through it. Going through the gate does not change the height, and this is the step along the avenue. So *each time the fair walk goes through the gate, the walker on the comb goes one step along the avenue*, to the east or to the west.

[^gate]: ![gate]
  Below, the fair walk on the line. Above, the height that belongs to each place.

:::atom prob.walks.gate | The walker on the comb, seen through a gate
After $n$ steps no height has a larger chance than $\tfrac1{\sqrt{n+1}}$. And the chance that the walker has made fewer than $k$ steps along the avenue is at most $k\sqrt{\tfrac kn}$.
:::

Both come from the fair walk. After $n$ steps it is at a given place with a chance of at most $\tfrac1{\sqrt{n+1}}$, and of the two places with the height $h$ only one can be reached, since one is even and the other odd. For the second claim, look at the time between two passages of the gate. It is seldom long: it exceeds $t$ with a chance of at most $\tfrac1{\sqrt{t+1}}$. If the gate is passed fewer than $k$ times in $n$ steps, one of the first $k$ waiting times must be longer than $\tfrac nk$.

::drills gate

## Three things must agree

Now we put the three conditions together. The two walkers are independent. So both have the height $h$ after $n$ steps with a chance of at most $\tfrac1{\sqrt n} \cdot \tfrac1{\sqrt n} = \tfrac1n$.

This alone would not be enough. There are up to $n$ possible heights, with the weights $1, 1, \tfrac12, \tfrac13, \dots$, and these add up to at most $2 + \ln n$. So the average weight of a meeting after $n$ steps would be at most $\tfrac{2 + \ln n}n$, and the sum of these numbers over all $n$ is infinite.

But they must also be in the same tooth. Each of them has gone to and fro on the avenue, and usually many times. If the two together have made $j$ steps along the avenue, they are in the same tooth with a chance of at most $\tfrac1{\sqrt{j+1}}$. By the gate, $j$ is seldom smaller than $n^{1/4}$. So the third condition gives another small factor. How small it is does not matter much, as long as it is a power of $n$. Let $p_n(h)$ be the chance that they are together after $n$ steps, at the height $h$. With [some care][^care] one gets for $n \ge 2$

$$p_n(h) \;\le\; \frac7{n^{9/8}} .$$

[^care]: The first height and the steps along the avenue belong to the same walker, so they are not independent. Therefore count the steps along the avenue only in the first half of the time. Whatever happens there, a given height at the end still has a chance of at most $\sqrt{\tfrac2n}$.

Now the average weight of a meeting after $n$ steps is at most $\tfrac{7\,(2 + \ln n)}{n^{9/8}}$, and the sum over all $n$ is finite. The exponent is only a little larger than $1$. It is the avenue that saves us.

:::atom prob.walks.comb | Two walkers on the comb
On the comb each walker surely comes home again and again. Two independent walkers surely meet only finitely often, wherever they start. If they start together, the average number of their meetings is infinite.
:::

:::note
*Who found it.* Manjunath Krishnapur and Yuval Peres, "Recurrent graphs where two independent random walks collide finitely often", 2004. They cut time and height into blocks and count the blocks. The story of the walk in the woods is quoted there from Pólya's own account.
:::

:::recall guess
This was your guess. Each of the two comes home infinitely often, and still one day they see each other for the last time.
:::

## What the comb has and the grid has not

On squared paper two walkers cannot part for ever, and on the comb they do. What makes the difference?

When two walkers meet, everything begins anew. Let $q$ be the chance that they will meet again. If all corners look alike, $q$ is the same after each meeting. Then at least $k$ further meetings have the chance $q^k$, and for $q < 1$ the average number of meetings would be $1 + q + q^2 + \dots = \tfrac1{1-q}$, a finite number. But the average is infinite whenever a single walker surely comes home. So $q = 1$, and they meet again and again.

On the comb $q$ depends on the height. High up in a tooth it is nearly $1$, and on the avenue it is smaller. The large average comes from the heights, and at each return to the avenue the two may lose each other.

::drills alike

:::write whole-proof proof | The last meeting, from memory
Two walkers start together on the comb. Suppose you know already that the chance to meet after $n \ge 2$ steps at the height $h$ is at most $\tfrac7{n^{9/8}}$, and that from any common corner the average weight of all meetings, this one included, is at least $c > 0$. Show that they surely meet only finitely often.
+++ hint
Which weight has a meeting at the height $h$? How large can the height be after $n$ steps?
+++ hint
Look at the first meeting after the moment $N$, and at the average weight that is to be expected from there on.
+++
A meeting at the height $h \ge 1$ has the weight $\tfrac1h$, and a meeting on the avenue the weight $1$. Let $w_n$ be the weight of the meeting after $n$ steps, and $w_n = 0$ if there is none.

*The average total weight is finite.* After $n$ steps the height is at most $n$. So for $n \ge 2$ the average of $w_n$ is at most $\tfrac7{n^{9/8}}\bigl(1 + 1 + \tfrac12 + \dots + \tfrac1n\bigr) \le \tfrac{7(2 + \ln n)}{n^{9/8}}$. Since $\ln n \le 16\,n^{1/16}$, the sum over $n$ is finite.

*Every meeting promises a weight.* Let $B_N$ be the event that they meet at some moment $n \ge N$. Take the first such moment. What follows does not depend on what was before, and it is a pair of walks from a common corner. So the average of $w_N + w_{N+1} + \dots$ is at least $c\,P(B_N)$.

*Together.* The average of $w_N + w_{N+1} + \dots$ is the rest of a convergent series and tends to $0$. So $P(B_N)$ tends to $0$. If they meet infinitely often, all $B_N$ happen. So this has the chance $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An infinite average does not make anything certain. Ask whether it comes from many ordinary cases or from few enormous ones.
- If things come in crowds, give each a weight such that every crowd counts about the same. Then the crowds need not be told apart.
- To show that something stops, show two things: each occurrence promises a fixed amount in the future, and the amount still to come tends to zero.
- When a process behaves oddly at one place, try to see it as an ordinary one that is looked at in another way. The height on the comb is a fair walk, seen from a gate.
:::

## Problems

::problem x.prob.walks.places-alike
