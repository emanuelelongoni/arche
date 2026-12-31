---
id: dev.prob.chains.past.two-rooms
title: When may one stop?
status: draft
commission: the reading "when-may-one-stop" of the inquiry "chains" in docs/proposals/levels (issue 3234)
mathematics: dev.prob.chains.past.two-rooms/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.prob.chains.sample.hundred-cells]
---

There are two rooms. In each step a fair coin is tossed, independently of the other tosses, and everybody obeys the same toss. For heads everybody goes to the first room, or stays there. For tails everybody changes the room.

If the chance to be in the first room is $p$, it is $\frac12p + (1 - p) = 1 - \frac p2$ after the next toss. So a walker who is there with the chance $\frac23$ has this chance for ever, and [in the long run every start leads to it](/read/dev.prob.chains.forget.six-starts). We want to draw a room with exactly these chances. So we put one walker into each room, let both obey the same coin, and stop as soon as they have met. Then the start is forgotten.

*How often do we find them in the first room?*

:::write guess line | Write your guess
In which share of all trials are the two in the first room when they meet?
:::

## They meet at one place only

:::pause
The two walkers are in different rooms. What does tails do with them, and what does heads do?
+++
For tails they change places and are still in different rooms. For heads both are in the first room. *So they can only meet when heads comes, and then they are in the first room. Always.*
:::

This is not two thirds. It is every time. The start is forgotten, that is true. But we do not stop at any moment. *We always stop just after heads, and then they are in the first room.*

At a fixed time there is no such trouble. With each toss the difference from $\frac23$ is multiplied by $-\frac12$. So after exactly ten tosses a walker is in the first room with a chance that differs from $\frac23$ by less than one thousandth. And [with the red card](/read/dev.prob.chains.shuffle.lowest-card) we stopped at a moment that depended on chance and it was right, because for every possible value of this moment all orders of the cards were equally likely. Here, for every possible value of the moment, the first room is certain.

:::pause
So let us go on for one more step after the meeting, as with the red card. Is the chance right now?
+++
No. From the first room one stays with the chance $\frac12$. So now it is $\frac12$ instead of $\frac23$. After another step it is $\frac34$. It comes closer to $\frac23$, but at no fixed number of further steps it is exact.
:::

There is a way to do it exactly, and it needs neither a new coin nor a longer walk. It only needs another *order*.

## The other end

We write the two instructions as maps. Let $a$ be "go to the first room" and $b$ "change the room". Each toss chooses one of them. If the tosses give $\varphi_1, \varphi_2, \varphi_3, \ldots$, the walkers obey first $\varphi_1$, then $\varphi_2$, and so on. After $k$ tosses the start $x$ has become
$$\varphi_k\bigl(\cdots\varphi_2(\varphi_1(x))\bigr) .$$
A new instruction is put at the end.

Now *put each new instruction at the beginning*, before all the old ones. After $k$ tosses the start $x$ becomes
$$\varphi_1\bigl(\varphi_2(\cdots\varphi_k(x))\bigr) .$$
Here $\varphi_k$ is obeyed first and $\varphi_1$ last.

:::pause
Suppose that after some tosses all starts lead to the same room $y$. What happens if we go on and put a new instruction $\varphi_{k+1}$ at the beginning?
+++
It sends each start to some room. From there the old instructions lead to $y$, wherever one is. *So the result is $y$ again. It will never change any more.*
:::

If the new instruction stands at the end, this is different. Then the walkers are together, but they still obey each new instruction together, and it can lead them to another room.

Matrices show the same. An instruction is a square with a single $1$ in each row, namely
$$A = \begin{pmatrix}1 & 0\\ 1 & 0\end{pmatrix} \quad\text{and}\quad B = \begin{pmatrix}0 & 1\\ 1 & 0\end{pmatrix} ,$$
and the matrix of the chain is their average, $P = \frac12(A + B)$. The instruction that is obeyed first stands on the left. In a product of such squares each row has a single $1$, too. So there equal rows mean that everybody is in the same room, wherever they began. (In a matrix of chances like $P$ equal rows only mean that everybody has the same chances.) In our method the new instruction is obeyed first, so its matrix stands on the left. If $C$ has equal rows, then $AC = C$ and $BC = C$. But $CA$ and $CB$ have equal rows that can be different from those of $C$. *A factor on the left cannot change it any more, and a factor on the right can.*

:::pause
Calculate it for the two rooms. The tosses are thrown until the first heads comes, at the toss number $K$. Where does one end?
+++
Before the first heads all tosses are tails. So one obeys first $a$ and then $K - 1$ times $b$. One goes to the first room and then changes $K - 1$ times. *If $K$ is odd one ends in the first room, and if $K$ is even in the second.* The first heads comes at an odd toss with the chance $\frac12 + \frac18 + \frac1{32} + \cdots = \frac23$.
:::

This is exactly the right chance, and not only nearly.

:::figure orders
The same three tosses, tails, tails, heads, in the two orders. In the upper picture each new instruction comes at the right end, in the lower one at the left end. In both of them the two paths have run into one. In the upper picture tails as the next toss would move them on. In the lower one no further toss changes the room.
:::

::live prob-chains/own-past

::drills order

## Why it is exact

Think of a walk that has been going on for ever. Now is the time $0$. The instruction $\varphi_1$ was the last one before now, $\varphi_2$ the one before it, and so on, back into the past. If the walk had the stationary distribution $\pi$ at some time in the past, independently of all later tosses, it has it now as well. We want to know where it is.

We look back one step after the other. As soon as all rooms at the time $-k$ lead to the same room now, we need not look back any further. *The walk is in this room, wherever it was at the time $-k$.*

:::pause
Make this into a proof. Let $X$ be drawn from $\pi$, independently of the tosses. What is the distribution of $\varphi_1(\cdots\varphi_k(X))$ for a fixed $k$? How does it compare with the common value $Y$?
+++
Each instruction moves a walker by the rule of the chain, and $\pi$ is stationary. So the result has exactly the distribution $\pi$, *for every fixed $k$*. And if the starts have run together within these $k$ tosses, the result is $Y$. So for every room $y$ the chance of $Y = y$ differs from $\pi_y$ by at most the chance that they have not yet run together. This tends to $0$ if $k$ grows. The two numbers do not depend on $k$. So they are equal.
:::

:::atom prob.mixing.from-the-past | Exact samples from the past
Let a finite chain with the stationary distribution $\pi$ be moved by independent random maps $\varphi_1, \varphi_2, \ldots$ with the same distribution, and suppose that for some $m$ the map $\varphi_1 \circ \varphi_2 \circ \cdots \circ \varphi_m$ is constant with a positive chance. Then with certainty there is a first $K$ for which $\varphi_1 \circ \cdots \circ \varphi_K$ is constant. Its value has exactly the distribution $\pi$.
:::

James Propp and David Wilson found this in 1996 and called it *coupling from the past*. One does not have to know $\pi$, nor how fast the chain forgets. The method says by itself when it is finished.

:::note
*Keep the old tosses.* Whoever goes further back must use the same $\varphi_1, \ldots, \varphi_k$ again. The proof compares the results for different $k$, and it needs the same tosses. With new tosses each time the answer can be wrong. For the two rooms it is, because one prefers the results that come quickly.
:::

The condition speaks about the maps, and not only about the chances. For two rooms the instructions "stay" and "change", each with the chance $\frac12$, make a chain that has forgotten everything after a single step. But two walkers with these instructions never meet.

::drills past

:::write whole-proof proof | The value that stays
Let $\varphi_1, \varphi_2, \ldots$ be independent random maps of a finite set $S$ to itself, all with the same distribution, and let $\pi$ be a distribution such that $\varphi_1(X)$ has the distribution $\pi$ if $X$ has it and is independent of $\varphi_1$. Suppose that with certainty there is a first $K$ for which $\Phi_K = \varphi_1 \circ \cdots \circ \varphi_K$ is constant, and let $Y$ be its value. Prove that $Y$ has the distribution $\pi$.
+++ hint
First show that $\Phi_k$ has the value $Y$ for all $k \ge K$. Then put $X$ into $\Phi_k$.
+++
*The value stays.* For $k > K$ we have $\Phi_k = \Phi_K \circ (\varphi_{K+1} \circ \cdots \circ \varphi_k)$. The map $\Phi_K$ sends everything to $Y$, so $\Phi_k$ does so, too.

*A start from $\pi$.* Let $X$ have the distribution $\pi$ and be independent of all maps. Then $\varphi_k(X)$ has the distribution $\pi$ and is independent of $\varphi_1, \ldots, \varphi_{k-1}$. So $\varphi_{k-1}(\varphi_k(X))$ has it as well, and so on. After $k$ steps $\Phi_k(X)$ has the distribution $\pi$.

*Comparison.* Let $y \in S$. If $K \le k$, then $\Phi_k(X) = Y$. So the events $\Phi_k(X) = y$ and $Y = y$ can only differ if $K > k$, and
$$|\pi_y - P(Y = y)| \le P(K > k) .$$
As $K$ is finite with certainty, the right side tends to $0$ for $k \to \infty$. The left side does not depend on $k$, so it is $0$.
:::

:::recall guess
Whoever stops at the first meeting finds them in the first room every time. The right share, two thirds, comes out if each new instruction is put before the old ones. Your guess was perhaps two thirds. Then you argued as nearly everybody does: "they have met, so the start is forgotten, so it is the long run." The last step is wrong. The start is forgotten, but we have chosen a moment at which heads has just come. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- What is true at every fixed time can be false at a time that depends on chance.
- Before you stop, ask what your rule for stopping has selected.
- With maps the order decides. Once all starts lead to one value, a new map after the old ones can still change it, and a new map before them cannot.
- To know the present, one need not know the whole past, but only as much of it as has an influence.
:::

## Problems

:::write impatient proof | No patience
Somebody uses the method for the two rooms, but they have little time. If no heads has come within three tosses, they throw everything away and begin again with new tosses. With which chance do they get the first room? Is it right?
+++ hint
Which values of $K$ lead to a result, and with which chances?
+++
A result comes for $K = 1, 2, 3$ with the chances $\frac12, \frac14, \frac18$. The first room belongs to $K = 1$ and $K = 3$, so to $\frac58$ of altogether $\frac78$. Beginning again does not change the quotient. So the first room comes with the chance $\frac57$ and not with $\frac23$. *Long runs are thrown away, and they do not give the same results as short ones.* Patience is a part of the method.
:::

:::write ladder proof | Two walkers stand for all
A ladder has the steps $1, \ldots, n$. In each step of time a fair coin is tossed, independently of the other tosses, and all walkers obey it. For heads everybody goes up one step, and at the top one stays. For tails everybody goes down one step, and at the bottom one stays.

(a) Show that two walkers who obey the same tosses never overtake each other. So in the method one only needs to follow two walkers. Which ones?

(b) What is the stationary distribution? Does the method end with certainty?
+++ hint
(a) What happens to $x \le y$ in one step?
+++
(a) If $x \le y$, then after heads the places are $\min(x + 1, n) \le \min(y + 1, n)$, and after tails $\max(x - 1, 1) \le \max(y - 1, 1)$. So the order remains. All walkers are always between the one who began at $1$ and the one who began at $n$. If these two are at the same place, all are.

(b) Between neighbouring steps one goes up with the chance $\frac12$ and down with the chance $\frac12$. So the uniform distribution is in balance. If heads comes $n - 1$ times in a row, everybody is at the top. This has the chance $2^{-(n-1)} > 0$, so the condition of the theorem holds with $m = n - 1$ (for $n = 1$ there is nothing to do). The method ends with certainty and gives each step with the chance $\frac1n$. *For a set with a million elements one follows two walkers, not a million.*
:::

:::write dice proof | A row of dice without a beginning
Fair dice are thrown independently, one for every whole number, negative ones included, and lie in a row that is endless on both sides. Each is thrown once, and all walkers use the same row. A walker who stands on a die goes on by as many places as it shows. Show that with certainty there is an $N$ such that either all walkers who begin at places $-N, -N - 1, \ldots$ step on the die at $0$, or none of them does. What is the chance that all of them do?
+++ hint
In every six places that lie side by side each walker who comes from the left steps on at least one. And you know how six walkers behave.
+++
Each step is at most $6$ long. So every walker who comes from the left steps on one of the six places $-N - 5, \ldots, -N$. The six walkers who begin there have run together before $0$ with a chance that tends to $1$ for large $N$, by [the reading on the six starts](/read/dev.prob.chains.forget.six-starts). So with certainty this happens for some $N$. From then on all go the same way, and all step on $0$ or none does.

The chance that a walker who begins far away steps on the die at $0$ tends to $\frac27$. This is the problem "The die that is read" in [the reading on the knight](/read/dev.prob.chains.share.knight-in-the-corner). If the six paths have run together before $0$, this walker steps on $0$ exactly if all do. So the chance that all do differs from that for this walker by at most the chance that the paths have not yet run together, and this tends to $0$. So the chance is exactly $\frac27$. *Here, too, one looks further and further back, and the answer at $0$ stays the same from some moment on.*
:::
