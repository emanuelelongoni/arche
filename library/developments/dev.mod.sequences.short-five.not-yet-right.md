---
id: dev.mod.sequences.short-five.not-yet-right
title: How does one follow an element through a diagram?
status: draft
commission: the reading "first-chase" of the inquiry "sequences" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.mod.sequences.short-five.not-yet-right/checks/
mathematics: dev.mod.sequences.short-five.not-yet-right/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Solve these two equations:

$$\begin{aligned} 3x + 5y &= 1 \\ 2y &= 4 \end{aligned}$$

You begin below, for there only $y$ occurs: $y = 2$. Now try it with $x = 0$. Above you get $10$ instead of $1$. This is not yet right. But the second equation is already satisfied, and it stays so if you change only $x$. The error is $-9$, and $x = -3$ repairs it.

That was easy, because one can divide by the $3$ above and by the $2$ below. The number $5$ changes the solution, but not whether there is one.

Now forget the numbers. A linear map $\beta$ sends a module $B$ to itself. It sends a submodule $A$ into itself, and so it sends [classes modulo $A$ to classes][^plane]. On $A$ it is bijective. On the classes it is bijective too.

[^plane]: ![plane]
  The map $(x, y) \mapsto (3x + 5y, 2y)$. The submodule is the horizontal axis. The classes are the horizontal lines, and each goes to one of them. The shaded square goes to the shaded parallelogram.

:::write guess line
Must $\beta$ be bijective? Or can it still send an element that is not $0$ to $0$? Guess, and say what makes you think so.
:::

## A diagram

Let us draw what is given. The submodule $A$ with the module $B$ and the classes $C = B/A$ form a [short exact sequence][^exact]. We have it twice, and three maps lead from the upper one to the lower one. We may even allow that the lower one is another sequence.

$$\begin{array}{rcccl} 0 \to A & \xrightarrow{f} & B & \xrightarrow{g} & C \to 0 \\ {\scriptstyle\alpha}\downarrow & & \downarrow{\scriptstyle\beta} & & \downarrow{\scriptstyle\gamma} \\ 0 \to A' & \xrightarrow{f'} & B' & \xrightarrow{g'} & C' \to 0 \end{array}$$

[^exact]: *Exact* means: what arrives at a place is exactly what dies in the next step. For $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ this says that $f$ is injective, $g$ is surjective, and $g$ kills exactly $f(A)$. [More about short sequences](/read/dev.mod.sequences.short.lock-and-counter).

:::atom mod.exact.sequence | Diagrams that commute
A diagram of maps *commutes* if any two ways along the arrows from one module to another give the same map.
:::

There are two squares. That the left one commutes says $\beta(f(a)) = f'(\alpha(a))$: whether one goes first right and then down, or first down and then right, one arrives at the same element. The right one says $\gamma(g(b)) = g'(\beta(b))$.

:::aloud
$f'(\alpha(a))$ | f prime of alpha of a
$\gamma(g(b))$ | gamma of g of b
:::

:::pause
Fill in the opening: which are $A$, $B$, $C$, and which are $\alpha$, $\beta$, $\gamma$? Take real numbers. What do the two squares say?
+++
$B = \mathbb{R}^2$ above and below, $A = \mathbb{R}$ with $f(x) = (x, 0)$, and $C = \mathbb{R}$ with $g(x, y) = y$. The map $\beta$ is $(x, y) \mapsto (3x + 5y, 2y)$, and $\alpha$ multiplies by $3$, and $\gamma$ by $2$. The left square says $\beta(x, 0) = (3x, 0)$. The right one says that the second entry of $\beta(x, y)$ is $2y$.
:::

::drills squares

## Does anything die?

Let $\alpha$ and $\gamma$ be injective. Suppose that $\beta(b) = 0$. We want to show that $b = 0$. There is nothing to calculate with. We can only [move $b$ along the arrows][^first].

[^first]: ![first]
  The way of $b$, in three steps: right, back to the left, down.

:::pause
First step: go right, to $g(b)$. What do you know about it? Use the right square.
+++
$\gamma(g(b)) = g'(\beta(b)) = g'(0) = 0$. As $\gamma$ is injective, $g(b) = 0$.
:::

:::pause
Second step: $g$ kills $b$. Where does $b$ come from? And then the third step: follow this element down. What do you find?
+++
By exactness $b = f(a)$ for some $a$ in $A$. The left square says $f'(\alpha(a)) = \beta(f(a)) = \beta(b) = 0$. As $f'$ is injective, $\alpha(a) = 0$. As $\alpha$ is injective, $a = 0$. So $b = f(0) = 0$.
:::

Such a walk is called a *diagram chase*. At each step there is little that one can do, and what one concludes rests on hypotheses that one can name. It is a good habit to say them aloud: "because the square commutes", "because the row is exact here", "because $\gamma$ is injective".

## Is everything reached?

Now let $\alpha$ and $\gamma$ be surjective. Take any $b'$ in $B'$. We look for a $b$ with $\beta(b) = b'$. This is an equation to solve, and we do [what we did at the beginning][^second].

*Begin with the class.* Go right to $g'(b')$. As $\gamma$ is surjective, it is $\gamma(c)$ for some $c$, and $c = g(b)$ for some $b$, as $g$ is surjective.

*Not yet right.* There is no reason why $\beta(b)$ should be $b'$. We have chosen $b$ somehow in its class. But how wrong is it?

[^second]: ![second]
  To the right, up, back to the left: there is a first try $b$. The error comes from $A'$, and so it can be repaired from $A$.

:::pause
Show that $g'$ kills the error $b' - \beta(b)$. So where does the error come from, and how can you repair it?
+++
$g'(\beta(b)) = \gamma(g(b)) = \gamma(c) = g'(b')$. So $g'$ kills the difference. By exactness $b' - \beta(b) = f'(a')$ for some $a'$ in $A'$. As $\alpha$ is surjective, $a' = \alpha(a)$ for some $a$. Then $\beta(f(a)) = f'(\alpha(a)) = b' - \beta(b)$. So $\beta(b + f(a)) = b'$.
:::

This is the heart of the matter: *not yet right, but wrong only by something from the left.* With $y = 2$ and $x = 0$ the first try was $b = (0, 2)$. The error was $(-9, 0)$, and it came from $\alpha(-3)$.

:::atom mod.sequences.short-five | A map between two short sequences
Let the diagram above commute, and let both rows be exact.

- If $\alpha$ and $\gamma$ are injective, then so is $\beta$.
- If $\alpha$ and $\gamma$ are surjective, then so is $\beta$.
- So if $\alpha$ and $\gamma$ are isomorphisms, then so is $\beta$.
:::

:::recall guess
So $\beta$ must be bijective, whatever the "$5$" of the map may be. The map of the beginning is one example.
:::

::drills chase

::live mod-seq/repair

## What the ends do not say

It is tempting to say: "The middle map is determined by the outer ones." It is not.

- *There may be many.* With $3$ and $2$ at the ends one may have any number in place of the $5$.
- *There may be none.* Take $\mathbb{Z}/4$ above, with $f(1) = 2$ and the remainder modulo $2$ as $g$. Take $\mathbb{Z}/2 \oplus \mathbb{Z}/2$ below, with $f'(x) = (x, 0)$ and $g'(x, y) = y$. All ends are $\mathbb{Z}/2$, and let $\alpha$ and $\gamma$ be the identity.

:::pause
Why is there no $\beta$ in the second case?
+++
By the theorem it would be an isomorphism. But [the two groups are not isomorphic](/read/dev.mod.sequences.short.lock-and-counter): in one of them $1 + 1 \neq 0$, and in the other $b + b = 0$ for all $b$.
:::

- *Zero at both ends does not give zero in the middle.* Multiply everything by $2$ in $0 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 0$. At the ends one gets $0$. But in the middle $1$ goes to $2$.

So the theorem speaks of a $\beta$ that is given. It says: if $\alpha$ and $\gamma$ are both injective, then so is $\beta$, and in the same way for surjective and bijective. The converse is false, as you will see in the first problem.

::drills ladder

::live mod-seq/middle

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a diagram that commutes one may go round a square on either side.
- To show that nothing dies: go right, back to the left, down. At each step name the hypotheses that you use.
- To show that everything is reached: get the class right first. What is still wrong comes from the left and can be repaired there.
- Let a diagram with two short exact rows commute. If the outer maps are both injective, both surjective or both bijective, then so is the middle one.
- The middle map must be given. The outer ones do not determine it, and there may be none.
:::

:::write whole-proof proof | Everything is reached, from memory
Draw the diagram with two short exact rows and the maps $\alpha$, $\beta$, $\gamma$. Let it commute, and let $\alpha$ and $\gamma$ be surjective. Prove that $\beta$ is surjective. Name the hypothesis that you use at each step.
+++ hint
First find a $b$ such that $\beta(b)$ and $b'$ go to the same element of $C'$.
+++
Let $b'$ be in $B'$. As $\gamma$ is surjective, there is a $c$ with $\gamma(c) = g'(b')$. As $g$ is surjective, there is a $b$ with $g(b) = c$. As the right square commutes, $g'(\beta(b)) = \gamma(g(b)) = g'(b')$. So $g'(b' - \beta(b)) = 0$. As the lower row is exact at $B'$, there is an $a'$ with $f'(a') = b' - \beta(b)$. As $\alpha$ is surjective, there is an $a$ with $\alpha(a) = a'$. As the left square commutes, $\beta(f(a)) = f'(\alpha(a)) = b' - \beta(b)$. So $\beta(b + f(a)) = b'$.
:::

## Problems

:::write two-of-three proof | Two out of three
Let the diagram with two short exact rows commute.

1. Let $\alpha$ and $\beta$ be isomorphisms. Show that $\gamma$ is an isomorphism.
2. Let $\beta$ and $\gamma$ be isomorphisms. Show that $\alpha$ is an isomorphism.
3. Find an example in which $\beta$ is an isomorphism and neither $\alpha$ nor $\gamma$ is one.
+++ hint
In the third part take the identity of $\mathbb{Z}$ for $\beta$, and two different submodules.
+++
1. *$\gamma$ is surjective.* Let $c'$ be in $C'$. It is $g'(b')$, and $b' = \beta(b)$. So $c' = g'(\beta(b)) = \gamma(g(b))$. *$\gamma$ is injective.* Let $\gamma(c) = 0$, and $c = g(b)$. Then $g'(\beta(b)) = 0$, so $\beta(b) = f'(a')$, and $a' = \alpha(a)$. So $\beta(b) = f'(\alpha(a)) = \beta(f(a))$. As $\beta$ is injective, $b = f(a)$, and $c = g(f(a)) = 0$.
2. *$\alpha$ is injective.* If $\alpha(a) = 0$, then $\beta(f(a)) = f'(\alpha(a)) = 0$, so $f(a) = 0$ and $a = 0$. *$\alpha$ is surjective.* Let $a'$ be in $A'$, and $f'(a') = \beta(b)$. Then $\gamma(g(b)) = g'(\beta(b)) = g'(f'(a')) = 0$, so $g(b) = 0$ and $b = f(a)$. So $f'(\alpha(a)) = \beta(f(a)) = f'(a')$, and $\alpha(a) = a'$.
3. Take the rows $0 \to 4\mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/4 \to 0$ and $0 \to 2\mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/2 \to 0$, and the identity in the middle. Then $\alpha$ is the inclusion of $4\mathbb{Z}$ in $2\mathbb{Z}$. It is not surjective. And $\gamma$ sends a remainder modulo $4$ to the remainder modulo $2$, and is not injective.
:::

:::write five proof | Five in a row
Let two exact rows with five modules each be joined by five maps, so that all four squares commute:

$$\footnotesize \begin{array}{ccccccccc} A_1 & \to & A_2 & \to & A_3 & \to & A_4 & \to & A_5 \\ \downarrow{\scriptstyle\varphi_1} & & \downarrow{\scriptstyle\varphi_2} & & \downarrow{\scriptstyle\varphi_3} & & \downarrow{\scriptstyle\varphi_4} & & \downarrow{\scriptstyle\varphi_5} \\ B_1 & \to & B_2 & \to & B_3 & \to & B_4 & \to & B_5 \end{array}$$

1. Let $\varphi_2$ and $\varphi_4$ be surjective, and let $\varphi_5$ be injective. Show that $\varphi_3$ is surjective.
2. Which conditions make sure that $\varphi_3$ is injective? Guess them from the first part: turn all arrows round, and exchange "injective" and "surjective". Then prove it.
+++ hint
In the first part the first step now needs one step more: an element of $A_4$ need not come from $A_3$. How can you see that yours does?
+++
Call all horizontal maps $d$.

1. Let $b$ be in $B_3$. As $\varphi_4$ is surjective, there is an $a_4$ with $\varphi_4(a_4) = d(b)$. Then $\varphi_5(d(a_4)) = d(\varphi_4(a_4)) = d(d(b)) = 0$, as the lower row is exact. As $\varphi_5$ is injective, $d(a_4) = 0$. By exactness at $A_4$ we have $a_4 = d(a_3)$ for some $a_3$. Now $d(b - \varphi_3(a_3)) = d(b) - \varphi_4(d(a_3)) = 0$. By exactness at $B_3$ we have $b - \varphi_3(a_3) = d(b_2)$, and $b_2 = \varphi_2(a_2)$, as $\varphi_2$ is surjective. So $\varphi_3(a_3 + d(a_2)) = \varphi_3(a_3) + d(\varphi_2(a_2)) = b$.
2. $\varphi_2$ and $\varphi_4$ injective, $\varphi_1$ surjective. Let $\varphi_3(a_3) = 0$. Then $\varphi_4(d(a_3)) = d(\varphi_3(a_3)) = 0$, so $d(a_3) = 0$, as $\varphi_4$ is injective, and $a_3 = d(a_2)$ by exactness at $A_3$. Now $d(\varphi_2(a_2)) = \varphi_3(d(a_2)) = 0$, so $\varphi_2(a_2) = d(b_1)$ by exactness at $B_2$, and $b_1 = \varphi_1(a_1)$, as $\varphi_1$ is surjective. So $\varphi_2(a_2) = d(\varphi_1(a_1)) = \varphi_2(d(a_1))$. As $\varphi_2$ is injective, $a_2 = d(a_1)$. So $a_3 = d(d(a_1)) = 0$.

Both parts together are known as the *five lemma*.
:::
