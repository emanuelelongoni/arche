---
id: ana.contract.banach
status: draft
reading:
  - id: dev.ana.contract.banach.repeating-a-step
    says: How one finds the theorem, beginning with a number that is halved again and again, and both proofs.
  - id: dev.ana.contract.banach.one-proof-many-spaces
    says: What one gets from it when the points are pictures, matrices or remainders.
  - id: dev.ana.contract.converse.what-fixed-points-know
    says: Why no space with a hole will do, if the theorem is to hold on its closed parts too.
says: |-
  Let $X$ be a complete space with a distance $d$, not empty. Let $T : X \to X$ be a *contraction*: for some fixed number $q$ with $0 \le q < 1$
  $$d(Tx, Ty) \le q\, d(x, y) \quad \text{for all } x, y \in X.$$
  Then **exactly one** point $p$ has $Tp = p$. Repeating $T$ leads there from every point $x$, and after $n$ steps the distance from $p$ is at most
  $\frac{q^n}{1 - q}\, d(x, Tx)$. (Here $q^0 = 1$, also for $q = 0$.)
needs: 'What a [distance](/atom/top.base.metric) is, and limits of sequences. A space is *complete* if every sequence whose terms crowd together, a *Cauchy sequence*, converges in it. The real line is complete, and so is each of its closed parts. One example uses the slope of the cosine.'
techniques:
  - name: Write the equation as a step
    says: 'To solve an equation, bring it to the form $x = T(x)$. There are many ways to do so. Look for a contraction, on a closed part of a complete space, not empty, that $T$ does not leave. It is not enough that $T$ brings any two different points of the part closer. One factor $q$ with $0 \le q < 1$ must serve for all pairs. What you learn then holds for this part: there is one solution in it, and there may be others outside.'
  - name: Judge a point by how far it moves
    says: 'If $y$ lies in the part of the space on which $T$ is a contraction, and moves only by $\varepsilon$, it is within $\frac{\varepsilon}{1 - q}$ of the solution. It does not matter who found $y$, or how.'
  - name: Let the uniqueness work
    says: 'If you can show that some other point does not move either, it is the same point. So whatever leaves the problem unchanged leaves the solution unchanged.'
neighbours:
  stronger:
    items:
      - atom: ana.contract.power
        name: Some power of $T$ is a contraction
        says: 'If $T$ applied $m$ times shrinks distances by one factor below $1$, for one $m \ge 1$, then $T$ has exactly one fixed point, and repeating $T$ leads there from every point. $T$ itself may stretch, and need not even be continuous. But the estimate after $n$ steps need not hold for single steps, only for blocks of $m$ steps.'
  weaker:
    items:
      - atom: ana.contract.eg-square-root
        name: Computing the square root of two
        says: Repeat $x \mapsto \frac12\left(x + \frac2x\right)$ on the numbers from $1$ to $2$.
  elsewhere:
    items:
      - atom: ana.contract.compact-weak
        name: Shrinking maps of a compact space
        how: only alike
        says: 'Here it is enough that every two points come closer, with no common factor. In exchange the space must be compact, and not empty. There is one fixed point, and repeating the map leads there, but the assumption promises no common speed.'
      - atom: ana.cont.fixed-point
        name: A continuous map of an interval $a \le x \le b$ into itself
        how: only alike
        says: 'It has a fixed point because its graph must meet the diagonal. There may be many, and repeating the map may lead to none of them.'
      - atom: grp.order.knaster-tarski
        name: A map that respects an order
        how: only alike
        says: 'If every family has a least upper and a greatest lower bound, such a map has a least fixed point. No distance is needed, and the point is the greatest lower bound of all $x$ with $T(x) \le x$. The theorem does not say that repeating the map leads there: a map that exchanges two elements, neither below the other, only goes back and forth between them.'
  confused:
    items:
      - atom: ana.contract.false-weak
        name: A map that brings every two points closer
        says: 'False on complete spaces. The map $x \mapsto \sqrt{1 + x^2}$ of $\mathbb R$ does this, and it moves every point to the right.'
  next:
    items:
      - atom: ana.contract.converse
        name: The converse
        says: If on every closed part, except the empty one, every contraction has a fixed point, the space is complete.
      - atom: ana.contract.picard
        name: Laws of change have one solution
        says: 'Once the state at the beginning is given, and for a short time. The law has to depend continuously on the time and the state, and near the beginning its values for two states may differ by at most a fixed multiple of the distance of the states. The points are functions, and the step is the state at the beginning plus an integral.'
      - atom: ana.contract.perturbation
        name: Matrices near an invertible one
        says: 'They are invertible too. Near the identity one sees it so: if $B$ is small enough, $x \mapsto Bx + b$ is a contraction for every $b$, and $(1 - B)x = b$ has exactly one solution.'
      - atom: ana.contract.inverse-function
        name: The inverse function theorem
        says: 'Solving $f(x) = y$ near a known solution, by correcting the error again and again.'
---

## A map on the ground

:::note
![town-map]
*The map shows itself.* On the map lies a smaller map, and on this a smaller one. Exactly one point is in all of them, and it stays where it is. For the town has a bounded size, and so the sizes of the maps tend to $0$.
:::

Take a map of the town in which you are, and let it fall to the ground. It may lie crooked, but the whole map lies inside the town. (The town includes its border, so that it is complete.) Is there a point of the map that lies exactly on the place that it shows? And could there be two?

There is one, and never two. Think of the step $T$ that takes each place in the town to the place where its picture now lies on the ground. Two places a hundred metres apart have pictures that are, say, one centimetre apart. So $T$ shrinks all distances by one factor, the scale of the map. A point that lies on its own picture is a point with $Tp = p$. *Two* such points would have the same distance as their pictures, and that is impossible, since the pictures are nearer. And *one* can be found by repeating: go to your picture on the map, then to the picture of this place, and so on. The steps soon become too short to be seen.

The same happens in places where nobody would think of a map.

| The points | The step | The factor $q$ | What stays where it is |
| --- | --- | --- | --- |
| the places of a town | to the picture on the ground | the scale, say $\tfrac1{10000}$ | the point that lies on itself |
| the numbers from $1$ to $2$ | $x \mapsto \tfrac12\left(x + \tfrac2x\right)$ | $\tfrac12$ | $\sqrt2$ |
| the continuous functions on the interval from $0$ to $\tfrac12$; the distance is the largest gap between the graphs ([complete](/atom/ana.contract.sup-norm)) | $f \mapsto 1 + \int_0^t f(s)\,ds$ | $\tfrac12$ | $e^t$ |
| the lists of $n \ge 1$ numbers; the distance is the largest absolute difference in one place | $x \mapsto Bx + b$, where the absolute values in each row of $B$ add up to at most $q < 1$ | $q$ | the solution of $x = Bx + b$ |
| the ways to share one unit of attention among $n \ge 1$ web pages; each has a link, and all links lead to pages of the list; the distance is the sum of all absolute differences | of the attention for each page, the part $0.85$ goes on along its links, always in the same proportions, and the part $0.15$ is shared equally among all $n$ pages | $0.85$ | the importance of each page |

The last line is the idea [with which Google began](https://snap.stanford.edu/class/cs224w-readings/Brin98Anatomy.pdf). That there are such weights, that there is only one choice of them, and that one can compute it by repeating the step: all this is one theorem. It says that the shares settle down. It says nothing about the way of a single reader. (The formula in the paper gives each page $0.15$ and not $\frac{0.15}n$. For pages and links as in our table, the weights that solve it add up to $n$. The sentence after the formula says that they add up to $1$. For that one has to divide them by $n$, and then they are the shares in our table.)

::drills step

## The move it allows

Somebody asks for a solution of $x = \cos x$. No rearranging that we know from school brings $x$ alone to one side. But it already has the form $x = T(x)$. Three questions remain.

- *Does $T$ stay in a complete space?* The cosine sends the numbers from $0$ to $1$ to numbers from $0$ to $1$. This is a closed part of the line, so it is complete.
- *Does it shrink with one factor?* The slope of the cosine at $x$ is $-\sin x$. On our interval its absolute value is at most $\sin 1$, which is less than $0.85$. By the mean value theorem $|\cos x - \cos y| \le 0.85\,|x - y|$.
- *Is there a point at all?* It contains $0$.

So there is exactly one solution between $0$ and $1$. Press the cosine key of a calculator again and again, with angles in radians, and you see it: $0.739085\dots$ Now one need not trust the long walk. One value of the cosine is enough. The cosine moves the number $0.7391$ by less than $0.00003$. So $0.7391$ is within $\tfrac{0.00003}{1 - 0.85} = 0.0002$ of the solution.

::drills judge

## Two proofs, and a third for compact spaces

All three get uniqueness in the same way. If two different points $p$ and $p'$ both stayed, then $d(p, p') = d(Tp, Tp') < d(p, p')$, which is impossible. They differ in how they find a point.

All three also look at the same quantity, the distance $d(x, Tx)$ by which $x$ is moved. For a contraction it shrinks with every step: $d(Tx, TTx) \le q\,d(x, Tx)$.

**The walk.** Start at any $x$ and repeat $T$. The first step has the length $c = d(x, Tx)$, the next at most $qc$, the next at most $q^2c$. All steps after the $n$-th together are at most

$$q^n c + q^{n+1} c + \cdots = \frac{q^n}{1 - q}\,c .$$

So the places crowd together. The space is complete, hence they converge to some $p$. For any point $y$, $Ty$ is at least as near to $Tp$ as $y$ is to $p$. So the walk also converges to $Tp$, and $Tp = p$.

**Those who hardly move.** Do not walk. Compare any two points $x$ and $y$. The detour through $Tx$ and $Ty$ gives $d(x, y) \le d(x, Tx) + q\,d(x, y) + d(y, Ty)$, and therefore

$$d(x, y) \le \frac{d(x, Tx) + d(y, Ty)}{1 - q} .$$

So points that hardly move lie close together. And there are points that move as little as one likes. The space is not empty, so let $m$ be the greatest lower bound of all the numbers $d(x, Tx)$. Since $Tx$ is moved by at most $q\,d(x, Tx)$, we have $m \le q\,d(x, Tx)$ for all $x$, so $m \le qm$, and $m = 0$. Choose $x_k$ with $d(x_k, Tx_k) \le \frac1k$. These points crowd together, and as the space is complete, they converge to some $p$. By the detour through $x_k$ and $Tx_k$ we get $d(p, Tp) \le 2\,d(p, x_k) + \frac1k$, which tends to $0$. So $Tp = p$.

**The one that moves least.** Let the space be [compact](/atom/top.compact.sequential) and not empty, and let $T$ bring any two different points closer. Then $T$ is continuous, and so is $d(x, Tx)$. [A continuous function on it has a smallest value](/atom/ana.contract.compact), so some $p$ has the smallest $d(p, Tp)$. If $Tp \ne p$, then $Tp$ would move less than $p$ does, for $d(Tp, TTp) < d(p, Tp)$. That is impossible. So $Tp = p$.

::proofs contraction

:::note
*Two kinds of ground.* Two of the proofs need a promise that something converges. The third needs a promise that something is smallest.
:::

What do they know of each other? The second and the third are one thought: *look for the point with the smallest $d(x, Tx)$*. In a compact space there is one, by compactness. In a complete space nobody promises it. But if there is a common factor, the points for which $d(x, Tx)$ comes near its greatest lower bound crowd together, and completeness gives their limit. So a factor can pay for what compactness would give.

The first and the second need the same: one factor, no holes, and a point to begin with. The first tells you *where to go*. The second tells you *what to think of a point*, wherever it comes from. And the second contains the estimate of the first. Take $p$ for one of the two points. It does not move, so

$$d(y, p) \le \frac{d(y, Ty)}{1 - q} .$$

For $y = T^n x$ the right side is at most $\frac{q^n}{1 - q}\,d(x, Tx)$.

The third proof does not use the factor $q$ at all. It asks only that $T$ brings any two different points closer. What it loses is the speed: it says that there is such a point, and not how to come near it. In fact [the walk still arrives](/read/dev.ana.contract.converse.what-fixed-points-know), but no speed serves for all such maps. For $a > 0$ take $x \mapsto \frac x{1 + ax}$ on the numbers from $0$ to $1$. It brings any two different points closer, and $n$ steps lead from $1$ to $\frac1{1 + na}$. For a small $a$ this is still near $1$, and the fixed point is $0$.

| If one changes the problem … | the walk | those who hardly move | the one that moves least |
| --- | --- | --- | --- |
| each step is rounded, with an error of at most $\eta$ | need not converge | every $y$ that is *seen* to move by at most $\varepsilon$ is within $\frac{\varepsilon + \eta}{1 - q}$ of $p$ | says nothing about it |
| any two different points come closer, without a common factor, and the space is compact and not empty | still arrives, but this needs another proof, and the assumption gives no common factor and no bound for all that is still to come | the inequality is gone | holds as it stands |
| the same, but the space is only complete | may run away | the inequality is gone | there need not be a smallest value |

In the last line no other proof can help, since the statement is false: $x \mapsto \sqrt{1 + x^2}$ moves every real number to the right.

::drills which-proof

## No word can be spared

This is the first of the proofs, the walk, line by line. Take a condition away, and say which line falls first.

::bench ana.contract.banach

Here is another example for each condition. For “not empty” there is only one.

| Without … | there is |
| --- | --- |
| “complete” | $x \mapsto \tfrac12x$ on the numbers with $0 < x \le 1$. The point where the walk leads is missing. |
| “not empty” | the empty space, with nothing that could stay |
| “into $X$ itself” | $x \mapsto \tfrac12x$ from the numbers with $1 \le x \le 2$ to the line. After one or two steps one has left the space. |
| “one factor for all pairs” | the map $x \mapsto \sqrt{1 + x^2}$ |

“Complete” cannot be replaced by something weaker, either, if the theorem is to hold for the closed parts of the space too. That is [the converse](/atom/ana.contract.converse).

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write symmetry proof | What respects the step keeps the point
Let $T$ be a contraction of a complete space $X$ that is not empty, with the fixed point $p$. Let $S : X \to X$ be *any* map with $S(T(x)) = T(S(x))$ for all $x$. Show that $S(p) = p$. What does it say about the solution of an equation if turning the picture by $90$ degrees leaves the equation unchanged?
+++ hint
Which point is $T(S(p))$?
+++
We have $T(S(p)) = S(T(p)) = S(p)$. So $S(p)$ is a point that $T$ does not move. There is only one, so $S(p) = p$.

If the step $T$ and the turn $S$ may be exchanged, then the turn does not move the solution. So the solution has the symmetry of the problem. One knows this before one has computed anything. Nothing else was asked of $S$, not even that it be continuous.
:::

:::write rounding proof | A walk with small mistakes
Let $T$ be a contraction with the factor $q$, where $0 \le q < 1$, and the fixed point $p$. A computer makes a mistake of at most $\eta$ in each step: its places $y_0, y_1, y_2, \dots$ satisfy $d(y_{n+1}, Ty_n) \le \eta$. Show that
$$d(y_n, p) \le q^n\,d(y_0, p) + \frac{\eta}{1 - q} .$$
+++ hint
Compare $d(y_{n+1}, p)$ with $d(y_n, p)$, by a detour through $Ty_n$.
+++
Since $Tp = p$,

$$\begin{aligned} d(y_{n+1}, p) &\le d(y_{n+1}, Ty_n) + d(Ty_n, Tp) \\ &\le \eta + q\,d(y_n, p) . \end{aligned}$$

For $n = 0$ the claim is true, as $\eta \ge 0$. If it is true for $n$, then, since $q \ge 0$,
$$d(y_{n+1}, p) \le \eta + q^{n+1}\,d(y_0, p) + \frac{q\,\eta}{1 - q} = q^{n+1}\,d(y_0, p) + \frac{\eta}{1 - q} .$$
Early mistakes are forgotten. In the end one is within about $\frac{\eta}{1 - q}$ of the solution, however long the computation was.
:::

::problem x.ana.contract.kepler
