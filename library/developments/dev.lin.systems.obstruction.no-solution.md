---
id: dev.lin.systems.obstruction.no-solution
title: What prevents a system from being solvable?
status: draft
mathematics: dev.lin.systems.obstruction.no-solution/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
commission: no-solution in docs/proposals/levels/designs/elimination.yaml
purpose: >-
  For a reader who can bring a matrix into reduced form: why a system over a field has a solution unless some
  combination of its equations says 0 = 1, two ways to prove it, and how to decide it by comparing two ranks.
assumes:
  - {atom: lin.pivot.reduced, capability: apply}
  - {atom: lin.systems.same-solutions, capability: apply}
  - {atom: lin.systems.rank, capability: apply}
  - {atom: lin.systems.pivots-count-rank, capability: apply}
---

Can you fill [this table][^table] with numbers? The three rows should have the sums $6, 15, 24$, and the three columns the sums $12, 15, 19$.

[^table]: ![table]
  Nine numbers are wanted. Their row sums stand on the right and their column sums below.

These are six linear equations for nine unknown numbers, so there seems to be plenty of room. But add all nine numbers, once row by row and once column by column. The rows give $6 + 15 + 24 = 45$, and the columns give $12 + 15 + 19 = 46$. So there is no such table.

We were lucky to see it. In a system of a hundred equations nobody sees such a thing. If the system has no solution, must there always be a contradiction that one can show?

:::write guess short | A guess
What do you expect? Suppose that a system of linear equations over the rational numbers has no solution. Can one always multiply the equations by suitable numbers and add them up, so that the result is $0 = 1$? Or can a system fail for another reason?
:::

## What a contradiction looks like

Write the system as $Av = b$. The matrix $A$ has $m$ rows and $n$ columns, with entries in a field $K$. To combine the equations, choose a number $y_i$ for each of them. Multiply the $i$-th equation by $y_i$, and add. If $y$ is the row $(y_1, \ldots, y_m)$, then the left sides give $yA$, applied to $v$, and the right sides give the number $yb$.

For the table take $1$ for each row and $-1$ for each column. Every unknown occurs in one row and in one column, so it cancels. This means that $yA = 0$. On the right we get $yb = 45 - 46 = -1$. The combination says $0 = -1$.

Whenever $yA = 0$ and $yb \neq 0$, the system has no solution. For if $Av = b$, then
$$yb = y(Av) = (yA)v = 0 .$$

That is the easy half. The surprising half is that nothing else can go wrong.

:::atom lin.systems.obstruction | The only obstacle
Let $A$ be a matrix with $m$ rows over a field $K$, and let $b$ be in $K^m$. The system $Av = b$ has a solution exactly when every row $y$ of $m$ elements of $K$ with $yA = 0$ also satisfies $yb = 0$.
:::

If $yb$ is not $0$, one can divide $y$ by this number. So a contradiction can always be brought to the form $0 = 1$.

:::pause
Keep the table, but let the last column have the sum $18$. Which combinations $y$ satisfy $yA = 0$? What follows?
+++
Let $y$ take the rows $p_1, p_2, p_3$ times and the columns $q_1, q_2, q_3$ times. The unknown in row $i$ and column $j$ is then counted $p_i + q_j$ times. This is $0$ for all $i$ and $j$ only if all $p_i$ are one number $p$ and all $q_j$ are $-p$. So up to a factor there is only one combination to test, rows minus columns. It gives $45 - 45 = 0$. So there is such a table, if the theorem is true, and we know this without having found one.
:::

::live lin-systems/own-table

::drills combine

## First proof: let elimination look for it

Here is a small system over the rational numbers, with letters on the right.

$$x_1 + x_2 = b_1, \qquad x_1 - x_2 = b_2, \qquad 3x_1 + x_2 = b_3$$

To keep account of what we do, we write the identity matrix beside $A$ and change it along with $A$.

$$\left(\begin{array}{cc|ccc} 1 & 1 & 1 & 0 & 0 \\ 1 & -1 & 0 & 1 & 0 \\ 3 & 1 & 0 & 0 & 1 \end{array}\right) \longrightarrow \left(\begin{array}{cc|ccc} 1 & 0 & \frac12 & \frac12 & 0 \\[3pt] 0 & 1 & \frac12 & -\frac12 & 0 \\[3pt] 0 & 0 & -2 & -1 & 1 \end{array}\right)$$

On the left stands the reduced matrix $R$. On the right stands an invertible matrix $P$ with $R = PA$, because every step has multiplied both sides from the left by the same invertible matrix. Row by row, $P$ tells how the new equations are made from the old ones.

:::pause
Read off the last row. What does it say about $b_1, b_2, b_3$? What does it say if $b$ is the column with the entries $4, 0, 4$, for which we also write $(4, 0, 4)$?
+++
Minus two times the first equation, minus the second, plus the third: on the left everything cancels. So $0 = -2b_1 - b_2 + b_3$ must hold. For $b = (4, 0, 4)$ it says $0 = -4$. So these three equations [have no common solution][^triangle].
:::

[^triangle]: ![triangle]
  The lines $x_1 + x_2 = 4$, $x_1 - x_2 = 0$ and $3x_1 + x_2 = 4$. Any two of them meet. No point lies on all three. The second goes through $0$, and the third is the steepest.

It is the same in general.

:::atom lin.systems.obstruction.proof-by-elimination | Elimination finds the combination
Let $R = PA$ be reduced, with $P$ invertible. The systems $Av = b$ and $Rv = Pb$ have the same solutions, since one gets from one to the other by multiplying with $P$ or with $P^{-1}$.

The second system can be read off. The nonzero rows of $R$ can all be satisfied together: put $0$ for the unknowns without a pivot. Each pivot unknown occurs in one row only, so this row gives its value. A zero row says $0 = c_i$, where $c_i$ is an entry of $Pb$. So there is a solution unless some $c_i$ beside a zero row is not $0$.

In this case let $y$ be that row of $P$. Then $yA$ is the zero row of $R$, and $yb = c_i \neq 0$.
:::

This proof gives more than was asked. One does not have to test every $y$ with $yA = 0$. It is enough to test the rows of $P$ that stand beside the zero rows of $R$. If $A$ has rank $r$, there are $m - r$ of them, and they serve for every right side $b$.

:::recall guess
If you expected another reason, where would it have to show in the reduced matrix?
:::

::live lin-systems/own-lines

::drills record

## Second proof: separate a point from a space

Now forget the equations and look at the right sides. The columns $Av$ that are reached form a subspace $U$ of $K^m$, the image of $A$. A right side $b$ without a solution is [a point outside of $U$][^separate].

[^separate]: ![separate]
  The space $U$, seen from the side, and a point $b$ outside. The thin lines show where the function $f$ has the values $\frac12$ and $1$. The line through $b$ has the value $1$. On $U$ it is $0$.

:::atom lin.systems.obstruction.proof-by-a-functional | A function that tells them apart
Let $b$ be outside of $U$. Choose a basis $u_1, \ldots, u_r$ of $U$. Since $b$ is not in $U$, the columns $u_1, \ldots, u_r, b$ are independent, and they can be completed to a basis of $K^m$.

A linear function on $K^m$ is a linear map from $K^m$ to $K$. It may be given any values on a basis. Let $f$ be $1$ at $b$ and $0$ at all the other vectors of the basis. Then $f$ is $0$ on all of $U$.

A linear function on columns is a row: $f(w) = yw$, where $y_i$ is the value of $f$ at the column with a $1$ in place $i$ and zeros elsewhere. Now $yAv = f(Av) = 0$ for every $v$, so $yA = 0$. And $yb = f(b) = 1$.
:::

In the small system $U$ consists of all $b$ with $b_3 = 2b_1 + b_2$, a plane. The row $(-2, -1, 1)$ is $0$ on this plane and nowhere else.

::drills separate

## What does each proof give?

The first proof is a procedure. It produces the combinations that must be tested, once and for all right sides. But it needs a matrix, with finitely many rows to work through.

The second proof starts from one $b$ and does not say how to find $y$. In return it shows what is behind the theorem: a point outside of a subspace can be separated from it by a linear function. In this form the idea comes back in spaces of infinite dimension, where there is no elimination.

:::pause
Suppose that somebody gives you a solution $v$ of a system with a hundred equations, or a row $y$ with $yA = 0$ and $yb \neq 0$. How much work is it to check what they say? How much would it be to find it yourself?
+++
To check, you only multiply and compare: $Av$ with $b$, or $yA$ and $yb$ with $0$. To find either of them, you would in general need something like a whole elimination. In both cases the answer comes with a proof that is easy to check.
:::

## Comparing two ranks

Sometimes one only wants to know whether there is a solution. Then it is enough to compare two numbers. Write $(A \mid b)$ for the matrix that has $b$ as one more column.

:::aloud
$(A \mid b)$ | A with b beside it
:::

:::atom lin.systems.rank-criterion | One more column
The rank of $(A \mid b)$ is the rank of $A$ or one more. The system $Av = b$ has a solution exactly when the two ranks are the same.
:::

:::atom lin.systems.rank-criterion.proof | What the new column adds
The rank is the dimension of the space that the columns span. For $A$ this is $U$. With $b$ as a further column it is the space of all $u + tb$, with $u$ in $U$ and $t$ in $K$.

The system has a solution exactly when $b$ is in $U$. If $b$ is in $U$, the new space is $U$ again. If $b$ is not in $U$, then $b$ together with a basis of $U$ is a basis of the new space, and the dimension grows by one.
:::

In elimination this is easy to see. Reduce $(A \mid b)$. If there is a solution, all pivots stand in the columns of $A$. If there is none, one pivot stands in the last column. Its row is $(0 \; \cdots \; 0 \mid 1)$, and this is the equation $0 = 1$.

One might think that *if the rank of $A$ is the number of unknowns, there is a solution*. This is false. In the small system there are two unknowns and the rank is $2$, and still there is no solution for $b = (4, 0, 4)$. The rank of $A$ alone does not decide it, unless this rank is the number of equations: for a smaller rank some right sides have a solution and others have none. It decides something else: if there is a solution, it is the only one exactly when no unknown is free, that is, when the rank of $A$ is the number of unknowns.

:::pause
Which rank must $A$ have so that every right side has a solution?
+++
The number $m$ of equations. For the image must be all of $K^m$, and a subspace of $K^m$ is all of it exactly when its dimension is $m$. This needs at least $m$ unknowns. In terms of combinations: then $R$ has no zero row, so there is nothing to test.
:::

::drills two-ranks

## Why a field?

The equation $2x = 1$ has no solution in the integers. Is there an integer combination that shows it? The only one with $2y = 0$ is $y = 0$, and this says $0 = 0$. So the theorem is false for integers.

Both proofs show where division was used. The first makes each pivot equal to $1$. The second says that $u_1, \ldots, u_r, b$ are independent because $b$ is not in $U$, and for this one divides by the coefficient of $b$. In our equation $U$ consists of the even numbers, and $1$ is not in $U$. And yet $2$ and $1$ are not independent, since $1 \cdot 2 - 2 \cdot 1 = 0$. Take half of the equation instead: it says that $x = \frac12$. This is also a contradiction, but of another kind. An integer would be equal to a number that is not an integer.

::drills larger-field

## What to take with you

- To show that a system has a solution, show one. To show that it has none, show a combination of its equations that says $0 = 1$. Over a field one of the two always exists.
- When you eliminate, write down what you do. The record is the proof.
- If a theorem says that something exists, ask whether its proof also finds it.
- To separate a vector from a subspace, take a linear function that is $0$ on the subspace and not at the vector.

:::write whole-proof proof | The only obstacle, with nothing in front of you
Let $A$ be a matrix with $m$ rows over a field $K$, and let $b$ be in $K^m$. Prove that $Av = b$ has a solution exactly when every row $y$ with $yA = 0$ also satisfies $yb = 0$. Here $y$ has $m$ entries in $K$. Choose the proof that you like better. You may use that $PA$ is reduced for some invertible matrix $P$, or that independent vectors can be completed to a basis.
+++ hint
One direction is a short calculation. For the other, suppose that there is no solution, and find a row $y$ with $yA = 0$ and $yb \neq 0$.
+++
Let $Av = b$ and $yA = 0$. Then $yb = y(Av) = (yA)v = 0$.

Conversely, suppose that $Av = b$ has no solution. Let $R = PA$ be reduced, with $P$ invertible. Then $Rv = Pb$ has no solution either, for a solution of it would also satisfy $Av = P^{-1}Rv = b$.

If each zero row of $R$ had a $0$ beside it in $Pb$, there would be a solution: put $0$ for the unknowns without a pivot. Each pivot unknown occurs in one row only, so each nonzero row then gives the value of its pivot unknown. So for some $i$ row $i$ of $R$ is zero, and the entry $c_i$ of $Pb$ is not. Let $y$ be row $i$ of $P$. Then $yA$ is row $i$ of $R$, which is zero, and $yb = c_i \neq 0$.
:::

## Problems

The first problem is about [stairs][^landings], and the second about tables in which all sums are $0$.

[^landings]: ![landings]
  Four landings and five stairs. An arrow points from the landing where one starts to the landing where one arrives.

::problem x.lin.systems.rises

::problem x.lin.systems.zero-margins
