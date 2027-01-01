---
id: dev.geo.incidence.two.cut-out-piece
title: Is there a line through exactly two points?
status: draft
commission: the reading "there-line-through-exactly-two" of the inquiry "incidence" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.incidence.two.cut-out-piece/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Take endless squared paper and draw a line through two of its crossings. It passes through infinitely many others. Every line that contains two crossings contains more.

Now cut out a finite piece, in any shape you like. Only one thing is forbidden: the crossings on your piece must not all lie on one line. *Then some line contains exactly two of them.* (Such a line is called *ordinary*.) Try to avoid it.

:::write guess line | Write your guess
Does it matter that the points were crossings of squared paper? What if you may put them anywhere?
:::

::live geo-incidence/own-piece

## Walking from line to line

You want a line with exactly two of the points. So begin with any line through two of them. If it has only these two, you are done. If it has three or more, go on to another line. There are only finitely many lines. So this must end.

:::pause
Must it?
+++
No. One may come back to a line where one has been before, and walk in a circle for ever. That there are only finitely many lines does not help, as long as nothing forbids to come back.
:::

And there is a small world in which everybody walks in circles. Take [nine points in a square][^nine], with coordinates $0, 1, 2$, and calculate with the coordinates *modulo three*: after $2$ comes $0$ again. A line is what you get if you start at a point and repeat a step $v$ that is not zero:

$$p, \quad p + v, \quad p + 2v, \quad p + 3v = p .$$

So each line has three points. No line has two.

[^nine]: ![nine]
  The nine points modulo three. One of the bent lines is drawn bold.

:::atom geo.plane.false-sylvester | It fails in a small plane
Let $K$ be a field and $M$ a finite set of points in $K^2$ that do not all lie on one line. Then there is a line that contains exactly two points of $M$.
:::

On paper the same nine points have eight lines with three points and twelve lines with exactly two. Modulo three these twelve are bent together, three at a time, into four lines with three points.

:::atom geo.incidence.eg-nine-points | Nine points twice
On paper, the nine points $(x, y)$ with $x, y \in \lbrace 0, 1, 2 \rbrace$ have $8$ lines with three points and $12$ lines with exactly two. Modulo three there are $12$ lines, each with three points.
:::

So a proof must use something that the paper has and the small plane has not. Up to now we have used only that two points have one line, and this is true in both.

## Something that gets smaller

*A walk ends if something gets smaller at each step and can take only finitely many values.* What could get smaller on paper? Lengths can. The small plane has none.

So take not only a line but a line and a point: a line $\ell$ through at least two of the points, and one of the points, $P$, that is not on $\ell$. Look at the distance $h$ of $P$ from $\ell$.

:::pause
Let $\ell$ contain three of the points. Let $Q$ be the foot of the perpendicular from $P$ to $\ell$. Can you find another pair, of a line and a point, with a smaller distance? Make a drawing, and use only the points that you have.
+++
The three points lie on $\ell$ to the left or to the right of $Q$. So two of them are [on the same side of $Q$][^step], where $Q$ itself counts for both sides. Call the nearer one $X$ and the other one $Y$. Now take the line $PY$ and the point $X$.
:::

[^step]: ![step]
  From $P$ and $\ell$ to $X$ and the line $PY$. The dashed distance is shorter.

So two of the three points lie on the same side of $Q$, where $Q$ counts for both sides. Let $X$ be the nearer one and $Y$ the other one. The new pair is the line $PY$ and the point $X$. Its distance looks smaller. Why is it? Compute the area of the triangle $XYP$ in two ways. With the side $XY$ it is $\frac12 |XY| \cdot h$. With the side $PY$ it is $\frac12 |PY| \cdot h'$, where $h'$ is the new distance. So

$$h' = h \cdot \frac{|XY|}{|PY|} .$$

And $|XY| \le |QY| < |PY|$, since the longest side in the triangle with the right angle at $Q$ is $PY$. So $h' < h$.

There are finitely many pairs of a line and a point, so the distance gets smaller only finitely often. *The walk ends, and it can only end at a line with exactly two points.* One may also go there at once and begin with the smallest distance of all.

:::atom geo.plane.sylvester-gallai | The theorem of Sylvester and Gallai
Let $M$ be a finite set of points in the real plane that do not all lie on one line. Then there is a line that contains exactly two points of $M$.
:::

[James Joseph Sylvester asked for a proof][^sylvester] in 1893, and it took more than forty years until one was found. The one above is Kelly's.

[^sylvester]: As question 11851 in the *Educational Times*. Tibor Gallai found the first proof that became widely known. Leroy Kelly's was printed by H. S. M. Coxeter in *A problem of collinear points*, American Mathematical Monthly 55 (1948).

:::pause
The small plane has points and lines, but no lengths. One could still define a foot $Q$ by an equation. Which sentence about the three points on $\ell$ has no meaning there even then?
+++
The sentence "two of them are on the same side of $Q$". Modulo three no point is between two others: the steps $p, p + v, p + 2v$ go round, and each of the three is as much in the middle as the others. There are no sides, and no "nearer" either.
:::

*Order is what the real plane has more.* The theorem holds in every plane [over numbers that can be ordered][^ordered], for example with rational coordinates. For complex coordinates it is false. There one finds [nine points][^complex] with the same lines as our nine points modulo three.

[^ordered]: The lengths themselves need not be numbers of this kind, but their squares are. The square of the distance of $P$ from the line through $A$ in the direction $v$ is $\frac{\det(v,\ P - A)^2}{v \cdot v}$. So take the pair with the smallest square. The proof is the same, with $h'^2 = h^2 \cdot \frac{|XY|^2}{|PY|^2}$.

[^complex]: Let $w \ne 1$ with $w^3 = 1$. For $i, j, k \in \lbrace 0, 1, 2 \rbrace$ take the vectors $A_i = (0, 1, -w^i)$, $B_j = (-w^j, 0, 1)$ and $C_k = (1, -w^k, 0)$. Multiply each by a number such that it lies in the plane $x + 2y + 3z = 1$. Three of these points lie on a line exactly if their vectors have the determinant $0$. This is so for the three $A_i$, for the three $B_j$ and for the three $C_k$. For $A_i, B_j, C_k$ the determinant is $1 - w^{i+j+k}$, up to a factor that is not $0$, so it vanishes exactly if $i + j + k$ is divisible by $3$. The points $(0, i)$, $(1, j)$, $(2, k)$ modulo three behave in the same way.

::drills closer

## How many lines at least?

What is left in the small plane? Nine points have twelve lines there. On paper you can find nine points with only nine lines: put eight on one line and [one beside it][^pencil]. Can there be fewer lines than points?

[^pencil]: ![pencil]
  Nine points and nine lines.

:::pause
Play with a few points in the real plane. If you take away a point, which lines disappear? Use the theorem to show that $n$ points, not all on one line, always have at least $n$ lines.
+++
Exactly those lines disappear that contain the point and only one other. By the theorem there is a line that contains exactly two of the points, $P$ and $Q$. Take away $P$. Then this line is lost, since only $Q$ is left on it. If the other $n - 1$ points are not all on one line, they still have at least $n - 1$ lines, by induction. Together with the line $PQ$ these are at least $n$.

And if the others are all on one line, there are $n - 1$ lines through $P$ and this one: again $n$. The induction begins with three points and three lines.
:::

This uses the theorem, so it says nothing about the small plane. But the result is true there, too. It follows from the one rule that two points have exactly one line. Here is a proof that makes [an unusual bargain][^conway].

[^conway]: It is ascribed to John Conway. The theorem itself was proved by Nicolaas de Bruijn and Paul Erdős in 1948.

Let there be $n$ points and $b$ lines. For a point $x$ let $r_x$ be the number of lines through it, and for a line $\ell$ let $k_\ell$ be the number of points on it.

*Look at a point $x$ and a line $\ell$ that does not contain it.* From $x$ there is a line to each point of $\ell$, and these lines are different. So

$$r_x \ge k_\ell .$$

Now suppose that $b < n$. Then $b\,k_\ell < n\,r_x$, and so $n(b - r_x) < b(n - k_\ell)$. The number $b - r_x$ counts the lines that miss $x$, and $n - k_\ell$ counts the points that $\ell$ misses.

:::pause
For each pair of a point $x$ and a line $\ell$ that miss each other, write down the fraction $\dfrac1{n(b - r_x)}$. What is the sum of all these fractions? And what is the sum of the fractions $\dfrac1{b(n - k_\ell)}$?
+++
Sort the first sum by points. Each $x$ is in $b - r_x$ pairs, and they give $\frac1n$ together. There are $n$ points, so the sum is $1$. Sort the second sum by lines. Each $\ell$ is in $n - k_\ell$ pairs, and they give $\frac1b$. So this sum is $1$, too.

(No denominator is $0$. A line that contains all points is excluded. And for each $x$ there is a line that misses it: join a second point on one line through $x$ with a second point on another.)
:::

If $b < n$, each fraction of the first kind is greater than the one of the second kind for the same pair. But both sums are $1$. This cannot be. So $b \ge n$.

:::atom comb.algebraic.lines | At least as many lines as points
Let $V$ be a set of $n \ge 2$ points, and let $\mathcal{L}$ be a set of subsets of $V$, called lines, such that every line has at least two points and is different from $V$, and any two different points lie together in exactly one line. Then $|\mathcal{L}| \ge n$.
:::

*Two proofs, and each knows something the other does not.* The first needs a line with two points again and again, also for the points that are left, as in the real plane. It shows by the way that a line with two points is there to be removed. The second needs no paper at all. It holds for clubs and members just as well, if there are at least two people: if any two people belong together to exactly one club, and no club has all people, there are at least as many clubs as people.

::drills counting

## How many lines with two points?

Back to the real plane. For finitely many points that do not all lie on one line, one line with exactly two of them is certain. How many are there really? In 2013 Ben Green and Terence Tao proved that [$n$ points of the real plane have at least $\frac n2$ such lines][^green-tao], if they are not all on one line and $n$ is large enough. For even $n$ this cannot be improved. Their proof is long, and we only quote it.

[^green-tao]: B. Green and T. Tao, [*On sets defining few ordinary lines*](https://arxiv.org/abs/1208.4714), Discrete & Computational Geometry 50 (2013).

:::write whole-proof proof | A line through exactly two, from memory
Let $M$ be a finite set of points in the real plane that do not all lie on one line. Prove without looking back that some line contains exactly two of them. Say where you use more than which points lie on which lines.
+++ hint
Which pair of a line and a point do you choose?
+++ hint
If the line contains three points, two of them are on the same side of a certain point.
+++
Look at all pairs $(\ell, P)$, where $\ell$ is a line through at least two points of $M$, and $P \in M$ is not on $\ell$. There are such pairs, because the points do not all lie on one line, and there are finitely many. Choose one with the smallest distance $h > 0$. *Here distances are used, and that they can be compared.*

Suppose that $\ell$ contains three points of $M$. Let $Q$ be the foot of the perpendicular from $P$ to $\ell$. *Two of the three points are on the same side of $Q$, where $Q$ counts for both sides; here the order on a real line is used.* Let $X$ be the nearer one and $Y$ the other one, so that $|XY| \le |QY|$. The line $PY$ contains two points of $M$. It does not contain $X$, for it meets $\ell$ only in $Y$. For the distance $h'$ of $X$ from $PY$ the area of the triangle $XYP$ gives $|PY| \cdot h' = |XY| \cdot h$. As $|XY| \le |QY| < |PY|$, by the right angle at $Q$, we have $h' < h$, against the choice of the pair.

So $\ell$ contains exactly two points of $M$.
:::

:::recall guess
The place does not matter, as long as there are finitely many points and they are not all on one line. The pair of a point and a line with the smallest distance shows it. What would you say about infinitely many points? This was your guess about points that lie anywhere:
:::

Here one line with two points was enough. [How many meetings of points and lines](/read/dev.geo.incidence.meet.thousand-and-nine) there can be altogether is another question, and there the plane of the paper differs from other planes even more.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "There are only finitely many" does not end a walk. Something must get smaller.
- Then one can also begin at the end: take the smallest one, and show that it has what you want.
- Test a claim on points and lines modulo three. If it fails there, a proof must use something that this small plane has not got. Here it was order and distance.
- Count something in two ways, and choose the weights such that both sums are known.
:::

## Problems

::problem x.geo.plane.many-lines

:::write turned-round proof | Points on two lines
Finitely many lines are drawn in the plane. No two of them are parallel, and they do not all pass through one point. Show that there is a point through which exactly two of the lines pass.
+++ hint
Turn the paper such that no line is vertical. A line $y = ax + b$ is then given by two numbers.
+++ hint
When do the lines given by $(a, b)$, $(a', b')$ and $(a'', b'')$ pass through one point $(x_0, y_0)$?
+++
Let the lines be $y = a_ix + b_i$. No two are parallel, so the $a_i$ are all different. Take the points $A_i = (a_i, b_i)$.

The line number $i$ passes through $(x_0, y_0)$ exactly if $b_i = y_0 - x_0\,a_i$, that is, if $A_i$ lies on the line with the equation $b = y_0 - x_0\,a$. So points $(x_0, y_0)$ of the old picture belong to lines of the new one that are not vertical, and the number of old lines through the point is the number of points $A_i$ on the new line.

The $A_i$ do not all lie on one line: it would not be vertical, since the $a_i$ are different, and so all old lines would pass through one point. (There are at least three lines, because two lines that are not parallel pass through one point.) By the theorem of Sylvester and Gallai some line contains exactly two of the $A_i$. It is not vertical either. So it belongs to a point through which exactly two of the old lines pass.
:::

:::write circles proof | A circle through exactly three
Finitely many points of the plane are given, at least three, and they do not all lie on one circle or one line. Show that there is a circle *or a line* that contains exactly three of them.

You may use the inversion $z \mapsto \frac{z}{|z|^2}$ of the plane without the point $0$. It is its own inverse. It carries each line that does not pass through $0$ to a circle through $0$, without the point $0$, and each line through $0$ to itself.
+++ hint
Put one of the points at $0$.
+++
Choose one of the points and shift the plane such that it is $0$. Apply the inversion to all the others. Their images do not all lie on one line. For if they did, the points themselves would lie, together with $0$, on a circle through $0$ or on a line through $0$.

There are at least three images, for two points always lie on a line. So by the theorem of Sylvester and Gallai some line $\ell$ contains exactly two of the images. Go back with the inversion. If $\ell$ does not pass through $0$, it becomes a circle through $0$, and this circle contains the two points and the point $0$, and no other of the given points. If $\ell$ passes through $0$, it stays where it is and contains exactly these three.
:::
