title: Which root is meant?
question: How does a field fit into a larger one?
design: places-for-a-field
needs: calculating with polynomials, fields, remainders; complex numbers and conjugation; roots of an equation of degree n; the degree of an extension and the minimal polynomial (dev.fld.extensions.one-element.one-equation-or-none); linear independence; partial fractions in the fourth chapter; the four readings of this design go further
colour: #6b4410
form: chapters

# Three dictionaries
@ When do two people speak of the same numbers?

Ada and Ben calculate with eight numbers each. In both worlds $1 + 1 = 0$, so there is no minus sign to worry about. Ada writes her numbers with a letter $x$:
$$0,\ 1,\ x,\ x + 1,\ x^2,\ x^2 + 1,\ x^2 + x,\ x^2 + x + 1 .$$
She adds them in the obvious way. When she multiplies, higher powers of $x$ appear, and for them she has one rule: $x^3 = x + 1$. So $x^4 = x^2 + x$, and $(x + 1)(x^2 + 1) = x^3 + x^2 + x + 1 = x^2$.

Ben does the same with a letter $y$. But his rule is $y^3 = y^2 + 1$.

Ada sends Ben the message "$x^2 + 1$". Which of his numbers does she mean?

One might think: $y^2 + 1$, of course. But then the dictionary must turn each $x$ into $y$, and Ada's rule becomes $y^3 = y + 1$. In Ben's world this is false. Whoever calculates with this dictionary soon gets different results on the two sides.

:::piece dictionary
:::

*Choose what $x$ shall be called in Ben's world.* The rest of the dictionary follows, if sums are to stay sums and squares to stay squares: $x^2 + x$ must become the square of that number plus the number itself. The piece tests all $64$ products.

:::try translate
Which translations of $x$ make a dictionary without a mistake? How many are there? Can you say *beforehand* which they are, without testing $64$ products?
+++ A hint
In all her multiplications Ada uses only one rule that is not true for every letter.
+++ Another hint
Let $b$ be the translation of $x$. What must Ben find when he calculates $b^3$? Test $b = y + 1$.
+++ Ours
Ada's rule must be true in Ben's world: $b^3 = b + 1$. If it is, then every product is right. For to multiply two of her numbers, Ada multiplies out as with any letter and then uses $x^3 = x + 1$. Ben can do the same steps with $b$.

So one looks for Ben's solutions of $t^3 = t + 1$. For $y + 1$ we get $(y + 1)^3 = y^3 + y^2 + y + 1 = (y^2 + 1) + y^2 + y + 1 = y$, and this is $(y + 1) + 1$. It works. When $b$ is a solution, so is $b^2$: where $1 + 1 = 0$, one has $(u + v)^2 = u^2 + v^2$, so squaring $b^3 = b + 1$ gives $(b^2)^3 = b^2 + 1$. This gives $y^2 + 1$, and once more $y^4 + 1 = y^2 + y$.

There are three dictionaries, with $x$ as $y + 1$, as $y^2 + 1$ or as $y^2 + y$. There is no fourth, because an equation of degree three has at most three solutions in a field.
:::

Three dictionaries, all without a mistake. Ada's message has three translations, and Ben has no way to find out which one she meant. It does not help to ask her for more equations. Every equation that she can write about her $x$ is true for all three.

:::answer 0
A first answer, however rough. **How does a field fit into a larger one?** Take two fields that you know, such as the fractions and the real numbers, or two that you do not know well. What does it mean that one of them lies in the other, and in how many ways can it be done?
:::

## Nothing falls together

A *field* is a set of numbers in which one can add, subtract, multiply, and divide by everything except $0$. An *embedding* of a field $K$ into a field $\Omega$ is a map $\varphi$ with
$$\varphi(a + b) = \varphi(a) + \varphi(b), \qquad \varphi(ab) = \varphi(a)\varphi(b), \qquad \varphi(1) = 1 .$$
It is a dictionary from $K$ into a part of $\Omega$. The part that is reached, the set of all $\varphi(a)$, is again a field. We call it a *place* of $K$ in $\Omega$.

:::try fold
Nothing in these three rules says that different numbers go to different numbers. Prove that they do.
+++ A hint
Two numbers $a \neq b$ have a difference, and one can divide by it.
+++ Ours
Let $a \ne b$, and let $d = a - b$. Then $d$ has an inverse, and $\varphi(d)\,\varphi(\tfrac1d) = \varphi(1) = 1$. So $\varphi(d) \neq 0$. As $\varphi(a) = \varphi(d) + \varphi(b)$, the numbers $\varphi(a)$ and $\varphi(b)$ are different.
:::

A field cannot be folded. It can only be laid into another one as it is. That is why the question "how does it fit?" has sharp answers.

## Where one root may go

What helped Ben will help always. Let $K$ be a field inside a larger field, and let $a$ be a number of the larger one that satisfies some equation with coefficients in $K$. Take the shortest equation: a polynomial $p$ of least degree $n$ with $p(a) = 0$ and the first coefficient $1$. Division with remainder shows that every polynomial $f$ over $K$ with $f(a) = 0$ is a multiple of $p$. The remainder is shorter than $p$ and also has the value $0$ at $a$, so it is $0$.

Write $K(a)$ for the smallest field that contains $K$ and $a$. All its numbers are [polynomials in $a$](A:fld.extensions.one-element).

:::law Where one root may go
Let $p$ be the shortest equation of $a$ over $K$, and let $\Omega$ be a field that contains $K$. For each root $b$ of $p$ in $\Omega$ there is exactly one embedding of $K(a)$ into $\Omega$ that leaves every number of $K$ where it is and sends $a$ to $b$. There are no other embeddings that leave $K$ where it is.
:::

:::try oneroot
Prove it. The map must be $f(a) \mapsto f(b)$. What could go wrong with this rule?
+++ A hint
The same number may be written as $f(a)$ and as $g(a)$ with two different polynomials.
+++ Ours
An embedding that leaves $K$ alone turns $p(a) = 0$ into $p(\varphi(a)) = 0$. So $a$ goes to a root $b$ of $p$, and then $f(a)$ must go to $f(b)$, for each polynomial $f$ over $K$. So there is at most one embedding for each root.

Now let $b$ be any root. If $f(a) = g(a)$, then $f - g$ is a multiple of $p$, and so $f(b) = g(b)$. So the rule $f(a) \mapsto f(b)$ gives each number only one value. It respects sums and products, because polynomials are added and multiplied before anything is put in for the letter.
:::

Let us try it on three small fields of numbers. Each contains the field $\mathbb Q$ of the fractions, and an embedding cannot move a fraction, since $1$ goes to $1$.

- $\mathbb Q(\sqrt2)$ has two embeddings into the real numbers, one for $\sqrt2$ and one for $-\sqrt2$. Both have the same place.
- $\mathbb Q(\sqrt[3]2)$ has the shortest equation $t^3 = 2$. In the real numbers this has *one* root, so there is one embedding. In the complex numbers there are three, and they have three different places.
- $\mathbb Q(i)$, the numbers $a + bi$ with fractions $a$ and $b$, has no embedding into the real numbers at all.

:::read R:dev.fld.embeddings.splitting-unique.no-preferred-root | Why is there no preferred square root of minus one?
Two people build the complex numbers, and nobody can say whose $i$ is whose. There you also find what happens if one adjoins all roots of an equation at once.
:::

:::found
- Everything follows from where a root goes, and a root may go to every root of its shortest equation
- A field is never folded
- Between Ada's world and Ben's there are three perfect dictionaries, and no reason to prefer one
:::

# What gives a number away
@ Which sentences know which root is meant?

Two roots of one shortest equation satisfy the same equations. But $\sqrt2$ and $-\sqrt2$ are not the same number, and everybody can tell them apart: one is positive. So some sentences do know which root is meant. Which are they?

Look at the real numbers. They contain $\sqrt2$, and all other roots, and $\pi$. How can they be laid into themselves? One might expect many ways, since $\mathbb Q(\sqrt2)$ alone has two.

:::try rigid
Let $\varphi$ be an embedding of the real numbers $\mathbb R$ into $\mathbb R$. Show that $\varphi(a) = a$ for all $a$.
+++ A hint
"Positive" can be said without the sign $<$. Which real numbers are squares?
+++ Another hint
Squares go to squares. So $a \le b$ implies $\varphi(a) \le \varphi(b)$. And fractions do not move.
+++ Ours
A real number is a square exactly if it is not negative. If $a \leq b$, then $b - a = c^2$ for some $c$, and $\varphi(b) - \varphi(a) = \varphi(c)^2 \ge 0$. So $\varphi$ keeps the order. Suppose $\varphi(a) \ne a$ for some $a$. Between the two lies a fraction $q$. If $a < q < \varphi(a)$, then $\varphi(a) \le \varphi(q) = q$, a contradiction. If $\varphi(a) < q < a$, then $q = \varphi(q) \le \varphi(a)$, again a contradiction.
:::

So the real line has *one* embedding into itself. With $\sqrt2$ it also contains $\sqrt[4]2$, whose square is $\sqrt2$, and nothing in $\mathbb R$ has the square $-\sqrt2$. The field $\mathbb Q(\sqrt2)$ has two embeddings because it is too small to know which of the two is a square. *A small field does not know the order. The more roots one adds, the more it knows.*

## Without an equation

What if a number satisfies no equation at all? Such numbers are called *transcendental*. [$\pi$ is one, and so is $e$](A:nt.transc.values). Then $\mathbb Q(\pi)$ consists of all fractions $\frac{f(\pi)}{g(\pi)}$, where $f$ and $g$ are polynomials with fractions as coefficients and $g$ is not the zero polynomial. No such denominator is $0$, and two such expressions are equal only if they are equal as formulas, for otherwise $\pi$ would satisfy an equation.

:::try free
Into which numbers can $\pi$ go, in an embedding of $\mathbb Q(\pi)$ into $\mathbb C$? Can the field be laid into *itself* so that something remains uncovered?
+++ A hint
$\pi \mapsto \pi^2$.
+++ Ours
It can go to every number $b$ that is transcendental, and to no other. For each such $b$ the rule $\frac{f(\pi)}{g(\pi)} \mapsto \frac{f(b)}{g(b)}$ makes sense, because $g(b)$ is not $0$, and it respects sums and products. If $b$ satisfied an equation $g(b) = 0$, then $g(\pi) \neq 0$ would have to go to $0$, and a field does not fold.

So $\pi$ can go to $e$, to $-\pi$, to $\pi + 1$. It can go to $\pi^2$. The place is then the field $\mathbb Q(\pi^2)$, a perfect copy of $\mathbb Q(\pi)$ inside $\mathbb Q(\pi)$. It does not contain $\pi$. For $\pi = \frac{f(\pi^2)}{g(\pi^2)}$ would mean $t\,g(t^2) = f(t^2)$ as polynomials. On the left all exponents are odd and on the right they are even.
:::

A number without an equation can go almost anywhere. No sentence that uses only fractions and the four operations tells $\pi$ from $e$. To know $\pi$, one has to know its size.

And the complex numbers? They have all roots, and still they are the opposite of rigid. Conjugation is an embedding that moves $i$. There are [more others](A:fld.transcendental.complex-automorphisms) than there are complex numbers, and some of them send $\sqrt2$ to $-\sqrt2$. The proof uses the axiom of choice, and it gives no rule by which one could calculate a single one of them.

:::try tornline
Let $\varphi$ be an embedding of $\mathbb C$ into $\mathbb C$ with $\varphi(\sqrt2) = -\sqrt2$. Where does the real line go? Can it go onto itself?
+++ Ours
No. If all real numbers went to real numbers, $\varphi$ would be an embedding of $\mathbb R$ into $\mathbb R$. The only one leaves $\sqrt2$ where it is. So some real numbers go to numbers that are not real. The new place of the real line is a field with the same rules of calculation, lying elsewhere among the complex numbers.
:::

:::found
- The real numbers have only one place in themselves, because they know from squares what is positive
- A number without an equation can go to every other one of this kind
- Which root is meant can be said by size, and sometimes by further roots, never by an equation with fractions alone
:::

# A square made of paper sheets
@ Can the other root forbid something that one can see?

A sheet of paper of the usual European kind has sides in the ratio $1 : \sqrt2$. Fold it in the middle, and each half has the same shape again. So there is one sheet for posters, one for letters, one for notes, all of one shape.

*Can one lay a square with such sheets?* The sheets may have any sizes whatever, also sizes that no shop sells. They may lie upright or on their sides. They must not overlap, and nothing may stay uncovered. Finitely many are allowed.

Take some paper and try. It nearly works in many ways.

Let us first see how one could lay a square with rectangles of *some* common shape. The shape is given by a number $r$: the sides have the ratio $1 : r$. Cut $k_1$ upright strips from the square, each as high as the square, with the width $r$ times the height. From the rest cut $k_2$ rectangles lying across it, with the height $r$ times the width. From what is left again $k_3$ upright ones, and so on. The last lot must fill the rest exactly.

:::piece strips
:::

*Choose how many of each.* For most $r$ something is left over at the end. The piece looks for the shapes $r$ with which nothing is left. They are the solutions of an equation, and the small picture shows *all* its solutions, the complex ones too.

:::try three
Cut a square into three rectangles of the same shape and of three *different* sizes. Which equation does the shape satisfy?
+++ A hint
One of each: one upright strip, one across, and one that fills the rest.
+++ Ours
Let the square have the side $1$. The strip has the width $r$, and a piece with the width $w = 1 - r$ and the height $1$ remains. Across it lies a rectangle with the height $rw$. The rest has the height $1 - rw$ and the width $w$, and it must be upright with the shape $r$, so $w = r(1 - rw)$. This gives $w(1 + r^2) = r$, and with $w = 1 - r$
$$r^3 - r^2 + 2r - 1 = 0 .$$
The only real solution is $r = 0.5698\dots$ The three widths and heights are all different.
:::

Play with the numbers, and watch the small picture. For two lots one gets two real shapes, or one of them twice, or two complex numbers. For three lots there may be one real shape with two complex companions. All of them, real and complex, lie to the right of the vertical axis. Never on it or to the left. Why should the complex solutions care? Nobody can cut a rectangle with a complex side.

:::try sheets
Now the paper. Let $r = \sqrt2$. Suppose that a square with the side $1$ is laid with finitely many sheets, and suppose for the moment that all their sides are numbers $a + b\sqrt2$ with fractions $a$ and $b$. Show that this is impossible.
+++ A hint
Write down that the areas of the sheets add up to $1$. It is an equation in $\mathbb Q(\sqrt2)$. This field has another embedding.
+++ Another hint
A sheet with the short side $s$ has the area $\sqrt2\,s^2$. What does this become?
+++ Ours
Let $s_1, \dots, s_m$ be the short sides. Then
$$\sqrt2\,s_1^2 + \sqrt2\,s_2^2 + \dots + \sqrt2\,s_m^2 = 1 .$$
Let $\varphi$ be the embedding with $\varphi(\sqrt2) = -\sqrt2$, and apply it to both sides:
$$-\sqrt2\,\varphi(s_1)^2 - \sqrt2\,\varphi(s_2)^2 - \dots - \sqrt2\,\varphi(s_m)^2 = 1 .$$
All $\varphi(s_j)$ are real. So the left side is not positive, and the right side is $1$.
:::

That is the whole reason. The other root has told us something about paper. In the other place, each sheet has a *negative* area. Nobody can lay such sheets on a table, but one can add them up, and the sum must be the area of the square, which is $1$ in both places.

## Sides that are other numbers

There is a gap. Perhaps the sides are not in $\mathbb Q(\sqrt2)$. Somebody may have used a sheet with the short side $\frac1\pi$.

:::try sides
Show that then there would also be a way of laying the square in which all sides are numbers $a + b\sqrt2$ with fractions $a$ and $b$.
+++ A hint
Write down the places of all edges as unknowns: $x_1 < x_2 < \dots$ for the upright ones and $y_1 < y_2 < \dots$ for the others. Which *linear* equations say that every rectangle has the right shape?
+++ Another hint
A system of linear equations with coefficients in a field is solved by elimination. Some unknowns can be chosen freely, and the others are calculated from them. Everything stays in the field. How near can one come to the solution that somebody has found?
+++ Ours
Let $x_1 < \dots < x_k$ be all the places where an upright edge lies, and $y_1 < \dots < y_l$ the heights of the others. Each sheet reaches from some $x_i$ to some $x_j$ and from some $y_u$ to some $y_v$. That it has the right shape is an equation $x_j - x_i = \sqrt2\,(y_v - y_u)$, or the same with the sides exchanged. Also $x_1 = y_1 = 0$ and $x_k = y_l = 1$. All these equations are linear, with coefficients in $\mathbb Q(\sqrt2)$.

Elimination gives all solutions: some unknowns are free, and the others are expressions $c_0 + c_1t_1 + \dots$ in the free ones, with coefficients in $\mathbb Q(\sqrt2)$. Now replace the values of the free unknowns by fractions that are very near to them. Then all unknowns change very little, and they are in $\mathbb Q(\sqrt2)$. If the change is small enough, the order of the $x_i$ and of the $y_u$ stays the same. Then the picture has the same pattern as before, so the sheets still cover the square and do not overlap. And all shapes are right, because the equations hold.
:::

So a square cannot be laid with sheets of the usual shape, however small and however many.

:::try golden
Try other shapes. A square shall be laid with rectangles of the shape $r$. What about the golden ratio $\frac{1 + \sqrt5}2$? What about $\frac{3 + \sqrt5}2$? And $\sqrt2 + 1$?
+++ A hint
Only one of the three has a companion that does not forbid it.
+++ Ours
The companion of $\frac{1 + \sqrt5}2 = 1.618\dots$ is $\frac{1 - \sqrt5}2 = -0.618\dots$, so it is impossible. The companion of $1 + \sqrt2$ is $1 - \sqrt2 < 0$, and it is impossible too. The companion of $\frac{3 + \sqrt5}2 = 2.618\dots$ is $\frac{3 - \sqrt5}2 = 0.381\dots$ It does not forbid anything. That is no proof that it can be done. But with $r^2 = 3r - 1$ one finds $\frac r3 + \frac1{3r} = \frac{r^2 + 1}{3r} = 1$. So cut the square into a strip of the width $\frac r3$ and one of the width $\frac1{3r}$. The first is a pile of three sheets with the height $\frac13$ and the width $r \cdot \frac13$. The second is a pile of three with the width $\frac1{3r}$ and the height $\frac13$. Six sheets, all of the same shape.
:::

## Complex companions, and none at all

The numbers $\sqrt2$ and $\frac{1+\sqrt5}2$ have one companion each, a real one. Let $r$ be a positive number that satisfies an equation of any degree with fractions as coefficients. Its shortest equation may have complex roots.

:::try complexroot
Let $s$ be a complex root of the shortest equation of $r$, with a real part that is not positive. Show that a square cannot be laid with rectangles of the shape $r$. By the argument with the edges you may suppose that all sides lie in $\mathbb Q(r)$.
+++ A hint
Let $\varphi$ be the embedding with $\varphi(r) = s$. The area $\varphi(w)\varphi(h)$ is of no use: a square of a complex number can point in any direction. What can one multiply to get something with a known sign?
+++ Another hint
Give a rectangle with the width $w$ and the height $h$ the new area $\varphi(w)\,\overline{\varphi(h)}$. When a rectangle is cut into smaller ones, do these new areas add up?
+++ Ours
The new area is $[w, h] = \varphi(w)\,\overline{\varphi(h)}$. It is additive in the width and in the height: $[w + w', h] = [w, h] + [w', h]$, and the same for $h$. So if one lengthens all edges of the pattern right across the square, the square is cut into a grid, and the new area of the square is the sum over all cells of the grid. The new area of each sheet is the sum over the cells in it. So the new areas of the sheets add up to that of the square, which is $1 \cdot 1 = 1$.

A sheet with $w = rh$ has the new area $s\,\varphi(h)\overline{\varphi(h)} = s\,|\varphi(h)|^2$, and one with $h = rw$ has $\overline s\,|\varphi(w)|^2$. In both cases the real part is not positive. So the sum cannot be $1$.
:::

:::try noequation
And if $r$ satisfies no equation at all?
+++ Ours
Then $r$ can go to every number without an equation, for example to $-r$. The embedding $\varphi$ of $\mathbb Q(r)$ into $\mathbb R$ with $\varphi(r) = -r$ gives each sheet the area $\varphi(w)\varphi(h) = -r\,\varphi(\cdot)^2 \leq 0$. So it is impossible. No square can be laid with rectangles of the shape $1 : \pi$.
:::

The freedom of a number is what forbids the figure. The more places a field has, the more tests a figure must pass.

:::found
- An equation that holds in one place holds in every place, also if it speaks of areas
- Sheets of the shape $1 : \sqrt2$ never fill a square
- If a square can be laid with rectangles of the shape $r$, then $r$ satisfies an equation, and all roots of its shortest equation have positive real part
:::

# Nothing else forbids it
@ If no root objects, how does one find the cuts?

A list of obstacles is worth much more when one knows that it is complete. In 1994 and 1995 Christopher Freiling and David Rinne, and Miklós Laczkovich and György Szekeres, [published this theorem](https://arxiv.org/abs/1604.00316).

:::law Squares made of one shape
Let $r > 0$. A square can be cut into finitely many rectangles whose sides have the ratio $1 : r$ if and only if $r$ satisfies an equation with fractions as coefficients and all roots of its shortest equation have positive real part.
:::

One half is done. For the other half we need a way to cut, and we already have one: strips, then strips across, and so on. Let us allow strips of any thickness that is a fraction times $r$.

:::try fraction
A rectangle has the height $h$ and the width $\frac mn \cdot rh$, with whole numbers $m, n \ge 1$. Cut it into rectangles of the shape $r$.
+++ Ours
Cut it into $n$ rows, each with the height $\frac hn$. A row has the width $m \cdot r\frac hn$, so it can be cut into $m$ rectangles with the height $\frac hn$ and the width $r\frac hn$. Together there are $mn$ of them.
:::

:::try chain
Suppose that there are positive fractions $c_1, \dots, c_n$ with
$$1 = c_1r + \cfrac1{c_2r + \cfrac1{\ddots + \cfrac1{c_nr}}} .$$
Show that then a square can be cut.
+++ A hint
Read the formula from the outside. The number $1$ is the width of the square divided by its height. After the first strip, what is the *height* of the rest divided by its *width*?
+++ Ours
Let the square have the side $1$. A strip with the width $c_1r$ and the height $1$ can be cut by the last task. The rest has the height $1$ and the width $1 - c_1r$. So its height divided by its width is $c_2r + \frac1{\cdots}$, the denominator in the formula. Turn the sheet by a quarter turn, and the task is the same again with a shorter formula: a rectangle whose width divided by its height is $c_2r + \frac1{\cdots}$. The strip of the width $c_2r$ times the height can be cut, and so on. At the end the width divided by the height is $c_nr$, and that is one strip. All widths are positive, because all the numbers in the formula are.
:::

So we look for such a formula. For $\frac{3 + \sqrt5}2$ it was $\frac r3 + \frac1{3r}$. In general we shall take it from the equation.

Let $P$ be the shortest equation of $r$, with the roots $s_1, \dots, s_n$, all with positive real part. Its coefficients are fractions. Its mirror image is $Q(z) = (z + s_1)(z + s_2) \cdots (z + s_n)$, which is $P(-z)$, up to the sign. In $Q + P$ and in $Q - P$ every second power of $z$ is missing. Consider
$$G(z) = \frac{Q(z) + P(z)}{Q(z) - P(z)} .$$

For $r^2 - 3r + 1$ the mirror image is $z^2 + 3z + 1$, and $G(z) = \frac{2z^2 + 2}{6z} = \frac z3 + \frac1{3z}$. That is our formula. And in general $G(r) = 1$, because $P(r) = 0$. So it remains to see that $G$ can always be taken apart in this way.

:::try halfplane
Let $z$ be a complex number with positive real part. Show that $|P(z)| < |Q(z)|$, and that $G(z)$ has positive real part.
+++ A hint
Of the two points $s$ and $-\overline s$, one lies to the right of the vertical axis, and the other is its mirror image. To which of them is $z$ nearer?
+++ Another hint
Put $w = \frac{P(z)}{Q(z)}$. Then $G(z) = \frac{1 + w}{1 - w}$. Calculate $(1 + w)(1 - \overline w)$.
+++ Ours
If $z$ and $s$ lie to the right of the axis, then $z$ is nearer to $s$ than to its mirror image $-\overline s$. So $|z - s| < |z + \overline s|$. Multiply this over all roots. As $P$ has real coefficients, with each root $s$ the number $\overline s$ is a root as well, so the product of all $|z + \overline s_j|$ is $|Q(z)|$. This gives $|P(z)| < |Q(z)|$.

So $w = \frac{P(z)}{Q(z)}$ has $|w| < 1$, and
$$\frac{1 + w}{1 - w} = \frac{(1 + w)(1 - \overline w)}{|1 - w|^2} = \frac{1 - |w|^2 + (w - \overline w)}{|1 - w|^2} .$$
Here $w - \overline w$ has the real part $0$. So the real part is $\frac{1 - |w|^2}{|1 - w|^2} > 0$.
:::

So $G$ sends the right half of the plane into the right half. Also $G(-z) = -G(z)$, because $z \mapsto -z$ exchanges $P$ and $Q$ up to a common sign. Hence it sends the left half into the left half.

:::try peel
Show that $G(z) = c_1z + R(z)$, where $c_1$ is a positive fraction and $R$ is $0$ or again sends the right half to the right half, with $R(-z) = -R(z)$. Then finish the proof.
+++ A hint
Where can the denominator of $G$ be $0$? Near such a place $G$ takes very large values in all directions. And how fast do the directions turn?
+++ Another hint
Partial fractions. All places where $G$ becomes infinite lie on the vertical axis, and each contributes a term $\frac a{z - iy}$ with $a > 0$.
+++ Ours
The highest power of $z$ is $2z^n$ in $Q + P$ and $2(s_1 + \dots + s_n)z^{n-1}$ in $Q - P$. The sum of the roots is a fraction, and it is positive. So $G(z) = c_1z + R(z)$ with $c_1 = \frac1{s_1 + \dots + s_n}$, and $R$ stays bounded for large $z$. In fact it tends to $0$, because $R(-z) = -R(z)$.

Let $G$ become infinite at $z_0$, like $\frac a{(z - z_0)^m}$. Near $z_0$ its values point in all directions. So $z_0$ cannot lie in the right half, where the values have positive real part, nor in the left half. So $z_0 = iy$ lies on the axis. Now go round $z_0$ on a small half circle on the right side. The direction of $z - z_0$ turns by half a turn, and that of $G$ by $m$ half turns. It must never point to the left. So $m = 1$, and $a$ is positive.

So partial fractions give
$$R(z) = \frac{a_1}{z - iy_1} + \dots + \frac{a_k}{z - iy_k}, \qquad a_j > 0 .$$
If $z$ is in the right half, so is each $z - iy_j$, and so is $\frac{a_j}{z - iy_j}$. So $R$ sends the right half to the right half, or there are no terms at all and $R = 0$.

If $R$ is not $0$, then $\frac1R$ has the same two properties, because $\frac1w$ has positive real part if $w$ has. It grows like $\frac z{a_1 + \dots + a_k}$. Its numerator and denominator have smaller degrees than those of $G$, and their coefficients are still fractions, since one has only divided polynomials. So the same can be done with $\frac1R$, and then again. The degrees fall, so it ends after finitely many steps, and
$$G(z) = c_1z + \cfrac1{c_2z + \cfrac1{\ddots + \cfrac1{c_mz}}}$$
with positive fractions. Put $z = r$. The left side is $1$.
:::

So the method finds the cuts as well. For the shape $2 + \sqrt2$, with $P = z^2 - 4z + 2$, it gives $1 = \frac r4 + \frac1{2r}$: four sheets in one strip and two in the other. In the next piece the shape is $q + \sqrt2$, and you choose $q$.

:::piece cuts
:::

*Move $q$.* As long as $q < \sqrt2$, the companion $q - \sqrt2$ is negative and nothing can be done. As soon as it is positive, the square falls into finitely many sheets. Just behind the border it takes many.

:::try cuberoot
Which of these shapes can fill a square: $\sqrt[3]2$, or $1 + \sqrt[3]2$? Find the formula for the one that can.
+++ A hint
The roots of $z^3 = 2$ are $\sqrt[3]2$ and two complex numbers with the real part $-\frac12\sqrt[3]2 = -0.62\dots$
+++ Ours
$\sqrt[3]2$ cannot. $1 + \sqrt[3]2$ can, for its companions have the real part $0.37\dots$ Its equation is $(z - 1)^3 = 2$, that is $P = z^3 - 3z^2 + 3z - 3$, and $Q = z^3 + 3z^2 + 3z + 3$. So
$$G = \frac{z^3 + 3z}{3z^2 + 3} = \frac z3 + \frac{2z}{3z^2 + 3}, \qquad \frac{3z^2 + 3}{2z} = \frac{3z}2 + \frac3{2z} .$$
So $1 = \frac r3 + \cfrac1{\frac32r + \cfrac1{\frac23r}}$. That is $3 + 6 + 6 = 15$ sheets.
:::

In 1940 Rowland Brooks, Cedric Smith, Arthur Stone and William Tutte turned squares cut into squares into electric circuits. This method can be read in the same way. A formula of this kind describes a ladder of coils and capacitors, and "positive real part" means that such a circuit never creates energy.

:::answer 1
A question about scissors was decided by numbers that lie elsewhere. **How does a field fit into a larger one?** What can one learn from the fact that there are several ways?
:::

# Positive wherever one looks
@ When is a number a sum of squares?

In the real numbers, positive means "a square". In the field $\mathbb Q$ of the fractions, $2$ is not a square. But it is a sum of squares, $1 + 1$, and [every positive whole number is the sum of four](A:nt.squares.four-squares). So is every positive fraction: $\frac mn = \frac{mn}{n^2}$.

Now take $\mathbb Q(\sqrt2)$. The number $3 + 2\sqrt2$ is a square, $(1 + \sqrt2)^2$. And $1 + \sqrt2$?

:::try notsum
Show that $1 + \sqrt2$ is not a sum of squares of numbers in $\mathbb Q(\sqrt2)$, though it is positive.
+++ Ours
If $1 + \sqrt2 = u_1^2 + \dots + u_k^2$, apply the embedding with $\sqrt2 \mapsto -\sqrt2$. Then $1 - \sqrt2 = \varphi(u_1)^2 + \dots + \varphi(u_k)^2 \ge 0$. But $1 - \sqrt2 < 0$.
:::

A sum of squares must be positive, or $0$, in *every* real place. Is this enough? Take $3 + \sqrt2$, which is positive in both places. It is not a square in $\mathbb Q(\sqrt2)$. Is it a sum of squares?

Draw each number $u$ of $\mathbb Q(\sqrt2)$ as a point of the plane, with its value in the first place to the right and its value in the second place upwards. A square lies in the upper right quarter. Multiplying by a positive fraction moves a point along its ray from the origin.

:::piece quadrant
:::

*Choose a fraction $t$, and look at the square of $t + \sqrt2$ and that of $t - \sqrt2$.* The goal is a pair of rays with $3 + \sqrt2$ between them.

:::try foursquares
Let $a + b\sqrt2$ be positive in both places. Show that it is a sum of squares in $\mathbb Q(\sqrt2)$.
+++ A hint
If a point lies between two rays, it is a sum of a point on the one and a point on the other. Which rays are the rays of squares, and how close do they come to the two axes?
+++ Another hint
$(t \pm \sqrt2)^2 = t^2 + 2 \pm 2t\sqrt2$. For $t$ near $\sqrt2$ the square $(t - \sqrt2)^2$ is almost $0$ in one place and not in the other. And a positive fraction is a sum of four squares.
+++ Ours
That both places are positive means $a > |b|\sqrt2$. If $b = 0$, then $a$ is a positive fraction, and we are done. Otherwise let $b > 0$. (For $b < 0$ exchange the two places.)

For a fraction $t > 0$ we have $(t + \sqrt2)^2 = (t^2 + 2) + 2t\sqrt2$. Here the quotient of the two coefficients is $\frac{2t}{t^2 + 2}$. At $t = \sqrt2$ it would be $\frac1{\sqrt2}$. As $\frac ba < \frac1{\sqrt2}$, there is a fraction $t$ so near to $\sqrt2$ that $\frac{2t}{t^2 + 2} > \frac ba$. Let $v = \frac b{2t}$, a positive fraction. Then
$$a + b\sqrt2 = v\,(t + \sqrt2)^2 + \bigl(a - v(t^2 + 2)\bigr),$$
and the last bracket is a positive fraction, by the choice of $t$. Now write $v$ as a sum of four squares of fractions, and the bracket as well. This gives $a + b\sqrt2$ as a sum of eight squares.
:::

For $3 + \sqrt2$ one may take $t = 1$. Then $3 + \sqrt2 = \frac12(1 + \sqrt2)^2 + \frac32$. With $\frac12 = \frac14 + \frac14$ and $\frac32 = 1 + \frac14 + \frac14$ these are five squares.

:::law Sums of squares, seen from both places
A number $u \neq 0$ of $\mathbb Q(\sqrt2)$ is a sum of squares of numbers in $\mathbb Q(\sqrt2)$ if and only if it is positive in both places.
:::

In every field of finite degree over $\mathbb Q$ the same holds with all its real places, and four squares are enough. David Hilbert conjectured it in 1902, and the first [published proof](https://arxiv.org/abs/2005.06566) is by Carl Ludwig Siegel, in 1921.

:::try noplace
Take a field that has *no* place in the real numbers, such as $\mathbb Q(\sqrt{-2})$. Then nothing is demanded of its numbers. Is really *every* number of this field a sum of squares? Begin with $-1$.
+++ A hint
$1 + 1 = 2$, and there is a number with the square $-2$. And $c = \left(\frac{c+1}2\right)^2 - \left(\frac{c-1}2\right)^2$ for every $c$.
+++ Ours
$1^2 + (\sqrt{-2})^2 = 1 - 2 = -1$. So $-1$ is a sum of two squares. For every number $c$
$$c = \left(\frac{c + 1}2\right)^2 - \left(\frac{c - 1}2\right)^2 = \left(\frac{c+1}2\right)^2 + \left(\frac{c-1}2\right)^2 + \left(\sqrt{-2}\cdot\frac{c-1}2\right)^2 .$$
So every number is a sum of three squares.
:::

Among the paper sheets, a companion with the wrong sign forbade a square, and if none did, there was one. Here a place with the wrong sign forbids a sum of squares, and if none does, there is one. In both cases one has to look at the number from every place where it can stand.

:::found
- "Positive" makes sense only in a real place, and a field may have several of them, or none
- A number of $\mathbb Q(\sqrt2)$ is a sum of squares exactly if it is $0$ or positive in both places
- Where there is no real place, nothing is negative
:::

# A pattern that never repeats
@ What do two places make together?

A number of the form $a + b\sqrt2$ with *whole* $a$ and $b$ can come as near as one likes to any point of the line. Choose from all these numbers only some, by a rule. The rule does not look at the number itself. It looks at its value in the other place: take $u = a + b\sqrt2$ if
$$0 \leq a - b\sqrt2 < 1 .$$

:::piece window
:::

Above you see the numbers $u$ that are chosen, on the line. Below, each point $(a, b)$ of the grid is drawn by its two values, and the band is the window. *Walk along the line.* The points are not crowded any more. They stand like posts of a fence, and the fence has only two kinds of gaps.

:::try gaps
Let $u$ be chosen, and write $u'$ for its value in the other place. Show that the next chosen number is $u + 2 + \sqrt2$ if $u' < \sqrt2 - 1$, and $u + 1 + \sqrt2$ otherwise.
+++ A hint
First find all $d = a + b\sqrt2 > 0$ with whole $a, b$ and $|d'| < 1$, for the smallest values of $d$. Note that $a = \frac{d + d'}2$.
+++ Another hint
What does adding $1 + \sqrt2$ do in the other place? And adding $2 + \sqrt2$?
+++ Ours
If $u$ and $u + d$ are both chosen, then $|d'| < 1$, because both values in the other place lie in a window of length $1$. Let $0 < d \le 2 + \sqrt2$. Then $a = \frac{d + d'}2$ lies between $-\frac12$ and $2.21$, so it is $0$, $1$ or $2$. If $a = 0$, then $d = b\sqrt2$ with $b \geq 1$, and $d' = -b\sqrt2$ is larger than $1$ in size. That is excluded. If $a = 1$, then $|1 - b\sqrt2| < 1$ gives $b = 1$. If $a = 2$, then $|2 - b\sqrt2| < 1$ gives $b = 1$ or $b = 2$, and $2 + 2\sqrt2$ is too large. So only $1 + \sqrt2$ and $2 + \sqrt2$ are possible.

In the other place the first adds $1 - \sqrt2 = -0.41\dots$ and the second adds $2 - \sqrt2 = 0.58\dots$ If $u' \geq \sqrt2 - 1$, the first step leads into the window. If $u' < \sqrt2 - 1$, it leads out, and then the second leads to $u' + 2 - \sqrt2$, which lies between $0$ and $1$. So exactly the step named is the next one.
:::

Is there a rule in the order of short and long gaps? One sees that two long gaps never stand side by side, and that short ones come singly or in pairs. It looks nearly regular. Does it repeat?

:::try never
Suppose that the whole pattern falls onto itself when it is shifted by some number $P$. Show that $P = 0$.
+++ A hint
Shift it again and again. What happens in the other place?
+++ Ours
$0$ is chosen, so $P$ is chosen, and it is of the form $a + b\sqrt2$. With $u$ also $u + P$, $u + 2P$, $u + 3P$ and so on are chosen, and because one can shift back, also $u - P$, $u - 2P$ and so on. In the other place these are $u' + nP'$ for all whole $n$, and all of them lie in the window. This is possible only if $P' = 0$. Then $a = b\sqrt2$, so $a = b = 0$ and $P = 0$.
:::

So the fence never repeats. And yet it is as orderly as something can be that does not repeat. Every finite piece of it occurs again and again, and never farther apart than some fixed distance.

:::try again
Show this. Take the posts between two given places. Show that there are infinitely many $d$ such that the pattern looks the same when one goes on by $d$.
+++ A hint
For the posts to be there again, their values in the other place must stay in the window. For no new posts to appear, the values of those that are not chosen must stay outside. How much room is there?
+++ Ours
In a piece of finite length there are finitely many posts. For all other numbers $a + b\sqrt2$ in the piece the value in the other place is outside the window. If this value lies below $-1$ or above $2$, a shift by less than $1$ does no harm. Only finitely many numbers $a + b\sqrt2$ lie in the piece and have their other value between $-1$ and $2$, because $a$ and $b$ are then bounded.

Suppose first that no other value lies exactly on the edge $0$ of the window. Then there is an $\varepsilon > 0$ such that none of these finitely many values crosses an edge when it is moved by less than $\varepsilon$. So every $d = a + b\sqrt2$ with $|d'| < \varepsilon$ works. There are infinitely many, for example the powers of $1 + \sqrt2$ from some point on, because $1 - \sqrt2$ is smaller than $1$ in size. The value $0$ belongs only to the number $0$ itself, and the value $1$ only to $1$. If one of these lies in the piece, take only shifts with $0 \le d' < \varepsilon$, that is, the even powers. Then $0$ stays in the window, and $1$ stays outside.

Such shifts are never farther apart than a fixed distance. For multiply all posts of the fence by $\lambda = (1 + \sqrt2)^{2k}$. In the other place this multiplies by $(\sqrt2 - 1)^{2k}$, which is below $\varepsilon$ if $k$ is large. So all the products are numbers $d$ with $0 \leq d' < \varepsilon$, and their gaps are at most $\lambda(2 + \sqrt2)$.
:::

:::try share
Which part of all gaps is long?
+++ A hint
Follow the walk in the other place only. It adds $1 - \sqrt2$, or $2 - \sqrt2$ if it would fall out. Bend the window into a circle.
+++ Ours
On a circle of length $1$ both steps are the same, a turn by $1 - \sqrt2$, because the two differ by $1$. So the walk in the other place turns by an irrational part of the circle, again and again. It visits every arc [as often as its length says](A:nt.approx.equidistribution). A gap is long when the walk is in the arc from $0$ to $\sqrt2 - 1$. So the part is $\sqrt2 - 1 = 41.4\dots$ per cent. It is not a fraction, and this proves once more that the pattern does not repeat.
:::

In the plane and in space one can do the same, and get patterns with an order that no wallpaper can have. In 1982 Dan Shechtman saw that a rapidly cooled alloy of aluminium and manganese throws electrons into sharp points, as a crystal does, but with a [symmetry of order ten](https://en.wikipedia.org/wiki/Quasicrystal), which no repeating pattern has. A band cut from a grid is a model for such solids. The atoms stand in our place, and the reason why they stand there is in another one.

:::answer 2
You have seen a field forbid a figure, and you have seen one arrange a pattern. **How does a field fit into a larger one?** What do its places know together that none of them knows alone?
:::

# How many places?
@ How many embeddings can there be, and when are there fewer?

So far we have counted by eye: two for $\mathbb Q(\sqrt2)$, three for Ada's world in Ben's. Let us count in general. Let $K$ be a field inside $L$. If $L$ has finite dimension $n$ over $K$, one says that $L$ has the *degree* $n$ over $K$. We look at the embeddings of $L$ into a field $\Omega \supseteq K$ that leave the numbers of $K$ where they are.

:::law Different embeddings do not cancel
Let $\varphi_1, \dots, \varphi_m$ be different embeddings of a field $L$ into a field $\Omega$, and let $c_1, \dots, c_m$ be numbers of $\Omega$ with
$$c_1\varphi_1(u) + c_2\varphi_2(u) + \dots + c_m\varphi_m(u) = 0 \quad \text{for all } u \text{ in } L .$$
Then all $c_j$ are $0$.
:::

:::try dedekind
Prove it. Suppose that there is a sum which is always $0$, with as few terms as possible, and make a shorter one.
+++ A hint
There is a $v$ with $\varphi_1(v) \neq \varphi_2(v)$. Put $uv$ in the place of $u$.
+++ Ours
Take such a sum with as few terms as possible, all with $c_j \ne 0$. One term alone is impossible, since $\varphi_1(1) = 1$. So there are at least two. Choose $v$ with $\varphi_1(v) \neq \varphi_2(v)$. If the sum is $0$ for all $u$, it is also $0$ for all $uv$:
$$c_1\varphi_1(v)\varphi_1(u) + c_2\varphi_2(v)\varphi_2(u) + \dots = 0 .$$
Multiply the first equation by $\varphi_1(v)$ and subtract. The first term is gone. The second has the coefficient $c_2(\varphi_1(v) - \varphi_2(v)) \neq 0$. So this is a shorter sum of the same kind, a contradiction.
:::

:::try atmost
Let $L$ have the degree $n$ over $K$. Conclude that there are at most $n$ embeddings of $L$ into $\Omega$ that leave $K$ where it is.
+++ A hint
Suppose there were $n + 1$. An embedding of this kind is known when one knows where a basis goes. Set up linear equations for numbers $c_1, \dots, c_{n+1}$.
+++ Ours
Let $e_1, \dots, e_n$ be a basis of $L$ over $K$, and suppose there are $n + 1$ such embeddings. The $n$ equations
$$c_1\varphi_1(e_k) + \dots + c_{n+1}\varphi_{n+1}(e_k) = 0, \qquad k = 1, \dots, n,$$
for $n + 1$ unknowns have a solution other than $0$. Each $u$ in $L$ is a sum of multiples $a_ke_k$ with $a_k$ in $K$, and all $\varphi_j$ leave $a_k$ where it is. So the sum is $0$ for all $u$, and this contradicts the law.
:::

When there are fewer than $n$, something is missing or something has fallen together. *Missing* is easy to mend: $\mathbb Q(\sqrt[3]2)$ has the degree $3$ and one embedding into $\mathbb R$, but three into $\mathbb C$. In $\mathbb C$ no root is ever missing. Can two roots of a shortest equation fall together?

:::try double
Let $p$ be the shortest equation of a complex number over a field $K$ of complex numbers. Show that $p$ has no double root. Use the slope $p'$.
+++ Ours
At a double root $b$ both $p$ and $p'$ are $0$. The polynomial $p$ is the shortest equation of $b$ as well: the shortest equation of $b$ divides $p$, and $p$ has no divisor over $K$ of a smaller positive degree, for one of the two factors would be a shorter equation of the number we began with. But $p'$ is shorter than $p$ and is not the zero polynomial, since it begins with $nX^{n-1}$. So $p'(b) \ne 0$.
:::

So for a field of finite degree $n$ over $\mathbb Q$ there are [exactly $n$ embeddings](A:fld.embeddings.count) into $\mathbb C$, also if it is built from several roots. But look at the proof. It uses that $n$ is not $0$ when it stands before $X^{n-1}$. In Ada's world $1 + 1 = 0$.

:::try onlyone
Let $K$ be the field of all fractions of polynomials in a letter $t$, with coefficients $0$ and $1$ and $1 + 1 = 0$. Adjoin a square root $s$ of $t$. Show that $t$ is no square in $K$, so that $K(s)$ has the degree $2$. How many embeddings into a larger field leave $K$ where it is?
+++ A hint
In this world $X^2 - s^2 = (X - s)^2$.
+++ Ours
If $t = \left(\frac fg\right)^2$, then $t\,g^2 = f^2$. The degree on the left is odd, and on the right it is even. So $X^2 - t$ is the shortest equation of $s$. An embedding must send $s$ to a root of it. But $X^2 - t = X^2 - s^2 = (X - s)^2$, and if a product is $0$, one of the factors is. The only root is $s$. In every larger field there is just *one* embedding, though the degree is $2$. No larger field can mend this.
:::

:::read R:dev.fld.embeddings.perfect.roots-coincide | When can two roots of an irreducible polynomial coincide?
It happens only in worlds where some number of ones adds up to $0$, and not even in all of these. There you see exactly in which.
:::

## The same place twice

An embedding is a map, and its place is only what the map reaches. The two embeddings of $\mathbb Q(\sqrt2)$ have the same place. The three of $\mathbb Q(\sqrt[3]2)$ into $\mathbb C$ have three.

:::try ninth
The number $a = 2\cos 20°$ has the shortest equation $t^3 - 3t - 1 = 0$. Show that $2 - a^2$ is another root of it, and that all three embeddings of $\mathbb Q(a)$ into $\mathbb C$ have the same place.
+++ A hint
$2\cos 2x = (2\cos x)^2 - 2$ and $2\cos 3x = (2\cos x)^3 - 3 \cdot 2\cos x$. For which angles $x$ is $2\cos x$ a root?
+++ Ours
By the formula for the triple angle, $2\cos x$ is a root exactly if $2\cos 3x = 1$. This holds for $x = 20°$, $140°$ and $260°$, and it gives three different numbers. The formula for the double angle gives $2 - a^2 = -2\cos 40° = 2\cos 140°$. So this is another root. (No fraction is a root, since only $1$ and $-1$ come into question. So the equation cannot be shortened.)

The sum of the three roots is $0$, because there is no term with $t^2$. So the third is $a^2 - a - 2$. All three lie in $\mathbb Q(a)$. An embedding sends $a$ to one of them, so its place lies in $\mathbb Q(a)$. It has the same dimension over $\mathbb Q$, so it is all of $\mathbb Q(a)$.
:::

A field of finite degree over $K$ that has the same place in every embedding is called *normal* over $K$. It contains, with one root of a shortest equation, [all its roots](A:fld.embeddings.normal). Whoever has it, has all companions in the same house. In a field that is not normal the companions live elsewhere, and one can speak of them only from outside.

:::read R:dev.fld.embeddings.normal.all-or-none | When does a field have only one place in every larger one?
Three ways to see it, and why two normal steps, one after the other, need not make a normal extension.
:::

:::found
- There are at most as many embeddings as the degree, because different embeddings cannot cancel
- Over $\mathbb Q$ the full number is reached in $\mathbb C$. In a world with $1 + 1 = 0$ it may be missed for good
- Several embeddings may share one place
:::

# Your turn
@ From where should one look?

*Let the number stand in all its places at once.* Some questions about one number are answered by another one with the same equation. Ask what your sentence is made of: sums and products, which are true everywhere, or size, which is true only here.

## Four problems

:::try letters
**A long letter.** Which rectangles can be laid with sheets of the shape $1 : \sqrt2$? Show that exactly those can whose sides have a ratio $1 : f\sqrt2$ with a fraction $f > 0$.
+++ A hint
Measure widths in centimetres and heights in units of $\sqrt2$ centimetres. What shapes do the sheets have now?
+++ Another hint
Use Dehn's theorem: a rectangle that is cut into finitely many squares has sides with a [ratio that is a fraction](A:comb.tilings.squares).
+++ Ours
Let a sheet have the width $w$ and the height $h$, and put $H = \frac h{\sqrt2}$. If $h = \sqrt2\,w$, then $H = w$. If $w = \sqrt2\,h$, then $w = 2H$. So on the stretched paper each sheet becomes a square, or a rectangle with the ratio $2 : 1$, which is two squares. So the whole rectangle is cut into squares, and by Dehn's theorem its width divided by its new height is a fraction. So the ratio of the true sides is a fraction times $\sqrt2$.

Conversely, a rectangle with the height $h$ and the width $\frac mn\sqrt2\,h$ can be laid with $mn$ sheets, as we have seen. In particular a square cannot be laid, because $\sqrt2$ is not a fraction. That is a second proof.
:::

:::try fraction2
**Who does not move?** Let $L$ be a field with finite degree over $\mathbb Q$, and let $a$ be a number of $L$ that has the same value in all embeddings of $L$ into $\mathbb C$. Show that $a$ is a fraction.
+++ A hint
Suppose the shortest equation of $a$ has the degree $k > 1$. How many embeddings has $\mathbb Q(a)$? Do they come from embeddings of $L$?
+++ Ours
Let $k$ be the degree of the shortest equation of $a$. It has $k$ different roots in $\mathbb C$. For each root there is an embedding of $\mathbb Q(a)$ that sends $a$ there. It [can be continued](A:fld.embeddings.extend) to an embedding of $L$, because in $\mathbb C$ no root is missing. So $a$ takes $k$ different values. By assumption $k = 1$, and then $a$ is a fraction.
:::

:::try smooth
**No jumps.** Show that there are exactly two embeddings of $\mathbb C$ into $\mathbb C$ that are continuous.
+++ A hint
Fractions do not move. Which real numbers are limits of fractions?
+++ Ours
A real number is a limit of fractions. If $\varphi$ is continuous, it leaves every real number where it is. And $\varphi(i)^2 = -1$, so $\varphi(i)$ is $i$ or $-i$. The first gives $\varphi(x + iy) = x + iy$, the second gives $x - iy$. Both are embeddings, and both are continuous.
:::

:::try threegaps
**A wider window.** Choose the numbers $u = a + b\sqrt2$ with whole $a, b$ for which $0 \leq u' < \frac65$. Find all gaps, and say which gap follows which posts.
+++ A hint
There is room for one more step now. Which $d > 0$ with $|d'| < \frac65$ are smaller than $1 + \sqrt2$?
+++ Another hint
In the other place $1$ adds $1$, the step $1 + \sqrt2$ adds $1 - \sqrt2$, and $2 + \sqrt2$ adds $2 - \sqrt2$.
+++ Ours
There are three gaps: $1$, $1 + \sqrt2$ and $2 + \sqrt2$, and the largest is the sum of the two others.

For a step $d = a + b\sqrt2$ with $0 < d \leq 2 + \sqrt2$ and $|d'| < \frac65$ the number $a = \frac{d + d'}2$ lies between $-\frac35$ and $2.31$. For $a = 0$ one gets $|b|\sqrt2 < \frac65$, so $b = 0$, which is no step. For $a = 1$ one gets $b = 0$ or $b = 1$. For $a = 2$ one gets $b = 1$ or $b = 2$, and $2 + 2\sqrt2$ is too large. So the steps are $1$, $1 + \sqrt2$ and $2 + \sqrt2$.

If $u' < \frac15$, the step $1$ stays in the window. If $u' \geq \sqrt2 - 1$, the step $1$ leads out, since $\sqrt2 - 1 > \frac15$, and $1 + \sqrt2$ stays inside. If $\frac15 \leq u' < \sqrt2 - 1$, both lead out, and $2 + \sqrt2$ leads to a value below $1$.
:::

## Still open

- Is there an embedding of $\mathbb Q(\pi, e)$ into itself that exchanges $\pi$ and $e$? If the two satisfy no equation together, there is one: then each of them is as free as if the other were not there. For a very long time nobody could even exclude that $\pi + e$ is a fraction. In December 2026 a proof was announced of a much more general statement, [Schanuel's conjecture](https://mathworld.wolfram.com/SchanuelsConjecture.html), and from it follows that they satisfy no equation. A formal version of it has been checked by computer. As far as we know, no expert has yet published a review of the written proof.
- If a square can be laid with rectangles of the shape $r$, our method finds a way. How few rectangles are enough, for a given $r$? We know of no formula. For the shape $q + \sqrt2$ look at the piece just behind the border, and try to do with fewer.

:::answer 3
Again, without looking at what you wrote before. **How does a field fit into a larger one?** What decides where its numbers can go? And what do you know about a number when you have seen it in all its places?
:::

:::ours
By sending roots to roots. A number that satisfies an equation over the small field can go to every root of its shortest equation, and to nothing else. A number without an equation can go to every other number without one. Once the places of the generators are chosen, all the rest follows, and no two numbers ever fall together. If the degree is $n$, there are at most $n$ embeddings over the small field. There are fewer if a root is missing in the larger field or if roots coincide.

Sums and products cannot tell the places apart. So an equation that is true in one place is true in all, and that is how the invisible root of $t^2 = 2$ forbids us to lay a square with sheets of paper, and how a place with a negative value forbids a sum of squares. In both cases it turned out that nothing else forbids it. Size is different: it belongs to one place. Two sizes together, one in each place, can arrange an order that neither of them shows alone, as in the fence that never repeats.

And where several places are equally good, there is no right one. One has to choose, and to say that one has chosen.
:::

:::found
- An embedding is a choice of roots, one after the other
- What is true by calculation is true in every place. What is true by size is true here
- It is worth asking a number's companions before one looks for something for a long time
:::
