title: Twice the same is nothing
question: What does a determinant measure?
design: determinant
needs: coordinates in the plane, sums and products of letters; the derivative and the exponential function in one section; the scalar product in the sixth chapter
colour: #b0103a
form: chapters

# Round the field
@ How does one measure a field from its border?

Somebody walks once round a field and writes down where the corners are. Nothing else is written down, neither what lies inside nor how long the sides are. Can the area of the field be found from this list?

Stand anywhere, and look at one side of the field after the other. Each side forms a triangle with the place where you stand.

:::piece field
:::

*Stand in the middle of the field first.* The triangles fill it, one after the other, and their areas add up. *Then go and stand outside.* Now some triangles cover ground that does not belong to the field at all.

:::try stand
From outside the sum is far too large. Which triangles should be taken away instead of added? Look for a rule that can be followed without seeing the whole field.
+++ A hint
Turn your head to follow the walker. For some sides you turn it to the left, for others to the right.
+++ Ours
Let the walker go round so that the field is always on the left. If the walker moves to your left while going along a side, add the triangle. If the walker moves to your right, take it away. A side that lies exactly in the direction in which you look gives a triangle without width, and counts as $0$.

From the middle of a round field the walker always moves to the left, and nothing is taken away. From outside, the far sides are added, and the near sides take away the ground between you and the field.
:::

:::law The walker's sum
Let a field be enclosed by a walk along straight sides that returns to its beginning and never meets itself, with the field always on the left. Take any point $O$ of the plane. Add the triangles from $O$ to the sides, each with the sign $+$ if the walker moves to the left as seen from $O$, and with $-$ if to the right. The sum is the area of the field.
:::

*Proof.* Look at one crumb of ground $X$, and ask how often it is counted. (We leave out the crumbs on the lines that were drawn. They have no area.) Send a ray from $O$ through $X$ into the distance. The triangle over a side contains $X$ exactly when this side crosses the ray beyond $X$.

Now come back along the ray from far away. Out there is no field. The first side that you cross leads into the field. The walker had the field on the left, so there the walker moved to the left, and the sign is $+$. The next side leads out again, and its sign is $-$. So the signs alternate, beginning with $+$. When you arrive at $X$, their sum is $1$ if $X$ lies in the field, and $0$ if it does not. Each crumb is counted correctly. $\square$

What looked like a mistake, the ground outside, was counted once with $+$ and once with $-$. *It has cancelled.* The price is that a triangle may have a negative area.

## Two slides

It remains to find the area of a triangle from the coordinates of its corners. Put $O$ at the origin, and write $v = (a, b)$ and $w = (c, d)$ for the arrows to the other two corners. The triangle is half of the parallelogram with the sides $v$ and $w$. Let $D(v, w)$ be the area of this parallelogram, with $+$ if $w$ points to the left of $v$, and with $-$ if it points to the right.

What do we know about $D$? If one side is made three times as long, so is the area. If a side is turned round, the other one changes from left to right, and the area changes its sign. So for every number $c$
$$D(cv, w) = c\,D(v, w) = D(v, cw) .$$
And the end of $w$ may slide along a line parallel to $v$. The base and the height remain, and so does the area:
$$D(v, w + cv) = D(v, w) = D(v + cw, w) .$$

:::try slides
Let $v = (3, 1)$ and $w = (1, 2)$. Find $D(v, w)$ without any formula, with two slides that turn the parallelogram into a rectangle with upright sides.
+++ A hint
First slide $w$ along the direction of $v$, until its first coordinate is $0$.
+++ Ours
$w - \frac13 v = \left(0, \frac53\right)$. Now slide $v$ along the direction of this new, upright arrow, until it lies flat: $v - \frac35\left(0, \frac53\right) = (3, 0)$. So the area is $3 \cdot \frac53 = 5$.
:::

:::law Two rules and one formula
Let $D$ give a number to any two arrows of the plane, and let it obey the rules of stretching and of sliding. Then
$$D\bigl((a, b), (c, d)\bigr) = (ad - bc)\cdot D(e_1, e_2), \qquad e_1 = (1, 0),\ e_2 = (0, 1).$$
:::

*Proof.* Let $a \ne 0$. Take away $\frac ca$ times the first arrow from the second. What remains of it is $h\,e_2$ with $h = d - \frac{bc}a$. Then slide the first arrow along $e_2$ until it is $a\,e_1$. The value is $D(ae_1, he_2) = ah\,D(e_1, e_2)$, and $ah = ad - bc$.

Let $a = 0$. The first arrow is $b\,e_2$, and a slide turns the second one into $c\,e_1$, if $b \neq 0$. (For $b = 0$ all is $0$.) So the value is $bc\,D(e_2, e_1)$. And three slides exchange two arrows, up to a sign: $D(e_2, e_1) = D(e_2, e_1 + e_2) = D(-e_1, e_1 + e_2) = D(-e_1, e_2) = -D(e_1, e_2)$. $\square$

For the area $D(e_1, e_2) = 1$. So the parallelogram has the area $ad - bc$, with its sign. This number is called the *determinant* of the table $\begin{pmatrix} a & c \\ b & d \end{pmatrix}$, whose columns are the two arrows. We write $\det(v, w)$ for it.

:::answer 0
A first answer, however rough. **What does a determinant measure?**
:::

Something has come out that nobody has put in. If one adds two arrows $w$ and $w'$, the formula says that $D(v, w + w') = D(v, w) + D(v, w')$. Without signs this would be false: the arrows $(0, 1)$ and $(0, -1)$ give two unit squares over the side $(1, 0)$, one above it and one below, but their sum is no arrow at all. With signs the two squares cancel, as the ground outside the field did.

And the field is measured. If its corners, in the order of the walk, are $(x_1, y_1), \dots, (x_n, y_n)$, and after the last one comes the first, its area is
$$\tfrac12\bigl((x_1y_2 - x_2y_1) + (x_2y_3 - x_3y_2) + \dots + (x_ny_1 - x_1y_n)\bigr) .$$

:::try dots
On dotted paper the dots are the points with whole coordinates. Is there a triangle with three equal sides whose corners are all dots?
+++ A hint
What kind of number is the area of a field whose corners are dots?
+++ Another hint
The height of such a triangle with the side $s$ is $\frac{\sqrt3}2 s$. What kind of number is $s^2$?
+++ Ours
There is none. By the formula, the area of a field whose corners are dots is a whole number or half of one. Now let a triangle have three equal sides of length $s > 0$, with dots as corners. By the theorem of Pythagoras $s^2$ is a whole number. The area is $\frac{\sqrt3}4 s^2$. If this were a fraction, $\sqrt3$ would be one, and it is not.
:::

## The sun pulls

Here is what two slides can do. A planet moves in a plane, and the sun stands still at the origin. Without the sun the planet would go on in a straight line, by the same step in each second. Now let the sun pull, but in jerks: at the end of each second the planet gets a kick straight towards the sun. How strong the kicks are is left to you.

:::piece kicks
:::

:::try kicks
Whatever you choose, the triangles that the planet sweeps over have the same area, second by second. Only a kick to the side spoils it. Why? Let $x$ be the arrow from the sun to the planet and $v$ the step that comes next. So the next triangle has the area $\frac12 D(x, v)$.
+++ A hint
Without a kick the planet moves to $x + v$, and the next step is $v$ again. Compare $D(x + v, v)$ with $D(x, v)$.
+++ Another hint
A kick towards the sun adds to the step $v$ some multiple of the arrow on which the planet stands.
+++ Ours
Without a kick the next triangle has the area $\frac12 D(x + v, v) = \frac12 D(x, v)$. That is a slide. Now let $x' = x + v$ be the new place, and let the kick change the step $v$ into $v + cx'$. Then $D(x', v + cx') = D(x', v)$. That is the other slide. The number $c$ does not matter. It may even be positive, and then the sun pushes.
:::

This is how Newton proves it, in the first theorem of his *Principia*, with triangles between parallel lines. For the planets it is one of Kepler's laws: the line from the sun to the planet sweeps over equal areas in equal times. One sees how little it says about gravity. *It holds for every force that acts along the line to the sun, whatever its strength.*

If time flows and does not jerk, the two slides become two zeros. By the product rule the derivative of $D(x, x')$ is
$$D(x', x') + D(x, x'') .$$
In the first term there is twice the same arrow. In the second the acceleration $x''$ points along $x$. In both a parallelogram has no width. *That twice the same arrow encloses nothing* is a triviality, and it moves the planets. How much can be built on it?

:::read R:dev.lin.det.sign.two-squares | Why must an area have a sign?
The two rules once more and more slowly, over any numbers that one can divide. There you also see what happens if the rule for stretching is changed.
:::

# Twice the same
@ What is a volume in a space that nobody can see?

Three arrows in space span a box with slanted sides. It has a volume, and one can slide it upright as before. But why stop at three? To say where a planet is and how fast it moves one needs six numbers. A list of six numbers is an arrow in a space of six dimensions, and six such arrows span a box. Nobody has seen it. Before one can calculate its volume, one has to say what the word means.

In the plane it was enough to know how $D$ behaves. So let us do the same: *a volume is whatever behaves like one.* Let an arrow now be a list of $n$ numbers. We demand two things.

:::law What we call a volume
A volume gives a number $D(v_1, \dots, v_n)$ to any $n$ arrows, such that
1. it is linear in each place: if one arrow is a sum, the numbers are added, and if one arrow is multiplied by $c$, so is the number;
2. it is $0$ whenever the same arrow stands in two places.
:::

The second rule says that a box with two equal sides is flat. The first is what we gained in the plane by allowing signs.

:::try exchange
Show from these two rules alone: *an exchange of two arrows changes the sign*, and *a slide changes nothing*. (In a slide a multiple of one arrow is added to another one.)
+++ A hint
For the exchange put $v + w$ in both places.
+++ Ours
The other arrows stay where they are, so we write only the two places. By the second rule
$$0 = D(v + w, v + w) = D(v, v) + D(v, w) + D(w, v) + D(w, w) = D(v, w) + D(w, v) .$$
So $D(w, v) = -D(v, w)$. And $D(v, w + cv) = D(v, w) + c\,D(v, v) = D(v, w)$.
:::

But do such volumes exist? And how many are there? It could be that people in different places measure volumes in quite different ways, all of them obeying the rules. Or the rules could contradict each other, and then only the number $0$ would be left.

## Twenty-seven terms

Let $e_1, e_2, e_3$ be the three unit arrows in space. So $v = (a, b, c)$ is $a\,e_1 + b\,e_2 + c\,e_3$. If one multiplies out $D(u, v, w)$, one has to choose one of three unit arrows for each of three places. This gives $27$ terms.

:::try twentyseven
Which of the $27$ terms can be different from $0$? What do the others have to do with one another?
+++ Ours
In a term such as $D(e_2, e_1, e_2)$ the same arrow stands twice, and it is $0$. What remains are the terms in which each of the three arrows occurs once. There are $3 \cdot 2 \cdot 1 = 6$. And these six are the same up to the sign, because exchanges turn $e_2, e_3, e_1$ into $e_1, e_2, e_3$. So everything is a multiple of the one number $D(e_1, e_2, e_3)$.
:::

So a volume has no freedom at all. Whoever knows it for the unit arrows knows it everywhere. Out of $27$ terms $21$ have disappeared, and in ten dimensions, out of ten thousand million terms, all but $3628800$.

There remains a doubt. One can bring $e_2, e_3, e_1$ into the right order in many ways, by two exchanges or by four, or perhaps by three? If one way needed an even number of exchanges and another way an odd number, then $D(e_1, e_2, e_3)$ would be equal to minus itself, and the rules would leave nothing but $0$.

## Strings

Draw a string from each place to the number of the unit arrow that stands there.

:::piece strings
:::

*Exchange two ends, and watch the number of crossings.* Two strings cross exactly when the arrows in the two places stand in the wrong order.

:::try crossings
If two ends are exchanged, the number of crossings always changes by an odd number. Why?
+++ A hint
First exchange two *neighbouring* ends. Which pairs of strings can notice it?
+++ Another hint
If the two ends are $d$ places apart, how many exchanges of neighbours does one need to make them change places, with everything between them back in its place?
+++ Ours
If the ends of two strings are neighbours and are exchanged, the order of these two is reversed, and no other pair notices anything. So there is one crossing more or one less.

If the ends are $d$ places apart, bring the first one to the place of the second by $d$ exchanges of neighbours. Now the second one stands a place before it, and with $d - 1$ further exchanges it gets to where the first one was. All between them are back. These are $2d - 1$ exchanges, an odd number, and each of them changes the number of crossings by one.
:::

So the doubt is settled. Whichever way one takes, the number of exchanges is even if the number of crossings is even, and odd if it is odd. This tells us what a volume must be, if there is one. Write $a_{ij}$ for the number in the row $i$ of the arrow $v_j$. For each way $\sigma$ to join the places with the unit arrows, take the product of the numbers $a_{\sigma(1)1}, a_{\sigma(2)2}, \dots, a_{\sigma(n)n}$, with $+$ if the number of crossings of $\sigma$ is even, and with $-$ if it is odd. The sum of all these $1 \cdot 2 \cdots n = n!$ terms is the *determinant*,
$$\det(v_1, \dots, v_n) = \sum_\sigma \pm\, a_{\sigma(1)1}\,a_{\sigma(2)2} \cdots a_{\sigma(n)n} .$$

:::law There is only one volume
The determinant is a volume, and it is $1$ for the unit arrows. Every volume $D$ is a multiple of it:
$$D(v_1, \dots, v_n) = \det(v_1, \dots, v_n)\cdot D(e_1, \dots, e_n) .$$
:::

*Proof.* The second sentence we have just seen: expand, and only these terms are left. It remains to see that the sum on the right obeys both rules. It is linear in each place, because each term contains one factor from each place. Now let the arrows in the places $i$ and $j$ be the same. Give each $\sigma$ a partner, by exchanging the ends of the strings that begin at $i$ and $j$. The two terms have the same factors, because the two arrows agree. Their numbers of crossings differ by an odd number, so they have opposite signs. So all terms cancel in pairs. $\square$

Once more everything that does not belong has a partner with the opposite sign. That is the second time, after the ground outside the field.

And notice what was *not* used. We added, subtracted and multiplied, and it did not matter in which order one multiplies. *Nowhere did we divide.* So all of this is also true for whole numbers, for remainders on division by $12$, and for polynomials.

:::try upside
Write the rows of a table as columns and the columns as rows. Show that the determinant stays the same.
+++ A hint
What do the strings look like if one stands on one's head?
+++ Ours
In the new table the number $a_{ij}$ stands in the row $j$ and the column $i$. So the term of $\sigma$ becomes the term of the same strings, read from the bottom to the top. It has the same factors. And if a picture is turned upside down, it has as many crossings as before.

So everything that is true for columns is true for rows.
:::

:::try toomany
Nine arrows $f_1, \dots, f_9$ are such that every arrow of a space is a combination of them in exactly one way. Could it be that eight others, $e_1, \dots, e_8$, do the same in the same space? One would like to say that the space has nine dimensions, and not eight. Prove that both cannot happen.
+++ A hint
Because of the nine, there is a volume $D$ on lists of nine arrows with $D(f_1, \dots, f_9) = 1$. Express each $f$ by the $e$.
+++ Ours
In the coordinates that belong to $f_1, \dots, f_9$ the determinant is a volume $D$ with $D(f_1, \dots, f_9) = 1$. Write each $f_j$ as a combination of the eight arrows $e_i$ and expand. Each term is a multiple of some $D(e_{i_1}, \dots, e_{i_9})$. There are nine places and only eight different arrows, so one of them stands there twice, and the term is $0$. So $1 = 0$. That cannot be.

So *the number of dimensions does not depend on who counts them*. And we did not divide.
:::

## How one calculates it

A volume does not change in a slide. If the table has only zeros above its diagonal, one term is left, the product of the diagonal: the first row allows only $a_{11}$, then the second row allows only $a_{22}$, and so on. So slide until this is the case.

:::try compute
Find the volume of the box with the sides $(1, 2, 1)$, $(2, 5, 4)$ and $(1, 4, 8)$.
+++ A hint
Use the first arrow to make the first coordinates of the other two vanish. Then the second arrow to clear the second coordinate of the third.
+++ Ours
Take away the first arrow twice from the second and once from the third: $(1, 2, 1)$, $(0, 1, 2)$, $(0, 2, 7)$. Take away the second twice from the third: $(0, 0, 3)$. The product of the diagonal is $1 \cdot 1 \cdot 3 = 3$.
:::

If one can divide, this always leads to an end. Go down the rows. If one of the arrows that have not been used yet has something other than $0$ in this row, bring it to the front, at the price of a sign, and clear the row in those behind it. If in the end each arrow has been used, the table has zeros above its diagonal and no zero on it, and the determinant is not $0$. Otherwise some arrow has become $0$. Then the determinant is $0$, and in the original list some arrow is a combination of the others.

:::law When a box is flat
For numbers that one can divide, $\det(v_1, \dots, v_n) = 0$ exactly when one of the arrows is a combination of the others.
:::

(For $n = 1$ this means that the arrow is $0$. If one arrow is a combination of the others, expand it: in each term some arrow stands twice.)

:::read R:dev.lin.det.unique.twenty-seven-terms | Why are all volumes multiples of one?
There the $27$ terms lie in a cube, and one sees which six survive. You also find what a table with a block of zeros does.
:::

# One factor for everything
@ What does a machine do to all figures at once?

A machine takes each arrow $v$ and makes another arrow $Av$ of it. It is *linear*: $A(v + w) = Av + Aw$ and $A(cv) = c\,Av$. So squared paper becomes paper with equal parallelograms. Turning, stretching in one direction, mirroring and slanting are of this kind. It is enough to know where the unit arrows go.

:::piece factor
:::

*Pull at the two arrows.* The three figures have nothing to do with each other. The machine distorts each in its own way. And yet all three areas are multiplied by the same number.

:::try samefactor
For parallelograms this follows from what we know, without any calculation. In the space of $n$ dimensions, consider the number $\det(Av_1, \dots, Av_n)$ for arbitrary arrows $v_1, \dots, v_n$. Of what kind is it, as a function of $v_1, \dots, v_n$?
+++ Ours
It is linear in each place, because $A$ is. If the same arrow stands in two places, the same arrow $Av$ stands in both afterwards, and the number is $0$. So *it is a volume*. There is only one volume, up to a factor. So there is a number $\delta$ with
$$\det(Av_1, \dots, Av_n) = \delta \cdot \det(v_1, \dots, v_n)$$
for all arrows at once.
:::

This factor $\delta$ is called the determinant of $A$, written $\det A$. It belongs to the machine and not to a table. If one puts in the unit arrows, one sees that $\det A = \det(Ae_1, \dots, Ae_n)$, the determinant of the table with the columns $Ae_i$. Somebody who uses other axes gets a table with other numbers, and the same determinant.

And the other figures? Lay a net of very small squares over a fish. The squares inside the fish become equal little parallelograms, each with $|\det A|$ times the area. The squares that meet its border are together as small in area as one likes, if the net is fine enough, and so are their images. So the area of the fish is multiplied by $|\det A|$ too. If $\det A$ is negative, the fish looks the other way.

:::law One factor
A linear map $A$ of the space with $n$ dimensions multiplies the volume of every figure that has one by $|\det A|$. The sign of $\det A$ says whether left and right have been exchanged.
:::

:::try ellipse
An ellipse has the half axes $a$ and $b$. What is its area? And which triangles with their corners on the ellipse have the largest area? Is there one, or are there several?
+++ A hint
Which machine makes the ellipse out of a circle?
+++ Another hint
In a circle, keep two corners of the triangle. Where must the third one be, so that the triangle is as high as possible?
+++ Ours
Stretch the circle with radius $1$ by $a$ in one direction and by $b$ in the other. The determinant is $ab$. So the area is $\pi ab$.

The machine multiplies the areas of all triangles by the same factor. So the largest triangles of the ellipse come from the largest of the circle. For given corners $P$ and $Q$ on the circle a triangle is highest if the third corner lies in the middle of the longer arc from $P$ to $Q$. So in a largest triangle any two sides are equal. (There is a largest one, since the area depends continuously on three points of a circle.) Its area is $\frac{3\sqrt3}4$, and all its turned copies are as large.

So in the ellipse the largest triangles have the area $\frac{3\sqrt3}4\,ab$, and *there are infinitely many*. Each point of the ellipse is a corner of one. In general their sides are not equal any more, but no other triangle covers more.
:::

## One machine after the other

:::law The product rule
$\det(AB) = \det A \cdot \det B$.
:::

*Proof.* $B$ multiplies all volumes by $\det B$, and then $A$ multiplies them by $\det A$. $\square$

As a statement about tables this is a surprise. For tables with two rows and two columns it claims that
$$(ad - bc)(a'd' - b'c') = (aa' + bc')(cb' + dd') - (ab' + bd')(ca' + dc') .$$
One can multiply it out. But then one knows only that it is true.

:::try norms
Multiply the complex number $x + yi$ by the fixed number $a + bi$. In the plane of the pairs $(x, y)$ this is a linear map. Find its determinant. What does the product rule say about sums of two squares? Then do the same for the numbers $x + y\sqrt2$ with whole $x$ and $y$, and find infinitely many whole solutions of $a^2 - 2b^2 = 1$.
+++ A hint
Where do $1$ and $i$ go? Where do $1$ and $\sqrt2$ go?
+++ Ours
$1$ goes to $(a, b)$ and $i$ goes to $ai - b$, so to $(-b, a)$. The determinant is $a^2 + b^2$. First multiplying by $c + di$ and then by $a + bi$ is multiplying by the product $(ac - bd) + (ad + bc)i$. So
$$(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2 .$$
A product of two sums of two squares is a sum of two squares.

In the second case $1$ goes to $(a, b)$ and $\sqrt2$ goes to $(2b, a)$. The determinant is $a^2 - 2b^2$. For $1 + \sqrt2$ it is $-1$. So for its powers it is $-1$ and $1$ in turn: $1 + \sqrt2$, $3 + 2\sqrt2$, $7 + 5\sqrt2$, $17 + 12\sqrt2, \dots$ Indeed $9 - 8 = 1$ and $289 - 288 = 1$. The powers grow, so there are infinitely many solutions.
:::

## A cloud that flows

A machine need not act at one stroke. Suppose that each arrow $x$ moves with a speed that depends linearly on where it is: $x' = Ax$. A small box, or a cloud of points, is carried along and distorted. How does its volume change?

:::try flow
Let $n$ arrows $x_1, \dots, x_n$ all move by $x' = Ax$, and let $V(t) = \det(x_1, \dots, x_n)$. Show that $V' = \tau V$, where $\tau$ is the sum of the numbers on the diagonal of the table of $A$.
+++ A hint
By the product rule for derivatives $V'$ is the sum of $n$ terms. In each of them $A$ is applied to one of the arrows.
+++ Another hint
Show that this sum, as a function of $x_1, \dots, x_n$, is a volume. What happens if the same arrow stands in two places?
+++ Ours
$V'$ is the sum of the $n$ numbers $\det(x_1, \dots, Ax_i, \dots, x_n)$. This is linear in each place. Let the same arrow $v$ stand in the places $i$ and $j$. All terms in which $A$ is applied elsewhere contain $v$ twice, and are $0$. Two terms remain, with $Av, v$ and with $v, Av$ in these places. They differ by an exchange, so they cancel. So the sum is a volume, and so it is $\tau \cdot \det(x_1, \dots, x_n)$ with one number $\tau$. For the unit arrows, in the term with $Ae_i$ only the part $a_{ii}e_i$ counts, because the other parts repeat an arrow. So $\tau = a_{11} + \dots + a_{nn}$.
:::

The sum of the diagonal is called the *trace*. The volume grows like $V(t) = e^{\tau t}\,V(0)$, whatever the shape of the cloud.

Take a weight on a spring, with friction. Let $x$ be its place and $y$ its speed. Then $x' = y$ and $y' = -x - ky$, and the trace is $-k$. Suppose that one knows place and speed only roughly. Then the possible states form a cloud in the plane of the pairs $(x, y)$. With friction the area of the cloud shrinks like $e^{-kt}$, and the weight comes to rest wherever it began. Without friction the area stays the same for ever. The cloud turns, and with other forces it can be drawn out into a long thread. But *what one did not know at the beginning has not become less*.

:::read R:dev.lin.det.maps.same-factor | What does a linear map do to every volume?
There you also find what changes if a map leads from one space to another. Then the factor depends on two choices, and what is left is instructive.
:::

:::answer 1
**What does a determinant measure?** Compare with your first answer. Whose number is it now? What did one have to know in order to define it, and what did one not have to know?
:::

# One in five
@ What is left when one may not divide?

Look for *whole* numbers $x$ and $y$ with
$$3x + y = b_1, \qquad x + 2y = b_2 .$$
For $b_1 = 4$ and $b_2 = 3$ there are some, $x = y = 1$. For $b_1 = 1$ and $b_2 = 0$ there are only fractions. Which right sides can be reached?

In arrows: we may take whole steps $a_1 = (3, 1)$ and $a_2 = (1, 2)$, forwards and backwards, and ask to which dots they lead.

:::piece dots
:::

*Press a dot that is not reached.* All dots that one can reach from there light up. Then change the two steps, and count how many different kinds of dots there are.

:::try column
Find a test for $(b_1, b_2)$ that does not solve the equations. Use that $b = x\,a_1 + y\,a_2$, and that a volume is $0$ if an arrow stands twice.
+++ A hint
What is $\det(b, a_2)$?
+++ Ours
$\det(b, a_2) = x\det(a_1, a_2) + y\det(a_2, a_2) = x\det(a_1, a_2)$. In the same way $\det(a_1, b) = y\det(a_1, a_2)$. Here $\det(a_1, a_2) = 5$, and so
$$5x = 2b_1 - b_2, \qquad 5y = 3b_2 - b_1 .$$
So $b$ is reached exactly when $5$ divides both right sides. One test is enough: $3(2b_1 - b_2) + (3b_2 - b_1) = 5b_1$, so if $5$ divides the first, it divides the second. For each $b_1$, every fifth $b_2$ passes the test. *One dot in five is reached.*
:::

The step that did it is worth keeping. The unknown $y$ was not removed by calculation. It stood next to an arrow that occurred twice.

:::law The right side in the place of a column
Let $b = x_1a_1 + \dots + x_na_n$. Then for each $i$
$$\det(a_1, \dots, a_n)\cdot x_i = \det(a_1, \dots, b, \dots, a_n) ,$$
where $b$ stands in the place of $a_i$.
:::

This holds without division, and for every kind of number that we have used. Whoever may divide by the determinant gets the solution. It is called Cramer's rule.

## As many kinds as the area

Call two dots *of the same kind* if one can get from one to the other by the allowed steps. For $(3, 1)$ and $(1, 2)$ there are five kinds, and the parallelogram has the area $5$. That is no accident.

:::law Area counts kinds
Let $a_1, \dots, a_n$ be arrows with whole coordinates in $n$ dimensions, and let their determinant not be $0$. Then the dots fall into exactly $|\det(a_1, \dots, a_n)|$ kinds.
:::

:::try kinds
Prove it for two arrows. Pave the plane with copies of the parallelogram, one at each dot that is reached. Of the border of each copy count only the two sides that meet at the corner where it is attached. So each point of the plane lies in exactly one copy. Why does each kind of dot occur exactly once in one tile? And how many dots are in a tile?
+++ A hint
A point of the tile at the origin is $s\,a_1 + t\,a_2$ with $0 \le s < 1$ and $0 \le t < 1$.
+++ Another hint
For the number of dots in a tile, consider a very large square. Count its dots in two ways: once by unit squares, and once by tiles.
+++ Ours
Let $b = s\,a_1 + t\,a_2$ be a dot. Take away the whole parts of $s$ and $t$. These are allowed steps, and they lead to a dot of the same kind in the tile at the origin. And if two dots in this tile are of the same kind, their numbers $s$ differ by a whole number and by less than $1$, so they agree, and so do the numbers $t$. So the tile contains each kind exactly once. If there are $k$ kinds, there are $k$ dots in this tile, and also in every other, because the copies are moved from dot to dot.

Now take a square with the side $N$. It holds about $N^2$ dots, one for each unit square. It is covered by about $N^2 / A$ tiles, where $A$ is the area of a tile, and each holds $k$ dots. In both counts the mistake is made only at the border, so it is at most some fixed multiple of $N$. So $\frac{k}{A}N^2$ and $N^2$ differ by at most a multiple of $N$, however large $N$ is. This is only possible if $k = A$.
:::

The proof for $n$ arrows is the same, with boxes in place of parallelograms. So the determinant, which was an area, *counts* something. It counts the kinds of dots, and it says how much is missing if one uses only whole numbers. All dots are reached exactly when it is $1$ or $-1$.

## Undoing

A table $A$ can be *undone* if there is a table $B$ with $AB = BA = 1$, where $1$ is the table that changes nothing. Which numbers are allowed in $B$ makes all the difference.

:::law When a table can be undone
Let the entries be numbers of some kind, whole numbers, fractions, or remainders on division by $m$. A table $A$ with $n$ rows and $n$ columns can be undone by a table of the same kind of numbers exactly when $\det A$ has an inverse of this kind.
:::

*Proof.* If $AB = 1$, then $\det A \cdot \det B = 1$, so $\det A$ has the inverse $\det B$. Conversely, let $u \cdot \det A = 1$. The numbers $u \cdot \det(a_1, \dots, b, \dots, a_n)$, with $b$ in the place $1$, then $2$, up to $n$, depend linearly on $b$. So there is a table $B$ that makes them from $b$. For $b = a_j$ one gets $1$ in the place $j$, and $0$ in all others, because there $a_j$ stands twice. So $BA = 1$. If one exchanges rows and columns, the same argument gives a table $C$ with $AC = 1$. And $B = B(AC) = (BA)C = C$. $\square$

:::try clock
Take $A = \begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix}$ once more. Undo it in the remainders on division by $7$. Then calculate with the remainders on division by $5$, and find a column other than $0$ that $A$ sends to $0$.
+++ A hint
In the remainders of $7$ one has $5 \cdot 3 = 1$.
+++ Ours
From $5x = 2b_1 - b_2$ and $5y = 3b_2 - b_1$ one gets, modulo $7$, by multiplying with $3$: $x = 6b_1 + 4b_2$ and $y = 4b_1 + 2b_2$. So the inverse is $\begin{pmatrix} 6 & 4 \\ 4 & 2 \end{pmatrix}$. As a test, $\begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix}\begin{pmatrix} 6 & 4 \\ 4 & 2 \end{pmatrix} = \begin{pmatrix} 22 & 14 \\ 14 & 8 \end{pmatrix}$, and that is $1$ on the diagonal and $0$ elsewhere, modulo $7$.

Modulo $5$ the determinant is $0$, and $(1, 2)$ is sent to $(5, 5) = (0, 0)$.
:::

## An empty triangle

:::try empty
A triangle has its corners on dots, and no other dot lies in it or on its border. Show that its area is $\frac12$, however long and thin it is.
+++ A hint
Put a second copy of the triangle, turned by half a turn, against one side, so that a parallelogram arises. Which dots does the parallelogram contain?
+++ Ours
Turn the triangle by half a turn about the middle of one side. This turn sends dots to dots: if the side goes from the dot $P$ to the dot $Q$, it sends $X$ to $P + Q - X$. So the second triangle contains no dots except its corners either. Together they form a parallelogram whose only dots are its four corners. If one counts only the two sides at one corner, then of these four only this corner is left. So the tile contains one dot. By the law its area is $1$, and the triangle has half of it.
:::

In space nothing of the kind is true. The box with the sides $(1, 0, 0)$, $(0, 1, 0)$ and $(1, 1, r)$ has the volume $r$. But the pyramid with these three arrows as edges, with four corners, contains no dot except its corners, for each whole number $r \ge 1$. All the other kinds of dots hide in the rest of the box.

:::read R:dev.lin.det.division.one-in-five | What does a determinant say where one cannot divide?
Modulo $6$ a determinant can be different from $0$ and yet have no inverse. There you see what it says then, and for which numbers a table sends something to $0$.
:::

# Paths that must not meet
@ How can a sum with minus signs count something?

An area counts dots, if one has dots. But look at the formula itself: a sum of products, half of them with a minus sign. A number of things is never negative. If such a sum is to count things directly, then what is taken away must have been counted too much before. We have seen that twice, with the ground outside the field and with the arrow that stands twice.

Here is a town with streets like squared paper. One walks only to the right and upwards. Two people start at the corners $A_1$ and $A_2$ and want to go to $B_1$ and $B_2$.

:::piece paths
:::

*Change the two ways by pressing on their corners.* We ask: in how many ways can the two walk so that their paths *do not meet*, not even in a single corner?

First without this condition. A way from $A_1$ to $B_1$ has three steps to the right and three upwards, so there are $\binom63 = 20$ of them. There are as many from $A_2$ to $B_2$. So there are $20 \cdot 20 = 400$ pairs of ways. Some of them meet, and must be taken away.

:::try tails
Count the pairs that meet. The button "Exchange the tails" shows what to do. How many ways lead from $A_1$ to $B_2$, and from $A_2$ to $B_1$?
+++ A hint
Let the two change their roles at the first corner where they meet. Where do they arrive? Can this be undone?
+++ Another hint
Every pair of ways from $A_1$ to $B_2$ and from $A_2$ to $B_1$ meets somewhere. Why?
+++ Ours
Let the two ways meet, and let $X$ be the first corner that they have in common. From $X$ on, let each go on along the way of the other. So we get a way from $A_1$ to $B_2$ and one from $A_2$ to $B_1$. Their first common corner is $X$ again, and the same exchange leads back. So the pairs that meet are exactly as many as the pairs with crossed ends that meet.

But with crossed ends *all* pairs meet. $A_1$ lies to the upper left of $A_2$, and $B_1$ to the upper left of $B_2$. Both walkers are always on the same diagonal. At the beginning the first one is one place above the second, at the end one place below. In each step the distance changes by at most $1$, so it is $0$ at some time.

With crossed ends there are $\binom62 = 15$ ways for the first and $15$ for the second. So the number we want is
$$20 \cdot 20 - 15 \cdot 15 = 175 = \det\begin{pmatrix} 20 & 15 \\ 15 & 20 \end{pmatrix} .$$
:::

A determinant has *counted*, and the minus sign has taken away just what was too much.

## As many walkers as you like

Let there be any net of one-way roads, finite, and such that no tour leads back to where it began. Take starting places $A_1, \dots, A_n$ and ends $B_1, \dots, B_n$, all $A$ different and all $B$ different. Let $m_{ij}$ be the number of ways from $A_i$ to $B_j$. The walkers may arrive at the ends in any order. So a *family* consists of strings $\sigma$, which say who goes where, and one way from $A_i$ to $B_{\sigma(i)}$ for each $i$. Its sign is $+$ if the number of crossings of $\sigma$ is even, and $-$ if it is odd.

:::law Families that do not meet
The determinant of the table of the $m_{ij}$ is the number of families with $+$ in which no two ways meet, minus the number of those with $-$. In particular, if families that do not meet always join each $A_i$ with $B_i$, then
$$\det(m_{ij}) = \text{the number of families that do not meet} .$$
:::

:::try involution
Expand the determinant. Its terms count all families, those that meet as well, with their signs. Find a partner for each family that meets, with the opposite sign. With more than two walkers one has to say exactly which two exchange their tails, and where, so that doing it twice leads back.
+++ A hint
Take the first walker who meets anybody, and the first place where that happens. Several others may pass there.
+++ Ours
Let $i$ be the smallest number of a walker whose way meets another one. Let $X$ be the first place on this way through which another way passes. Among these others take the one with the smallest number $j$. From $X$ on, exchange the tails of $i$ and $j$.

Do it again, and see that the same choice is made. The places that are used by $i$ and $j$ together are the same as before. So the walkers with numbers below $i$ still meet nobody, and $i$ still meets $j$ in $X$. Up to $X$ the way of $i$ has not changed, and nobody else passes there: the others have not changed, and what $j$ has taken over lies behind $X$ on the way of $i$, which never returns to a place. In $X$ there are the same walkers as before, so $j$ is chosen again. So the exchange leads back.

The exchange of the tails exchanges the ends of two strings, so it changes the sign. So all families that meet cancel in pairs, and those that do not meet are left.
:::

Bernt Lindström published this in 1973, in a paper on something else. Ira Gessel and Xavier Viennot found it again and showed how much can be counted with it.

The law also tells what a determinant *is*. Put the arrows' places on one side and the unit arrows on the other, with a single road from the place $j$ to the unit arrow $i$, and write the number $a_{ij}$ on this road. Then a family that does not meet is a term of the determinant. To allow this, let each road carry a number, and let a way count as the product of the numbers on its roads. Let $m_{ij}$ be the sum over all ways, and count a family with the product of its ways. In the proof nothing changes, because the exchange of tails uses the same roads as before.

## Boxes in a corner

In the corner of a room stand boxes. Each is pushed as far as it goes towards both walls, and none hangs in the air.

:::piece boxes
:::

*Pile them up as you like.* The room for them is three boxes wide, three deep and three high. In how many ways can it be done? One of them is to put nothing there.

:::try boxes
Look at the three lines in the picture. Each one stays at one height, and passes over the upright faces that one sees at this height, of boxes or of the walls behind them. Why do the lines never meet? And how many piles are there?
+++ A hint
Each line crosses six faces. In the drawing it goes up by half a face or down by half a face with each step. How often does it go up? What ends can be reached from the lowest beginning?
+++ Another hint
From the beginning $i$ to the end $j$ there are $\binom{6}{3 + j - i}$ ways. Also ask why every family of three lines that do not meet comes from a pile.
+++ Ours
Two lines at different heights pass over different faces, so they do not meet. At each height one sees three faces of one direction and three of the other, wherever the boxes are. Each line has six steps. If it begins at the height $i$ and ends at the height $j$, it has $j - i$ steps upwards more than one that ends where it began, and that one has three. So there are $\binom6{3 + j - i}$ such ways.

Conversely, let three lines be given that do not meet, each beginning and ending at its own height. At each of the upright lines of the drawing the higher one is at least one whole unit above the lower one, because they differ by whole units there and cannot overtake each other without meeting. In the room this says that the border of the upper layer never lies in front of the border of the layer below. So the upper layer rests on the lower one, and one has a pile.

And lines that do not meet cannot exchange their order. So the number of piles is
$$\det\begin{pmatrix} 20 & 15 & 6 \\ 15 & 20 & 15 \\ 6 & 15 & 20 \end{pmatrix} = 20 \cdot 175 - 15 \cdot 210 + 6 \cdot 105 = 980 .$$
:::

In the same way one counts the piles in a room of any size. With a floor of $a$ by $b$ boxes and the height $c$ there is a table with $c$ rows and columns, with the numbers $\binom{a+b}{a+j-i}$. Nobody has to look at a single pile.

:::answer 2
An area, a factor, a number of kinds, a number of families. **What does a determinant measure?** What do these four have in common? Try to say it in one sentence.
:::

# Shadows
@ What if there are more directions than arrows?

Two arrows in space span a parallelogram. It has an area, but two arrows with three coordinates do not form a square table. What can one calculate? The sun can stand over each of three walls, and then the parallelogram throws three shadows. Each shadow lies in a plane, and its area is a determinant. One obtains it by covering one row of the table and looking at the other two.

:::try shadows
Take $v = (1, 2, 2)$ and $w = (2, 1, -2)$. Find the areas of the three shadows. Then find the area of the parallelogram itself, which is easy here, since the two arrows are perpendicular. How do the four numbers belong together?
+++ A hint
For a single arrow $(a, b, c)$ the three shadows on the axes have the lengths $|a|$, $|b|$, $|c|$. How long is the arrow?
+++ Ours
The shadows have the determinants $1 \cdot 1 - 2 \cdot 2 = -3$, then $1 \cdot (-2) - 2 \cdot 2 = -6$, and $2 \cdot (-2) - 2 \cdot 1 = -6$. Both arrows have the length $3$ and they are perpendicular, so the area is $9$. And
$$9^2 = 81 = 3^2 + 6^2 + 6^2 .$$
It looks like the theorem of Pythagoras, for areas in place of lengths.
:::

## Two towns one after the other

Is it always so? One can see it with paths. Let $A$ be a table with $m$ rows and $n$ columns, and $B$ one with $n$ rows and $m$ columns. Draw $m$ starting places, $n$ places in the middle, and $m$ ends. The road from the start $i$ to the middle place $k$ carries the number $a_{ik}$, and the road from $k$ to the end $j$ carries $b_{kj}$. The ways from $i$ to $j$ add up to
$$a_{i1}b_{1j} + a_{i2}b_{2j} + \dots + a_{in}b_{nj} ,$$
and this is the entry of the product $AB$. So the determinant of $AB$ counts, with signs, the families that do not meet.

What does such a family look like? Its $m$ walkers must pass through $m$ *different* middle places. Let $S$ be the set of these places. Between the start and $S$ one sees a term of the determinant of the columns $S$ of $A$, which we call $A_S$. Between $S$ and the ends one sees a term of the determinant of the rows $S$ of $B$, called $B_S$. If one ties the strings together in the middle, the crossings are added, up to an even number. So the signs are multiplied. (Tying together does one exchange after the other, and the numbers of exchanges are added.)

:::law The formula of Cauchy and Binet
$$\det(AB) = \sum_S \det A_S \cdot \det B_S ,$$
where $S$ runs through all choices of $m$ from the $n$ places in the middle.
:::

For $m = n$ there is only one choice, and this is the product rule, seen from quite another side. For $m > n$ there is none: too many walkers have to pass too few places, and the determinant is $0$.

Now let $A$ have the arrows $v_1, \dots, v_m$ as rows, and take for $B$ the same table with rows and columns exchanged. Then the entries of $AB$ are the scalar products $v_i \cdot v_j$, and in the formula each summand is a square.

:::law Pythagoras for volumes
Let $v_1, \dots, v_m$ be arrows in $n$ dimensions. The square of the $m$-dimensional volume of the box that they span is the sum of the squares of all its shadows, and it is the determinant of the table of the $v_i \cdot v_j$:
$$\text{volume}^2 = \det(v_i \cdot v_j) = \sum_S \det(A_S)^2 .$$
:::

*Proof.* The second equation is the formula of Cauchy and Binet. For the first, slide each arrow along the ones before it until it is perpendicular to them. The volume of the box stays the same. The table of the scalar products also changes only by slides of its rows and columns, so its determinant stays the same. In the end the arrows are perpendicular to each other, and the table has their squared lengths on the diagonal and $0$ elsewhere. So its determinant is the square of the product of the lengths. $\square$

:::try corner
Cut a corner off a box, by one straight cut through three of its edges. What falls off is a pyramid with three faces that are perpendicular to each other, and the cut. Show that the square of the area of the cut is the sum of the squares of the areas of the three other faces.
+++ A hint
What are the shadows of the cut?
+++ Ours
Put the corner at the origin. The cut is the triangle with the corners $(a, 0, 0)$, $(0, b, 0)$ and $(0, 0, c)$. Its shadow on the floor is the triangle with the corners $(a, 0)$, $(0, b)$ and the origin, and that is one of the three other faces. In the same way the other two faces are the other two shadows. A triangle is half of a parallelogram, and if all four areas are halved, all four squares are divided by $4$.
:::

## How few roads hold a net together?

Take a net of towns, with roads between different towns. We want to close as many roads as possible, so that one can still get from each town to each other one. What is left over then contains no round trip, since otherwise one could close another road. It is called a *tree* of the net.

:::piece trees
:::

*Find all the trees of this net.* How many has it? One could go on trying. But they are the shadows of a box.

Choose a direction for each road, it does not matter which. Leave out one town. Now write a table with a row for each of the other towns and a column for each road: $1$ where the road begins, $-1$ where it ends, and $0$ everywhere else. If there are $n$ towns, the table has $n - 1$ rows. Choosing $n - 1$ roads means looking at one shadow.

:::try forest
Show that the determinant of the chosen columns is $1$ or $-1$ if the chosen $n - 1$ roads form a tree, and $0$ if they do not.
+++ A hint
If the roads contain a round trip, go once round it and add up the columns, with a minus sign where a road is passed against its direction.
+++ Another hint
In a tree with at least two towns there are at least two towns with only one road. One of them has not been left out. What does its row look like?
+++ Ours
*No tree.* If the chosen $n - 1$ roads contained no round trip, they would form a tree: begin with $n$ separate towns and add the roads one by one. Each road joins two parts that were separate, since otherwise it would close a round trip. So after $n - 1$ roads there is a single part. So if they do not form a tree, there is a round trip. Go round it and add up its columns, with a minus sign where a road is passed backwards. Each town is entered once and left once, so the sum is $0$. So one column is a combination of the others, and the determinant is $0$.

*A tree.* Walk in the tree, never back, until you cannot go on. There is a town with only one road. If you start from there, you find a second one. At least one of the two has not been left out. In its row there is a single number, $1$ or $-1$, in the column of its only road. So every term of the determinant that is not $0$ uses this number. What is left is, up to the sign, the determinant of the tree without this town and this road. One town less, and one road less. In the end only the town that was left out remains, and the determinant is $\pm1$.
:::

So each shadow has the area $1$ or $0$, and its square is $1$ exactly for the trees. The sum of the squares is the number of trees. By the theorem of Pythagoras for volumes *the number of trees is the square of the volume of a box*.

:::law The number of trees
Let there be a net of towns, with roads between different towns. Leave out one town, and make a table with a row and a column for each other town. On the diagonal write the number of roads at the town, and outside it minus the number of roads between the two towns. The determinant of this table is the number of trees of the net.
:::

For these are the scalar products of the rows. The one of a row with itself counts the roads at the town, and in the one of two different rows each road between them gives $1 \cdot (-1)$.

The theorem goes back to a paper by Gustav Kirchhoff on electric currents, from 1847. He himself did not count trees.

:::try complete
Let there be $n$ towns, and one road between any two of them. How many trees are there? Find the determinant by slides.
+++ A hint
The table has $n - 1$ rows, with $n - 1$ on the diagonal and $-1$ elsewhere. Add all other rows to the first one.
+++ Ours
Let $n \ge 2$. In each column stand $n - 1$ once and $-1$ exactly $n - 2$ times, so the sum is $1$. So after adding all other rows to the first one, the first row consists of $1$ only. Now add this row to each of the others. Then they have $n$ on the diagonal and $0$ elsewhere. So below the diagonal everything is $0$, and the diagonal is $1, n, n, \dots, n$. So there are $n^{n-2}$ trees. For four towns there are $16$, and for ten towns a hundred million.

The formula carries the name of Arthur Cayley. James Joseph Sylvester had stated it before, and Carl Wilhelm Borchardt had proved it in another form.
:::

:::read R:dev.comb.graphs.trees.hold-together | How few lines hold everything together?
More about trees: why several descriptions of them agree, and how one finds one.
:::

# What one number cannot say
@ Where does it end?

The determinant puts a whole table into one number. That is its strength, and one pays for it.

**Without signs almost everything breaks.** Change every minus sign in the formula into a plus. The result is called the *permanent*. For a table of $0$ and $1$ it counts something quite natural: in how many ways can the tasks be given to the people, one to each, if $1$ says that a person can do a task?

:::try permanent
Go through the proofs. Which of these still hold for the permanent: linear in each place, the same if rows and columns are exchanged, the same after a slide, the product rule? For what fails, give an example with two rows.
+++ A hint
Try the table with four times $1$.
+++ Ours
Linear in each place it still is, because each term contains one factor from each column. And it is the same for rows and columns, because the strings can be read upside down.

But twice the same is no longer nothing. For $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ the permanent is $2$. A slide turns this table into $\begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ with the permanent $0$. And the square of the first table is $\begin{pmatrix} 2 & 2 \\ 2 & 2 \end{pmatrix}$, with the permanent $8$ and not $2 \cdot 2$.
:::

**The formula is not a method.** For a table with $25$ rows it has $25!$ terms. A machine that adds a thousand million terms in a second would need almost five hundred million years. Slides need fewer than six thousand multiplications and divisions. It is the rule "twice the same is nothing" that allows the slides, and so it makes the difference. For the permanent there are no slides. *On trust:* nobody knows a fast method for it, and there are good reasons to believe that there is none.

**A small determinant does not mean "nearly flat".** It is tempting to think so.

:::try nearly
Twenty perpendicular arrows of length $\frac1{10}$ span a box. What is its volume? And how much must one change the arrows $(1, 0)$ and $(1000000, 1)$, with the determinant $1$, so that they become flat?
+++ Ours
The volume is $10^{-20}$. But the box is a small cube, and nothing about it is nearly flat. For it to become flat, some arrow $u_i$ would have to change by more than a fifth of its length. For let $\delta_i$ be the changes, and let a combination $\sum c_i(u_i + \delta_i)$ be $0$, with numbers for which $\sum c_i^2 = 1$. As the $u_i$ are perpendicular, $\sum c_iu_i$ has the length $\frac1{10}$. So $\sum c_i\delta_i$ has it too. But its length is at most $\sqrt{20}$ times that of the longest $\delta_i$, and $\frac1{\sqrt{20}}$ is more than $\frac15$.

In the other case replace $(1, 0)$ by $(1, 0.000001)$. Then the determinant is $1 \cdot 1 - 0.000001 \cdot 1000000 = 0$. A change by a millionth has been enough, though the determinant was $1$.

A volume does not say how thin a box is. To know that, one has to compare the volume with the lengths.
:::

**Kinds are more than their number.** With the steps $(2, 0)$ and $(0, 2)$ there are four kinds of dots, and with $(1, 0)$ and $(0, 4)$ there are four too. But in the first case, a dot added to itself always gives a dot that is reached. In the second this is false for $(0, 1)$. One can *add* kinds, and the determinant knows only how many there are.

**Families may cross.** The law of the paths counts with signs. If walkers can get past each other without meeting, for instance over a bridge, some families are counted with $-$, and the determinant no longer is their number.

**The order of multiplying must not matter.** Suppose that the entries of a table are themselves tables, $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$. Is the determinant of the large table equal to $\det(AD - BC)$? Not in general. Take
$$A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \quad B = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}, \quad C = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}, \quad D = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix} .$$
The large table has a single $1$ in each row and each column, and its determinant is $-1$. But $AD = 0$, and $BC$ has a row of zeros, so $\det(AD - BC) = 0$. Where did the proof use the order? When it said that the two partners have the same factors.

:::read R:dev.lin.det.permanent.all-signs-plus | What if all the signs are plus?
What the permanent counts, and how for some patterns one can put in signs so skilfully that a determinant counts the same after all.
:::

# Your turn
@ Where is the volume hidden?

In each of these problems there is a determinant that nobody mentions. One has to find the arrows, the machine or the paths.

## Four problems

:::try missing
**The square that is missing.** Cut a square of $8$ by $8$ along straight lines into two triangles with the short sides $3$ and $8$, and two pieces with a slanted side, with the parallel sides $3$ and $5$ and the height $5$. The four pieces can be put together as a rectangle of $5$ by $13$, or so it seems. But $8 \cdot 8 = 64$ and $5 \cdot 13 = 65$. Where does the extra square come from? Then show that it is no accident. In the sequence $1, 1, 2, 3, 5, 8, 13, 21, \dots$ each number is the sum of the two before it. Take any three neighbours, make a square from the middle one and a rectangle from the two others. Their areas always differ by exactly one.
+++ A hint
In the rectangle look at the slanted line from corner to corner. The triangle rises by $3$ over a length of $8$, and the other piece by $2$ over a length of $5$.
+++ Another hint
For the second part look at the machine that makes $(a, b)$ into $(b, a + b)$. What is its determinant?
+++ Ours
The arrows $(8, 3)$ and $(5, 2)$ do not have the same direction. So the "diagonal" of the rectangle is no line. There remains a very thin gap between the pieces, a parallelogram with the sides $(8, 3)$ and $(5, 2)$. Its area is $|8 \cdot 2 - 3 \cdot 5| = 1$. That is the extra square, drawn out over the length of the whole rectangle.

Write $F_1 = F_2 = 1$ and $F_{k+1} = F_k + F_{k-1}$. The machine that makes $(b, a + b)$ from $(a, b)$ has the columns $(0, 1)$ and $(1, 1)$, so its determinant is $-1$. It moves the arrows $(F_{k-1}, F_k)$ and $(F_k, F_{k+1})$ one place further. For $k = 2$ their determinant is $1 \cdot 2 - 1 \cdot 1 = 1$. In each step it changes only its sign. So
$$F_{k-1}F_{k+1} - F_k^2 = \pm1$$
for ever. A square with the side $F_k$ and a rectangle with the sides $F_{k-1}$ and $F_{k+1}$ always differ by exactly one unit, and the larger the numbers, the thinner the gap.
:::

:::try points
**A curve through given points.** Let $x_1, \dots, x_n$ be different numbers and $y_1, \dots, y_n$ any numbers. Show that there is exactly one polynomial $c_0 + c_1x + \dots + c_{n-1}x^{n-1}$ that has the value $y_i$ at each $x_i$. For this find the determinant of the table with the rows $1, x_i, x_i^2, \dots, x_i^{n-1}$.
+++ A hint
The columns are the values of $1, x, x^2, \dots$ at the given places. What does a slide of columns do to these polynomials?
+++ Another hint
By slides $x^k$ becomes any polynomial of degree $k$ that begins with $x^k$. Choose one that is $0$ at as many of the given places as possible.
+++ Ours
The conditions are $n$ linear equations for $c_0, \dots, c_{n-1}$, with this table. If its determinant is not $0$, there is exactly one solution.

Begin with the last column and add to it multiples of the ones before it. So $x^{n-1}$ may be replaced by $(x - x_1)(x - x_2) \cdots (x - x_{n-1})$, since this is $x^{n-1}$ and a combination of lower powers. Then do the same with the column of $x^{n-2}$, which becomes $(x - x_1) \cdots (x - x_{n-2})$, and so on. The determinant has not changed. Now the column number $k + 1$ contains the values of $(x - x_1) \cdots (x - x_k)$. They are $0$ in the first $k$ rows. So everything above the diagonal is $0$, and the determinant is the product of the diagonal,
$$(x_2 - x_1)\cdot(x_3 - x_1)(x_3 - x_2)\cdots(x_n - x_{n-1}) ,$$
the product of all differences $x_j - x_i$ with $i < j$. It is not $0$, because the numbers are different.
:::

:::try arches
**Nested arches.** Walk along a line of ground in steps that go up or down by one, always one place to the right. Let $C_k$ be the number of such walks with $2k$ steps that begin and end on the ground and never go below it. So $C_0, C_1, C_2, \dots$ is $1, 1, 2, 5, 14, 42, \dots$ Show that
$$\det\begin{pmatrix} 1 & 1 & 2 \\ 1 & 2 & 5 \\ 2 & 5 & 14 \end{pmatrix} = 1 ,$$
and that this is so for every size: the table with $C_{i+j}$ in the row $i$ and the column $j$, both counted from $0$ to $n - 1$, has the determinant $1$.
+++ A hint
$C_{i+j}$ is the number of walks from the place $-2i$ to the place $2j$ on the ground. Now let $n$ walkers start, from $0, -2, -4, \dots$
+++ Another hint
How high can the walker who started from $-2i$ be when passing over the place $0$? All must pass there at different heights.
+++ Ours
Let the walker $i$ start on the ground at $-2i$, and let the end $j$ lie on the ground at $2j$. There are $C_{i+j}$ walks from the start $i$ to the end $j$. So the determinant counts the families that do not meet, with signs.

Look at the line above the place $0$. The walker $i$ gets there after $2i$ steps, so at an even height that is at most $2i$. The walker $0$ is at the height $0$. The walker $1$ is at $0$ or $2$, and $0$ is taken, so at $2$. The walker $2$ is at most at $4$, and $0$ and $2$ are taken. In this way the walker $i$ is at the height $2i$, and has only gone up. In the same way, whoever arrives at the end $j$ comes from a height of at most $2j$, and all heights are different. So from the height $2j$ one goes straight down to the end $j$. So there is exactly one family that does not meet, the nested arches, and it joins each start $i$ with the end $i$. The determinant is $1$.
:::

:::try largest
**The largest box.** All coordinates of $n$ arrows in $n$ dimensions lie between $-1$ and $1$. Show that their volume is at most $\sqrt n^{\,n}$. Then show: if this is reached for some $n \ge 3$, then $n$ is a multiple of $4$.
+++ A hint
How long can such an arrow be? What happens to its length if one slides it until it is perpendicular to the ones before it?
+++ Another hint
For the second part take three of the arrows, $u$, $v$ and $w$, and add up $(u_k + v_k)(u_k + w_k)$ over all coordinates $k$.
+++ Ours
Each arrow has at most the length $\sqrt n$. Slide the arrows one after the other until each is perpendicular to the ones before it. The volume stays the same. An arrow becomes the part of it that is perpendicular to the others, and this is not longer than the arrow. The volume of perpendicular arrows is the product of their lengths, by the theorem of Pythagoras for volumes. So it is at most $\sqrt n^{\,n}$.

If this is reached, each arrow has the full length $\sqrt n$, so all coordinates are $1$ or $-1$. And no arrow has become shorter, so they were perpendicular from the beginning. Let $u$, $v$ and $w$ be three of them. Then the sum over $k$ of $(u_k + v_k)(u_k + w_k)$ is $u \cdot u + u \cdot w + v \cdot u + v \cdot w = n$. But each factor is $0$, $2$ or $-2$, so each summand is $0$, $4$ or $-4$. So $n$ is a multiple of $4$.

For $n = 4$ it can be done: $(1,1,1,1)$, $(1,-1,1,-1)$, $(1,1,-1,-1)$ and $(1,-1,-1,1)$ are perpendicular, and they span a box of volume $16$.
:::

## Still open

**Is the largest box always there?** For $n = 4, 8, 12, 16, \dots$, does the largest possible box exist for *every* multiple of $4$? This is a conjecture that carries the name of Jacques Hadamard. For about twenty years the smallest number for which nobody knew was $668$. In August 2026 boxes for $668$ and several other numbers were announced. In a survey from October 2026 the smallest open case is $2396$. That there is always one, nobody can prove.

**How far apart are plus and minus?** The permanent of a table with two rows is a determinant: change one sign. For three rows changing signs is not enough. (Three of the six terms should keep their sign and three should change it. But each of the nine entries occurs once in the first three terms and once in the other three, so both products of signs are the same.) Still, the permanent is the determinant of a larger table, with seven rows, whose entries are made from the old ones by adding, and by multiplying with constants. With fewer than seven rows it cannot be done, even if complex numbers are allowed. In general a table with $2^n - 1$ rows is enough for $n$ rows. Could a much smaller one do, whose size grows only like some power of $n$? Leslie Valiant conjectured that it cannot. It would mean that no detour turns counting without signs into measuring volumes, unless one pays an enormous price. Nobody has a proof.

:::answer 3
**What does a determinant measure?** Answer for the last time. A good answer covers the field, the machine, the dots and the paths, and it says what the signs are for.
:::

:::ours
**Our answer.** Give a number to every $n$ arrows, linear in each, and such that twice the same is nothing. Up to one factor there is only one way to do it. That is why the same number appears in so many places: whoever measures something that obeys these two rules measures the determinant.

It is the volume of the box, with a sign that says on which side things lie. It is the factor by which a machine changes all volumes, whoever chooses the axes. For whole numbers it counts the kinds of dots, and it is the only thing that may be in the way if one wants to undo a table.

And it counts what does not repeat itself. In the sum everything is counted at first, also what does not belong: the ground outside the field, the terms with an arrow that stands twice, walkers who meet. Each of these has a partner with the opposite sign, and they cancel. What remains is what stays apart: a box that is not flat, paths that do not meet, roads without a round trip.

It is one number. It does not say how thin the box is, nor how the kinds of dots are added. And without the signs almost nothing of all this is left.
:::

:::found
- The area of a field from its corners, and why areas have signs
- Why a planet sweeps over equal areas, whatever the strength of the pull
- One volume in each dimension, and the reason for its signs
- One factor for all figures, the product rule, and the volume of a flowing cloud
- The right side in the place of a column, and when a table can be undone
- Why the area of a parallelogram counts the kinds of dots
- Families of paths that do not meet, and the $980$ piles of boxes
- The formula of Cauchy and Binet, and Pythagoras for volumes
- The number of trees in a net
- What a small determinant does not say
:::
