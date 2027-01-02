---
title: Upside down
question: What becomes small when this becomes large?
subject: Mathematics
turn: reversed
needs: >-
  To count with hours, so that $10$ and $5$ hours later make $3$. Under "Waves" sums of complex numbers of size $1$ are used, under "A field" that there is a field with $4096$ elements, and under "Points" that a polynomial that is not zero has only finitely many zeros.
---

Twelve hours stand on the left, from $0$ to $11$, and twelve questions above. The question $k$ is: *if one goes on by this hour $k$ times, starting at $0$, is one back at $0$?* A dot means yes. *Press an hour.*

[[four|Only the 4]] [[six|The 6 as well]] [[clear|Nobody]]

The questions to which everybody you have chosen says yes are red. The $4$ says yes to $0$, $3$, $6$ and $9$, since three times four hours are a whole round. Take the $6$ as well, and two of these questions are lost. Whoever joins can only spoil something. *The more hours, the fewer questions, and the more questions, the fewer hours.*

That is so simple that one hardly wants to say it. But it returns with waves, with coverings, with numbers, with equations, with proofs and with solid bodies, and each time a large thing on the one side has a small one on the other, as if the same picture were standing on its head.

## There and back
@ What can one know of a table without looking at it?

[[back|Who else says yes to all of these?]] [[other|Another table]] [[hours|The twelve hours]]

[[#back]]Choose the $4$ alone, and ask the other way round: who says yes to all the questions that are now red? The $4$, of course. But also the $0$ and the $8$. They have come along without being asked.

Let $A$ be a set of rows, in any table with yes and no. Let $A'$ be the columns in which all of $A$ say yes. For a set of columns, let the dash mean the same with rows and columns exchanged. So $A''$ is where one is after going there and back.

- *If $A$ becomes larger, $A'$ becomes smaller*, or stays.
- *Nobody is lost.* $A$ is contained in $A''$, for whoever is in $A$ says yes to all of $A'$.
- *The second time nothing new happens.* $A'''=A'$.

[[#third]]The third follows from the other two. By the second, used for columns, $A'$ is contained in $A'''$. And since $A''$ is at least as large as $A$, the first says that $A'''$ is at most as large as $A'$. {hinge}

Call a set *closed* if one comes back to exactly this set. **Then the closed sets of rows and the closed sets of columns belong together in pairs, and if one set of rows contains another, their partners contain each other the other way round.** Nothing was asked about the table for this. *Take any other one, and it is still true.*

So there is always a second picture that stands on its head. But this does not say which sets are closed, and it does not say how much larger the one is when the other is smaller. For that one has to look at the table.

## The clock
@ How much must the one give for the other?

[[#hours]]*Press an hour.* The picture takes everybody who has to come along, and shows them on the left clock. The partner is on the right.

[[turnover|Exchange the two]]

Let $g$ be the greatest common divisor of the chosen hours and $12$. If nobody is chosen, $g$ is $12$. Then a question $k$ is answered with yes by all exactly if $kg$ is a multiple of $12$. For the chosen hours are multiples of $g$, and $g$ is a sum of multiples of them and of $12$. So the partner consists of the multiples of $\frac{12}g$, and there are $g$ of them. The way back gives the multiples of $g$, and there are $\frac{12}g$. **So the closed sets are the six regular patterns, one for each divisor of $12$, and the sizes of two partners always have the product $12$.** {clock}

Here not only the direction is turned round, but the size as well. Twice as many hours, half as many questions. This is more than the table had promised, and it can be heard.

## Waves
@ Why can a short tone not have one exact pitch?

[[#comb]]Let the question $k$ be a wave that makes $k$ rounds while the hour goes round once: at the hour $h$ it has the value $\omega^{kh}$, where $\omega$ is a twelfth of a full turn. To say yes means that the wave has the value $1$ there. Every function $f$ on the twelve hours is made of these waves, and up to the factor $\frac1{12}$ the share of the wave $k$ is
$$\hat f(k)=\sum_h f(h)\,\omega^{-kh} .$$

*Press hours on the left clock.* There $f$ is $1$, elsewhere $0$. On the right one sees how strong each wave is in it.

[[one|One hour]] [[comb|Every third]] [[comb4|Every fourth]] [[any|Any]] [[all|All]]

If the hours are one of the six patterns, **then exactly the waves of the partner occur, and all others are missing.** {comb} For let $a$ be an hour of the pattern to which the wave does not say $1$. If one shifts the pattern by $a$, it stays the same. But the sum is multiplied by a number that is not $1$. So the sum is $0$.

[[#uncertain]]And if the hours are not a pattern? Then the waves that occur need not be the partner any more. In the hours $1$ and $7$ all six even waves occur, but only the question $0$ gets a yes from both. Still something remains. **If $f$ is not zero at $s$ hours, with $s\ge1$, and $t$ waves occur in it, then** {uncertain}
$$s\cdot t\ \ge\ 12 .$$
Let $M$ be the greatest size that $f$ reaches, and $N$ the greatest that $\hat f$ reaches. The sum for $\hat f$ has $s$ terms that are not zero, so $N\le sM$. One gets $f$ back as $f(h)=\frac1{12}\sum_k\hat f(k)\,\omega^{kh}$. For if one puts in what $\hat f(k)$ is, then $f(j)$ is multiplied by $\frac1{12}\sum_k\omega^{k(h-j)}$. For $j=h$ this is $1$. Otherwise the sum does not change if it is multiplied by $\omega^{h-j}$, which is not $1$, so it is $0$. The sum for $f(h)$ has $t$ terms that are not zero, so $M\le\frac{tN}{12}$. Together $M\le\frac{st}{12}M$, and $M$ is not $0$.

A click lasts one moment, and all waves are in it. A single wave is everywhere. On the number line, in place of twelve hours, there is a related law, [the inequality of Heisenberg](/atom/ana.hilbert.uncertainty). It no longer counts places, but measures distances. Take a function $f$, not zero, that is smooth and falls off fast together with its derivatives. Let $a$ be the root of the mean square of the distance from $0$, where each place counts with the weight $|f|^2$, and let $b$ be the same for the frequencies, with the weight $|\hat f|^2$. The inequality compares $a$ with the size of $f'$ in proportion to that of $f$. That proportion is $2\pi b$, for [taking the derivative multiplies the wave of frequency $\xi$ by $2\pi i\xi$](/atom/ana.transform.rules), and [the mean square of a function is that of its waves](/atom/ana.transform.plancherel). So $a\cdot b\ge\frac1{4\pi}$. If $f$ is concentrated near $0$, fast waves must have a large share in it. *What is narrow here is wide there*, and no instrument is to blame for it.

A wave comes back to where it was. So one can also wind it up, and look at it from the side.

## A coil
@ What lies between a circle and its winding?

[[#coil]]On the left a thread goes round twelve times before it closes. Above each point of the circle there are twelve points of the thread, one for each hour, and whoever goes round once on the thread comes from each hour to the next.

[[d1|1]] [[d2|2]] [[d3|3]] [[d4|4]] [[d6|6]] [[d12|12]]

Take one of the six patterns, with $d$ hours, and *glue together what lies above the same point and belongs to the same pattern, shifted or not*. The thread falls onto itself, and what remains goes round only $\frac{12}d$ times. {coil} The larger the pattern, the shorter the coil. With one hour nothing is glued, and with all twelve only the circle is left. And there is nothing else between: every thread in one piece that lies over the circle, and under the first one, comes about in this way.

So it is for every space in one piece, if it is not too wild. Choose a point in it, and take the closed ways that begin and end there. Two of them count as the same if one can be pulled into the other while the ends stay. Then they form a group. Now take the coverings in one piece, and choose in each a point above the first one. [They belong to the subgroups](/atom/top.coverings.classification), a large covering to a small subgroup.

On the circle [a closed way is known by its number of rounds](/atom/top.gear.winding), so the group consists of the whole numbers. The thread with twelve rounds belongs to the multiples of $12$. The subgroups that contain these are the multiples of $m$, one for each divisor $m$ of $12$, and they belong to the threads with $m$ rounds. That is why there is nothing else between.

The same picture had been seen before anybody spoke of coverings. In place of circles there were numbers.

## A field
@ Which numbers does nobody move?

[[#field]]There is a field with $4096=2^{12}$ elements. In it $1+1=0$, and so $(x+y)^2=x^2+y^2$. Squaring therefore respects sums as well as products, and if one squares twelve times, every element is back. In the picture each element is a small square. *Press one*, and see where it goes when it is squared again and again.

[[k1|After 1 squaring]] [[k2|2]] [[k3|3]] [[k4|4]] [[k6|6]] [[k12|12]]

Let the elements be the rows of a table, and let the question $k$ be: *are you back after $k$ squarings?* Those that say yes for a given $k$ are red. **There are $2^g$ of them, where $g$ is the greatest common divisor of $k$ and $12$, and they are a field themselves.** {field} So for the divisors $1,2,3,4,6,12$ there are fields with $2,4,8,16,64$ and $4096$ elements, and there are no others in it.

*Why?* Whoever is back after $k$ and after $12$ squarings is back after $g$, and the other way round. The $4095$ elements other than $0$ form a group under multiplication, so $x^{4095}=1$ for each of them. So all $4096$ elements are zeros of $X^{4096}-X$. Since $2^g-1$ divides $4095$, the polynomial $X^{2^g}-X$ is a factor of it, and so it has $2^g$ different zeros here. And with $x$ and $y$ also $x+y$ and $xy$ are back, since squaring respects sums and products, and so is $\frac1x$ if $x$ is not $0$. Now let any field with $q$ elements lie in the large one. The large one is a space of some dimension over it, so $4096$ is a power of $q$, and $q=2^e$ with a divisor $e$ of $12$. As before $x^q=x$ holds for its elements. So they are the $2^e$ elements that are back after $e$ squarings.

To square once, twice, up to twelve times makes twelve maps. If $k$ divides $12$, everybody who is back after $k$ squarings is left alone by the $\frac{12}k$ maps that square $k$, $2k$, and so on up to $12$ times. These are the numbers on the beam. The more maps must leave everything alone, the smaller the field.

Évariste Galois looks at the solutions of an equation in the same way. First one says which numbers are known. Here let them be the fractions. In place of the squarings he takes those ways to exchange the solutions that keep every equation between them, if it is built from the solutions and from known numbers by adding and multiplying. For $x^2=2$ one can exchange $\sqrt2$ and $-\sqrt2$. For $x^2=1$ one cannot exchange the solutions, for $1\cdot1=1$, but $(-1)(-1)$ is not $-1$. What he sees before he is twenty-one is taught today, in the language of fields, as [his theorem](/atom/fld.galois.correspondence). Let the large field consist of all that can be computed, by the four operations, from the known numbers and the solutions of an equation, all of them together. Then *every* group of such exchanges is closed, and so is *every* field between. With only one of the three cube roots of $2$ this would fail. So it is not contained in the table. Much is built on it, above all [the test that tells from the group whether the equation can be solved with roots](/atom/fld.galois.radicals).

And if one does not ask how the solutions are exchanged, but simply where they are?

## Points
@ What does a list of equations know of its solutions?

[[#points]]Now each point $z$ of the plane of complex numbers is a row, and each polynomial is a question: *are you a zero of it?* *Press points.* The picture shows how large the simplest polynomial is that is zero at all of them, and it is dark where it is small.

[[r3|z³ = 1]] [[r4|z⁴ = 1]] [[r12|z¹² = 1]] [[none|No point]]

If the points are $a_1,\dots,a_n$, all different, their partner consists of all multiples of
$$(z-a_1)(z-a_2)\cdots(z-a_n).$$
More points, fewer polynomials. And the way back gives the same points again. (There are always infinitely many polynomials. The beam only shows that with each further point some are lost.) **So every finite set of points is closed.** {points} But an infinite one is not, unless it is the whole plane. For only the polynomial $0$ is zero on it, and $0$ is zero everywhere. *An equation of this kind that holds at infinitely many points holds everywhere.*

On the other side something is lost as well. $z=0$ and $z^2=0$ have the same solution. So if one begins with the multiples of $z^2$, one comes back with the multiples of $z$. David Hilbert showed, for any number of unknowns and with complex numbers, that this is all that is ever lost. Begin with some polynomials, and with everything that can be made from them, the sums of multiples of them. If a polynomial $f$ comes along, then one of its powers can be made from them. The main step to it is that [equations without a common solution contradict each other](/atom/ring.comm.weak-nullstellensatz) openly: then the number $1$ can be made from them. One uses this with a new unknown $T$ and the further equation $T\cdot f=1$, for an $f$ that is not the polynomial $0$. Where all the given ones are zero, $f$ is zero too, so together these equations have no solution. Hence $1$ can be made from them, with factors in which $T$ may occur. Now put $\frac1f$ for $T$. The new equation drops out, and if one multiplies by a high enough power of $f$, no fraction is left: [this power has been made from the given polynomials alone](/atom/geo.vanish.strong). With two unknowns the solutions can be curves, and with three also surfaces, and each further equation can cut something away.

Equations are sentences, and points are places where they are true. One can do the same with all other sentences.

## Sentences
@ What follows from what?

[[#worlds]]It rains or it does not, there is wind or not, the lamp is on or not. That makes eight worlds, one for each column, and on the left stand twelve sentences. *Press sentences, and take them for true.*

[[wet|It rains]] [[ifthen|If it rains, there is wind]] [[forget|Forget all]]

The worlds in which all of them hold remain red. More axioms, fewer worlds. Go back: which sentences are true in all the worlds that are left? Those that you have chosen, and perhaps some more. *All of them together are what follows.* So to be closed means here that nothing follows that one does not have already, and the third rule says that what follows from all that follows is nothing new. {follow}

If the axioms contradict each other, no world is left, and then every sentence follows. That is the lowest corner on the one side and the highest on the other.

But is a conclusion really something that somebody can write down, step by step, or only something that happens to be true in every world that the axioms leave? For sentences of this kind both are the same. [That is a theorem](/atom/logic.models.completeness), and like Galois' and Hilbert's it is not contained in the table.

In all these tables one thing was asked, and another one answered. There is one in which both are of the same kind.

## Bodies
@ What does a body look like from its walls?

[[#polar]]Now the rows are the points $x$ of the plane, and the questions are the same points once more. The question $y$ is: is
$$x_1y_1+x_2y_2\le1\,?$$
For a point $y$ other than $0$ this asks whether $x$ lies on the right side of a line, and the farther out $y$ is, the closer the line comes to the middle. *Pull at the green corners.*

[[tri|Three corners]] [[quad|Four]] [[hex|Six]] [[many|Many]]

The partner is red. **Every corner of the one is a side of the other**, if the middle lies inside. {sides} Pull a corner out, and the side that belongs to it moves in. In space a cube becomes an octahedron in this way, and a convex solid with twelve faces and the middle inside becomes one with twelve corners.

[[#bipolar]]Which bodies are closed? *Those that contain the middle, are convex, and contain their border.* {polar} For if a point lies outside such a body, there is a line between them that does not go through the middle, and the line is a question to which the whole body says yes and the point says no. So one can know [such a body](/atom/geo.convex-bodies.polar) from inside, by its points, or from outside, by its walls, and each of the two lists determines the other.

## What the table knows
@ Is it always the same reason?

[[#six]]Here is the clock once more, with its six patterns, each joined to the larger ones that contain it with no other pattern between. *Turn it over.*

[[turn|Turn it over]] [[names|Other names]]

Below stands what is small, above what is large. After half a turn the partners stand in it, and the partner of the smallest is above. One can write hours into it, coils or fields. With the hours it is the same picture as before. The partner of a coil with $k$ rounds is the pattern of $\frac{12}k$ hours that has been glued together in it. The partner of the field with $2^k$ elements is no field, but the set of the $\frac{12}k$ maps that leave all of it alone. Each map is drawn as an hour, by its number of squarings, and the twelfth squaring, which moves nobody, is at the top.

That everything stands on its head has *one* reason in all these places: somewhere there is a table with yes and no. That needs no miracle, and nothing has to be proved a second time.

But what makes each place worth a journey is different each time. That the sizes have a fixed product, on the clock, is counting. That a function and its waves cannot both be narrow holds also for hours that are not a closed set. That no subgroup and no field between is missing, if one takes all solutions of an equation together, was seen by Galois. That a polynomial comes along only if a power of it can be made from the given ones was proved by Hilbert. That what is true in all the worlds of the axioms can also be proved from them is a theorem of logic. That a point outside a body can be cut off by a line is geometry. *The table says that there is a partner. It does not say who it is.*

And not everything that is turned round belongs here. When the price goes up, people often buy less. But that is an observation, and there is no table of yes and no from which it would have to follow.

::steps
