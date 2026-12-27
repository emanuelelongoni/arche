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

If all chosen hours are multiples of $g$, where $g$ is the greatest common divisor of them and $12$, then a question $k$ is answered with yes by all exactly if $kg$ is a multiple of $12$. So the partner consists of the multiples of $\frac{12}g$, and there are $g$ of them. The way back gives the multiples of $g$, and there are $\frac{12}g$. **So the closed sets are the six regular patterns, one for each divisor of $12$, and the sizes of two partners always have the product $12$.** {clock}

Here not only the direction is turned round, but the size as well. Twice as many hours, half as many questions. This is more than the table had promised, and it can be heard.

## Waves
@ Why can a short tone not have a pitch?

[[#comb]]Let the question $k$ be a wave that makes $k$ rounds while the hour goes round once: at the hour $h$ it has the value $\omega^{kh}$, where $\omega$ is a twelfth of a full turn. To say yes means that the wave has the value $1$ there. Every function $f$ on the twelve hours is made of these waves, and the wave $k$ has the share
$$\hat f(k)=\sum_h f(h)\,\omega^{-kh} .$$

*Press hours on the left clock.* There $f$ is $1$, elsewhere $0$. On the right one sees how strong each wave is in it.

[[one|One hour]] [[comb|Every third]] [[comb4|Every fourth]] [[any|Any]] [[all|All]]

If the hours are one of the six patterns, **then exactly the waves of the partner occur, and all others are missing.** {comb} For let $a$ be an hour of the pattern to which the wave does not say $1$. If one shifts the pattern by $a$, it stays the same. But the sum is multiplied by a number that is not $1$. So the sum is $0$.

[[#uncertain]]And if the hours are not a pattern? Then there is no partner, and still something remains. **If $f$ is not zero at $s$ hours, with $s\ge1$, and $t$ waves occur in it, then** {uncertain}
$$s\cdot t\ \ge\ 12 .$$
Let $M$ be the greatest size that $f$ reaches, and $N$ the greatest that $\hat f$ reaches. The sum for $\hat f$ has $s$ terms that are not zero, so $N\le sM$. One gets $f$ back as $f(h)=\frac1{12}\sum_k\hat f(k)\,\omega^{kh}$, and this sum has $t$ terms, so $M\le\frac{tN}{12}$. Together $M\le\frac{st}{12}M$.

A click lasts one moment, and all waves are in it. A pure tone has one wave, and it is everywhere. On the number line, in place of twelve hours, this becomes [the inequality of Heisenberg](/atom/ana.hilbert.uncertainty). *What is narrow here is wide there*, and no instrument is to blame for it.

A wave comes back to where it was. So one can also wind it up, and look at it from the side.

## A coil
@ What lies between a circle and its winding?

[[#coil]]On the left a thread goes round twelve times before it closes. Above each point of the circle there are twelve points of the thread, one for each hour, and whoever goes round once on the thread comes from each hour to the next.

[[d1|1]] [[d2|2]] [[d3|3]] [[d4|4]] [[d6|6]] [[d12|12]]

Take one of the six patterns, with $d$ hours, and *glue together what lies above the same point and belongs to the same pattern, shifted or not*. The thread falls onto itself, and what remains goes round only $\frac{12}d$ times. {coil} The larger the pattern, the shorter the coil. With one hour nothing is glued, and with all twelve only the circle is left. And there is nothing else between: every thread in one piece that lies over the circle, and under the first one, comes about in this way.

So it is for every space that has windings above it, if it is not too wild. Its closed ways form a group, and [the coverings belong to the subgroups](/atom/top.coverings.classification): a large covering to a small subgroup.

The same picture had been seen before anybody spoke of coverings. In place of circles there were numbers.

## A field
@ Which numbers does nobody move?

[[#field]]There is a field with $4096=2^{12}$ elements. In it $1+1=0$, and so $(x+y)^2=x^2+y^2$. Squaring therefore respects sums as well as products, and if one squares twelve times, every element is back. In the picture each element is a small square. *Press one*, and see where it goes when it is squared again and again.

[[k1|After 1 squaring]] [[k2|2]] [[k3|3]] [[k4|4]] [[k6|6]] [[k12|12]]

Let the elements be the rows of a table, and let the question $k$ be: *are you back after $k$ squarings?* Those that say yes for a given $k$ are red. **There are $2^g$ of them, where $g$ is the greatest common divisor of $k$ and $12$, and they are a field themselves.** {field} (Whoever is back after $k$ and after $12$ squarings is back after $g$. And $x^{2^g}=x$ has exactly $2^g$ solutions here, since all elements except $0$ are powers of one of them.) So for the divisors $1,2,3,4,6,12$ there are fields with $2,4,8,16,64$ and $4096$ elements, and there are no others in it.

The more squarings must leave everything alone, the smaller the field. In place of the twelve squarings, Évariste Galois takes all the ways to exchange the solutions of an equation. For them he sees, before he is twenty-one, what is taught today as [his theorem](/atom/fld.galois.correspondence): *every* group of exchanges is closed, and so is *every* field between. That is not contained in the table. It is the reason why one can find out from a group whether an equation can be solved with roots.

And if one does not ask how the solutions are exchanged, but simply where they are?

## Points
@ What does a list of equations know of its solutions?

[[#points]]Now each point $z$ of the plane of complex numbers is a row, and each polynomial is a question: *are you a zero of it?* *Press points.* The picture shows how large the simplest polynomial is that is zero at all of them, and it is dark where it is small.

[[r3|z³ = 1]] [[r4|z⁴ = 1]] [[r12|z¹² = 1]] [[none|No point]]

If the points are $a_1,\dots,a_n$, all different, their partner consists of all multiples of
$$(z-a_1)(z-a_2)\cdots(z-a_n).$$
More points, fewer polynomials. And the way back gives the same points again. **So every finite set of points is closed.** {points} But an infinite one is not, unless it is the whole plane. For only the polynomial $0$ is zero on it, and $0$ is zero everywhere. *An equation of this kind that holds at infinitely many points holds everywhere.*

On the other side something is lost as well. $z=0$ and $z^2=0$ have the same solution. So if one begins with the multiples of $z^2$, one comes back with the multiples of $z$. David Hilbert showed, for any number of unknowns, that this is all that is ever lost: a polynomial that comes along has a power that was there before. The main step to it is that [equations without a common solution contradict each other](/atom/ring.comm.weak-nullstellensatz) openly. With two unknowns the solutions can be curves, and with three also surfaces, and each further equation can cut something away.

Equations are sentences, and points are places where they are true. One can do the same with all other sentences.

## Sentences
@ What follows from what?

[[#worlds]]It rains or it does not, there is wind or not, the lamp is on or not. That makes eight worlds, one for each column, and on the left stand twelve sentences. *Press sentences, and take them for true.*

[[wet|It rains]] [[ifthen|If it rains, there is wind]] [[forget|Forget all]]

The worlds in which all of them hold remain red. More axioms, fewer worlds. Go back: which sentences are true in all the worlds that are left? Those that you have chosen, and some more. *These more are the conclusions.* So to be closed means here that one has already drawn all of them, and the third rule says that the conclusions of all conclusions are nothing new. {follow}

If the axioms contradict each other, no world is left, and then every sentence follows. That is the lowest corner on the one side and the highest on the other.

But is a conclusion really something that somebody can write down, step by step, or only something that happens to be true everywhere? For sentences of this kind both are the same. [That is a theorem](/atom/logic.models.completeness), and like Galois' and Hilbert's it is not contained in the table.

In all these tables one thing was asked, and another one answered. There is one in which both are of the same kind.

## Bodies
@ What does a body look like from its walls?

[[#polar]]Now the rows are the points $x$ of the plane, and the questions are the same points once more. The question $y$ is: is
$$x_1y_1+x_2y_2\le1\,?$$
For a point $y$ other than $0$ this asks whether $x$ lies on the right side of a line, and the farther out $y$ is, the closer the line comes to the middle. *Pull at the green corners.*

[[tri|Three corners]] [[quad|Four]] [[hex|Six]] [[many|Many]]

The partner is red. **Every corner of the one is a side of the other**, if the middle lies inside. {sides} Pull a corner out, and the side that belongs to it moves in. In space a cube becomes an octahedron in this way, and a solid with twelve faces becomes one with twelve corners.

[[#bipolar]]Which bodies are closed? *Those that contain the middle, are convex, and contain their border.* {polar} For if a point lies outside such a body, there is a line between them that does not go through the middle, and the line is a question to which the whole body says yes and the point says no. So one can know [such a body](/atom/geo.convex-bodies.polar) from inside, by its points, or from outside, by its walls, and each of the two lists determines the other.

## What the table knows
@ Is it always the same reason?

[[#six]]Here is the clock once more, with its six patterns, each joined to those that are next in size. *Turn it over.*

[[turn|Turn it over]] [[names|Other names]]

Below stands what is small, above what is large. After half a turn it is the same picture, with the partners in it. One can write hours into it, coils or fields.

That everything stands on its head has *one* reason in all these places: somewhere there is a table with yes and no. That needs no miracle, and nothing has to be proved a second time.

But what makes each place worth a journey is different each time. That the sizes have a fixed product, on the clock, is counting. That a tone and its waves cannot both be narrow holds also where nothing is closed. That no subgroup and no field between is missing was seen by Galois. That a polynomial comes along only if a power of it was there was proved by Hilbert. That what is true everywhere can also be proved is a theorem of logic. That a point outside a body can be cut off by a line is geometry. *The table says that there is a partner. It does not say who it is.*

And not everything that is turned round belongs here. When the price goes up, people often buy less. But that is an observation, and there is no table of yes and no from which it would have to follow.

::steps
