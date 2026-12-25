<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Dynamics

One map, repeated.

## First words

Orbits, maps between systems, limit sets, dense orbits, prediction and flows.

<a id="first-orbits"></a>

### What can happen when one step is repeated for ever?

In a finite set every point walks a tail once and then a cycle for ever. In a compact space the limit set takes the place of the cycle, a nonempty closed set that the step maps onto itself and that the orbit approaches. A quantity that never grows along the orbits can tell which set this is before one has followed any orbit. Nothing makes the orbits of one map alike. Under doubling on the circle some points rest, some run in cycles and some come near every place, and no measurement of the start, however exact, is good for all later times.

*What belongs here.* A reading belongs if it gives a word that all of dynamics needs and proves the first theorem that makes the word worth having. What happens near a fixed point, rotations of the circle, symbols, and averages over long times have inquiries of their own. Contractions have one in analysis.

1. **When does a repeated step come back to where it began?** 3 atoms.
   - *Answer:* In a finite set every point comes back to a place where it was before, but perhaps not to the start. The orbit is a tail that is walked once and then a cycle, and two different times show the same point exactly if both lie on the cycle and differ by a multiple of its length. If the map never joins two points, there is no tail.
   - *Opening:* Divide $1$ by $7$ by hand. The digits $142857$ come again and again, from the very first one. Divide $1$ by $12$ and you get $0.08333\ldots$ Here the digits $0$ and $8$ come once and never again. What will happen with $1$ divided by $56$, and can one know it before one divides?
   - *Afterwards the reader can* find the tail and the cycle of a point, and prove that both exist in a finite set
   - *Afterwards the reader can* decide from the lengths of the tail and the cycle whether two different times show the same point
   - *Afterwards the reader can* predict the tail and the cycle of a fraction under doubling, and the digits of a fraction in base ten
   - *Afterwards the reader can* show that a map of a finite set to itself has only cycles exactly if it is injective
   - *Needs* [When can a map be undone?](logic.md#maps): Injective, surjective and bijective maps.
   - *Needs* [What can one still do when only remainders are kept?](numbers.md#division): Calculating with remainders. The steps of a long division are steps from one remainder to the next.
   - *Helped by* [How is a permutation cut into cycles?](groups.md#cycles): The case of a bijective map on finitely many points, where there are only cycles.
   - *Helped by* [When does a power return to 1?](numbers.md#division): The length of the cycle is the order of $2$, or of $10$, among the remainders.
   - *Leads to* [When do two motions differ only in the names of the points?](#first-orbits): Two maps can have the same tails and cycles under different names. When are they the same?
   - *Leads to* [When do the powers of an element come back?](groups.md#order-of-element): Let a group element act on the group by multiplication. This step is injective, so there is no tail. If the element has finite order, the multiples of $p$ in the theorem are the exponents that give the identity.
   - *Leads to* [What does a proof of "and", "or" and "if" consist of?](logic.md#proof-objects): That every point of a finite set comes back somewhere is proved without showing where. The two runners of the last problem turn this proof into a procedure.
   - *For the writer:* The wrong turn is that the first point to be met twice is the start. The digits of $\frac1{12}$ break it, and in the smallest form $a\mapsto b\mapsto b$. Draw the orbit as the Greek letter rho. In the opening the state is the remainder and not the digit: the digit $3$ comes back because the remainder $4$ does, and equal digits alone prove nothing. The division by $12$ has the remainders $1,10,4,4,\ldots$, so it is the step $r\mapsto10r$ modulo $12$. Prove the theorem about sets first. Then do doubling in full, and let the reader do base ten. For $m=2^a5^bq$ with $q$ prime to $10$ the tail has the length $\max(a,b)$, so $\frac1{56}=0.017857142\ldots$ has three digits before a block of six. The heart of the proof is Step 3, where a later repetition is carried forward along the cycle until it can be compared with the least one. Doubling on the circle is introduced here and comes back on four of the other pages. Close with x.top.orbits.two-runners.
2. **When do two motions differ only in the names of the points?** 3 atoms.
   - *Answer:* When a bijection between the points turns one step into the other. A map that respects the steps but joins points may shorten tails and divide periods, and nothing else can happen to an orbit that repeats. A bijection of a finite set is known up to names as soon as one knows for each number of steps how many points are back.
   - *Opening:* Find all numbers $t$ with $c(c(c(t)))=t$, where $c(t)=2t^2-1$. This is an equation of degree eight. Its solutions can all be written down in one line. Read $t$ as the cosine of an angle. What does $c$ do to the angle?
   - *Afterwards the reader can* check that a map respects the steps, and use it to carry periodic points from one system to another
   - *Afterwards the reader can* show that two systems are not conjugate, by a tail, a period or a number of returns
   - *Afterwards the reader can* explain why a point is the same as a map out of counting, and a returning point a map out of a cycle
   - *Afterwards the reader can* solve an equation by passing to a system in which it is easy
   - *Needs* [When does a repeated step come back to where it began?](#first-orbits): Orbits, and the lengths of the tail and of the cycle.
   - *Needs* [When can a map be undone?](logic.md#maps): A bijection and its inverse.
   - *Helped by* [When are two permutations conjugate?](groups.md#cycles): For permutations of the same points a conjugacy is a renaming.
   - *Helped by* [What must maps do before one can reason with nothing else?](categories.md#through-maps): Maps of systems are the maps that respect a structure, here one step.
   - *Leads to* [Where does an orbit go if it never repeats?](#first-orbits): If the points form a space, the maps between systems have to be continuous. What does continuity say about an orbit that never repeats?
   - *Leads to* [What is a natural numbers object?](categories.md#numbers-cat): Part (a) of the first theorem is the property by which the natural numbers are known among all sets with a point and a step. The same theorem is the definition there.
   - *Leads to* [How can one tell whether two graphs have the same endless walks?](#symbols): For infinite systems the numbers of returns are still kept by a conjugacy, but they no longer decide. Counting from $0$ upwards and counting through all integers have no returns at all, and only one of them can be undone.
   - *For the writer:* The wrong turn is to compare finite systems by counting points and returns. It is right for bijections. Let the reader find the two systems on three points in which it fails. For the opening take $t=\cos2\pi x$. Then doubling $x$ becomes $c$. This is a map of systems and not a conjugacy, since $x$ and $-x$ have the same image. So the equation says that $8x$ is $x$ or $-x$ modulo $1$. Remind the reader of $\cos2\varphi=2\cos^2\varphi-1$. The solution is x.top.orbits.equation-of-degree-eight. Let the reader finish it, and do on the page the smaller case $c(c(t))=t$, with the four solutions $1$, $-\frac12$, $\cos\frac{2\pi}5$, $\cos\frac{4\pi}5$. It shows a cycle, and a period that becomes smaller: on the circle $\frac15$ has the least period $4$, and its image has the least period $2$. The picture is a square of arrows, and beside it the circle that is projected to its diameter. Say what a disjoint union of cycles is, since the last proof matches them one by one.
3. **Where does an orbit go if it never repeats?** 2 atoms.
   - *Answer:* To its limit set, the places that it approaches again and again at arbitrarily late times. In a compact space this set is closed and not empty, the step maps it onto itself, and the orbit approaches it. If it is finite, it is one cycle. If the orbit converges, the limit is a fixed point. But an orbit whose steps tend to zero need not converge.
   - *Opening:* Take the number $0.5$, square it, subtract the result from $1$, and do the same with what you get, again and again: $0.5$, $0.75$, $0.4375$, $0.8086$, $0.3462$, $0.8802$, $0.2253$, $0.9492\ldots$ The numbers never repeat, and they do not settle either. What becomes of them? Start with $2$, and they run away for ever. If they cannot run away, must there be places near which they come again and again?
   - *Afterwards the reader can* find the limit set of an orbit in simple cases, and say what it forgets
   - *Afterwards the reader can* prove that in a compact space the limit set is not empty and is mapped onto itself
   - *Afterwards the reader can* show that the limit of a converging orbit is a fixed point
   - *Afterwards the reader can* give an orbit in a compact space whose steps tend to zero and that does not converge
   - *Needs* [When does a repeated step come back to where it began?](#first-orbits): Cycles, and why an orbit inside a finite set ends in one.
   - *Needs* [What can be said with distances alone?](analysis.md#nearness): Distance, convergence and continuous maps.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness): Closed sets.
   - *Needs* [What is missing between the fractions?](analysis.md#line-gaps): A sequence of numbers that falls and stays above a bound has a limit.
   - *Needs* [What does compactness mean for a distance?](topology.md#compact): In a compact metric space every sequence has a convergent subsequence.
   - *Helped by* [When does repeating a step lead to a solution?](analysis.md#contraction): There every orbit converges, because the steps shrink like a geometric series.
   - *Helped by* [How can one see whether an infinite sum has a value?](analysis.md#series): Why $1+\frac12+\frac13+\cdots$ grows beyond every bound.
   - *Leads to* [How can one know the end without following the way?](#first-orbits): The limit set exists, but how does one find it?
   - *Leads to* [Where does a bounded solution end up?](#plane-flow): Solutions of a differential equation have limit sets too. In the plane there are very few kinds of them.
   - *Leads to* [Why does almost every point return?](#return): Here an orbit comes back to places near which it was. When does it come back to its own start?
   - *For the writer:* The wrong turn is that an orbit settles if its steps become as short as one likes. The cylinder breaks it, and it can be drawn: a point that sinks towards the rim and is carried round by $\frac12,\frac13,\frac14,\ldots$ of a full turn. Let the reader believe the claim first, and compare with the geometric series. In the opening the limit set is $\lbrace0,1\rbrace$. Prove it by hand: two steps are the map $x\mapsto2x^2-x^4$, which is less than $x$ for $0<x\le\frac12$ and keeps this interval, so every second number falls, and its limit is a fixed point, which can only be $0$. Say in a line that a cluster point of a sequence is the same idea without a map, and that continuity is what makes the set invariant. The proof that teaches most is the one that $T$ maps the limit set onto itself: one goes one step back along the times and passes to a subsequence once more. For the finite limit set show how the nearest point follows the map, and fold the last step, which finds the starting point. Close with x.top.orbits.short-steps, which repairs the wrong turn: with finitely many fixed points the short steps are enough. The existing atom top.dynamics.system calls only a compact Hausdorff space with a continuous map a dynamical system. This page is where that restriction gets its reason, so mention the name here.
4. **How can one know the end without following the way?** 2 atoms.
   - *Answer:* By watching a quantity. If a continuous function never increases along the orbits, it is constant on every limit set, so the step no longer lowers it there. If the space is compact, the function falls at every point that is not fixed, and there are only finitely many fixed points on each of its levels, then every orbit converges to a fixed point. A quantity that is kept then says which one.
   - *Opening:* Take $1$ and $2$. Replace them by their ordinary mean and by twice their product divided by their sum: $\frac32$ and $\frac43$. Do it again: $\frac{17}{12}$ and $\frac{24}{17}$. Once more: $\frac{577}{408}$ and $\frac{816}{577}$. Both come close to one number very fast. Which one is it? Something about the pair has not changed since the start.
   - *Afterwards the reader can* look for a quantity that is kept and one that falls, and find the limit of an orbit from them
   - *Afterwards the reader can* prove convergence without a formula for the orbit
   - *Afterwards the reader can* say what fails if the falling quantity stands still at a point that is not fixed
   - *Needs* [Where does an orbit go if it never repeats?](#first-orbits): The limit set, and that a finite one is a cycle.
   - *Helped by* [What does the sign of a slope say?](analysis.md#derivative-first): Many falling quantities are found with a derivative. This page does not need it.
   - *Leads to* [Can one orbit come near every place?](#first-orbits): If no continuous quantity but a constant one is kept, an orbit has more room. How much of the space can one orbit see?
   - *Leads to* [How does Newton's method find a root?](analysis.md#contraction): The first number of each pair follows Newton's method for the square root of $2$. The two pages prove the same convergence, there from the method for a quadratic polynomial and here with a product.
   - *Leads to* [When does a chain settle?](linear.md#positive-matrices): In part (a) of the round table the numbers are multiplied by one matrix again and again. Its powers settle, and the theorem there gives a condition under which this happens.
   - *For the writer:* The wrong turn is that a quantity which never grows is enough for convergence. In part (b) of the closing problem, x.top.orbits.round-table, the sum of the squares never grows, and $1,0,1,0$ goes back and forth. What is needed is that it falls wherever the point still moves. Do the two means as the main example, in the order of the proof: the product chooses the limit, the difference shows that there is one, and compactness does the rest. Then say that here the inequality alone would do as well, since the difference is at least halved each time. The theorem earns its place at the round table, where no factor is visible. The reader has to be told to restrict the space to the pairs with the given product. On the whole square the difference is $0$ on a line of fixed points, and the theorem as stated says nothing. The picture is the hyperbola $uv=2$ with the orbit on it, stepping towards the diagonal.
5. **Can one orbit come near every place?** 2 atoms.
   - *Answer:* Yes, for a map as simple as doubling. In a nonempty complete space with a countable dense set such an orbit exists as soon as one can get from every region to every other. The proof names no orbit. In a space without isolated points the converse holds.
   - *Opening:* Write $0$, $1$, $00$, $01$, $10$, $11$, $000$ and so on, all finite words of zeros and ones, one after another behind a point: $0.0100011011000\ldots$ Read this as a number in base two and double it again and again, always dropping the whole part. What does doubling do to the digits? Can you find a moment at which the number lies between $0.625$ and $0.75$? And is there an interval that it never visits?
   - *Afterwards the reader can* build a number whose orbit under doubling is dense
   - *Afterwards the reader can* prove with Baire's theorem that a dense orbit exists, and say where completeness is used
   - *Afterwards the reader can* decide whether one can get from every region to every other, and find a dense orbit or an obstacle
   - *Needs* [When does a repeated step come back to where it began?](#first-orbits): Doubling on the circle and its periodic points.
   - *Needs* [Why can small sets not fill a complete space?](topology.md#baire): Countably many dense open sets in a complete space have a dense intersection.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness): Complete spaces.
   - *Helped by* [Where does an orbit go if it never repeats?](#first-orbits): In a space without isolated points a dense orbit is one whose limit set is everything.
   - *Leads to* [Can one predict a motion whose rule one knows exactly?](#first-orbits): Under doubling, orbits that go everywhere sit close to orbits that repeat. What does this do to a prediction?
   - *Leads to* [Which digits are typical?](#ergodic): An orbit under doubling is dense if every word occurs among the digits. One can also ask how often each word occurs.
   - *Leads to* [What exists because most things are like it?](topology.md#baire): The orbit was not built. The points that miss some region are few, and something remains. The same argument finds continuous functions without a derivative anywhere.
   - *For the writer:* The wrong turn is that one dense orbit makes all orbits dense. Under doubling $0$ rests, and near every point there are points that end at $0$ and points in cycles. A second one is in the refuted claim, with two points: an orbit may have seen a region and never come back to it. Begin with the number of the opening and prove that its orbit is dense. A number in base two begins with a word of length $n$ exactly if it lies in a certain interval of the length $2^{-n}$, up to one end point. The interval of the question belongs to the word $101$. Then ask what was used, and find that it was only that one can get from any interval to any other. That is the step to the theorem. In the proof say aloud that each region is one wish, that a wish holds on a dense open set, and that there are countably many wishes. The picture shows an arc that doubles until it covers the circle. Prove here once, in a line, that the points which a continuous map sends into an open set form an open set. The next page uses it too.
6. **Can one predict a motion whose rule one knows exactly?** 2 atoms.
   - *Answer:* Not always. Under doubling the distance of two near points doubles, so a small error at the start grows until it is at least a quarter of the circle. More generally, if one can get from every region to every other and there are cycles in every region of an infinite space, then near every start there is another one whose orbit is far away at some later time. A dense orbit alone is not enough.
   - *Opening:* Double one tenth again and again, and always drop the whole part: $0.1$, $0.2$, $0.4$, $0.8$, $0.6$, $0.2$, and so on in a cycle for ever. Now let a computer do it. It writes numbers in base two and keeps $53$ digits. After $55$ steps it says $0$, and it stays there. Each of the $55$ doublings was carried out without any error. What went wrong?
   - *Afterwards the reader can* follow the size of an error under doubling, and say after how many steps a measurement is worthless
   - *Afterwards the reader can* prove that a map depends sensitively on the start, from cycles in every region
   - *Afterwards the reader can* tell a map that is unpredictable from one whose orbits only look disorderly
   - *Needs* [Can one orbit come near every place?](#first-orbits): That one can get from every region to every other, and that the cycles of doubling are dense.
   - *Needs* [When does a repeated step come back to where it began?](#first-orbits): The cycle of a fraction under doubling. The orbits of all other fractions.
   - *Needs* [Do they come near every place?](numbers.md#spread): The multiples of an irrational number come near every point of the circle. The refuted claim uses this.
   - *Leads to* [What changes when time does not come in steps?](#first-orbits): So far time has come in steps. What if it runs?
   - *Leads to* [How are errors enlarged?](linear.md#numerics): For a linear system too the answer can be far off although every step of the calculation is nearly exact. There the matrix enlarges an error once, by a bounded factor, and here every repetition enlarges it again, until it is as large as the circle allows.
   - *Leads to* [What does an orbit look like that never closes and never spreads out?](#circle): A rotation keeps every error as small as it was. Its orbits go everywhere and can still be predicted.
   - *Leads to* [Why does chaos survive small changes?](#hyperbolic-dyn): Although no single orbit can be computed for long, the whole pattern of orbits may be stable.
   - *For the writer:* The wrong turn is that an orbit which goes everywhere cannot be predicted. The irrational rotation breaks it. Before the opening is resolved let the reader look for the error in the steps, where there is none. The number that the computer stores for $0.1$ is not $\frac1{10}$, and the orbit it shows is the true orbit of the stored number. The picture for the general theorem has three orbits: the one of $x$, a neighbour that is home at regular times, and a neighbour that is led to a distant cycle. That doubling fulfils both conditions comes from top.dynamics.doubling, whose part (b) sends every arc onto the circle. Two cycles with a common point are equal, which deserves a line. Part (c) of top.orbits.doubling-separates is a drill. When the computer says $0$, the true orbit is at $\frac45$, at the distance $\frac15$, so do not say that the error has reached a quarter then. Fix the constants $4c$, $c$ and $2c$ in the picture before writing the proof. Say that in the last proof the two neighbours are compared with each other and not with $x$. The theorem was found by Banks, Brooks, Cairns, Davis and Stacey in 1992: until then sensitive dependence stood as a third condition in Devaney's definition of chaos, and in an infinite space it follows from the other two. Source: On Devaney's definition of chaos, American Mathematical Monthly 99 (1992), 332 to 334. One margin note is enough for this. Close with x.top.orbits.no-cycle-without-stretching.
7. **What changes when time does not come in steps?** 2 atoms.
   - *Answer:* There are no tails, and an orbit is a point, a circle or a line that never meets itself, because the times at which a point is back form a closed subgroup of the real numbers. Seen in steps, a flow has roots of every order, and its cycles with at least two points never come alone. So not every step that can be undone belongs to a flow.
   - *Opening:* A lamp moves without jumps and by a fixed rule: where it goes next depends only on where it is, and not on the time. Three photographs, now, after one second and after $\sqrt2$ seconds, show it at the same place. If time came in steps, the lamp could have been elsewhere in between. Here it cannot have moved at all. Why?
   - *Afterwards the reader can* determine from a few times of return what a point does at all times
   - *Afterwards the reader can* prove that there are three kinds of orbits, and say which theorem on subgroups of the line is used
   - *Afterwards the reader can* show for a given map that it is not one moment of a flow
   - *Needs* [Why are the fibres of an orbit map cosets?](groups.md#fibres): Two group elements carry a point to the same place exactly if they differ by an element that keeps the point.
   - *Needs* [When does a repeated step come back to where it began?](#first-orbits): The case of time in steps, which is compared throughout.
   - *Needs* [Why is no value skipped?](analysis.md#continuity): A continuous path from one side of $0$ to the other passes through $0$.
   - *Needs* [How are points glued?](topology.md#gluing-spaces): The circle as the line with $t$ and $t+p$ glued.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness): Closed sets. A reader who knows only metric spaces may read Hausdorff space as metric space.
   - *Needs* [Do they come near every place?](numbers.md#spread): A subgroup of the line consists of the multiples of one number or is dense.
   - *Leads to* [How does a differential equation show at a resting point whether the motion dies out?](#fixed): Near a point that rests, the flow of a differentiable law is nearly linear. What do the eigenvalues say about it?
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): The linear flows of a finite-dimensional space are the maps $e^{tA}$. For them the rule for sums of times is the rule for exponents.
   - *Leads to* [Why does a symmetry conserve something?](physics.md#conserved): A flow can also consist of symmetries. If it leaves the Lagrange function of a motion unchanged, it gives a quantity that is kept.
   - *Leads to* [What can be lifted?](topology.md#coverings): The third step of the proof wraps the line round a circle. The theorem on coverings goes the other way and unwinds every path on the circle.
   - *For the writer:* The wrong turn is that every step which can be undone can be filled in to a flow. The step $x\mapsto-x$ on the line breaks it, and it breaks at one place: on the way from $1$ to $-1$ the point has to pass $0$, and at $0$ it would have to stay. In the plane the same step is half a turn. Show both side by side. This is the picture of the page. The proof on the three kinds of orbits has one idea, that the times of return form a group, and one fact from elsewhere, nt.approx.line-subgroups: a subgroup of the line consists of the multiples of one number or is dense. Its short proof may be folded in. The opening is part (a) of x.top.orbits.two-photographs. Keep the parts (b) and (c) for the end. Doubling is no moment of a flow because it joins points. The page may close the inquiry with this, and with the table: tail, cycle and never coming back on the one side, and rest, circle and line on the other.

## Orbits

Points, circles and intervals.

<a id="fixed"></a>

### What happens near a point that stays put?

Take a step that is continuously differentiable near the point. If its derivative there is invertible and has no eigenvalue of absolute value one, the linear part tells how many directions come in, how many go out, and what the motion looks like near the point up to a continuous change of names. If all eigenvalues are smaller than one in absolute value, everything near comes in at a geometric rate. If one is larger, some points as near as you like go away. If none is larger but one lies on the unit circle, the derivative alone need not decide. There one has to look at the next term, or find a height that cannot rise. For a differential equation the real parts of the eigenvalues, compared with zero, take the place of the absolute values, compared with one.

*What belongs here.* A reading belongs if it asks what a map or a flow does near one resting point or one cycle. That a resting point exists has inquiries of its own, on contractions and in topology. What happens when the map itself is changed belongs to families, for example to maps of an interval. Whole regions of saddles belong to hyperbolic dynamics.

1. **Which number tells whether a resting point pulls its neighbours in or pushes them away?** 2 atoms.
   - *Answer:* The derivative at the point. If it is smaller than one in absolute value, near points come in, each step multiplying the distance by about this absolute value. If it is larger, they are pushed away at first. If it is one, more has to be known. A whole cycle has one such number too, the product of the derivatives along it.
   - *Opening:* Set a calculator to radians, type any number and press the cosine key again and again. After some fifty presses the display stands still at $0.7390851$. Now press cosine and double, again and again. Here too there is a number that stays put, near $1.0299$. Start with $1.03$ and watch: $1.0300$, $1.0296$, $1.0303$, $1.0292$, $1.0310$, and a dozen rounds later the display is far away. What is the difference between the two resting points?
   - *Afterwards the reader can* decide from the derivative whether a fixed point of a function attracts or repels, if its absolute value is not one, and prove it
   - *Afterwards the reader can* tell how many steps one more correct digit costs if the absolute value of the derivative lies strictly between zero and one
   - *Afterwards the reader can* compute the multiplier of a cycle and explain why every point of the cycle gives the same number
   - *Afterwards the reader can* give functions with the derivative one that attract, that repel, and that do one on each side
   - *Needs* [When does a repeated step come back to where it began?](#first-orbits): Orbits, fixed points and cycles.
   - *Needs* [Where does an orbit go if it never repeats?](#first-orbits): If an orbit of a continuous map converges, its limit is a fixed point.
   - *Needs* [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first): The derivative, the chain rule and the mean value theorem.
   - *Needs* [Why is no value skipped?](analysis.md#continuity): The intermediate value theorem, for the fixed point of the cosine.
   - *Needs* [What is missing between the fractions?](analysis.md#line-gaps): A bounded monotone sequence converges.
   - *Helped by* [When does repeating a step lead to a solution?](analysis.md#contraction): There a contraction is shown to have a fixed point. Here the point is given, and one asks only what is near it.
   - *Leads to* [How slowly does an orbit arrive when the derivative is one?](#fixed): With the derivative one the function $x-x^3$ still attracts. How fast?
   - *Leads to* [If everything near a point ends up there, does it stay near on the way?](#fixed): Here the points that come in never go far on the way. Must that be so?
   - *Leads to* [How does Newton's method find a root?](analysis.md#contraction): Newton's method is made so that the multiplier at a root with $f'\ne0$ is $0$. If $f$ has a continuous second derivative, the error is even squared up to a factor, and the number of correct digits about doubles.
   - *Leads to* [What does period three imply?](#interval): When a multiplier passes through $-1$, a cycle of length two can branch off. What other cycles does an interval map have?
   - *For the writer:* The wrong turn is that a resting point which exists will also be found by repeating the step. The doubled cosine breaks it. Its multiplier at $1.0299$ is about $-1.71$. Draw the cobweb for both. The heart is that the quotient $\frac{f(x)-p}{x-p}$ is nearly $f'(p)$, and nothing else is used, not even continuity elsewhere. For cycles let the reader first compute the derivative of $f^2$ at both points of a cycle with two points and see that the two numbers are equal. The logistic maps of top.dynamics.eg-first-doubling give the numbers. Close with x.top.fixed.cosine-key.
2. **How slowly does an orbit arrive when the derivative is one?** 1 atoms.
   - *Answer:* If the step takes from a small $x>0$ about $cx^{q+1}$ with $c,q>0$, then like a negative power of the time. Every orbit that tends to $0$ from the right satisfies $n^{1/q}x_n\to(qc)^{-1/q}$, whatever its start was. One more digit then costs a fixed factor in the number of steps and not a fixed number of them.
   - *Opening:* Stay in radians and press the sine key instead. From $0.5$, after three hundred presses, the display is still at $0.098$. Begin with $0.5$, with $1.5$ or with $3$: after a thousand presses you see $0.0544$, $0.0546$ and $0.0511$, and after a hundred thousand presses $0.005477$, $0.005477$ and $0.005473$. Where did the start go, and why do a hundred times as many presses make the number only ten times smaller?
   - *Afterwards the reader can* find how fast an orbit tends to zero from the first term that the step loses
   - *Afterwards the reader can* explain in which sense the start is forgotten
   - *Afterwards the reader can* estimate how many steps are needed for a given accuracy
   - *Needs* [Which number tells whether a resting point pulls its neighbours in or pushes them away?](#fixed): The multiplier, and that the number one decides nothing.
   - *Needs* [How well does a polynomial follow a function?](analysis.md#derivative-first): The first terms of a function near a point.
   - *Needs* [What does a power series do at its border?](analysis.md#series): The theorem of Stolz and Cesàro. If the increases of a sequence tend to a number, so does the sequence divided by $n$.
   - *Leads to* [What can one still see of a motion if the points may be renamed at will, but continuously?](#fixed): Halving is fast and the sine is slow. Are they still the same motion under other names?
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): The proof watches $x^{-q}$ because this is what grows evenly under the law $x'=-cx^{q+1}$. For the linear law $x'=-cx$ it is the logarithm that changes evenly.
   - *For the writer:* The wrong turn is that a convergent process gains its digits at a steady rate. Let the reader guess from a table of $n$ and $x_n$ that $nx_n^2$ settles near $3$. The proof rests on one idea, the change of units $u=x^{-q}$: each step adds nearly the same amount to $u$, and by the theorem of Stolz and Cesàro a sequence whose increases tend to a number grows like this number times $n$. Tell where the idea comes from, namely from the differential equation. Do $x-x^2$ by hand first, where $u=\frac1x$ and $nx_n\to1$. Say that the theorem is about one side of the point, and that the start is forgotten only in the limit of $n^{1/q}x_n$. For the fixed bound $\frac1{1000}$ a start very near a multiple of $\pi$ needs far fewer presses. Close with x.top.fixed.sine-key.
3. **If everything near a point ends up there, does it stay near on the way?** 2 atoms.
   - *Answer:* On a circle it need not. All points can move round in one direction to the only resting point, and those that start just past it have to go all the way round. On the line, for a continuous step, it does. The way back would lead past another resting point, and by the intermediate value theorem some near point would be caught there.
   - *Opening:* Measure the place on a round track by $x$ from $0$ to $1$, where $0$ and $1$ are the same gate. In each step a runner goes from $x$ to $x+\frac12x(1-x)$. Start one runner at $0.99$ and another at $0.01$, both one hundredth of the track away from the gate. Where are they after five steps, and after twenty?
   - *Afterwards the reader can* keep apart that near points stay near and that near points arrive in the end
   - *Afterwards the reader can* prove that on the line, for a continuous map, the second implies the first
   - *Afterwards the reader can* say what a common time of arrival has to do with it
   - *Needs* [Which number tells whether a resting point pulls its neighbours in or pushes them away?](#fixed): The words stable, attracting and repelling, and maps with the multiplier one.
   - *Needs* [Why is no value skipped?](analysis.md#continuity): The intermediate value theorem.
   - *Needs* [What does a closed interval give?](analysis.md#continuity): A continuous function on a closed bounded interval has a least value.
   - *Needs* [Where does an orbit go if it never repeats?](#first-orbits): If an orbit of a continuous map converges, its limit is a fixed point.
   - *Needs* [What does compactness mean for a distance?](topology.md#compact): A compact metric space, in which a cover by open sets has a finite part that covers.
   - *Leads to* [What do the eigenvalues promise for a map?](#fixed): In the plane one number is not enough. What takes its place?
   - *Leads to* [Has a map of the circle one angle, although each point moves by a different amount?](#circle): The step on the track is a homeomorphism of the circle with a fixed point. What if a homeomorphism of the circle has none?
   - *For the writer:* The wrong turn is to define a stable point as one to which the near points tend. The track breaks it. The runner from $0.01$ is at $0.073$ after five steps, far away in between, and beyond $0.99$ after twenty. The map of the opening has a corner at the gate. The witness top.fixed.false-attracts has a smooth map, $x\mapsto x+\frac1{10}(1-\cos2\pi x)$. Draw its graph above the diagonal of the unit square, which it touches only in the corners. The theorem on the line surprises, because nothing is asked of the map but continuity, and it may jump over $p$ in every step. The proof has two halves. First no near point is moved outwards on its own side, because the orbit would have to come back: $f(x)<x$ to the right of $p$ and $f(x)>x$ to the left. It may still land farther away on the other side, as for $x\mapsto-2x$ on the right and $x\mapsto-\frac x4$ on the left. Then an interval is built that the map does not leave, with the square $f\circ f$ controlling what lies on the other side. Draw the second half. The example in the plane, ana.plane-flows.false-attracting, has the same picture with a circle in it that attracts from both sides. Close with x.top.fixed.every-second-step.
4. **What do the eigenvalues promise for a map?** 2 atoms.
   - *Answer:* If all eigenvalues of the derivative at a fixed point have an absolute value less than one, every near point comes in at a geometric rate, though perhaps not from the first step on. One eigenvalue outside the unit circle is enough to send some points away that start as near as you like.
   - *Opening:* Repeat the step $(x,y)\mapsto(\frac x2+100y,\frac y2)$. From $(0,1)$ it leads to $(100,\frac12)$, then to $(100,\frac14)$, then to $(75,\frac18)$. Both eigenvalues are $\frac12$, so in the end everything dies out. Now add a small term and repeat $(x,y)\mapsto(\frac x2+100y,\frac y2+x^2)$. From $(0,1)$ the third step is already beyond a million. From $(0,0.00001)$ the orbit dies out. What do the eigenvalues still promise?
   - *Afterwards the reader can* decide from the eigenvalues whether a fixed point of a map is stable, and say when they do not decide
   - *Afterwards the reader can* choose a norm in which a linear map with small eigenvalues shrinks every vector
   - *Afterwards the reader can* prove that one eigenvalue outside the unit circle spoils stability
   - *Afterwards the reader can* multiply the derivatives along a cycle before asking for eigenvalues
   - *Needs* [Which number tells whether a resting point pulls its neighbours in or pushes them away?](#fixed): The case of one variable.
   - *Needs* [If everything near a point ends up there, does it stay near on the way?](#fixed): What it means to hold and to attract.
   - *Needs* [What takes the place of the slope?](analysis.md#best-linear): The derivative as a linear map, and the chain rule.
   - *Needs* [What do the powers of a matrix do in the long run?](linear.md#exponential): The powers of a matrix tend to zero exactly if all eigenvalues have an absolute value less than one.
   - *Needs* [Why does an operator satisfy its own polynomial?](linear.md#annihilate): The theorem of Cayley and Hamilton.
   - *Needs* [How do the factors of a polynomial split a space?](linear.md#canonical): Two polynomials without a common factor split the space on which their product vanishes.
   - *Needs* [When does a distance come from a length?](analysis.md#nearness): Norms. In a space of finite dimension any two bound each other.
   - *Leads to* [How does a differential equation show at a resting point whether the motion dies out?](#fixed): For a differential equation there are no steps. What do the eigenvalues say then?
   - *Leads to* [How does one see that a motion dies out without solving it?](#fixed): If no eigenvalue lies outside the unit circle but one lies on it, the derivative alone need not decide. Is there another way to see that a motion dies out?
   - *Leads to* [Which points still come in when one direction pulls and another pushes?](#fixed): One eigenvalue outside spoils stability, but perhaps some points still come in. Which?
   - *Leads to* [When does a chain settle?](linear.md#positive-matrices): The matrix of a chance process has the eigenvalue one. If all others are smaller in absolute value, the chain settles, and they decide how fast.
   - *For the writer:* The wrong turn is that small eigenvalues shrink every vector in every step. The first step of the opening breaks it. After it the lengths decrease, at first hardly at all. Then the idea: choose the norm that fits the map. It adds up the lengths of the whole future under the map divided by $s$, and one step takes away the first term. The second theorem has one picture, the double cone around the directions that grow: a point in it stays in it and moves outwards, as long as it is near. The refuted claim on cycles is the place where matrices do not commute: on the line the product decides as well, but there small factors make a small product. Close with x.top.fixed.last-years-food.
5. **How does a differential equation show at a resting point whether the motion dies out?** 4 atoms.
   - *Answer:* If the law is continuously differentiable, look at the real parts of the eigenvalues of its derivative there. If all are negative, every near solution comes in at an exponential rate, and if one is positive, the point is not stable. The reason is that the map after one unit of time has at the point a derivative with the eigenvalues $e^\mu$, and $|e^\mu|<1$ says that the real part of $\mu$ is negative.
   - *Opening:* A pendulum with friction obeys the law $\theta''=-\sin\theta-\frac12\theta'$. Let it hang and push it a little: the swings die out. Stand it upright and push it a little: it falls. The same law holds in both places, and it says nothing of dying out or of falling. Where can one read it off, without solving the equation?
   - *Afterwards the reader can* decide whether a resting point of a flow is stable or attracting by looking at the map after one fixed time, and prove that this is enough
   - *Afterwards the reader can* decide the stability of an equilibrium from the eigenvalues, and say when they do not decide
   - *Afterwards the reader can* tell a saddle, a node, a focus and a centre of a linear law in the plane from the trace and the determinant
   - *Needs* [What do the eigenvalues promise for a map?](#fixed): The theorem for maps.
   - *Needs* [What changes when time does not come in steps?](#first-orbits): A flow, and the step that belongs to a fixed time.
   - *Needs* [How is a linear law of change solved?](linear.md#exponential): The exponential of a matrix solves the linear law.
   - *Needs* [Which triangles can be reached?](linear.md#invariant): Over the complex numbers a matrix has a triangular form.
   - *Needs* [When does a law of change fix the future?](analysis.md#contraction): A law with a continuous derivative has exactly one solution for each start.
   - *Leads to* [How does one see that a motion dies out without solving it?](#fixed): Without friction the real parts at the hanging pendulum are zero, and the eigenvalues do not decide. The energy does.
   - *Leads to* [What can be reached and what can be seen?](analysis.md#control): Can one choose a force so that all eigenvalues get negative real parts?
   - *Leads to* [Where does a bounded solution end up?](#plane-flow): Where does a solution in the plane go if it does not come to rest?
   - *For the writer:* The wrong turn is that eigenvalues smaller than one in absolute value are what counts here too. The law $x'=\frac x2$ breaks it. For the opening write the law as $x'=y$, $y'=-\sin x-\frac12y$. Below, the matrix has the trace $-\frac12$ and the determinant $1$, and above, the trace $-\frac12$ and the determinant $-1$. The idea of the page is to look once a second. Do top.fixed.flow-by-steps in full. The proof of top.fixed.equilibrium takes one fact from elsewhere, geo.mechanics.flow-derivative: the solutions depend differentiably on the start, and the derivative solves a linear equation. Quote it. Quote ana.ode.linearise as well, whose proof in the library goes by a quadratic form. The outlined reading exponential/what-powers-matrix-long-run lists it too, and it may prove it. The portraits of ana.plane-flows.linear are one figure, with the trace and the determinant as axes. Their proof is folded in or left out. ana.plane-flows.instability proves the case of the plane by hand and can be linked. Close with x.top.fixed.more-friction.
6. **How does one see that a motion dies out without solving it?** 2 atoms.
   - *Answer:* For a continuous step one finds a continuous height on a compact neighbourhood of the resting point whose only lowest point is this point, and which no step raises. Then the point holds what is near. If every step from another point lowers it, the point also attracts. This can work where the eigenvalues are silent, and no orbit has to be computed.
   - *Opening:* Repeat the step $(x,y)\mapsto(-y+ys,\ x-xs)$ with $s=x^2+y^2$, and then the same step with the two signs before $s$ exchanged. At the origin both have the same derivative, a quarter turn. Start each at $(0.1,0)$. Does the point tend to the origin, and what would you watch to be sure without computing every step?
   - *Afterwards the reader can* prove stability by a height, for maps and for differential equations
   - *Afterwards the reader can* say where the proof uses compactness and that a step is continuous
   - *Afterwards the reader can* find out where the orbits end when the height sometimes stands still
   - *Needs* [What do the eigenvalues promise for a map?](#fixed): What the eigenvalues decide, and what they leave open.
   - *Needs* [How can one know the end without following the way?](#first-orbits): A quantity that never grows along the orbits finds the limit set.
   - *Needs* [Where does an orbit go if it never repeats?](#first-orbits): The limit set of an orbit in a compact space, and that a finite one is a cycle.
   - *Needs* [What does compactness mean for a distance?](topology.md#compact): In a compact metric space every sequence has a convergent subsequence.
   - *Needs* [What are the images of an interval?](topology.md#connected): A continuous function on a compact set that is not empty has a least value.
   - *Needs* [When does a law of change fix the future?](analysis.md#contraction): For the case of a differential equation, that solutions exist and are determined by their start.
   - *Leads to* [Why does a symmetry conserve something?](physics.md#conserved): Sometimes a height does not fall at all, but is kept for ever. Where do such quantities come from?
   - *For the writer:* The wrong turn is that a height which never rises must bring the point to rest. The quarter turn with a constant distance breaks it, and so does the closing problem, where whole axes consist of cycles. In the opening the square of the distance is multiplied by $(1-s)^2$ or by $(1+s)^2$. Picture: a bowl, with the water line drawn at a height below the lowest point of its rim. For a map there is one trap that a flow does not have. A single step could jump over the rim, and continuity at the resting point forbids it. For the opening let the reader try the eigenvalues first and find $i$ and $-i$ for both maps. Lyapunov's theorem for differential equations is from 1892. The proof for differential equations is the same, with the derivative of the height along a solution in place of its change in one step, so quote ana.plane-flows.lyapunov. The energy of the pendulum with friction never rises, but it stands still at the turning points, so only part (a) applies to it. Do not give a method for finding heights, because no general one is known. Close with x.top.fixed.two-that-swap.
7. **What can one still see of a motion if the points may be renamed at will, but continuously?** 2 atoms.
   - *Answer:* Near a resting point on the line, if the step is continuous and strictly increasing and moves every other near point, hardly more than on which side a point is and whether it comes in or goes out. Any two continuous, strictly increasing functions, from $[0,a]$ into itself and from $[0,b]$ into itself, that keep $0$ and move every other point nearer to it are the same up to such a change of names. If the change of names has an invertible derivative at the resting point, the eigenvalues can be read off again.
   - *Opening:* Halve a number again and again, and it falls to zero like $2^{-n}$. Press the sine key again and again, and it falls like $\sqrt{3/n}$. After a hundred steps from $1$ the first is below $10^{-30}$, and the second is still about $0.17$. Can the two be one and the same motion, with the points only named differently?
   - *Afterwards the reader can* build a conjugacy by prescribing it on one step and carrying it on
   - *Afterwards the reader can* sort the maps that multiply by a number up to continuous changes of names
   - *Afterwards the reader can* explain why a change of names with an invertible derivative keeps the eigenvalues
   - *Needs* [When do two motions differ only in the names of the points?](#first-orbits): What it means that two systems are conjugate.
   - *Needs* [How slowly does an orbit arrive when the derivative is one?](#fixed): How the orbits of the sine arrive.
   - *Needs* [What is missing between the fractions?](analysis.md#line-gaps): A bounded monotone sequence converges.
   - *Needs* [What takes the place of the slope?](analysis.md#best-linear): The derivative as a linear map, and the chain rule.
   - *Leads to* [When is a map, up to new names for the points, the same as its linear part?](#fixed): The sine is not the same as its own linear part $x\mapsto x$, which moves nothing. When is a map the same as its linear part?
   - *Leads to* [How smooth must a map be to be a rotation in disguise?](#circle): On the circle one asks in the same way when a map is a rotation under other names.
   - *For the writer:* The wrong turn is that a continuous change of names keeps speeds. The opening breaks it. Let the reader build the conjugacy: choose any increasing bijection from $[\sin1,1]$ to $[\frac12,1]$, and the rest is forced. Draw the two staircases side by side. Then the seven kinds of multiplication show what a homeomorphism can see. Say why the conjugacy of the opening cannot have an invertible derivative at $0$: the multipliers are $\frac12$ and $1$. Close with x.top.fixed.seven-kinds.
8. **When is a map, up to new names for the points, the same as its linear part?** 3 atoms.
   - *Answer:* Near a fixed point, if the map is continuously differentiable there, its derivative at the point is invertible and no eigenvalue lies on the unit circle. Then there is a continuous change of names that turns the map into its linear part. A change of names that is continuously differentiable near the point, with an invertible derivative there, need not exist, even for a polynomial map.
   - *Opening:* Take $F(x,y)=(2x,4y+x^2)$ and its linear part $A(x,y)=(2x,4y)$. Can one get rid of the term $x^2$ by new coordinates? Try $v=y+cx^2$ and compute what one step does with $v$. Now do the same with $5y$ in place of $4y$.
   - *Afterwards the reader can* say what a hyperbolic matrix is and split the space into its two parts
   - *Afterwards the reader can* state the theorem of Hartman and Grobman with its hypotheses, and give a map that shows why no eigenvalue may lie on the unit circle and one that shows why the derivative must be invertible
   - *Afterwards the reader can* follow the proof that a small change of a hyperbolic linear map changes only the names
   - *Afterwards the reader can* find a term that no twice differentiable change of coordinates removes
   - *Needs* [What can one still see of a motion if the points may be renamed at will, but continuously?](#fixed): How a change of names is carried on, and what it keeps.
   - *Needs* [What do the eigenvalues promise for a map?](#fixed): Norms that fit a linear map, and the splitting of the space by the eigenvalues.
   - *Needs* [When does repeating a step lead to a solution?](analysis.md#contraction): A contraction of a complete space has exactly one fixed point.
   - *Needs* [What takes the place of the slope?](analysis.md#best-linear): The derivative as a linear map.
   - *Needs* [How far apart can two maps with the same derivative be?](analysis.md#best-linear): A map moves no farther along a segment than its derivative allows.
   - *Leads to* [Which points still come in when one direction pulls and another pushes?](#fixed): The change of names carries the stable space to a set of points that come in. Is this set a smooth curve?
   - *Leads to* [Can new coordinates turn a map exactly into multiplication by one number?](#fixed): What if the map has a complex derivative? Then the change of names can be much better than continuous.
   - *Leads to* [Why does chaos survive small changes?](#hyperbolic-dyn): The global theorem says that small changes of a hyperbolic linear map do not matter. The same is proved there for hyperbolic maps of a torus, if the change is small together with its derivative.
   - *For the writer:* The wrong turn is that one more term can always be calculated away. With $5y$ one finds $c=1$, and with $4y$ there is no $c$, because $4=2^2$. Yet the theorem says that a continuous change of names exists. In the closing problem the reader checks one with a logarithm. The splitting is the one of fixed/what-eigenvalues-promise with nothing on the unit circle. Say this and do not prove it again. In the proof of the global theorem the conjugacy is the fixed point of a contraction, and it is found with the two parts of the space treated in opposite directions of time. That is the one proof to do in full. An example for each of the two hypotheses on the derivative: for an eigenvalue on the circle $x-x^3$, whose linear part moves nothing, and for a derivative that is not invertible $x^2$. Say that everything is local. The example of top.hyperbolic-dynamics.false-smooth needs dimension three. What it reports about dimensions one and two is quoted there and not proved. Close with x.top.fixed.in-step.
9. **Which points still come in when one direction pulls and another pushes?** 1 atoms.
   - *Answer:* Near such a point, a saddle, those whose whole orbit stays near. If the map is continuously differentiable with a hyperbolic derivative, they form a smooth piece of a surface that touches the directions in which the linear part shrinks and has the same dimension. All other points near it leave the neighbourhood at some time.
   - *Opening:* Repeat the step $(x,y)\mapsto(\frac x2,2y+x^2)$. Its linear part halves $x$ and doubles $y$, so one expects the points with $y=0$ to come in to $(0,0)$ and all others to be thrown out. Start at $(1,0)$: you get $(\frac12,1)$, then $(\frac14,\frac94)$, and you are thrown out. Is there any point with $x=1$ that comes in?
   - *Afterwards the reader can* find the curve of the points that come in for a simple map
   - *Afterwards the reader can* say what the theorem on the stable manifold claims, and for which points
   - *Afterwards the reader can* find an orbit by a fixed point theorem, with the future as the unknown
   - *Needs* [When is a map, up to new names for the points, the same as its linear part?](#fixed): Hyperbolic matrices, their two spaces and the norms that fit them.
   - *Needs* [When does repeating a step lead to a solution?](analysis.md#contraction): A contraction of a complete space has exactly one fixed point.
   - *Needs* [What takes the place of the slope?](analysis.md#best-linear): The derivative as a linear map.
   - *Leads to* [What does a horseshoe contain?](#hyperbolic-dyn): The points that come in and the points that go out can meet again far from the saddle. What follows?
   - *Leads to* [What does an invertible derivative give?](analysis.md#implicit): The smoothness of the curve comes from the implicit function theorem, used for whole sequences. What does an invertible derivative give in general?
   - *For the writer:* The wrong turn is that the stable set is the line of the eigenvector. The opening breaks it. Let the reader start at $(1,-1)$ too, be thrown down, and look in between. Then let the reader guess that the points form a curve $y=cx^2$, and leave $c$ to the closing problem. The proof by Perron asks not for a point but for a whole orbit: the part that shrinks is computed forwards from the start, and the part that grows is computed backwards from the future. Do parts (a) and (b) in full. Part (c), that the graph is smooth, uses the implicit function theorem in a space of sequences. Quote it. Say that a point which leaves the small ball may come back later and tend to the saddle. It is not in the local set. Close with x.top.fixed.find-the-curve. Its part (d) is not a saddle. It looks back to the term that keeps step on the page before.
10. **Can new coordinates turn a map exactly into multiplication by one number?** 2 atoms.
   - *Answer:* Near a fixed point of a map with a complex derivative, yes, if the multiplier is neither zero nor of absolute value one. Near the point there is exactly one holomorphic coordinate with the value zero and the derivative one there in which the map is a multiplication, and it is a limit that one can write down. If the multiplier is zero and the map is not constant near the point, there is a coordinate in which the map is a pure power.
   - *Opening:* Begin with $t=0$ and repeat $t\mapsto\sqrt{\frac{1+t}2}$. The numbers tend to $1$. Multiply their distances from $1$ by $2$, $8$, $32$, $128$, $512$ in turn. You get $2$, $2.343$, $2.436$, $2.459$, $2.465$. The products settle near $2.4674$, and this is $\frac{\pi^2}4$. Why does the factor four fit so exactly, and where does a circle come from in this calculation?
   - *Afterwards the reader can* find the coordinate in which a holomorphic map is a multiplication, as a limit and in simple cases by a formula
   - *Afterwards the reader can* prove that there is only one
   - *Afterwards the reader can* give a map with the multiplier one for which there is no such coordinate
   - *Needs* [What can one still see of a motion if the points may be renamed at will, but continuously?](#fixed): Changes of coordinates, and that those with an invertible derivative keep the multiplier.
   - *Needs* [What does complex differentiability say about directions?](analysis.md#holomorphic): What a complex derivative is.
   - *Needs* [What does a circle know about its inside?](analysis.md#holomorphic): A holomorphic function is a power series, and a uniform limit of holomorphic functions is holomorphic.
   - *Leads to* [How smooth must a map be to be a rotation in disguise?](#circle): On the unit circle the coordinate can fail to exist. For homeomorphisms of the circle there is a similar question, when such a map is a rotation in other coordinates.
   - *Leads to* [What is the Julia set?](#complex-dyn): The coordinates live near one point. What does the map do with the rest of the plane?
   - *For the writer:* The wrong turn is that the coordinate must be guessed. For $0<|\lambda|<1$ it is the limit of $\lambda^{-n}f^n$. For $|\lambda|>1$ one uses the same limit for the local inverse $g$, which is $\lambda^ng^n$. The opening is this second case, with $f(t)=2t^2-1$, the fixed point $1$, $\lambda=4$ and $g(t)=\sqrt{\frac{1+t}2}$. There the coordinate with derivative one is $-\frac12(\arccos t)^2$, because the map doubles an angle and so multiplies its square by four. The factor $2$ in the opening and the change of sign turn it into $(\arccos t)^2$, and $\arccos0=\frac\pi2$. Ask the reader to find this before the theorem. For the convergence with $|\lambda|<1$ choose $s$ with $|\lambda|<s<1$ and $s^2<|\lambda|$. This is where the quadratic error is used. Facts to name: a holomorphic function with a derivative that is not zero is injective near the point (ana.contract.inverse-function), and then its inverse is holomorphic (ana.conformal.injective). A function with a zero of order $m$ at $a$ is $(z-a)^mg(z)$ with a holomorphic $g$ and $g(a)\ne0$ (ana.complex.local-form). For $\lambda=1$ the map $z+z^2$ has no such coordinate. For an irrational angle it can fail to exist if fractions approximate the angle too well (Cremer), and it exists if they approximate it badly (Siegel). The library has neither theorem yet. Close with x.top.fixed.guess-the-coordinate, whose last part returns to the map $2t^2-1$, now at its fixed point $\infty$, where the multiplier is $0$ and Böttcher's theorem applies.

<a id="circle"></a>

### When is a map of the circle a rotation in disguise?

An orientation-preserving homeomorphism of the circle has one average speed, its rotation number. If this number is irrational, the points of every orbit lie on the circle in the same order as those of the rotation by this number, and a continuous map that may join points turns the one into the other. It joins none if the map has two continuous derivatives with the first one positive, or if one orbit is dense. A single continuous derivative is not enough. If the number is rational, some points close up, and the map is a rotation in disguise only if all points do.

*What belongs here.* A reading belongs if it compares a continuous map of the circle with a rotation, or with multiplication by a whole number. How evenly the multiples of a number are spread belongs to number theory, averages along orbits belong to ergodic theory, and the disturbance of rotations in more dimensions belongs to small divisors.

1. **What does an orbit look like that never closes and never spreads out?** 2 atoms.
   - *Answer:* Every step of a rotation keeps all distances. For an irrational angle the orbit still comes near every place, and it does so in an orderly way: at each moment the points visited divide the circle into arcs of at most three lengths.
   - *Opening:* Mark a point on a circle of circumference $1$, go forward by $0.382$, mark again, and go on until there are eight marks. Measure the gaps between neighbouring marks. You find only two lengths, $0.146$ and $0.090$. Take one mark more. How many lengths do you expect now, and how many after a hundred marks with another step?
   - *Afterwards the reader can* prove that the marks of a rotation leave gaps of at most three lengths
   - *Afterwards the reader can* predict which gap the next mark will cut
   - *Afterwards the reader can* say why an irrational rotation has a dense orbit and still no unpredictable one
   - *Needs* [Do they come near every place?](numbers.md#spread): The multiples of an irrational number come near every point of the circle, and they are evenly spread.
   - *Needs* [Can one orbit come near every place?](#first-orbits): What it means that one orbit comes near every place.
   - *Needs* [Can one predict a motion whose rule one knows exactly?](#first-orbits): What it means that a small error grows.
   - *Leads to* [Has a map of the circle one angle, although each point moves by a different amount?](#circle): Now bend the rotation a little, so that the steps are no longer equal. Is there still one angle?
   - *Leads to* [Which averages along an orbit converge?](#ergodic): The share of the time that an orbit spends in an arc is the length of the arc. For which maps does something like this hold?
   - *Leads to* [What does a continued fraction give?](numbers.md#continued): The moments at which only two lengths occur are ruled by the continued fraction of the angle.
   - *For the writer:* The wrong turn is that an orbit which never closes makes the gaps more and more irregular. The step of the opening is $0.381966\ldots$, that is $\frac{3-\sqrt5}2$. Draw the circle after $5$, $8$, $9$ and $13$ marks. The proof has one idea: the rotation carries a gap to a gap, unless a new or a lost mark interferes, and this happens in at most three places. That the largest of three lengths is the sum of the others falls out when one also runs the rotation backwards. Kronecker's theorem is quoted from spread/they-come-near-every-place, which lists the theorem of the three gaps as well. The page that is written second refers to the first. Close with x.nt.approx.leading-digits.
2. **Has a map of the circle one angle, although each point moves by a different amount?** 3 atoms.
   - *Answer:* Yes, if it is a homeomorphism that keeps the orientation. In the long run all points move forward at the same average speed, because no point can overtake another. The speed is rational exactly if some orbit closes, and it changes continuously with the map. A continuous change of names cannot hide it, except for a reflection, which changes its sign.
   - *Opening:* Somebody has repeated an unknown map of the circle five times, begun at $0$, and counted the turns: $0.41$, $0.77$, $1.18$, $1.62$, $2.02$. The steps have the lengths $0.41$, $0.36$, $0.41$, $0.44$, $0.40$. Another point would give other steps. What can you say about the average step of that other point after a million repetitions?
   - *Afterwards the reader can* define the rotation number by a lift and prove that it exists and does not depend on the point
   - *Afterwards the reader can* bound the rotation number from a few points of one orbit
   - *Afterwards the reader can* prove that it is rational exactly if there is a periodic point
   - *Afterwards the reader can* show that two rotations are the same up to names only if their angles are equal or opposite
   - *Needs* [When do two motions differ only in the names of the points?](#first-orbits): What it means that two systems are conjugate.
   - *Needs* [Why is no value skipped?](analysis.md#continuity): The intermediate value theorem.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness): Cauchy sequences of real numbers converge.
   - *Needs* [What can be lifted?](topology.md#coverings): A path on the circle lifts to the line.
   - *Needs* [What does an orbit look like that never closes and never spreads out?](#circle): The orbits of a rotation.
   - *Leads to* [How much of a map of the circle does its rotation number remember?](#circle): The rotation number is one number. How much of the map does it remember?
   - *Leads to* [Why does a rhythm lock?](#circle): The rotation number depends continuously on the map. How does it move if one turns a knob?
   - *For the writer:* The wrong turn is to look for the angle in the derivative or in the length of one step. The heart is $F^n(x)\le F^n(y)\le F^n(x)+1$ for $x\le y\le x+1$: on the line the points keep their places in the queue. Introduce the lift with the opening, where turns are counted. In the first step of the proof the sequence $a_n=F^n(0)$ satisfies $|a_{n+m}-a_n-a_m|\le1$, and this alone gives the limit. Of top.circle-maps.continuity do part (a) in full. It is the tool for everything later. Parts (b) to (e) can be quoted with their short proofs folded in. Compare with x.top.fixed.seven-kinds, where on the line the factor could be hidden. Close with x.top.circle.five-steps, which has the numbers of the opening. x.top.circle-maps.product is a good second problem: two maps of rotation number zero whose composite has a positive one.
3. **How much of a map of the circle does its rotation number remember?** 2 atoms.
   - *Answer:* If the number is irrational, the order of every orbit. The points can then be renamed by the places that the rotation gives them, and this renaming respects the steps, though it may join points. If the number is rational, it can remember very little, and no renaming of this kind need exist.
   - *Opening:* Run an unknown homeomorphism of the circle that keeps the orientation and has the rotation number $\sqrt2-1$. Mark the points $x$, $f(x)$, $f^2(x)$, up to $f^{10}(x)$. You do not know the map, and you do not know a single distance. Can you still say in which order the eleven marks lie on the circle?
   - *Afterwards the reader can* put the points of an orbit in order from the rotation number alone
   - *Afterwards the reader can* build the renaming from one orbit and prove that it is continuous
   - *Afterwards the reader can* decide from a dense orbit whether the renaming joins points
   - *Afterwards the reader can* turn a map of which a power is the identity into a rotation by an average
   - *Needs* [Has a map of the circle one angle, although each point moves by a different amount?](#circle): Lifts, the rotation number, and how it is compared with a fraction.
   - *Needs* [Do they come near every place?](numbers.md#spread): The numbers $n\alpha+m$ are dense if $\alpha$ is irrational.
   - *Needs* [When do two motions differ only in the names of the points?](#first-orbits): Factors and conjugacies.
   - *Needs* [If everything near a point ends up there, does it stay near on the way?](#fixed): The map of the circle on which all points run to one gate.
   - *Leads to* [How smooth must a map be to be a rotation in disguise?](#circle): When does the renaming join no points?
   - *Leads to* [How few words can a sequence have if it never becomes periodic?](#symbols): Write down on which side of a mark an orbit of a rotation is at each moment. Which sequences of two letters arise?
   - *For the writer:* The wrong turn is that the same rotation number makes two maps the same. For a rational number the map with one gate breaks it, and for an irrational one the next page does. The order for the opening is the one of the numbers $n(\sqrt2-1)$ modulo $1$. The proof of the theorem of Poincaré has one idea: name the point $F^n(0)+m$ by $n\alpha+m$. The names are increasing and dense, so all other points get their names by squeezing. Draw both lines, one above the other. For a map with a finite order the names come from an average instead. There is no single argument for both, so do not promise one. Part (c) of the theorem tells what is left open. Close with x.top.circle.two-sets-of-names, where for a finite order the names are not unique.
4. **How smooth must a map be to be a rotation in disguise?** 4 atoms.
   - *Answer:* Two continuous derivatives, with the first one positive, are enough if no orbit closes, and one continuous derivative is not. If the map were no rotation in disguise, there would be an arc whose images never meet. They would have to become short in both directions of time, and a derivative of bounded variation forbids this.
   - *Opening:* Cut the circle at the points of one orbit of an irrational rotation, and put a small arc into each cut, shorter and shorter, so that all together have a finite length. Let the new map carry each new arc onto the next one. No orbit of the new map closes. Is any of its orbits dense, and how smooth can you make the map?
   - *Afterwards the reader can* explain what an arc has to do whose images never meet
   - *Afterwards the reader can* prove Denjoy's theorem from the bound for the derivatives
   - *Afterwards the reader can* describe the counterexample with one derivative and say which hypothesis it misses
   - *Afterwards the reader can* determine all homeomorphisms that commute with a smooth map without periodic points
   - *Needs* [How much of a map of the circle does its rotation number remember?](#circle): The renaming, and that it joins points exactly if no orbit is dense.
   - *Needs* [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first): The chain rule and the mean value theorem.
   - *Needs* [Do they come near every place?](numbers.md#spread): There are times at which the rotation comes nearer to the start than ever before.
   - *Leads to* [Can new coordinates turn a map exactly into multiplication by one number?](#fixed): Near a fixed point of a complex map one asks for the same kind of coordinate. There a multiplier on the unit circle can make it impossible.
   - *For the writer:* The wrong turn is that smoothness cannot matter for a question about continuous names. The heart of the proof is a product of derivatives along $q$ steps forwards, compared with one along $q$ steps backwards, at a time $q$ of closest return. The arcs between the matched points do not overlap, so the differences of $\log F'$ add up to at most the variation $V$. Draw these arcs for $q=5$. Then two lines finish Denjoy's theorem, with the inequality between the two means. Of the counterexample show the construction of the opening and the condition that the quotient of neighbouring lengths tends to $1$. Leave the calculation folded in. The theorem gives continuous names only. Whether they are smooth is another question, and the answer depends on the angle. The library does not have this yet. Both the theorem and the counterexample are Denjoy's, from 1932. Close with x.top.circle.who-commutes.
5. **Why does a rhythm lock?** 1 atoms.
   - *Answer:* Because a cycle that attracts survives small changes. In the family $x+a+\frac b{2\pi}\sin2\pi x$ with $0<b\le1$ every rational rotation number belongs to a whole interval of values $a$, and every irrational one to a single value.
   - *Opening:* Two clocks that influence each other may tick at slightly different rates. Take the map $x\mapsto x+a+\frac b{2\pi}\sin2\pi x$ with $b=0.8$ and compute the average step after many repetitions. For $a=0.49$ it is $0.5$, for $a=0.50$ it is $0.5$, and for $a=0.51$ it is $0.5$ again. For $a=0.53$ it is about $0.519$. Why does it not move at first?
   - *Afterwards the reader can* show that a rational rotation number survives small changes if the graph of an iterate crosses the shifted diagonal
   - *Afterwards the reader can* prove that in this family each irrational rotation number belongs to one parameter only
   - *Afterwards the reader can* describe the graph of the rotation number as a function of $a$
   - *Needs* [Has a map of the circle one angle, although each point moves by a different amount?](#circle): The rotation number is continuous and monotone in the map, and how it is compared with a fraction.
   - *Needs* [Which number tells whether a resting point pulls its neighbours in or pushes them away?](#fixed): The multiplier of a cycle, and that a cycle with a small multiplier attracts.
   - *Needs* [Why is no value skipped?](analysis.md#continuity): The intermediate value theorem.
   - *Leads to* [How smooth must a map be to be a rotation in disguise?](#circle): At a parameter with an irrational rotation number and $b<1$ the map is a rotation in disguise.
   - *Leads to* [What does period three imply?](#interval): For maps of an interval a cycle of length three forces all other lengths. On a circle it does not.
   - *For the writer:* The wrong turn is that a continuous function which takes every rational value on a whole interval can take no other values. It takes all of them. Draw the staircase for $b=0.8$ and the tongues in the plane of $a$ and $b$. The first idea of the page is the crossing: if $F^q(x)-x-p$ changes its sign, it does so for all near parameters. The proof that no tongue is a single line needs one theorem from complex analysis, that two analytic functions which agree on a convergent sequence are equal. Name it (ana.complex.identity). Give the interval for the number $0$ by hand, part (e). For the lead on intervals use top.dynamics.false-circle, the rotation by a third. Do not claim how large the set of parameters with an irrational number is. Close with x.top.circle.locked-clock.
6. **What if the map winds the circle round itself twice?** *(tangent)* 1 atoms.
   - *Answer:* Then its model is doubling and no longer a rotation. Every continuous map of degree $d$ with $|d|\ge2$ has multiplication by $d$ as a factor, and for a given lift of the map there is only one renaming, by a function on the line that moves on by one with each turn. If the map stretches all distances on the line by a factor above one, the renaming joins no points.
   - *Opening:* Double each point of the circle and shake it a little: $x\mapsto2x+\frac1{10}\sin2\pi x$. For doubling exactly $2^n-1$ points are back after $n$ steps. How many are there now? Try $n=1$ and $n=2$ with a drawing.
   - *Afterwards the reader can* find the renaming as the limit of $\frac{F^n(x)}{d^n}$ and prove that it exists
   - *Afterwards the reader can* say why expansion makes the renaming a homeomorphism, and give a map of degree two that is not doubling in disguise
   - *Afterwards the reader can* count the points that are back after $n$ steps
   - *Needs* [Has a map of the circle one angle, although each point moves by a different amount?](#circle): Lifts of maps of the circle.
   - *Needs* [Can one orbit come near every place?](#first-orbits): Doubling, its dense orbit and its cycles.
   - *Needs* [What can one still see of a motion if the points may be renamed at will, but continuously?](#fixed): A change of names with an invertible derivative keeps the multiplier.
   - *Leads to* [Why does chaos survive small changes?](#hyperbolic-dyn): Doubling is not changed by a small push, except for the names. The same is true of hyperbolic maps of a torus.
   - *Leads to* [How often does a map cover a sphere?](topology.md#degree): The number $d$ is the degree of the map. What takes its place in higher dimensions?
   - *For the writer:* The wrong turn is that irregular maps need irregular counting. The limit $\lim\frac{F^n(x)}{d^n}$ should remind the reader of the rotation number, $\lim\frac{F^n(x)}n$. There one divides by the time and gets one number for all points, and here one divides by $d^n$ and gets a name for each. The error is made once and then divided by $d$ in every step. Then ask what the graph of the new names looks like. It is continuous and increasing, and at $0$ it is steeper than every line. Close with x.top.circle.steep-names.
1. **Where does an irrational rotation send a point?** 4 atoms.
   - *Needs, traced:* [What does a continued fraction give?](numbers.md#continued) · [May one integrate in either order?](analysis.md#limit-integral)
2. **What is a rotation number?** 3 atoms.
   - *Needs, traced:* [Where does an irrational rotation send a point?](#circle)
3. **When is there a change of coordinates?** 3 atoms.
   - *Needs, traced:* [What is a rotation number?](#circle) · [Where does an irrational rotation send a point?](#circle)
4. **What do families of circle maps do?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What is a rotation number?](#circle) · [Why is no value skipped?](analysis.md#continuity) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [How much of such a function decides all of it?](analysis.md#holomorphic)

<a id="interval"></a>

### How does a simple family of maps pass from order to chaos?

1. **What does period three imply?** 4 atoms.
   - *Needs, traced:* [Why is no value skipped?](analysis.md#continuity)
   - *Missing, statement:* Period doubling in a one-parameter family of interval maps (the bifurcation theorem). The library has the start and the end of the passage.
   - *Missing, statement:* The kneading sequence decides the order of the quadratic family (statement, first cases). Links intervals to symbols.

<a id="plane-flow"></a>

### What can happen on a plane?

1. **Where does a bounded solution end up?** 6 atoms.
   - *Needs, traced:* [What can integrals of differential forms detect?](topology.md#cohomology)
2. **When does a system oscillate for ever?** 6 atoms.

## Coming back

Measure and time.

<a id="return"></a>

### Must a system come back to where it started?

1. **Why does almost every point return?** 4 atoms.
   - *Needs, traced:* [What does it look like backwards?](probability.md#chains) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [When does a chain settle?](linear.md#positive-matrices)
2. **When must patterns repeat?** 4 atoms.
   - *Needs, traced:* [How do local facts become finite ones?](topology.md#compact) · [Which averages along an orbit converge?](#ergodic) · [Which patterns survive every colouring?](combinatorics.md#ramsey) · [Why does almost every point return?](#return)
3. **What does Furstenberg's idea say about numbers?** *(bridge)* 3 atoms.
   - *Needs, traced:* [How do local facts become finite ones?](topology.md#compact) · [Which averages along an orbit converge?](#ergodic) · [When must patterns repeat?](#return) · [Why does almost every point return?](#return) · [What does every large graph look like from afar?](combinatorics.md#turan)
   - Joins: [What must a dense set contain?](numbers.md#additive)
   - *Missing, statement:* Furstenberg's correspondence principle. The bridge between dense sets of integers and measure-preserving systems.

<a id="ergodic"></a>

### When does the average over time equal the average over space?

1. **Which averages along an orbit converge?** 6 atoms.
2. **Which digits are typical?** 4 atoms.
   - *Needs, traced:* [How can every number be given a name in whole numbers?](numbers.md#approximations) · [Why does the average of coins converge?](probability.md#averages-settle) · [Which averages along an orbit converge?](#ergodic) · [What is length for a complicated set?](analysis.md#measure)
3. **What is stronger than ergodic?** 2 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral) · [What is length for a complicated set?](analysis.md#measure)

## Disorder

Symbols, entropy, stretching.

<a id="symbols"></a>

### How can a motion be written as a sequence of symbols?

Cut the space into finitely many parts, give each part a letter, and write down in which part the point is at each moment. One step of the motion then moves the whole sequence by one place. If the parts are closed and cover a compact space, the sequences that arise form a closed set that the shift maps into itself, a subshift. It is given by the words that do not occur. One can count its words, ask how few of them are possible without a period, and decide in some cases whether two such systems are the same up to names. How much of the motion the letters keep depends on the parts.

*What belongs here.* A reading belongs if its motion is the shift on sequences over a finite alphabet. Machines that read finite words belong to automata, entropy of other motions has an inquiry of its own, and the symbols for stretching and folding belong to hyperbolic dynamics.

1. **Which sequences can a motion write, and how many are there?** 3 atoms.
   - *Answer:* If finitely many closed parts cover a compact space, the sequences of parts that the points visit form a closed set, and the shift maps it into itself. If the letters determine the point, the motion is a factor of the shift on this set. Such a set is known once one knows its finite words. The number of words of length $n$ has a rate of growth, $\lim\frac1n\ln|L_n|$, if there are any sequences at all. This is the entropy.
   - *Opening:* Write down all words of zeros and ones in which no two ones stand side by side. There are $2$ with one letter, $3$ with two letters and $5$ with three. How many have ten letters? By what factor does the number grow, roughly, with each further letter, and what would the factor be without the rule?
   - *Afterwards the reader can* write the sequences of a motion for given parts, and say when they determine the point
   - *Afterwards the reader can* pass from a set of forbidden words to a set of sequences and back
   - *Afterwards the reader can* prove that the number of words has a rate of growth
   - *Afterwards the reader can* compute the entropy of the sequences without two neighbouring ones
   - *Afterwards the reader can* bound the number of periodic sequences by the number of words, and say why the entropy cannot be read off from them
   - *Needs* [Can one orbit come near every place?](#first-orbits): Doubling a point of the circle, written with zeros and ones.
   - *Needs* [When do two motions differ only in the names of the points?](#first-orbits): Factors and conjugacies.
   - *Needs* [What does compactness mean for a distance?](topology.md#compact): Each sequence of points in a compact metric space has a convergent subsequence.
   - *Leads to* [When can one sequence be translated into another letter by letter?](#symbols): The same motion can be written with other letters. Which translations are possible?
   - *Leads to* [How few words can a sequence have if it never becomes periodic?](#symbols): Here one counts the words of many sequences together. How few words can a single sequence have?
   - *Leads to* [How fast do orbits separate?](#entropy-dyn): The same rate of growth can be defined for a motion that is not written in letters.
   - *For the writer:* The wrong turn is that a list of what is forbidden is the same as a list of what occurs. A word can fail to occur although no forbidden word is in it, because it cannot be continued. Begin with the opening and the Fibonacci numbers, there are $144$ words with ten letters. Then let the letters come from a motion: which half of the circle is a point in, when its angle is doubled again and again? The sequences $0111\ldots$ and $1000\ldots$ show that points on a boundary have two names. top.dynamics.golden speaks of sequences with a beginning and the other atoms of doubly infinite ones. Say so in the margin. The words are the same. The limit in the definition of the entropy comes from $|L_{m+n}|\le|L_m||L_n|$ and Fekete's lemma, which should be shown with its short proof. Close with x.top.symbols.short-lists.
2. **When can one sequence be translated into another letter by letter?** 2 atoms.
   - *Answer:* The continuous maps between subshifts that respect the shift are exactly the codes with a window: each new letter is found by looking at a fixed finite stretch around its place. If such a code is a bijection, the way back has a window too.
   - *Opening:* Replace every letter of a doubly infinite sequence of zeros and ones by the sum of itself and its right neighbour, where $1+1$ is $0$. So $\ldots0110\ldots$ gives $\ldots101\ldots$ Can a machine undo this, if it may look at a thousand letters to each side of a place before it writes the letter for this place?
   - *Afterwards the reader can* prove that a continuous map that commutes with the shift has a window
   - *Afterwards the reader can* say why a bijective code has an inverse with a window, although its size is not visible at first
   - *Afterwards the reader can* turn sequences with finitely many forbidden words into walks in a graph
   - *Afterwards the reader can* show that a given code has no inverse, not even on one side
   - *Needs* [Which sequences can a motion write, and how many are there?](#symbols): Subshifts, their words and their distance.
   - *Needs* [What does compactness mean for a distance?](topology.md#compact): Continuous functions on compact spaces are uniformly continuous, and a continuous bijection between compact metric spaces has a continuous inverse.
   - *Leads to* [Which sequences can be written by walking through a finite graph?](#symbols): A code need not be a bijection. What does it make of the walks in a graph?
   - *Leads to* [How can one tell whether two graphs have the same endless walks?](#symbols): Which walks in two graphs can be translated into each other?
   - *Leads to* [What must be remembered of a number that is read digit by digit?](computation.md#finite-memory): A window looks a fixed distance to both sides and then forgets. A machine that reads from left to right may keep something in mind.
   - *For the writer:* The wrong turn is that continuity says little about sequences. It says that a letter of the answer depends on finitely many letters of the question. Compactness makes their number the same for all sequences, and the shift makes it the same for all places. Show these two uses apart. The theorem is due to Curtis, Hedlund and Lyndon. For the graphs do the sequences without two neighbouring ones: the vertices are $0$ and $1$, the edges are the words $00$, $01$ and $10$. The code of the opening is one of the oldest examples of a cellular automaton. Close with x.top.symbols.sum-of-neighbours.
3. **Which sequences can be written by walking through a finite graph?** 1 atoms.
   - *Answer:* Those for which only finitely many different futures are possible after a word. They are exactly the images of the shifts of finite type under codes, and there are more of them than shifts of finite type.
   - *Opening:* In a doubly infinite sequence of zeros and ones the number of zeros between any two successive ones shall be even. One inspector sees a window of a thousand letters, moves it along the sequence and remembers nothing. Another one reads letter after letter from a one onwards and may remember a single bit. Which of them finds every violation of the rule?
   - *Afterwards the reader can* build a graph from the futures of words
   - *Afterwards the reader can* show that the sequences with even blocks of zeros are not given by finitely many forbidden words
   - *Afterwards the reader can* decide by futures that a subshift comes from no finite graph
   - *Needs* [When can one sequence be translated into another letter by letter?](#symbols): Codes, shifts of finite type and edge shifts.
   - *Needs* [What must be remembered of a number that is read digit by digit?](computation.md#finite-memory): Two words are alike if the same continuations are possible.
   - *Leads to* [When does an automaton remember too much?](computation.md#finite-memory): For finite words the futures give the smallest machine that recognises them.
   - *For the writer:* The wrong turn is that a finite description must be a finite list of forbidden words. The rule of the opening has a graph with two vertices and no finite list. The heart of the proof is that the futures themselves are the vertices: reading a letter leads from the future of $w$ to the future of $wa$. The reader knows the idea from machines that read finite words. Here nothing is accepted at the end, because there is no end, and a walk has no beginning either. So the last step of the proof, from walks to doubly infinite sequences, needs compactness. Point it out. The subshifts of this page are called sofic, a name that Weiss gave them. Close with x.top.symbols.equal-blocks.
4. **How few words can a sequence have if it never becomes periodic?** 2 atoms.
   - *Answer:* At least $n+1$ of length $n$, for every $n$. This is possible for all $n$ at once: write down when the integer part of $n\alpha+\beta$ jumps, for an irrational $\alpha$. In other words, watch a rotation of the circle through a window.
   - *Opening:* Somebody has an endless sequence of zeros and ones. In the whole sequence they find only five different words of length five. They have looked at all places. What do you know about the sequence? And what if they had found six?
   - *Afterwards the reader can* prove that a sequence with at most $n$ words of some length $n$ is periodic from some place on
   - *Afterwards the reader can* write a sequence with exactly $n+1$ words of each length $n$ from an irrational number
   - *Afterwards the reader can* find from the number which pairs of letters are missing and how far apart the ones stand
   - *Needs* [Which sequences can a motion write, and how many are there?](#symbols): Words of a sequence and their number.
   - *Needs* [What does an orbit look like that never closes and never spreads out?](#circle): The orbits of an irrational rotation.
   - *Needs* [Do they come near every place?](numbers.md#spread): The multiples of an irrational number come near every point of the circle.
   - *Leads to* [How much of a map of the circle does its rotation number remember?](#circle): The letters tell on which side of a mark the point is. For a map of the circle with an irrational rotation number the order of an orbit is the same as for the rotation.
   - *Leads to* [Can a simple rule write a sequence that never repeats itself?](#symbols): Other rules give sequences that never repeat and still have every word again and again.
   - *For the writer:* The wrong turn is that few words mean a period only if there are very few. The bound is sharp, and it holds at every single length. The heart is that the number of words cannot stand still once without standing still for ever: then each word knows its next letter. For six words of length five nothing follows, since both kinds of sequence exist. For the sequences from rotations draw the circle with the points $1-\{i\alpha\}$, $1\le i\le n$. Together with $0$ they cut it into $n+1$ arcs, one for each word. The three gaps of circle/where-irrational-rotation-send-point are the lengths of these arcs and so tell how often the words occur. That every sequence with $n+1$ words of length $n$ comes from a rotation is true for sequences with a beginning if one allows both kinds of rounding. It is quoted and not proved. Close with x.top.symbols.missing-pair, whose last part shows a doubly infinite sequence with $n+1$ words that comes from no rotation.
5. **Can a simple rule write a sequence that never repeats itself?** 3 atoms.
   - *Answer:* Yes. Replace each letter by a fixed word, again and again. If the letters mix, each letter has a frequency and each word comes back after a bounded time, although the sequence need not be periodic. Filling the empty places of a sequence step by step along arithmetic progressions gives sequences in which every word comes back too.
   - *Opening:* Begin with $0$. Write after it the same word with $0$ and $1$ exchanged, and do this again with what you have: $0$, $01$, $0110$, $01101001$, and so on. In the endless sequence that arises, look for a word that stands three times in a row. How far do you have to go?
   - *Afterwards the reader can* find the fixed sequence of a substitution and the frequencies of its letters
   - *Afterwards the reader can* prove that the sequence of the opening contains no word three times in a row
   - *Afterwards the reader can* show that a sequence is not periodic because a frequency is irrational
   - *Afterwards the reader can* construct a sequence by filling gaps and compute a frequency in it
   - *Needs* [How few words can a sequence have if it never becomes periodic?](#symbols): Periodic from some place on, and the number of words.
   - *Needs* [Why is there one dominant direction?](linear.md#positive-matrices): Perron's theorem, that a positive matrix has one dominant positive direction.
   - *Leads to* [Can one orbit come near every place?](#first-orbits): Every orbit in the closed set that belongs to such a sequence is dense in it. For doubling some orbits are dense and others are cycles.
   - *Leads to* [Which averages along an orbit converge?](#ergodic): Here the frequencies exist for every orbit and uniformly. In general one has to leave out some orbits.
   - *For the writer:* The wrong turn is that a sequence without a period must be irregular. Do the sequence of Thue and Morse first, in both descriptions, by exchange and by the number of ones in the binary representation. Then show the substitution behind it, $0\mapsto01$, $1\mapsto10$. The matrix that counts letters turns a question on an endless sequence into one on the powers of a small matrix. Of Toeplitz sequences show the one with $0\mapsto01$, $1\mapsto00$ and its construction by gaps, and quote the general statement. The theorem on substitutions does not promise that there is no period, and part (c) of x.top.symbols.rabbits warns of this. Close with this problem.
6. **How can one tell whether two graphs have the same endless walks?** 2 atoms.
   - *Answer:* Count the closed walks and the growth of the number of all walks. If the counts differ, the shifts are different. If the matrices are connected by a chain of steps from $RS$ to $SR$, with matrices of whole numbers that are not negative, the shifts are the same. For matrices without zero rows and columns the converse of this is Williams' theorem. No general method is known that decides whether such a chain exists.
   - *Opening:* The first graph has a single point and two loops. The second one has two points, and from each point one arrow goes to each of the two, itself included. A walk in the first graph is a sequence of two letters. What is a walk in the second one? Can you translate the walks of one graph into those of the other, so that nothing is lost and each step can be translated by looking at a few neighbouring steps?
   - *Afterwards the reader can* count periodic sequences with the trace of a power of a matrix
   - *Afterwards the reader can* compute the entropy of an edge shift from an eigenvector
   - *Afterwards the reader can* build a conjugacy from a factorisation of a matrix
   - *Afterwards the reader can* show that two shifts are different by counting periodic sequences
   - *Needs* [When can one sequence be translated into another letter by letter?](#symbols): Edge shifts and conjugacies by codes with a window.
   - *Needs* [Which sequences can a motion write, and how many are there?](#symbols): The entropy.
   - *Needs* [Why is there one dominant direction?](linear.md#positive-matrices): Perron's theorem.
   - *Needs* [When do two motions differ only in the names of the points?](#first-orbits): Numbers that a change of names cannot alter.
   - *Leads to* [Why does chaos survive small changes?](#hyperbolic-dyn): For some smooth maps a well chosen division into parts turns the motion into walks in a graph.
   - *For the writer:* The wrong turn is that two shifts are the same if they have the same entropy. The third matrix of x.top.symbolic.three-matrices has the entropy of the other two and one fixed sequence fewer. The heart of the construction is one walk that is read in two ways, as $\ldots(r_0s_0)(r_1s_1)\ldots$ and as $\ldots(s_0r_1)(s_1r_2)\ldots$ For the graphs of the opening take $R=\begin{pmatrix}1&1\end{pmatrix}$ and $S=\begin{pmatrix}1\\1\end{pmatrix}$. Traces and entropy only separate. They do not prove equality, and this must be said. The answer says that no general method is known. This was so in December 2026, so check again before you write, and quote Williams and the example of Kim and Roush as the atom does. Close with x.top.symbolic.three-matrices.

<a id="entropy-dyn"></a>

### How is disorder measured?

1. **How fast do orbits separate?** 3 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [How do local facts become finite ones?](topology.md#compact) · [How is uncertainty measured?](probability.md#entropy) · [Why is there one dominant direction?](linear.md#positive-matrices)
   - *Missing, statement:* The variational principle: topological entropy is the supremum of the measure entropies. Both entropies are held and never compared.

<a id="hyperbolic-dyn"></a>

### What must happen when a map stretches and folds?

1. **What does a horseshoe contain?** 3 atoms.
   - *Needs, traced:* [When does repeating a step lead to a solution?](analysis.md#contraction) · [When is a map, up to new names for the points, the same as its linear part?](#fixed) · [Which points still come in when one direction pulls and another pushes?](#fixed) · [What does an invertible derivative give?](analysis.md#implicit)
2. **Why does chaos survive small changes?** 5 atoms.

<a id="complex-dyn"></a>

### What does iterating a quadratic polynomial draw?

1. **What is the Julia set?** 4 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin) · [What can a function omit?](analysis.md#conformal) · [When do families of functions have limits?](analysis.md#conformal) · [Where can such a function be largest?](analysis.md#holomorphic) · [How does an integral count zeros?](analysis.md#residues)
2. **What does the critical point decide?** 4 atoms.
   - *Needs, traced:* [What is the Julia set?](#complex-dyn) · [When do families of functions have limits?](analysis.md#conformal) · [When is a map the same as its linear part?](#fixed) · [What does self-similarity give?](#fractals) · [How much of such a function decides all of it?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [Where can such a function be largest?](analysis.md#holomorphic)
   - *Needs, traced:* [What is the Julia set?](#complex-dyn) · [When do families of functions have limits?](analysis.md#conformal) · [Can new coordinates turn a map exactly into multiplication by one number?](#fixed) · [What does self-similarity give?](#fractals) · [How rigid is such a function?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic)
3. **Which starting point finds which root?** *(tangent)* 1 atoms.
4. **What does the map of all the parameters look like?** 0 atoms.
   - *Missing, statement:* The Mandelbrot set is connected (Douady and Hubbard). The family has the dichotomy and the definition; this is the theorem of the picture.

<a id="fractals"></a>

### What dimension has a set that repeats itself?

1. **How are boxes counted?** 3 atoms.
2. **What does self-similarity give?** 4 atoms.
   - *Needs, traced:* [What does compactness mean for a distance?](topology.md#compact) · [How are boxes counted?](#fractals) · [What is length for a complicated set?](analysis.md#measure)

<a id="lattices-flow"></a>

### What can a flow on a space of lattices say about numbers?

1. **What is the space of lattices?** 4 atoms.
   - *Needs, traced:* [What do angles determine?](geometry.md#hyperbolic)
   - *Missing, statement:* Mahler's compactness criterion. The first theorem on the space of lattices.
   - *Missing, statement:* Dani's correspondence: a number is badly approximable exactly when an orbit is bounded. The answer to the question; nt-continued-fractions/2 is the other side.

<a id="small-divisors"></a>

### What survives when a regular motion is disturbed?

- *Missing, statement:* Siegel's theorem on linearisation near an irrationally indifferent fixed point, for Diophantine rotation numbers. No atom on small divisors. This is the simplest complete case.
- *Missing, statement:* The theorem of Kolmogorov, Arnold and Moser (statement for the standard map, quoted). Where the road leads.
- No reading can be written yet.
