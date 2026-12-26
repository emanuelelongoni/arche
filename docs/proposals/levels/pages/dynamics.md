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
   - *Leads to* [When are two shifts the same?](#symbols): For infinite systems the numbers of returns are still kept by a conjugacy, but they no longer decide. Counting from $0$ upwards and counting through all integers have no returns at all, and only one of them can be undone.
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
   - *Leads to* [Why does almost every point come back, although nobody has told us the rule?](#return): Here an orbit comes back to places near which it was. When does it come back to its own start?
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
   - *Needs* [Can countably many thin sets fill the plane?](topology.md#baire): Countably many dense open sets in a complete space have a dense intersection.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness): Complete spaces.
   - *Helped by* [Where does an orbit go if it never repeats?](#first-orbits): In a space without isolated points a dense orbit is one whose limit set is everything.
   - *Leads to* [Can one predict a motion whose rule one knows exactly?](#first-orbits): Under doubling, orbits that go everywhere sit close to orbits that repeat. What does this do to a prediction?
   - *Leads to* [Which digits are typical?](#ergodic): An orbit under doubling is dense if every word occurs among the digits. One can also ask how often each word occurs.
   - *Leads to* [Can one find a thing by showing that most things are like it?](topology.md#baire): The orbit was not built. The points that miss some region are few, and something remains. The same argument finds continuous functions without a derivative anywhere.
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
   - *Leads to* [Whose fault is a wrong answer?](computation.md#numerics): For a linear system too the answer can be far off although every step of the calculation is nearly exact. There the matrix enlarges an error once, by a bounded factor, and here every repetition enlarges it again, until it is as large as the circle allows.
   - *Leads to* [Where does an irrational rotation send a point?](#circle): A rotation keeps every error as small as it was. Its orbits go everywhere and can still be predicted.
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
   - *Leads to* [What is a rotation number?](#circle): The step on the track is a homeomorphism of the circle with a fixed point. What if a homeomorphism of the circle has none?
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
   - *Needs* [Is a limit of solvable problems solvable?](topology.md#compact): A continuous function on a compact set that is not empty has a least value.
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
   - *Leads to* [When is there a change of coordinates?](#circle): On the circle one asks in the same way when a map is a rotation under other names.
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
   - *Leads to* [When is there a change of coordinates?](#circle): On the unit circle the coordinate can fail to exist. For homeomorphisms of the circle there is a similar question, when such a map is a rotation in other coordinates.
   - *Leads to* [What is the Julia set?](#complex-dyn): The coordinates live near one point. What does the map do with the rest of the plane?
   - *For the writer:* The wrong turn is that the coordinate must be guessed. For $0<|\lambda|<1$ it is the limit of $\lambda^{-n}f^n$. For $|\lambda|>1$ one uses the same limit for the local inverse $g$, which is $\lambda^ng^n$. The opening is this second case, with $f(t)=2t^2-1$, the fixed point $1$, $\lambda=4$ and $g(t)=\sqrt{\frac{1+t}2}$. There the coordinate with derivative one is $-\frac12(\arccos t)^2$, because the map doubles an angle and so multiplies its square by four. The factor $2$ in the opening and the change of sign turn it into $(\arccos t)^2$, and $\arccos0=\frac\pi2$. Ask the reader to find this before the theorem. For the convergence with $|\lambda|<1$ choose $s$ with $|\lambda|<s<1$ and $s^2<|\lambda|$. This is where the quadratic error is used. Facts to name: a holomorphic function with a derivative that is not zero is injective near the point (ana.contract.inverse-function), and then its inverse is holomorphic (ana.conformal.injective). A function with a zero of order $m$ at $a$ is $(z-a)^mg(z)$ with a holomorphic $g$ and $g(a)\ne0$ (ana.complex.local-form). For $\lambda=1$ the map $z+z^2$ has no such coordinate. For an irrational angle it can fail to exist if fractions approximate the angle too well (Cremer), and it exists if they approximate it badly (Siegel). The library has neither theorem yet. Close with x.top.fixed.guess-the-coordinate, whose last part returns to the map $2t^2-1$, now at its fixed point $\infty$, where the multiplier is $0$ and Böttcher's theorem applies.

<a id="circle"></a>

### When is a map of the circle a rotation in disguise?

1. **Where does an irrational rotation send a point?** 4 atoms.
   - *Needs, traced:* [What does a continued fraction give?](numbers.md#continued) · [May one integrate in either order?](analysis.md#limit-integral)
2. **What is a rotation number?** 3 atoms.
   - *Needs, traced:* [Where does an irrational rotation send a point?](#circle)
3. **When is there a change of coordinates?** 3 atoms.
   - *Needs, traced:* [What is a rotation number?](#circle) · [Where does an irrational rotation send a point?](#circle)
4. **What do families of circle maps do?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What is a rotation number?](#circle) · [Why is no value skipped?](analysis.md#continuity) · [Why is uniform convergence the right notion?](analysis.md#function-limits) · [How much of such a function decides all of it?](analysis.md#holomorphic)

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

Nearly, yes. If the step keeps a measure, the whole has a finite size and distances are given by a metric with a countable dense set, almost every point comes back as near to its start as one likes. Otherwise infinitely many sets of one positive size would lie side by side. A second count gives the mean wait. For a region of positive size that almost every point visits it is the size of the whole divided by the size of the region. If no size is kept, a continuous step on a nonempty compact metric space still has a point that comes back near itself, and with bounded waits. If the step is a homeomorphism, some point is nearly back at any given number of equally spaced times. Read for sequences of colours or of zeros and ones, this becomes theorems about whole numbers.

*What belongs here.* A reading belongs if it asks whether, how soon, how near or at which times a motion comes back. How often an orbit visits a region in the long run belongs to averages. The return of random walks and of chains belongs to probability, and proofs about patterns in sets of numbers that use no motion belong to combinatorics and to additive number theory.

1. **Why does almost every point come back, although nobody has told us the rule?** 3 atoms.
   - *Answer:* Because sets of one size do not fit side by side without end. If the points that are about to land in a region always have together the size of the region, and the whole has a finite size, then the points of a region that never return to it have the measure zero, and almost every other point returns for ever.
   - *Opening:* A machine moves the points of a table top of area $1$. You may not see the rule. You are told only this: whatever region you mark, the points that will be in it after the next step have together its area. Lay a coin of area $\frac1{100}$ on the table. I claim that some point under the coin is under it again after at most $100$ steps. How can I know that? And I claim more: the points under the coin that never come back have together no area at all.
   - *Afterwards the reader can* check that a step keeps a measure, by looking at preimages
   - *Afterwards the reader can* bound the time after which some points of a region must be back
   - *Afterwards the reader can* prove that almost every point of a region returns to it infinitely often, and say where the finite size is used
   - *Afterwards the reader can* pass from fixed regions to the start itself with countably many balls
   - *Needs* [When does a repeated step come back to where it began?](#first-orbits): Orbits, and doubling on the circle.
   - *Needs* [What is length for a complicated set?](analysis.md#measure): What a measure is, and that countably many sets of measure zero have together the measure zero.
   - *Needs* [What can be said with distances alone?](analysis.md#nearness): Balls and convergence in a metric space.
   - *Helped by* [Where does an orbit go if it never repeats?](#first-orbits): There an orbit comes back to places near which it was. Here it comes back to its own start.
   - *Helped by* [When have two collections the same number of elements?](combinatorics.md#counting-means): More things than boxes put two things into one box. Here the boxes are replaced by a measure.
   - *Leads to* [How long must one wait on average until one is back?](#return): The theorem says that a point returns. How long does it take?
   - *Leads to* [Can everything come back although there is infinite room?](#return): On the infinite line the step $x\mapsto x+1$ brings nothing back. Is infinite room always the end of the theorem?
   - *Leads to* [Why does a symmetry conserve something?](physics.md#conserved): The motion of a mechanical system without friction keeps the volume of its states, by a theorem of Liouville. If the states of bounded energy form a bounded region, and every motion in it goes on for ever, then almost every one of these states nearly comes back. The theorem of this page carries it.
   - *Leads to* [Why does everything come back and yet look as if it did not?](physics.md#heat): A gas in a closed box, left to itself, is such a system. Why does nobody ever see it come back?
   - *For the writer:* The wrong turn is to follow the coin forwards. Its images, one thinks, have all the same area, so they must overlap. Doubling breaks this at its first word: it keeps length, but the image of an arc of length $0.01$ has the length $0.02$. Forwards, points may be joined, for example $\frac18$ and $\frac58$. The preimages keep their size, and that is all the proof needs. So do the claim of the opening first: the points that are under the coin at the times $0,1,\ldots,100$ form $101$ sets with the total area $1.01$. Then ask what changes if one looks only at the points that never return: now no two of the sets meet. Let the reader find that no inverse of the step is needed. Say that the theorem allows exceptions, and show one: under doubling $\frac12$ goes to $0$ and stays there. The picture is a box of area $1$ that is filled by $100$ slices of equal area, and beside it an arc with its preimage, two arcs of half the length. Say aloud that two claims are made, that some point returns and that almost every point does, and that the second needs a new idea. The treatise library/treatises/film.md tells the same idea with images instead of preimages, for one step that can be undone. Link it. Close with x.ana.recurrence.digits-again.
2. **How long must one wait on average until one is back?** 2 atoms.
   - *Answer:* Over a region the return times add up to the size of everything that ever visits the region. So if the whole has the size one and almost every point visits a region of positive size, the mean wait of its points is one divided by its size. If the whole is cut into $k$ pieces of positive size and almost every point visits every piece, a point needs on average exactly $k$ steps to be back in its own piece.
   - *Opening:* A die is loaded, and nobody knows how. We know only that each of the six numbers can come. Throw it, remember the number, and go on until this number comes again. How many further throws does this take on average? Now toss a coin ten times, write down the word, and go on until the last ten tosses spell this word. How many further tosses does that take, if the coin may be loaded too, as long as both sides can come and no throw depends on the others?
   - *Afterwards the reader can* find a mean time of return without solving equations
   - *Afterwards the reader can* prove the formula by one equation for each number of steps
   - *Afterwards the reader can* tell the mean time of return from the mean time of first arrival, and compute the second from the first in simple cases
   - *Afterwards the reader can* explain why a passenger who comes at a random time waits longer than half the mean gap if the gaps are very unequal
   - *Needs* [Why does almost every point come back, although nobody has told us the rule?](#return): What it means to keep a measure, and that almost every point of a region returns.
   - *Needs* [What are the three theorems?](analysis.md#limit-integral): The integral of a sum of functions that are not negative is the sum of the integrals.
   - *Needs* [When does one observation say nothing about another?](probability.md#independence): Independent throws, and the product of their chances.
   - *Needs* [What does a variance promise?](probability.md#averages-settle): A word that has a positive chance comes almost surely in endless independent throws, by the second lemma of Borel and Cantelli.
   - *Helped by* [Whose average is it?](probability.md#chance-means): There too a mean over the gaps differs from a mean over the people who wait in them.
   - *Leads to* [How near does a point come to its own start, and how soon?](#return): The formula speaks of a fixed region. What if the target is the start itself?
   - *Leads to* [Can everything come back although there is infinite room?](#return): What remains of the mean wait, and of the return itself, if the whole has an infinite size?
   - *Leads to* [What is a chain?](probability.md#chains): That a chain which can get from every state to every other, with stationary chances $\pi_x$ needs on average $\frac1{\pi_x}$ steps to come back to the state $x$ is this theorem, used for the shift on the paths of the chain. A theorem carries it.
   - *Leads to* [What is a typical message?](probability.md#entropy): For ten fair tosses the mean wait $1024$ is $2^{10}$. For a strongly loaded coin the mean wait is still $1024$, but nearly all points come back much sooner, and a few wait very long. How long a typical one waits is a question about entropy.
   - *For the writer:* The wrong turn is that a word returns as late, on average, as it arrives for the first time. With a fair coin $HH$ is met for the first time after $6$ tosses on average and $HT$ after $4$, but both return after $4$ on average. The place where it breaks is the $H$ that one has in hand after $HH$. Do the proof before the words. The one equation $b_n=a_n+b_{n+1}$ is the whole idea: $b_n$ counts those who are outside at $n$ moments in a row, once beginning now and once beginning at the next moment. The picture is a building. Over each point of the region stand as many floors as it has to wait, and the floors have together the size of all that ever visits the region. Say that this is literally true, up to a set of measure zero, if the step has an inverse that is measurable and keeps the measure too, and otherwise true for the numbers. Make the step from throws to a motion on the page: a point is an endless row of throws, the step forgets the first one, and the region holds all rows that begin with a given word. Poincaré's first step falls out as a gift, since the $a_n$ have a finite sum. The mean says little about one case: after ten heads of a fair coin the chance is $\frac12$ that one more toss is enough, and the mean is still $1024$. In the example $H$ and $T$ are the sides of the coin, so call the shift $\sigma$. Close with x.ana.recurrence.second-arrival, whose buses can be drawn. x.prob.chains.knight, the knight that returns to its corner after $168$ moves on average, is a drill. x.ana.ergodic.return-time proves the formula once more with the ergodic theorem, for a space that cannot be divided. Leave it to the inquiry on averages.
3. **How near does a point come to its own start, and how soon?** 2 atoms.
   - *Answer:* Let the step keep a measure of total size one on a cube of dimension $d$. Then for almost every point there is a constant $C$ such that at infinitely many times $n$ the point is back within the distance $C\,n^{-1/d}$. The step need not be continuous. The bound need not hold at all late times: for an irrational rotation of the circle it fails for every point again and again. For $d=1$ the power cannot be improved.
   - *Opening:* The decimals of $\pi$ begin with $1415926535\ldots$ Move along them until the first digit stands there again. It takes $2$ places. For the first two digits, $14$, it takes $102$ places, for $141$ it takes $294$, and for $1415$ it takes $6954$. For a random number the four mean waits are $10$, $100$, $1000$ and $10000$. Some numbers never see their first digit again, for example $0.1222\ldots$ But take a number at random. Can it happen, with a positive chance, that the wait for the first $k$ digits becomes larger than every multiple of $10^k$ as $k$ grows?
   - *Afterwards the reader can* prove a rate of return for a map of the interval or of the square that keeps area
   - *Afterwards the reader can* explain why the dimension appears in the exponent
   - *Afterwards the reader can* say why one constant for all points is not claimed
   - *Afterwards the reader can* show for the golden angle that a rotation comes back no sooner than the theorem promises, up to a factor
   - *Needs* [Why does almost every point come back, although nobody has told us the rule?](#return): The disjoint preimages of the points that do not return in time.
   - *Needs* [How long must one wait on average until one is back?](#return): The mean wait for a fixed region. The opening compares with it.
   - *Needs* [What is length for a complicated set?](analysis.md#measure): The measures of decreasing sets in a space of finite measure tend to the measure of the intersection.
   - *Needs* [Do they come near every place?](numbers.md#spread): The multiples of an irrational number come near every place of the circle.
   - *Helped by* [Which numbers resist?](numbers.md#continued): For a rotation the good times are found by continued fractions.
   - *Leads to* [If no size is kept, must any point come back?](#return): All this rests on a measure. What remains if nobody knows a size that is kept?
   - *Leads to* [Which numbers resist?](numbers.md#continued): For a rotation all points come back at the same times, and the theorem becomes Dirichlet's. For the golden angle the distance after $n$ steps is always greater than $\frac1{3n}$. A theorem carries it, since a rotation is a step that keeps length.
   - *Leads to* [How even can points be?](numbers.md#spread): Here a cube with $m^d$ cells is used as $m^d$ boxes. There one asks how evenly points can fill such boxes.
   - *For the writer:* The wrong turn is to use the mean wait for the small disc around $x$. It is a mean over the points of this disc, not a statement about its centre, and every $x$ has its own disc, so there are more targets than one can count. Cells repair it: there are finitely many, and each point lies in one. The count is then short. In a cell the points that need more than $N$ steps have at most the measure $\frac1{N+1}$, and with $N=Km^d$ and $m^d$ cells less than $\frac1K$ of all points are late. Do the case $d=1$, $K=2$ in full first. Fold the case in which the times stay bounded. Two numbers with the same first $k$ digits have a distance of at most $10^{-k}$, so an early return of the digits is a near return. The answer to the opening is no, and the proof gives it directly with $m=10^k$. The remarks of ana.recurrence.rate.proof say so. For $\pi$ the library knows no proof of anything like this. The multiples of an irrational number enter only for the claim that the bound fails at some late times. A picture on logarithmic axes: for the step $(x,y)\mapsto(2x+y,x+y)$ of the torus and the start $(\sqrt2-1,\sqrt3-1)$ the nearest returns up to $10\,000$ steps are among others at the times $2$, $22$, $535$, $1250$, $4733$ and $8381$ with the distances $0.149$, $0.075$, $0.027$, $0.0128$, $0.0031$ and $0.0011$, beside a line of the slope $-\frac12$. The theorem does not speak of this one point. Say so. The proof of Dirichlet's theorem by boxes, nt.approx.dirichlet.proof-by-pigeonholes, is recalled and not shown. Boshernitzan's theorem is from 1993. Close with x.ana.recurrence.golden.
4. **Can everything come back although there is infinite room?** *(tangent)* 3 atoms.
   - *Answer:* Yes, almost everything can. It does if the step keeps the measure and almost every point visits one region of finite size. One looks at the motion only while it is in this window. What one sees keeps the measure again, now a finite one, and so it comes back. But the mean wait over the window can be infinite.
   - *Opening:* Take a number, subtract its reciprocal, and do it again and again. From $0.5$ you get $-1.5$, and then $-0.8333$. How long does it take until the number is between $-1$ and $1$ again? From $0.5$ it takes $2$ steps, from $0.1$ it takes $51$, from $0.01$ it takes $5002$, and from $0.001$ it takes $500\,003$. Does every number come back, if $0$ may stay where it is? This step stretches every short interval, since its derivative is $1+\frac1{x^2}$. And yet I claim that it keeps lengths in the sense of this inquiry. How can both be true?
   - *Afterwards the reader can* show that a map of the line keeps length by adding up the preimages of an interval
   - *Afterwards the reader can* build the motion seen through a window, and prove that it keeps the measure
   - *Afterwards the reader can* use a window of finite size to prove that almost everything returns in an infinite space
   - *Needs* [Why does almost every point come back, although nobody has told us the rule?](#return): The theorem for finite size, and the shift of the line that brings nothing back.
   - *Needs* [How long must one wait on average until one is back?](#return): The return time and its mean.
   - *Needs* [What is length for a complicated set?](analysis.md#measure): Two finite measures that agree on the intervals agree on all Borel sets.
   - *Helped by* [What does a map do to the subsets of a set?](logic.md#maps): The preimage of a union is the union of the preimages.
   - *Leads to* [How does Newton's method find a root?](analysis.md#contraction): If one halves the result in each step, one gets Newton's method for $x^2+1=0$. It looks for a root that is not there. The closing problem shows that almost every start then comes back near itself, again and again, so the method cannot settle.
   - *Leads to* [Does it depend on the dimension?](probability.md#walks): The random walk on the line with two equally likely steps returns almost surely, and its mean wait is infinite, as here. The two are only alike, and the proof there counts paths.
   - *For the writer:* There are two wrong turns, and each has its own cure. The first is that a step which stretches by a large factor near $0$ cannot keep lengths. Images were used again where preimages are meant. The two preimages of $c$ are the roots of $y^2-cy-1=0$, and their sum is $c$. So together they move exactly as fast as $c$. The second is that points get lost where there is infinite room. For the shift $x\mapsto x+1$ this is true. The proof needs a finite place for the disjoint sets and not a finite world. In the proof of the window go back step by step: a point that arrives in $E$ was one step earlier inside or outside the window. This gives only an inequality. The same inequality for the complement of $E$ turns both into equations, and this is the point to dwell on. Do Boole's map first, up to the waits, then the window, then the criterion, and then return to Boole's map for the last part. The picture is the graph of $x-\frac1x$ with an interval on the vertical axis and its two preimages, and below it the orbit of $0.1$ as a staircase that comes home. On each side of $0$ both $x$ and $-\frac1x$ increase, so no derivative is needed for the two roots. One finite window is enough and not necessary: under the step that moves nothing everything comes back. Boole published the formula for integrals behind this map in 1857. Close with x.ana.recurrence.two-poles, where three preimages have the sum $c$. x.ana.recurrence.halve is a second problem, for the lead to Newton's method. It needs a substitution with the cotangent.
5. **If no size is kept, must any point come back?** 3 atoms.
   - *Answer:* At least one must, if the space is compact, metric and not empty and the step is continuous. One can choose it so that for every nearness the waits are bounded. A point comes back in this punctual way exactly if every orbit in the closure of its orbit is dense there.
   - *Opening:* Double on the circle, and write the points in base two, so that one step erases the first digit. The point $0.1000\ldots$ goes to $0$ and never comes back. The point $0.010101\ldots$ is home at every second step. Now write all words one after another, $0.0100011011000\ldots$ This point comes back as near as you like, but now and then it lets you wait, longer and longer. And take $0.01101001100101101001011001101001\ldots$, where each block is followed by the same block with $0$ and $1$ exchanged. It is never periodic, and yet its first three digits $011$ stand there again after $4$, $6$ or $8$ places, for ever. Doubling has the point $0$ at rest, which is as punctual as can be. An irrational rotation has no point at rest and no cycle. Must every continuous step on a compact space have a point that comes back near itself, for every nearness, with bounded waits?
   - *Afterwards the reader can* find a minimal set, and prove that every compact system contains one
   - *Afterwards the reader can* decide from the waits whether the closure of an orbit is minimal
   - *Afterwards the reader can* show with an example what compactness is needed for
   - *Afterwards the reader can* choose times one after another so that all their sums are good times too
   - *Needs* [Where does an orbit go if it never repeats?](#first-orbits): The limit set, and orbits in a compact space.
   - *Needs* [Is there one margin for all points?](topology.md#compact): From open sets that cover a compact space finitely many can be chosen that cover it.
   - *Needs* [Is a limit of solvable problems solvable?](topology.md#compact): Nonempty closed sets in a compact space that decrease have a common point.
   - *Needs* [Why does almost every point come back, although nobody has told us the rule?](#return): The theorem with a measure, against which this page is set.
   - *Helped by* [Can one orbit come near every place?](#first-orbits): A dense orbit. In a minimal set all orbits are dense.
   - *Leads to* [Can a point be nearly back after $n$, after $2n$ and after $3n$ steps?](#return): Can a point be nearly back after $n$, after $2n$ and after $3n$ steps?
   - *Leads to* [How complicated must a sequence be?](#symbols): For the shift, punctual return says that every word of the sequence comes again with bounded gaps. The sequence of Thue and Morse has this property. A theorem carries it.
   - *Leads to* [Which patterns survive every colouring?](combinatorics.md#ramsey): In the closing problem all sums of finitely many of the chosen times are good times. Hindman's theorem finds such a system of sums in one colour of every colouring. The two are alike, and that theorem says more.
   - *For the writer:* The wrong turn is that one can surely build a step without such a point: walk to the right for ever. On the line it works. So add a point at infinity to make the space compact. The step has to be continuous there too, so it leaves the new point where it is, and this point returns at every step. It breaks at the same place each time. Whatever the orbit approaches is again a system, and one can look for a smaller one in it. Prove the existence of a minimal set with a list of open sets, since the space is metric. The parts (b) and (c) are proved in top.dynamics.minimal.proof-by-zorn, in two lines each. Do part (b) on the page, because the list proof uses it. The proof that teaches most is the second half of ana.recurrence.bounded-gaps, where a bound for the waits makes one number $j$ occur infinitely often, and one can pass to the limit. The picture has four lines of time with a mark for each return: none, regular, frequent but now and then with longer and longer gaps, irregular but never far apart. Doubling does keep a measure. Say that this page does not use it: a measure may overlook single points, and we now ask for one point. Call a point punctual if for every nearness its waits are bounded, and say so before the word is used. top.dynamics.system calls the space a compact Hausdorff space. Say once that here it is metric. Close with x.ana.recurrence.sums.
6. **Can a point be nearly back after $n$, after $2n$ and after $3n$ steps?** 2 atoms.
   - *Answer:* Some point can, for each number of equal steps and each nearness, if the step is a homeomorphism of a nonempty compact metric space. If the points of the space are colourings of the integers with finitely many colours, this says that every such colouring contains rows of equally spaced numbers of one colour, as long as one likes.
   - *Opening:* Colour the numbers $1$ to $8$ red and blue so that no three equally spaced numbers have one colour. It can be done: red, red, blue, blue, red, red, blue, blue. Now colour $9$ as well. If it is red, look at $1,5,9$. If it is blue, look at $7,8,9$. The other ways to colour $1$ to $8$ fail in the same manner. So nine numbers cannot be coloured. Now regard a colouring of all integers as one point, and let the step move it by one place. Which returns of this point are three equally spaced numbers of one colour?
   - *Afterwards the reader can* turn a statement about colourings into a statement about the shift on a space of colourings
   - *Afterwards the reader can* follow the step of the proof from one return to two
   - *Afterwards the reader can* say why the proof gives no bound for the length one needs
   - *Afterwards the reader can* explain why rows of every finite length do not give an endless one
   - *Needs* [If no size is kept, must any point come back?](#return): Minimal sets, in which every orbit is dense.
   - *Needs* [Is there one margin for all points?](topology.md#compact): For an open cover of a compact metric space one distance serves all points.
   - *Needs* [What does compactness mean for a distance?](topology.md#compact): Of infinitely many points of a compact metric space two are as near to each other as one likes.
   - *Needs* [How does one name every point with yes and no?](topology.md#compact): The colourings of the integers form a compact metric space.
   - *Helped by* [What happens in infinite sets?](combinatorics.md#ramsey): How a statement about all integers gives one about finitely many.
   - *Leads to* [Which times of return can be avoided?](#return): Here one may choose the time $n$. What if the times are given, for example the squares?
   - *Leads to* [Which patterns survive every colouring?](combinatorics.md#ramsey): The same theorem, proved there by a game on words. Here a compact space does the work, and there a finite combinatorial step does it. A theorem carries it.
   - *Leads to* [What does a proof of "and", "or" and "if" consist of?](logic.md#proof-objects): The proof shows that there is a number $N$ and gives none. What does one have in hand after such a proof?
   - *For the writer:* The wrong turn is that a point which is nearly back after $n$ steps can simply repeat this. A stretching map of the torus breaks it: a point that is $0.144$ from its start after $3$ steps is $0.544$ away after $6$. The place is the step from the pair $x,T^nx$ to the pair $T^nx,T^{2n}x$, which the map may tear apart. For rotations the wrong turn is right. Show the theorem of the opening first, then translate it, then prove multiple recurrence. Do the induction from $k=1$ to $k=2$ in full, with a picture of points $x_0,x_1,x_2,\ldots$ that are chosen backwards. From each new point the arrows of one and of two equal steps lead near all the older ones, and two of the points must be near each other. Say afterwards what changes for larger $k$. The first step of the proof, that in a minimal system each open set contains a point that comes back to it at equal steps, deserves a frame of its own. There are exactly six ways to colour $1$ to $8$: up to the exchange of the colours they are RRBBRRBB, RBRBBRBR and RBBRRBBR. The proof by lines in a cube of words, comb.ramsey.van-der-waerden.proof, belongs to combinatorics and is only linked. Close with x.ana.recurrence.no-endless-row.
7. **Which times of return can be avoided?** 2 atoms.
   - *Answer:* A set of times can be avoided if it contains no multiple of some number, and also in subtler ways: the factorials can be avoided. In the other direction, for every step that keeps a measure of total size one, the times at which a region meets itself in at least nearly the square of its size come with bounded gaps. So a set of times with longer and longer runs cannot be avoided, however rare the runs are.
   - *Opening:* You may build a machine that keeps a measure of total size one, and mark a region of positive size in it. I give you a list of times. You win if no point of your region is in it again at a time of the list. The lists are $1,3,5,7,\ldots$ and $1,2,6,24,120,\ldots$ and $11,101,102,1001,1002,1003,\ldots$ Which of them can you beat?
   - *Afterwards the reader can* refute a list of times by a cycle or by a rotation
   - *Afterwards the reader can* prove that good times of return have bounded gaps, by a longest list
   - *Afterwards the reader can* test a list first with remainders, and say why this test does not decide everything
   - *Needs* [Why does almost every point come back, although nobody has told us the rule?](#return): Too many sets of one size must overlap.
   - *Needs* [What are the three theorems?](analysis.md#limit-integral): The integral of a sum of finitely many functions, and that the integral of a square is not negative.
   - *Needs* [Do they come near every place?](numbers.md#spread): Rotations of the circle.
   - *Helped by* [Can a point be nearly back after $n$, after $2n$ and after $3n$ steps?](#return): There one point is nearly back at a time that one may choose. Here a region is back, and the times are given.
   - *Leads to* [Why can the squares not be avoided?](#return): The squares have no long runs, and no remainder forbids them. Can they be avoided?
   - *For the writer:* The page before spoke of points in a compact space. This one returns to a measure, because now a whole region is asked for, and a measure counts it. Say this at the start. The wrong turn is that frequent times cannot be avoided and rare ones can. The odd numbers are half of all, and two halves that change places avoid them. The third list is very rare, and cannot be avoided. After the odd numbers the reader will guess that only cycles avoid a set of times. The factorials break this too: up to whole turns $n!\,\alpha$ is always at least an eighth of the circle away from $0$, for one cleverly chosen $\alpha$. Compute its first values, about $0.77$, $0.54$, $0.63$, $0.52$, and draw them on a circle with the forbidden arc before proving the bound. The estimate of the series may be folded. For the overlap no inequality of Cauchy and Schwarz is needed: if $f$ counts the sets that contain a point, $\int(f-ra)^2\,d\mu\ge0$ says all. Then the longest list, and with it the third list of the opening. Say plainly that the page gives no test that decides every list. Remainders are a test in one direction only. Close with x.ana.recurrence.which-lists.
8. **Why can the squares not be avoided?** 2 atoms.
   - *Answer:* Split the region, as a function, into a part that comes back after some number of steps and a part that is perpendicular to all such functions. For the first part one takes only squares of multiples of the period, and nothing moves. For the second the averages over these squares vanish, because the differences of successive squares are linear in the time. What remains is at least nearly the square of the size of the region. So for every step that keeps a measure of total size one and every region of positive size, a set of its points with a positive measure is back after a square number of steps.
   - *Opening:* Choose whole numbers from $0$ on, always the smallest that differs from no earlier one by a square. You get $0,2,5,7,10,12,15,17,20,22$. The rule seems clear: the numbers that leave $0$ or $2$ on division by $5$. The next one should be $25$. But $25-0$ is a square. The list goes on with $34,39,44,52$. A region that is never back after a square number of steps would do better: the times at which one of its points visits it would have no square difference, up to a few points that do not count, and for some points these times would fill a fixed share of all times again and again. Is there such a region?
   - *Afterwards the reader can* write the size of an overlap as a product of two functions
   - *Afterwards the reader can* follow the proof for the squares, and say what the periodic part and what the rest contributes
   - *Afterwards the reader can* carry the proof over to the numbers $n^2-k^2$, and say why it fails for $n^2-2$
   - *Needs* [Which times of return can be avoided?](#return): What it means that a set of times cannot be avoided, and how a cycle avoids one.
   - *Needs* [Which averages along an orbit converge?](#ergodic): Von Neumann's theorem. The averages of the images of a vector under a linear map that keeps lengths tend to its projection to the fixed vectors.
   - *Needs* [What remains of all this when the dimension is infinite?](linear.md#spectral): The projection to a closed subspace of a Hilbert space. The space of the functions with an integrable square is one.
   - *Needs* [What does positivity add?](linear.md#nearest): The inequality of Cauchy and Schwarz.
   - *Helped by* [Which modulus shows that an equation has no solution?](numbers.md#remainders): Squares modulo $5$. The step $0$ is a square modulo every number, and this is why no pattern of remainders avoids the squares.
   - *Leads to* [How does a set of whole numbers become a motion, and what does one gain?](#return): No motion makes a set of numbers as in the opening. Does every set of numbers come from a motion?
   - *Leads to* [How is evenness tested?](numbers.md#spread): The averages over the squares are handled by differences, since $(n+h)^2-n^2=2hn+h^2$ is linear in $n$. The same step shows that the multiples $n^2\alpha$ are evenly spread for irrational $\alpha$. Van der Corput's lemma carries it, in a space of dimension one.
   - *For the writer:* The wrong turn is to wait for a long run. The gaps between the squares grow, so the page before says nothing. The other wrong turn is a clever wheel. The picture is a wheel with $5$ places and the steps $0$, $1$ and $4$. One can avoid $1$ and $4$, but never $0$, and $0$ is a square on every wheel. Begin with the dictionary, for real functions: if $(Uf)(x)=f(Tx)$, then $U$ keeps products, since $T$ keeps the measure, and $\langle U^n1_A,1_A\rangle=\mu(A\cap T^{-n}A)$. No atom states this alone, so prove it in two lines. Then tell the proof as a division of labour. On functions that come back after $q$ steps the square $(qn)^2$ does nothing. On what is perpendicular to all of these the averages vanish, because differences of squares are linear and von Neumann's theorem applies to each difference. Say why the spaces belong to the factorials: the functions with the period $2$ and those with the period $3$ do not lie in each other, but both lie among those with the period $3!$. So one has an increasing row of spaces, and its union is a space. Of ana.ergodic.squares show here only part (a), with the first two steps of the proof. Part (b) belongs to the next page, and the opening is answered only there. Say so: here it is shown that no motion makes such a list. Close with x.ana.recurrence.shifted-squares, where the reader runs the proof alone.
9. **How does a set of whole numbers become a motion, and what does one gain?** *(bridge)* 3 atoms.
   - *Answer:* Write the set as a sequence of zeros and ones and shift it. Along suitable lengths the frequencies of all words settle, and they give a measure that the shift keeps. In it the sequences that begin with one have the upper density of the set. So a common return of this region is a pattern in the set. In the other direction, a theorem on dense sets of numbers, used for the visits of each single point, is a theorem on all motions that keep a finite measure.
   - *Opening:* Which share of the whole numbers begins with the digit $1$? Up to $999$ it is $\frac19$. Up to $1999$ it is more than $\frac12$. Up to $9999$ it is $\frac19$ again, and so it swings for ever. Is there any sense in which one can draw a whole number at random and ask for the chance that it begins with $1$? And if there is, look at the hundred numbers around the one that was drawn. How many of them begin with $1$?
   - *Afterwards the reader can* translate a pattern in a set of numbers into an intersection of preimages, and back
   - *Afterwards the reader can* find the measures that belong to a simple set of numbers along given lengths
   - *Afterwards the reader can* prove that two members of a set of positive upper density differ by a square
   - *Afterwards the reader can* deduce a return at two equal steps from Roth's theorem
   - *Needs* [Why can the squares not be avoided?](#return): That the squares cannot be avoided.
   - *Needs* [Which times of return can be avoided?](#return): What it means that a set of times cannot be avoided.
   - *Needs* [What is length for a complicated set?](analysis.md#measure): Sizes of simple sets that fit together extend to a measure, by the theorem of Carathéodory.
   - *Needs* [Which averages along an orbit converge?](#ergodic): Along a suitable sequence of lengths the averages of all continuous functions along an orbit converge, and the limits do not change under the step.
   - *Needs* [How does one name every point with yes and no?](topology.md#compact): The sequences of zeros and ones form a compact metric space.
   - *Needs* [How does one find three in a row?](numbers.md#additive): Roth's theorem.
   - *Needs* [What are the three theorems?](analysis.md#limit-integral): Fatou's lemma.
   - *Helped by* [Can one draw a whole number, all with the same chance?](probability.md#chance-means): Shares of sets of numbers are no probability. Here one draws not a number but what is seen from it.
   - *Helped by* [Can a point be nearly back after $n$, after $2n$ and after $3n$ steps?](#return): There a colouring became a point of a space. Here a set becomes a measure as well.
   - *Leads to* [How does one find three in a row?](numbers.md#additive): Three equally spaced numbers in every dense set, and a return at two equal steps in every motion that keeps a finite measure, are one theorem. The proof there finds the numbers with waves. The correspondence carries it in both directions.
   - *Leads to* [Which groups allow a mean?](groups.md#amenable): The integers have averages over long intervals, and this is why a dense set gives a measure that the shift keeps. Which other groups have such averages? The construction is alike there, and this page does not prove it.
   - Joins: [What must a dense set contain?](numbers.md#additive)
   - *For the writer:* The wrong turn is to use the shares themselves as a measure on the whole numbers. They need not exist, as in the opening, and even where they exist they need not add up over infinitely many sets, which prob.chance.false-frequency shows. Link it. The cure is to draw not a number but what is seen from it, and to ask only about finitely many places at a time. In the example the result is a surprise: the wild sequence becomes two points at rest, with the weights $\frac59$ and $\frac49$ or, along other lengths, $\frac19$ and $\frac89$. The proof uses two facts from elsewhere, and the page has to say so: ana.ergodic.invariant-mean (a), and Riesz's theorem that such a mean comes from a measure, which is quoted. For zeros and ones one can do without both. Choose the lengths by a diagonal argument so that the frequency of every word settles. These numbers fit together, and since a set of sequences that is given by a word is compact, the theorem of Carathéodory extends them to a measure. Take this way on the page, and name the other in the margin. Step 4 of the proof of the correspondence is the one that teaches most. It uses a theorem on numbers for every single point, and gets a theorem on motions. Do it in full for $k=2$. Part (b) of ana.ergodic.squares then takes two lines from the correspondence, so do not build the measure again. The atom on the squares counts from $1$ and the correspondence from $0$. Count from $0$ throughout. Szemerédi's theorem is the case of all lengths. State it and quote it. Roth's theorem is quoted too, from additive. Close with x.ana.recurrence.which-motion, whose second set shows what the measure does not see. Part (a) of x.ana.ergodic.differences is a drill. Its part (b) repeats the longest list from the page on times.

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

1. **What is a subshift?** 5 atoms.
2. **How complicated must a sequence be?** 5 atoms.
3. **When are two shifts the same?** 2 atoms.
   - *Needs, traced:* [Why is there one dominant direction?](linear.md#positive-matrices)

<a id="entropy-dyn"></a>

### How is disorder measured?

1. **How fast do orbits separate?** 3 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [Is there one margin for all points?](topology.md#compact) · [How is uncertainty measured?](probability.md#entropy) · [Why is there one dominant direction?](linear.md#positive-matrices)
   - *Missing, statement:* The variational principle: topological entropy is the supremum of the measure entropies. Both entropies are held and never compared.

<a id="hyperbolic-dyn"></a>

### What must happen when a map stretches and folds?

1. **What does a horseshoe contain?** 3 atoms.
   - *Needs, traced:* [When does repeating a step lead to a solution?](analysis.md#contraction) · [When is a map, up to new names for the points, the same as its linear part?](#fixed) · [Which points still come in when one direction pulls and another pushes?](#fixed) · [What does an invertible derivative give?](analysis.md#implicit)
2. **Why does chaos survive small changes?** 5 atoms.

<a id="complex-dyn"></a>

### What does iterating a quadratic polynomial draw?

1. **What is the Julia set?** 4 atoms.
   - *Needs, traced:* [Why does one square root pay for all real equations?](fields.md#adjoin) · [What can a function omit?](analysis.md#conformal) · [When do families of functions have limits?](analysis.md#conformal) · [Where can such a function be largest?](analysis.md#holomorphic) · [How does an integral count zeros?](analysis.md#residues)
2. **What does the critical point decide?** 4 atoms.
   - *Needs, traced:* [What is the Julia set?](#complex-dyn) · [When do families of functions have limits?](analysis.md#conformal) · [Can new coordinates turn a map exactly into multiplication by one number?](#fixed) · [What does self-similarity give?](#fractals) · [How much of such a function decides all of it?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [Where can such a function be largest?](analysis.md#holomorphic)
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
