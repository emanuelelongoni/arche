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
   - *Leads to* [What do the eigenvalues promise?](#fixed): Near a point that rests, the flow of a differentiable law is nearly linear. What do the eigenvalues say about it?
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): The linear flows of a finite-dimensional space are the maps $e^{tA}$. For them the rule for sums of times is the rule for exponents.
   - *Leads to* [Why does a symmetry conserve something?](physics.md#conserved): A flow can also consist of symmetries. If it leaves the Lagrange function of a motion unchanged, it gives a quantity that is kept.
   - *Leads to* [What can be lifted?](topology.md#coverings): The third step of the proof wraps the line round a circle. The theorem on coverings goes the other way and unwinds every path on the circle.
   - *For the writer:* The wrong turn is that every step which can be undone can be filled in to a flow. The step $x\mapsto-x$ on the line breaks it, and it breaks at one place: on the way from $1$ to $-1$ the point has to pass $0$, and at $0$ it would have to stay. In the plane the same step is half a turn. Show both side by side. This is the picture of the page. The proof on the three kinds of orbits has one idea, that the times of return form a group, and one fact from elsewhere, nt.approx.line-subgroups: a subgroup of the line consists of the multiples of one number or is dense. Its short proof may be folded in. The opening is part (a) of x.top.orbits.two-photographs. Keep the parts (b) and (c) for the end. Doubling is no moment of a flow because it joins points. The page may close the inquiry with this, and with the table: tail, cycle and never coming back on the one side, and rest, circle and line on the other.

## Orbits

Points, circles and intervals.

<a id="fixed"></a>

### What happens near a point that stays put?

If the derivative has no eigenvalue of absolute value one, the linear part tells which points come in, which leave, and what the motion looks like up to a continuous change of names. If all eigenvalues are smaller, everything near comes in at a geometric rate. If one is larger, some points as near as you like go away. On the unit circle the derivative says nothing. There one has to look at the next term, or find a height that cannot rise.

*What belongs here.* A reading belongs if it asks what a map or a flow does near one resting point or one cycle. That a resting point exists has inquiries of its own, on contractions and in topology. What happens when the map itself is changed belongs to families, for example to maps of an interval. Whole regions of saddles belong to hyperbolic dynamics.

1. **What does one number say about a point at rest?** 2 atoms.
   - *Answer:* It says whether the point pulls or pushes. If the derivative at the resting point is smaller than one in absolute value, near points come in, each step multiplying the distance by about this number. If it is larger, they are pushed away. A whole cycle has one such number too, the product of the derivatives along it.
   - *Opening:* Type any number and press the cosine key again and again. After some fifty presses the display stands still at $0.7390851$. Now press cosine and double, again and again. Here too there is a number that stays put, near $1.0299$. Start with $1.03$ and watch: $1.0300$, $1.0296$, $1.0303$, $1.0292$, $1.0310$, and a dozen rounds later the display is far away. What is the difference between the two resting points?
   - *Afterwards the reader can* decide from the derivative whether a fixed point of a function attracts or repels, and prove it
   - *Afterwards the reader can* tell how many steps one more correct digit costs
   - *Afterwards the reader can* compute the multiplier of a cycle and explain why every point of the cycle gives the same number
   - *Afterwards the reader can* give functions with the derivative one that attract, that repel, and that do one on each side
   - *Needs* [When does a repeated step come back to where it began?](#first-orbits): Orbits, fixed points and cycles.
   - *Needs* [How does one calculate with slopes, and what do they force?](analysis.md#derivative-first): The derivative, the chain rule and the mean value theorem.
   - *Helped by* [When does repeating a step lead to a solution?](analysis.md#contraction): There a contraction is shown to have a fixed point. Here the point is given, and one asks only what is near it.
   - *Leads to* [How slowly does an orbit arrive when the derivative is one?](#fixed): With the derivative one the function $x-x^3$ still attracts. How fast?
   - *Leads to* [Can a point attract everything and still let near points run away?](#fixed): Here the points that come in never go far on the way. Must that be so?
   - *Leads to* [How does Newton's method find a root?](analysis.md#contraction): Newton's method is made so that the multiplier at the root is $0$. That is why the number of correct digits doubles.
   - *Leads to* [What does period three imply?](#interval): When a multiplier passes through $-1$, a cycle of length two can branch off. What other cycles does an interval map have?
   - *For the writer:* The wrong turn is that a resting point which exists will also be found by repeating the step. The doubled cosine breaks it. Its multiplier at $1.0299$ is about $-1.71$. Draw the cobweb for both. The heart is that the quotient $\frac{f(x)-p}{x-p}$ is nearly $f'(p)$, and nothing else is used, not even continuity elsewhere. For cycles let the reader first compute the derivative of $f^2$ at both points of a cycle with two points and see that the two numbers are equal. The logistic maps of top.dynamics.eg-first-doubling give the numbers. Close with x.top.fixed.cosine-key.
2. **How slowly does an orbit arrive when the derivative is one?** 1 atoms.
   - *Answer:* Like a negative power of the time. If the step takes away about $cx^{q+1}$, then $x_n$ is about $(qcn)^{-1/q}$, whatever the start was. One more digit then costs a fixed factor in the number of steps and not a fixed number of them.
   - *Opening:* Press the sine key instead of the cosine key. After three hundred presses the display is still near $0.1$. Begin with $0.5$, with $1.5$ or with $3$: after a thousand presses you see $0.0544$, $0.0546$ and $0.0511$. After a hundred thousand presses all three show $0.00548$. Where did the start go, and what is this number?
   - *Afterwards the reader can* find how fast an orbit tends to zero from the first term that the step loses
   - *Afterwards the reader can* explain why the start is forgotten
   - *Afterwards the reader can* estimate how many steps are needed for a given accuracy
   - *Needs* [What does one number say about a point at rest?](#fixed): The multiplier, and that the number one decides nothing.
   - *Needs* [How well does a polynomial follow a function?](analysis.md#derivative-first): The first terms of a function near a point.
   - *Leads to* [When is a map the same as its linear part?](#fixed): Halving is fast and the sine is slow. Are they still the same motion under other names?
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): The proof watches $x^{-q}$ because this is what grows evenly under the law $x'=-cx^{q+1}$. For a linear law it is the logarithm that changes evenly.
   - *For the writer:* The wrong turn is that a convergent process gains its digits at a steady rate. Let the reader guess from a table of $n$ and $x_n$ that $nx_n^2$ settles near $3$. The proof is short and rests on one idea, the change of units $u=x^{-q}$: each step adds nearly the same amount to $u$, and a sequence with nearly equal increases grows like the time. Tell where the idea comes from, namely from the differential equation. Do $x-x^2$ by hand first, where $u=\frac1x$ and $nx_n\to1$. Say that the theorem is about one side of the point. Close with x.top.fixed.sine-key.
3. **Can a point attract everything and still let near points run away?** 2 atoms.
   - *Answer:* On a circle, yes. All points can move round in one direction to the only resting point, and those that start just behind it have to go all the way round. On the line, no. The way back would lead past another resting point, and by the intermediate value theorem some near point would be caught there.
   - *Opening:* On a round track there is one gate. All runners run in the same direction, and the nearer to the gate, the slower. Only at the gate itself nobody moves. Every runner arrives at the gate in the end. Would you say that the gate holds those who are near it?
   - *Afterwards the reader can* keep apart that near points stay near and that near points arrive in the end
   - *Afterwards the reader can* prove that on the line the second implies the first
   - *Afterwards the reader can* say what a common time of arrival has to do with it
   - *Needs* [What does one number say about a point at rest?](#fixed): The words stable, attracting and repelling, and maps with the multiplier one.
   - *Needs* [Why is no value skipped?](analysis.md#continuity): The intermediate value theorem.
   - *Needs* [Where does an orbit go if it never repeats?](#first-orbits): If an orbit of a continuous map converges, its limit is a fixed point. Compact spaces.
   - *Leads to* [What do the eigenvalues promise?](#fixed): In the plane one number is not enough. What takes its place?
   - *Leads to* [What is a rotation number?](#circle): The map of the track is a homeomorphism of the circle with a fixed point. What if a homeomorphism of the circle has none?
   - *For the writer:* The wrong turn is to define a stable point as one to which the near points tend. The track breaks it. Write the map down as $x\mapsto x+\frac1{10}(1-\cos2\pi x)$ and draw its graph under the diagonal of the unit square, where it touches the diagonal only in the corners. The theorem on the line surprises, because nothing is asked of the map but continuity, and it may jump over $p$ in every step. The proof has two halves. First no near point moves away, because the orbit would have to come back. Then an interval is built that the map does not leave, with the square $f\circ f$ controlling what lies on the other side. Draw the second half. The common time is Dini's idea in another dress. The example in the plane, ana.plane-flows.false-attracting, has the same picture with a circle in it that attracts from both sides. Close with x.top.fixed.every-second-step.
4. **What do the eigenvalues promise?** 6 atoms.
   - *Answer:* For a map: if all eigenvalues of the derivative have an absolute value less than one, every near point comes in at a geometric rate, though perhaps not from the first step on. One eigenvalue outside the unit circle is enough to send some points away that start as near as you like. For a differential equation the real parts take the place of the absolute values, with zero in the place of one, since the map after one unit of time has the eigenvalues $e^\mu$.
   - *Opening:* Repeat the step $(x,y)\mapsto(\frac x2+100y,\frac y2)$. From $(0,1)$ it leads to $(100,\frac12)$, then to $(100,\frac14)$, and then to $(75,\frac18)$. The start had the length $1$. Can one still say, without computing on, that everything will die out?
   - *Afterwards the reader can* decide the fate of the points near a fixed point of a map or an equilibrium of a differential equation from the eigenvalues
   - *Afterwards the reader can* choose a norm in which a linear map with small eigenvalues shrinks every vector
   - *Afterwards the reader can* prove that one eigenvalue outside the unit circle spoils stability
   - *Afterwards the reader can* multiply the derivatives along a cycle before asking for eigenvalues
   - *Needs* [What does one number say about a point at rest?](#fixed): The case of one variable.
   - *Needs* [Can a point attract everything and still let near points run away?](#fixed): What it means to hold and to attract.
   - *Needs* [What takes the place of the slope?](analysis.md#best-linear): The derivative as a linear map.
   - *Needs* [What do the powers of a matrix do in the long run?](linear.md#exponential): The powers of a matrix tend to zero exactly if all eigenvalues have an absolute value less than one.
   - *Needs* [What changes when time does not come in steps?](#first-orbits): A flow, and the step that belongs to a fixed time.
   - *Helped by* [When does a distance come from a length?](analysis.md#nearness): In a space of finite dimension any two norms agree about what is near.
   - *Leads to* [How does one see that a motion dies out without solving it?](#fixed): On the unit circle the eigenvalues promise nothing. Is there another way to see that a motion dies out?
   - *Leads to* [Which points still come in at a saddle?](#fixed): One eigenvalue outside spoils stability, but perhaps some points still come in. Which?
   - *Leads to* [What can be reached and what can be seen?](analysis.md#control): Can one choose a force so that all eigenvalues get negative real parts?
   - *Leads to* [When does a chain settle?](linear.md#positive-matrices): The matrix of a chance process has the eigenvalue one, and the others decide how fast it settles.
   - *For the writer:* The wrong turn is that small eigenvalues shrink every vector in every step. The opening breaks it. After the third step the lengths decrease. Then the idea: choose the norm that fits the map. It adds up the lengths of the whole future, and one step takes away the first term. The second theorem has one picture, the double cone around the directions that grow: a point in it stays in it and moves outwards. Do both for maps and do not repeat them for flows. top.fixed.flow-by-steps explains why the real part replaces the absolute value. top.fixed.equilibrium uses this once in full: the map after one unit of time has the derivative $e^A$. For ana.ode.linearise, the case in which all real parts are negative, the library has another proof, by a quadratic form. Quote it. ana.plane-flows.instability does the plane by hand and can be linked. The refuted claim on cycles is the place where matrices do not commute: on the line the product decides as well, but there small factors make a small product. The portraits of ana.plane-flows.linear belong in one figure. Close with x.top.fixed.last-years-food.
5. **How does one see that a motion dies out without solving it?** 2 atoms.
   - *Answer:* One finds a height with its only low point at the resting point that never rises along the motion. Then the point holds what is near. If the height falls at every step, the point also attracts. This works where the eigenvalues are silent, and no orbit has to be computed.
   - *Opening:* Each step turns the plane by a quarter and multiplies the distance $r$ from the origin by $1-r^2$. Another map turns in the same way and multiplies the distance by $1+r^2$. At the origin both have the same derivative, a quarter turn. Will a point near the origin come in, and what would you look at to find out?
   - *Afterwards the reader can* prove stability by a height, for maps and for differential equations
   - *Afterwards the reader can* say where the proof uses compactness and that a step is continuous
   - *Afterwards the reader can* find out where the orbits end when the height sometimes stands still
   - *Needs* [What do the eigenvalues promise?](#fixed): What the eigenvalues decide, and what they leave open.
   - *Needs* [How can one know the end without following the way?](#first-orbits): A quantity that never grows along the orbits finds the limit set.
   - *Needs* [Where does an orbit go if it never repeats?](#first-orbits): The limit set of an orbit in a compact space.
   - *Leads to* [Why does a symmetry conserve something?](physics.md#conserved): Sometimes a height does not fall at all, but is kept for ever. Where do such quantities come from?
   - *Leads to* [Where does a bounded solution end up?](#plane-flow): Without a height a bounded solution in the plane still cannot end up just anywhere.
   - *For the writer:* The wrong turn is that a height which never rises must bring the point to rest. The quarter turn with a constant distance breaks it, and so does the closing problem, where whole axes consist of cycles. Picture: a bowl, with the water line drawn at a height below the lowest point of its rim. For a map there is one trap that a flow does not have. A single step could jump over the rim, and continuity at the resting point forbids it. For the opening let the reader try the eigenvalues first, find $i$ and $-i$ for both maps, and then be asked for a quantity. Lyapunov's theorem for differential equations is from 1892. The proof for differential equations is the same, with the derivative of the height along a solution in place of its change in one step, so quote ana.plane-flows.lyapunov. Do not give a method for finding heights, because there is no general one. Close with x.top.fixed.two-that-swap.
6. **When is a map the same as its linear part?** 5 atoms.
   - *Answer:* If no eigenvalue of the invertible derivative lies on the unit circle, there is a continuous change of names near the point that turns the map into its linear part. Such a change of names may distort every speed. If it is to have an invertible derivative at the point, the eigenvalues can be read off again, and the change of names need no longer be possible to that quality.
   - *Opening:* Halve a number again and again, and it falls to zero like $2^{-n}$. Press the sine key again and again, and it falls like $\sqrt{3/n}$. After a hundred steps the first is smaller than the size of an atom, and the second is about $0.17$. Can the two be one and the same motion, with the points only named differently?
   - *Afterwards the reader can* build a conjugacy by prescribing it on one step and carrying it on
   - *Afterwards the reader can* sort the maps that multiply by a number up to continuous changes of names
   - *Afterwards the reader can* say what a hyperbolic matrix is, split the space into its two parts and state the theorem of Hartman and Grobman with its hypotheses
   - *Afterwards the reader can* explain why a differentiable change of names keeps the eigenvalues
   - *Needs* [When do two motions differ only in the names of the points?](#first-orbits): What it means that two systems are conjugate.
   - *Needs* [How slowly does an orbit arrive when the derivative is one?](#fixed): How the orbits of the sine arrive.
   - *Needs* [What do the eigenvalues promise?](#fixed): Norms that fit a linear map, and the splitting of the space by the eigenvalues.
   - *Needs* [When does repeating a step lead to a solution?](analysis.md#contraction): A contraction of a complete space has exactly one fixed point.
   - *Leads to* [Which points still come in at a saddle?](#fixed): The change of names carries the stable space to a set of points that come in. Is this set a smooth curve?
   - *Leads to* [Can the change of coordinates be perfect?](#fixed): What if the map has a complex derivative? Then the change of names can be much better than continuous.
   - *Leads to* [Why does chaos survive small changes?](#hyperbolic-dyn): The global theorem says that small changes of a hyperbolic linear map do not matter. The same is true of whole chaotic sets.
   - *For the writer:* The wrong turn is that a continuous change of names keeps speeds. The opening breaks it. First let the reader build the conjugacy of the opening: choose any names on the interval from $\sin1$ to $1$, and the rest is forced. Then the seven kinds of multiplication show what a homeomorphism can see. Only then come the matrices. In the proof of the global theorem the conjugacy is the fixed point of a contraction, and it is found with the two parts of the space treated in opposite directions of time. Say clearly that $F$ is continuously differentiable near the point, that the derivative is invertible and that everything is local. top.hyperbolic-dynamics.false-smooth needs dimension three for its example. What it reports about dimensions one and two is quoted there and not proved. Close with x.top.fixed.seven-kinds.
7. **Which points still come in at a saddle?** 1 atoms.
   - *Answer:* Those whose whole orbit stays near the point. They form a smooth piece of a surface that touches the directions in which the linear part shrinks and has the same dimension. All other points near it leave the neighbourhood at some time.
   - *Opening:* Repeat the step $(x,y)\mapsto(\frac x2,2y+x^2)$. Its linear part halves $x$ and doubles $y$, so one expects the points with $y=0$ to come in. Start at $(1,0)$: you get $(\frac12,1)$, then $(\frac14,\frac94)$, and you are thrown out. Is there any point with $x=1$ that comes in?
   - *Afterwards the reader can* find the curve of the points that come in for a simple map
   - *Afterwards the reader can* say what the theorem on the stable manifold claims, and for which points
   - *Afterwards the reader can* find an orbit by a fixed point theorem, with the future as the unknown
   - *Needs* [When is a map the same as its linear part?](#fixed): Hyperbolic matrices, their two spaces and the norms that fit them.
   - *Needs* [When does repeating a step lead to a solution?](analysis.md#contraction): A contraction of a complete space has exactly one fixed point.
   - *Needs* [What takes the place of the slope?](analysis.md#best-linear): The derivative as a linear map.
   - *Leads to* [What does a horseshoe contain?](#hyperbolic-dyn): The points that come in and the points that go out can meet again far from the saddle. What follows?
   - *Leads to* [What does an invertible derivative give?](analysis.md#implicit): The smoothness of the curve comes from the implicit function theorem, used for whole sequences. What does an invertible derivative give in general?
   - *For the writer:* The wrong turn is that the stable set is the line of the eigenvector. The opening breaks it. Let the reader try $y=cx^2$ and find $c=-\frac47$. The proof by Perron asks not for a point but for a whole orbit: the part that shrinks is computed forwards from the start, and the part that grows is computed backwards from the future. Do parts (a) and (b) in full. Part (c), that the graph is smooth, uses the implicit function theorem in a space of sequences and may be folded in. Say that a point which leaves the small ball may come back later and tend to the saddle. It is not in the local set. Close with x.top.fixed.find-the-curve, whose part (d) shows a term that no polynomial change of coordinates of the form $y+cx^2$ removes.
8. **Can the change of coordinates be perfect?** 2 atoms.
   - *Answer:* For a map with a complex derivative, yes, if the multiplier is neither zero nor of absolute value one. There is exactly one holomorphic coordinate with derivative one in which the map is a multiplication, and it is a limit that one can write down. If the multiplier is zero, there is a coordinate in which the map is a pure power.
   - *Opening:* Begin with $t=0$ and repeat $t\mapsto\sqrt{\frac{1+t}2}$. The numbers tend to $1$. Multiply the distance from $1$ by $2$, and in each later step by four times as much as before: $2$, $2.343$, $2.436$, $2.459$, $2.465$. The numbers settle near $2.4674$, and this is $\frac{\pi^2}4$. Where does a circle come from in this calculation?
   - *Afterwards the reader can* find the coordinate in which a holomorphic map is a multiplication, as a limit and in simple cases by a formula
   - *Afterwards the reader can* prove that there is only one
   - *Afterwards the reader can* explain why the same limit can fail for multipliers of absolute value one
   - *Needs* [When is a map the same as its linear part?](#fixed): Changes of coordinates, and that differentiable ones keep the multiplier.
   - *Needs* [What does complex differentiability say about directions?](analysis.md#holomorphic): What a complex derivative is.
   - *Leads to* [When is there a change of coordinates?](#circle): If the multiplier lies on the unit circle, the answer depends on how well its angle can be approximated by fractions.
   - *Leads to* [What is the Julia set?](#complex-dyn): The coordinates live near one point. What does the map do with the rest of the plane?
   - *For the writer:* The wrong turn is that the coordinate must be guessed. It is the limit of $\lambda^{-n}f^n$, and the opening is this limit for the map $2t^2-1$ at its fixed point $1$ with the multiplier $4$, read backwards. There the coordinate is $(\arccos t)^2$ up to the sign, because the map doubles an angle and so multiplies its square by four. Ask the reader to find this before the theorem. The proof of convergence needs that $s^2<|\lambda|$, and this is where the quadratic error is used. State the result of Morera's theorem that a uniform limit of holomorphic functions is holomorphic. Link the uniqueness to the comparison of coefficients. Close with x.top.fixed.guess-the-coordinate, whose last part returns to the opening.

<a id="circle"></a>

### When is a map of the circle a rotation in disguise?

1. **Where does an irrational rotation send a point?** 4 atoms.
   - *Needs, traced:* [What does a continued fraction give?](numbers.md#continued) · [May one integrate in either order?](analysis.md#limit-integral)
2. **What is a rotation number?** 3 atoms.
   - *Needs, traced:* [Where does an irrational rotation send a point?](#circle)
3. **When is there a change of coordinates?** 3 atoms.
   - *Needs, traced:* [What is a rotation number?](#circle) · [Where does an irrational rotation send a point?](#circle)
4. **What do families of circle maps do?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What is a rotation number?](#circle) · [Why is no value skipped?](analysis.md#continuity) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [How rigid is such a function?](analysis.md#holomorphic)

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

1. **What is a subshift?** 5 atoms.
2. **How complicated must a sequence be?** 5 atoms.
3. **When are two shifts the same?** 2 atoms.
   - *Needs, traced:* [Why is there one dominant direction?](linear.md#positive-matrices)

<a id="entropy-dyn"></a>

### How is disorder measured?

1. **How fast do orbits separate?** 3 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [How do local facts become finite ones?](topology.md#compact) · [How is uncertainty measured?](probability.md#entropy) · [Why is there one dominant direction?](linear.md#positive-matrices)
   - *Missing, statement:* The variational principle: topological entropy is the supremum of the measure entropies. Both entropies are held and never compared.

<a id="hyperbolic-dyn"></a>

### What must happen when a map stretches and folds?

1. **What does a horseshoe contain?** 3 atoms.
   - *Needs, traced:* [When does repeating a step lead to a solution?](analysis.md#contraction) · [When is a map the same as its linear part?](#fixed) · [Which points still come in at a saddle?](#fixed) · [What does an invertible derivative give?](analysis.md#implicit)
2. **Why does chaos survive small changes?** 5 atoms.

<a id="complex-dyn"></a>

### What does iterating a quadratic polynomial draw?

1. **What is the Julia set?** 4 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin) · [What can a function omit?](analysis.md#conformal) · [When do families of functions have limits?](analysis.md#conformal) · [How rigid is such a function?](analysis.md#holomorphic) · [How does an integral count zeros?](analysis.md#residues)
2. **What does the critical point decide?** 4 atoms.
   - *Needs, traced:* [What is the Julia set?](#complex-dyn) · [When do families of functions have limits?](analysis.md#conformal) · [Can the change of coordinates be perfect?](#fixed) · [What does self-similarity give?](#fractals) · [How rigid is such a function?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic)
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
