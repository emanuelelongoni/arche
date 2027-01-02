<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Analysis

A river: one source, the line without gaps; three channels, the derivative, the integral and the complex variable; and a delta where the equations are.

## First words

Distances, limits and linear approximation, from their definitions.

<a id="nearness"></a>

### What does it mean to be near?

It means that a distance is small, and a distance is any function of two points that obeys three laws. From these laws alone one gets limits, continuous maps, and sequences that settle among their own members. A distance on vectors that does not change under shifts and grows in proportion comes from a length. Whether a settling sequence has a limit depends on the space. If limits are missing, they can be added, in essentially one way.

*What belongs here.* A reading belongs if it speaks about distances and norms and uses neither derivatives nor integrals in its theorems. What remains when only the open sets are kept is asked in *Open sets*, and what complete spaces do for equations in *Repeating a step*.

1. **What can be said with distances alone?** **Exists:** `dev.ana.near.limits.distances-alone`. 3 atoms.
   - *Answer:* Where a sequence settles, whether its members settle among themselves, and how a map treats points that are close together. A map can promise this at each point, everywhere at once, or in proportion. These are three different promises, and each is what one kind of argument needs.
   - *Opening:* Call two integers close if their difference can be halved many times without leaving the integers. Then $2,4,8,16,\ldots$ comes closer and closer to $0$, and the sums $1,\ 1+2,\ 1+2+4,\ldots$ come closer and closer to $-1$. The three laws of a distance hold here too.
   - *Afterwards the reader can* check that a given function of two points is a distance
   - *Afterwards the reader can* prove that limits are unique and that convergent sequences are Cauchy sequences, in any metric space
   - *Afterwards the reader can* tell a continuous, a uniformly continuous and a Lipschitz map apart, and test the first two with sequences
   - *Afterwards the reader can* decide whether two distances on a set have the same limits
   - *Leads to* [When does a distance come from a length?](#nearness): Some distances come from a length of vectors.
   - *Leads to* [What is left of distance when only the open sets are kept?](topology.md#opens): Two distances with the same limits have the same open sets. What remains if one keeps the open sets and forgets the distance?
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): Call two whole numbers close if their difference can be divided by $2$ many times. With a prime $p$ in the place of $2$ the integers with this distance have gaps, and filling them gives the $p$-adic integers. The $p$-adic numbers come from the fractions in the same way.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): If two whole numbers are close when their difference can be halved often, every ball is a coset, such as $5 + 8\mathbb{Z}$. Each point of the ball is its centre, because each element of a coset can name it.
   - *Leads to* [When does repeating a step lead to a solution?](#contraction): A map of a complete space into itself that shortens all distances by a common factor less than 1 has exactly one fixed point, if the space is not empty.
   - *Leads to* [What inside a ring shows that it is a product?](rings.md#split-ring): Square $5$ again and again: $5, 25, 625, \dots$ Now call integers close if their decimal digits agree for long, read from the last one. The last digits settle, and lead to a number $e$ with endless digits to the left, in the ring of compatible remainders modulo $10, 100, 1000, \dots$ There $e^2 = e$, and $e$ is neither $0$ nor $1$. Such an element splits a commutative ring into a product.
   - *For the writer:* What the definitions are for: for limits continuity is enough, uniform continuity is enough to keep Cauchy sequences although the points move, and a Lipschitz constant bounds errors in proportion. Say this when the three are defined. The word complete is explained here, because a witness uses it, and has its own reading later. Say what an open set is: around each of its points it contains a ball. In the example the definition uses the largest power $2^v$ that divides an integer other than $0$, and gives $0$ the size $0$; say that $v$ is the number of halvings. Recall for the reader what a least upper bound is, and that a nonempty set of real numbers that is bounded above has one. The square root breaks the bound in proportion at $0$, where the graph starts vertically. Picture: the integers from 0 to 15 as the leaves of a binary tree, in which two leaves are close if their paths from the root stay together for long. The paths read the binary digits from the last one on.
2. **When does a distance come from a length?** **Exists:** `dev.ana.near.unit-ball.no-dents`. 3 atoms.
   - *Answer:* When every shift moves all points equally far, and $t$ times a shift moves them $|t|$ times as far. The triangle inequality then says that the vectors of length at most one form a convex set. In finite dimension all lengths give the same limits, and in the space of continuous functions they do not.
   - *Opening:* Ask the map on your telephone what you can reach in fifteen minutes. It colours a star, with arms along the fast roads. In a city on squared paper a step leads to one of the four next corners. The corners within ten steps fill a diamond. If a step may also go along one of the two diagonals of a square, they fill a hexagon, and with both diagonals a square. Now let every way in the plane be allowed, every place be like every other, and a part of a way cost the same part of its price. Why can a star not occur then?
   - *Afterwards the reader can* recognise the distances that come from a norm
   - *Afterwards the reader can* draw the unit ball of a norm in the plane, and take a formula that is positive for each vector except $0$ and grows by the factor $|t|$ if the vector is multiplied by $t$, and decide from a drawing of its unit ball whether it is a norm
   - *Afterwards the reader can* compare two norms by constants, and prove that constants exist in finite dimension
   - *Afterwards the reader can* find two norms on a space of functions that disagree about limits
   - *Needs* [What can be said with distances alone?](#nearness): Distances, limits, and two distances with the same limits.
   - *Needs* [What do columns, functions and sequences have in common?](linear.md#adding-scaling): Vector spaces, with functions as vectors.
   - *Needs* [When does a family give every vector exactly one name?](linear.md#basis): Coordinates with respect to a basis.
   - *Helped by* [What can one do with points when none of them is zero?](geometry.md#affine): Points and shifts. A distance belongs to the points, and a length to the shifts.
   - *Leads to* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): The limits of a space of functions depend on the norm, and with some norms they are missing.
   - *Leads to* [How is the shadow of a vector computed?](linear.md#nearest): If the length comes from an inner product, the point of a subspace with a finite basis that is nearest to a vector can be calculated: add the parts of the vector along an orthonormal basis of the subspace.
   - *Leads to* [What do few points decide?](geometry.md#helly): The unit ball of a length is convex. Convex sets have a law of their own: if at least three, but finitely many, lie in the plane and any three of them have a common point, then all have one.
   - *For the writer:* Name the torsor here. Points have no length, and their differences do, so a norm on the shifts is what a distance amounts to if it respects the shifts and grows in proportion. The page may say "affine space" and need not speak of groups; for readers who know groups the word torsor is explained in [[grp.actions.torsor]]. The proof by compactness uses that a bounded sequence of numbers has a convergent subsequence, [[ana.line.bolzano-weierstrass]]; say it in words before the proof. The second proof needs that complete subsets are closed, so it belongs to the next reading. Convexity is defined in the statement itself. The inequality of Cauchy and Schwarz gives the triangle inequality for the usual length and may be quoted ([[ana.ineq.cauchy-schwarz]]). The integral in the refuted claim is the area under a continuous curve. The page uses that it respects sums and multiples, that a larger function has a larger integral, that $\int_0^1x^n\,dx=\frac1{n+1}$, and that a continuous function $f\ge0$ which is not $0$ everywhere has a positive integral. Problem: x.ana.near.hexagon. Picture: the four sets of points at length at most one, drawn into each other.
3. **What if points come closer and closer, and there is nothing where they should meet?** **Exists:** `dev.ana.near.nested.nowhere-to-meet`. 4 atoms.
   - *Answer:* Then the space is not complete. Completeness can be said in three ways. Every Cauchy sequence has a limit. Nonempty closed sets that shrink to size zero, one inside the other, have a common point. In a normed space, every sum of vectors whose lengths have a finite sum converges. Inside a complete space the complete subsets are the closed ones.
   - *Opening:* Take ramps that rise from 0 to 1, always beginning at the middle of an interval, and make them steeper and steeper. The areas between any two late ramps are as small as one likes. The ramps ought to have a limit, and it has a jump. Among the continuous functions there is nothing where they should meet.
   - *Afterwards the reader can* decide for familiar spaces whether they are complete
   - *Afterwards the reader can* pass from Cauchy sequences to shrinking sets and to series, and back
   - *Afterwards the reader can* choose a subsequence with short steps, and turn it into a series
   - *Afterwards the reader can* prove in a second way that all norms on a space of finite dimension are equivalent, from the completeness of the scalars alone
   - *Afterwards the reader can* explain why completeness is not decided by the limits alone
   - *Needs* [What can be said with distances alone?](#nearness): Cauchy sequences.
   - *Needs* [When does a distance come from a length?](#nearness): Norms, and the space of continuous functions.
   - *Needs* [In how many ways can one say that the line has no gaps?](#line-gaps): The line is complete, said in several ways.
   - *Leads to* [Can what is missing be added?](#nearness): If something is missing, one can try to add it.
   - *Leads to* [When does repeating a step lead to a solution?](#contraction): In a complete space that is not empty a map into itself that shortens all distances by a common factor less than 1 has exactly one fixed point. So an equation of this form has a solution.
   - *Leads to* [Can countably many thin sets fill the plane?](topology.md#baire): A nonempty complete space is not a union of countably many closed sets that contain no ball. The proof puts closed balls inside each other, with radii that go to $0$, and completeness gives them a common point.
   - *For the writer:* Completeness is what one needs in order to define a point by approximation without knowing it beforehand. The attempt that fails without it is to take the limit of a Cauchy sequence, and the ramps show the failure. The proof by hyperplanes uses only that the scalars are complete. It is the reason to show the theorem on finite dimension a second time, and the comparison says what each proof would need over other fields. Say what a closed set is by balls and by sequences, as [[ana.near.closed]] does. Problem: x.ana.near.nested-balls, where the radii need not tend to $0$. Picture: a nest of closed sets with the points of a sequence, and beside it the ramps with the jump.
4. **Can what is missing be added?** **Exists:** `dev.ana.near.completion.the-horizon`. 5 atoms.
   - *Answer:* Yes. Every metric space lies densely in a complete one, with its distances kept, and between any two such spaces there is exactly one map onto the other that keeps all distances and fixes the given points. The completion is known by its maps. A uniformly continuous map into a complete space has exactly one continuous extension to the completion, and this is uniformly continuous. Sums and multiples extend too, so a normed space becomes a Banach space.
   - *Opening:* Put the numbers $1,2,3,\ldots$ at the places $1,\frac12,\frac13,\ldots$ and measure distances there. The large numbers crowd together at a place where no number stands. Add one point there, and the space is complete. In what sense is this point forced?
   - *Afterwards the reader can* build the completion from Cauchy sequences, and from functions
   - *Afterwards the reader can* extend a uniformly continuous map, and find a continuous one that does not extend
   - *Afterwards the reader can* prove that two completions are the same from what they do for maps
   - *Afterwards the reader can* carry the operations of a normed space over to its completion
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Complete spaces and their closed subsets.
   - *Needs* [What can be said with distances alone?](#nearness): Uniformly continuous maps keep Cauchy sequences.
   - *Helped by* [What does a product know of its factors?](categories.md#uniqueness): A completion is known by the maps out of it, a product by the maps into it. The proof that there is only one is the same: a map there, a map back, and only the identity does what the identity does.
   - *Helped by* [What is missing between the fractions?](#line-gaps): The rational numbers are the oldest example.
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): Let the difference of two different fractions be $\frac ab$ in lowest terms, and let the prime $p$ divide $a$ exactly $k$ times and $b$ exactly $m$ times. Give them the distance $p^{m-k}$. The completion of the fractions for this distance is the field of $p$-adic numbers.
   - *Leads to* [What does it mean to be free on something?](categories.md#free-forget): By [[ana.near.completion-arrows]] the completion is known by the maps out of it, as a free group is.
   - *Leads to* [What fills the gaps between functions?](#limit-integral): The continuous functions on $[0,1]$ with the norm $\int_0^1|f(x)|\,dx$ have a completion that one can describe. It consists of the integrable functions, where functions that are equal almost everywhere count as one.
   - *For the writer:* Two ideas are met here. The first is the universal property. A completion is known up to one isometry by the maps out of it, and [[ana.near.completion-arrows]] (b) says that for a distance-preserving map into a complete space this property forces the image to be dense. The second is that every step of the construction is a choice that does not matter in the end. The proof with functions embeds a space into bounded functions, which form a complete space, as its first step shows. Explain "dense" by sequences: every point is a limit of points of the subset. Words such as "category" are not needed. Say that the first proof assumes the real numbers, so it does not make them out of nothing. Problem: x.ana.near.one-point, which is also the opening. Picture: the points $1,\frac12,\frac13,\ldots$ on a line with an empty circle at 0, and a second line with the graph of a function that jumps at $\sqrt2$.

<a id="exchange"></a>

### When may two limits be exchanged?

When one of them is reached at one pace, in a complete space. Many statements of analysis have this form, because continuity, derivatives, integrals and infinite sums are limits. For each of them the question is where the common pace comes from. For a sum it comes from one series of numbers that bounds the terms, for a derivative from a bound for the slopes, and for an integral with a parameter from a closed bounded rectangle.

*What belongs here.* A reading belongs if its theorems exchange two limits by means of uniform convergence, or of one finite part that serves for all, for functions with values in a metric space or a Banach space. How rich the uniform limits of polynomials are, and how bad a limit can be, is asked in *What survives when functions converge, and what is lost?* What can be done with much less than uniform convergence, for the integral of Lebesgue, is asked in *When may a limit pass through an integral?*

1. **Does it matter which limit is taken first?** **Exists:** `dev.ana.exchange.limits.syrup-and-water`. 4 atoms.
   - *Answer:* In general it does. It does not if one of the two limits is uniform, the other exists for each member of the sequence, and the values lie in a complete space. Then one member of the sequence, chosen late enough, stands for all later ones at all points together, and the other limit can be taken for this one member. So a uniform limit of continuous maps is continuous, and the bounded maps into a complete space form a complete space.
   - *Opening:* Take a glass with one part of syrup and three parts of water. Pour in more and more water, and the share of syrup tends to 0. Pour in more and more syrup, and the share tends to 1. What is the share of syrup if there is infinitely much of both? With $m$ parts of syrup and $n$ parts of water the share is $\frac m{m+n}$, and this has no answer until one says which quantity grows first.
   - *Afterwards the reader can* find both iterated limits of a table of numbers, and give a table where they differ
   - *Afterwards the reader can* tell pointwise from uniform convergence, and refute uniform convergence with a moving point
   - *Afterwards the reader can* prove the theorem on the exchange of two limits, with the choices in the right order
   - *Afterwards the reader can* deduce that a uniform limit of continuous maps is continuous
   - *Afterwards the reader can* prove that the bounded maps into a complete space form a complete space with the supremum distance
   - *Needs* [What can be said with distances alone?](#nearness): Limits, Cauchy sequences and continuous maps in a metric space.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Complete spaces and their closed subsets.
   - *Leads to* [May one add infinitely many numbers in any order?](#exchange): An infinite sum is a limit, so adding a table by rows or by columns is an exchange.
   - *Leads to* [Why is uniform convergence the right notion?](#function-limits): Distance and convergence for the continuous functions on a closed interval.
   - *Leads to* [Can polynomials imitate every function?](#function-limits): Uniform limits of polynomials are continuous. On a closed bounded interval the converse is a theorem of Weierstrass.
   - *Leads to* [Can what is missing be added?](#nearness): The space of bounded functions is complete, and there every metric space finds room for its missing points.
   - *For the writer:* Begin with the table and only then define the two kinds of convergence, as the condition that the attempt to compare the two orders asks for. The heart is the order of the choices in [[ana.exchange.limits.proof]], first the late index, then the nearness of the point. Say that continuity of a uniform limit is an instance. The direct proof is shown because it does not need a complete target. The laws of the supremum should be recalled. Say in words that a point $a$ may be approached from $D$ if every ball around it meets $D$. The theorem of Dini is only quoted, for the reader who asks when pointwise convergence is enough. Problem: x.ana.exchange.table. Pictures: the strip around the graph of the limit, with a late graph inside it and the tent that always leaves it, and the table $\frac m{m+n}$ as a shaded square with the two edges in different colours.
2. **May one add infinitely many numbers in any order?** **Exists:** `dev.ana.exchange.double-sum.coins-and-debts`. 3 atoms.
   - *Answer:* Yes, if all finite parts have a bounded sum of absolute values. Then rows first, columns first and every other order give one total. And if one series with a finite sum bounds all rows of a table term by term, a limit of the rows may be taken in each term. Without a bound something can move away along the rows and be missing in the end.
   - *Opening:* Lay a coin in row 1, column 1, another in row 2, column 2, and so on, and write a debt of one coin to the right of each. In every row stand one coin and one debt, so every row is worth nothing. In every column but the first stand one debt and one coin, so these are worth nothing too. But the first column holds a coin and no debt. Is the whole table worth nothing, or one coin?
   - *Afterwards the reader can* find a table whose rows and columns have different totals
   - *Afterwards the reader can* prove that a table with bounded finite sums of absolute values has one total
   - *Afterwards the reader can* bound the terms of a series of functions by numbers, and conclude that its sum is continuous
   - *Afterwards the reader can* pass a limit into an infinite sum, and say which bound allows it
   - *Afterwards the reader can* evaluate a double series by adding it in the other order
   - *Needs* [Does it matter which limit is taken first?](#exchange): The exchange of two limits, one of them uniform.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Absolutely convergent series of vectors in a complete space.
   - *Needs* [How can one see whether an infinite sum has a value?](#series): A series of positive numbers under a convergent one converges.
   - *Helped by* [May the terms of an infinite sum be moved?](#series): One series and its rearrangements, for numbers.
   - *Leads to* [May one differentiate a limit?](#exchange): Series of functions are differentiated term by term.
   - *Leads to* [What are the three theorems?](#limit-integral): One function with a finite integral bounds all others. This is the bound of this reading for integrals in the place of sums.
   - *Leads to* [May one integrate in either order?](#limit-integral): The same question for integrals over a rectangle.
   - *Leads to* [What does the zeta function know?](numbers.md#pnt): A sum over all whole numbers is added in another order, by their factorisations.
   - *For the writer:* The three theorems have one idea. A finite part carries nearly everything, for all orders or for all rows at once. The proof of [[ana.exchange.termwise-limit]] reads the row number as the point $\frac1n$ that approaches $0$, and so it is the theorem of the first reading. The remark with the direct proof is the shorter way, and the page should let the reader see that both choose the same things in the same order. The example uses the binomial theorem and that $\sum\frac{r^k}{k!}$ converges. Do not call its sum $e^x$ before this has been said to be the definition or a known fact. Problem: x.ana.exchange.all-powers. Picture: the table of coins and debts, with squares of growing size drawn into it, each cutting off one debt.
3. **May one differentiate a limit?** **Exists:** `dev.ana.exchange.derivative.stairs-and-diagonal`. 3 atoms.
   - *Answer:* Not because the functions converge, however well. It is enough that the slopes converge at one pace. Then the functions do so too, if they converge at one point of a bounded interval. A bound for the slopes is a bound for all difference quotients, whatever the step is, and this makes one of the two limits uniform. An integral may be differentiated with respect to a parameter if the function and its slopes in the direction of the parameter are continuous on a closed rectangle.
   - *Opening:* Fold a strip of paper to a sharp corner. A smooth curve can follow the corner so closely that the eye sees no difference, and another curve more closely still. Take curves that are symmetric, like the corner. Then all have slope 0 at the tip, and the corner has no slope there. The heights agree in the limit, and the slopes do not.
   - *Afterwards the reader can* give smooth functions that converge uniformly to a function with a corner
   - *Afterwards the reader can* prove that a limit may be differentiated if the derivatives converge uniformly, and say where the mean value inequality enters
   - *Afterwards the reader can* decide for a series of functions whether it may be differentiated term by term
   - *Afterwards the reader can* differentiate an integral with respect to a parameter, and use it to find an integral
   - *Needs* [Does it matter which limit is taken first?](#exchange): The exchange of two limits, one of them uniform.
   - *Needs* [May one add infinitely many numbers in any order?](#exchange): A series of numbers that bounds a series of functions.
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): Derivatives, their rules and the mean value theorem.
   - *Needs* [What does the sign of a slope say?](#derivative-first): A bound for the derivative bounds the growth, also for vectors as values.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The integral, and how it undoes the derivative.
   - *Leads to* [What does a power series do at its border?](#series): Inside the circle a series of numbers bounds the terms. At the border this bound can fail, and other arguments are needed.
   - *Leads to* [Which areas can be calculated?](#riemann-integral): The integral of $e^{-x^2}$ can be found by differentiating with respect to a parameter.
   - *Leads to* [What is a distribution?](#distributions): One can also change what a function, a limit and a derivative mean, so that every limit in the new sense may be differentiated.
   - *Leads to* [How bad can a function be?](#continuity): Most continuous functions have a slope at no point, although each of them is a uniform limit of polynomials on a closed bounded interval.
   - *For the writer:* Integrals come first here, with [[ana.integral.uniform-limit]], because they are easy. For continuous functions the integral of a difference is at most its largest value times the length. Then ask the same for slopes and show the corner. In the proof the mean value inequality is used for the difference $f_m-f_n$, and the reader should see why two members are compared and not one member with the limit, whose derivative is not known to exist. Say what the derivative of a function with vectors as values is, one component at a time for the complex numbers. Uniform continuity on a closed bounded rectangle is quoted from [[ana.contract.compact]] and said in words. Problem: x.ana.exchange.logarithm. Pictures: the hyperbolas above the corner with their slopes below in a second picture, and a rectangle over which the slopes $\partial_tf$ form a surface.

<a id="operators"></a>

### What is a space whose points are maps?

It is a normed space like any other, if one measures a linear map by the least factor that is enough for all vectors. Continuous linear maps are exactly those with a finite factor. They can be added, composed and approximated, so one can solve equations between maps by series. If the maps take numbers as values, they are measurements, and there are enough of them to know every vector.

*What belongs here.* A reading belongs if its theorems speak about bounded linear maps between normed spaces and need only the definition of completeness and Hahn and Banach's theorem, which is quoted. What completeness forces on a family of such maps, and which unit balls are compact, is asked in *What goes wrong in infinitely many dimensions?* What an operator is made of is asked in the inquiries on spectra.

1. **When is a linear map continuous?** **Exists:** `dev.ana.operators.bounded.hairs-breadth`. 3 atoms.
   - *Answer:* Exactly when it stretches all vectors by at most a fixed factor. For this it is enough that it is continuous at one point. In finite dimension every linear map is of this kind, and on every space without a finite basis some linear map is not. For one linear equation the difference can be seen in the solutions. They form a closed set, or they come near every point.
   - *Opening:* Draw a curve over the interval from 0 to 1 that never rises higher than a hair's breadth. How steep can it be at its right end? As steep as one likes. So a tiny change of a function may change its slope at a point by a huge amount, although the slope depends linearly on the function.
   - *Afterwards the reader can* decide whether a given linear map is bounded, and compute its norm in simple cases
   - *Afterwards the reader can* prove that continuity at one point gives a bound for all vectors
   - *Afterwards the reader can* compute the norm of a matrix for the largest entry and for the sum of the entries as length
   - *Afterwards the reader can* give a linear map that is not continuous, and say why the space must have infinite dimension
   - *Needs* [When does a distance come from a length?](#nearness): Norms, and why all norms on a space of finite dimension give the same limits.
   - *Needs* [What can be said with distances alone?](#nearness): Continuous maps and Lipschitz maps.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Closed sets, by balls and by sequences.
   - *Needs* [What may a linear map do on a basis?](linear.md#basis): A linear map is known by its values on a basis, and these can be prescribed.
   - *Needs* [Why is there always a basis?](linear.md#basis): Every space has a basis, also one of infinite dimension.
   - *Leads to* [What can one do in a space whose points are maps?](#operators): The bounded maps form a normed space of their own.
   - *Leads to* [Do measurements see all of a vector?](#operators): Bounded maps into the scalars, and how many of them there are.
   - *Leads to* [Does every solvable equation have a small solution?](#banach): Between complete spaces a linear map is continuous as soon as its graph is closed.
   - *Leads to* [What does positivity add?](linear.md#nearest): With an inner product every vector gives a bounded functional, by the inequality of Cauchy and Schwarz.
   - *For the writer:* The word bounded is unfortunate and should be explained when it is defined, since no linear map except $0$ is bounded on the whole space. The example with the value at a point shows that boundedness belongs to the norms and not to the formula. That every space has a basis is quoted from [[lin.coords.between]], with the axiom of choice named. In the last theorem let the reader find the correction $x-\frac{f(x)}{f(y)}y$. Pictures: the unit square and its image under the matrix of the example, inside the smallest square that contains it, and the curves $x^n$ with their tangents at 1.
2. **What can one do in a space whose points are maps?** **Exists:** `dev.ana.operators.exponential.carousel`. 2 atoms.
   - *Answer:* One can take limits. If the target is complete, so is the space of maps, because a limit of linear maps on the unit ball is again linear. And as the norm of a composition is at most the product of the norms, a power series can be formed from a map. The exponential series solves the equation $x'=Ax$ for every bounded linear map $A$ of a complete space.
   - *Opening:* The equation $x'=ax$ says that something grows in proportion to itself, and $x=e^{ta}x_0$ solves it. Now let two quantities act on each other, each changing at a rate that depends linearly on both. Then $x$ is a vector and $a$ is a matrix. Can one still write $e^{ta}$?
   - *Afterwards the reader can* prove that the bounded maps into a complete space form a complete space
   - *Afterwards the reader can* bound the powers of a map, and prove with such bounds that a series of maps converges
   - *Afterwards the reader can* solve $x'=Ax$ with the exponential series, and prove that there is no other solution
   - *Afterwards the reader can* say where commuting maps are needed in $\exp(A+B)=\exp(A)\exp(B)$, and give two matrices for which it fails
   - *Needs* [When is a linear map continuous?](#operators): Bounded linear maps and their norm.
   - *Needs* [May one add infinitely many numbers in any order?](#exchange): Double series and absolutely convergent series of vectors.
   - *Needs* [May one differentiate a limit?](#exchange): Differentiating a series term by term.
   - *Leads to* [What does an invertible derivative give?](#implicit): The geometric series of a map inverts every map of a complete space that is close to an invertible one.
   - *Leads to* [What is the exponential of an unbounded operator?](#evolution): The equations of heat and of waves have the same form, with maps that are not bounded.
   - *Leads to* [Why is a spectrum never empty?](#spectral-ana): The numbers for which a map minus a multiple of the identity has no inverse.
   - *Leads to* [What takes the place of the slope?](#best-linear): The derivative of a map is a point of this space.
   - *For the writer:* The completeness proof should look at a linear map as a function on the unit ball. It then follows from the theorem on bounded functions, and only linearity of the limit is new. In the exponential the reader has met all three exchanges before and should be asked to name each. State that the product rule for differentiable functions holds for $\exp(-tA)y(t)$. Problem: x.ana.operators.volterra, in which $\|T^n\|=\frac1{n!}$ although $\|T\|^n=1$. Picture: the arrows of the equation $x'=Ax$ in the plane for the matrix of a quarter turn, with circles as solutions.
3. **What is the length of a vector if a subspace counts as zero?** **Exists:** `dev.ana.operators.quotient.free-rides`. 1 atoms.
   - *Answer:* It is the distance from the subspace. If the subspace is closed, this is a norm on the quotient, and a bounded map that kills the subspace passes through the quotient with the same norm. A quotient of a complete space is complete. If the subspace is not closed, all its limits are counted as zero too.
   - *Opening:* Two people compare endless lists of measurements and agree that errors which fade away do not matter. When are two lists far apart for them? The beginning of a list says nothing, and a single large entry says nothing. What remains is the largest size to which the differences come as close as one likes, again and again.
   - *Afterwards the reader can* compute the length of a class as a distance from a closed subspace
   - *Afterwards the reader can* pass a bounded map through a quotient, and prove that its norm does not change
   - *Afterwards the reader can* prove completeness of a quotient with absolutely convergent series
   - *Afterwards the reader can* find the closure of a subspace of sequences
   - *Needs* [When is a linear map continuous?](#operators): Bounded linear maps and their norm.
   - *Needs* [Does it matter which limit is taken first?](#exchange): The bounded sequences form a complete space.
   - *Needs* [Can what is missing be added?](#nearness): Dense subsets and completions.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Closed subsets, and absolutely convergent series as a test for completeness.
   - *Needs* [How can a whole subspace be made zero?](linear.md#adding-scaling): The quotient of a vector space by a subspace.
   - *Leads to* [How is the shadow of a vector computed?](linear.md#nearest): With an inner product the distance from a subspace of finite dimension is reached at exactly one point.
   - *Leads to* [How do the cosets form a group?](groups.md#quotient-group): The classes $x + U$ are the cosets of $U$ in the group of vectors under addition. In any group, the rule $(aN)(bN) = abN$ makes the cosets of a subgroup $N$ a group exactly if $N$ is normal.
   - *Leads to* [Do measurements see all of a vector?](#operators): The norm of a functional, and whether it is reached.
   - *For the writer:* The reader knows the algebraic quotient, so recall it in one sentence. New is the length, and the proof lives from representatives that are nearly as short as the class allows. The shortest one need not exist. An example can be made from the next reading: for the functional $f$ of [[ana.operators.false-attained]] the distance of $x$ from the kernel of $f$ is $|f(x)|$, and it is not reached if $f(x)\ne0$. Say that the statement on maps is the universal property, with the norms added. Problem: x.ana.operators.far-from-zero, which is also the opening. Picture: parallel lines in the plane, the classes, with the distances between them for two different norms.
4. **Do measurements see all of a vector?** **Exists:** `dev.ana.operators.dual-norm.stick-in-the-dark`. 2 atoms.
   - *Answer:* Yes. For every vector except zero there is a linear measurement of norm one that shows its full length, and so two vectors with the same measurements are equal. This follows from the theorem of Hahn and Banach, by beginning on the line through the vector. Hence a space sits inside the space of measurements of its measurements. A map between spaces carries measurements backwards, and has the same norm there.
   - *Opening:* Let light fall at a right angle on a line, and look at the shadow of a stick on it. The shadow may be short although the stick is long. Turn the line, and when it is parallel to the stick the shadow has the full length. Is there always such a line, also in a space of functions or of sequences?
   - *Afterwards the reader can* prove that every vector except zero has a functional of norm one that shows its length
   - *Afterwards the reader can* give a functional that does not reach its norm on the unit ball
   - *Afterwards the reader can* describe a completion of a normed space with functionals
   - *Afterwards the reader can* compute with the transpose of a map, and prove that it has the same norm
   - *Needs* [When is a linear map continuous?](#operators): Bounded functionals.
   - *Needs* [What can one do in a space whose points are maps?](#operators): The bounded functionals form a complete space.
   - *Needs* [Can what is missing be added?](#nearness): Completions, built in two other ways.
   - *Helped by* [What does a subspace become among the measurements?](linear.md#dual): The distance of a vector $x$ from a closed subspace $H$ is the largest $|f(x)|$ for functionals $f$ of norm at most $1$ that vanish on $H$. All linear functionals that vanish on $H$ form its annihilator.
   - *Leads to* [What may a new measurement show?](#banach): The theorem of Hahn and Banach is proved there, with its geometric form.
   - *Leads to* [What do ever finer stripes tend to?](#banach): The unit ball of a dual space is compact in a weaker sense.
   - *Leads to* [Why does only the second dual come for free?](linear.md#dual): In finite dimension the second dual gives the space back.
   - *For the writer:* The theorem of Hahn and Banach is quoted as [[ana.duality.extension]], and the page should say so at once and say what it promises. Two suprema meet here, and the difference between them is the point of the refuted claim. For a given vector the best functional exists, and for a given functional the best vector may not. The transpose turns arrows round, $(TS)^*=S^*T^*$, and the map into the second dual is defined without a choice. The last part of the theorem says that it fits together with every bounded map. The word "natural" may be used in its everyday sense. Picture: the unit ball of a norm in the plane with a line that touches it, which is the functional of a boundary point.

<a id="best-linear"></a>

### What is a derivative, if not a slope?

It is the linear map that a map follows near a point, with an error that is small even in comparison with the step. In one variable this linear map is multiplication by the slope. In general it takes steps to steps, and it is a point in a space of linear maps, so one can ask whether it, too, changes differentiably. With this reading the rules of calculus become shorter, and the chain rule says that approximations can be composed.

*What belongs here.* A reading belongs if its theorems speak about the derivative between normed spaces and need neither an inverse function nor an integral over a surface. What an invertible derivative gives is asked in *When can an equation be solved for some of its variables?* The derivative of a function of one variable, with its sign and its extreme values, is asked in *What does the derivative know about the function?*

1. **What takes the place of the slope?** **Exists:** `dev.ana.linearise.derivative.step-that-vanished`. 3 atoms.
   - *Answer:* A bounded linear map. It is determined by the map and the point, and it does not depend on the choice among equivalent norms. A bounded linear map is its own derivative at every point. The derivative of a composition is the composition of the derivatives, and every bounded bilinear product is differentiated by the same rule, with the factors kept in their order.
   - *Opening:* Square a matrix $A$, then change $A$ by a little matrix $H$ and square again. The difference is $AH+HA+H^2$. The last term is tiny. For numbers the first two are $2AH$, and for matrices they need not be. So what is the derivative of $A^2$?
   - *Afterwards the reader can* read off the derivative of a map by expanding $f(a+h)$ and sorting by the size of the terms
   - *Afterwards the reader can* compute derivatives along lines, and explain why they do not suffice
   - *Afterwards the reader can* use the chain rule and the product rule for maps between any normed spaces
   - *Afterwards the reader can* differentiate powers and inverses of matrices
   - *Needs* [When is a linear map continuous?](#operators): Bounded linear maps and their norm.
   - *Needs* [What can one do in a space whose points are maps?](#operators): Bounded linear maps can be composed, and they form a normed space.
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): The derivative in one variable.
   - *Helped by* [What can one do with points when none of them is zero?](geometry.md#affine): Points and shifts. A map takes points to points, and its derivative takes shifts to shifts.
   - *Leads to* [How far apart can two maps with the same derivative be?](#best-linear): What a derivative on a whole set says about the map.
   - *Leads to* [Is it enough to know how a map changes along the axes?](#best-linear): How one recognises a differentiable map from formulas.
   - *Leads to* [What does an invertible derivative give?](#implicit): If a map of $\mathbb R^n$ to itself is continuously differentiable and its derivative at a point can be inverted, the map can be inverted near this point.
   - *Leads to* [What is a best point on a surface?](#implicit): Let $f$ and $g$ be continuously differentiable functions, and look for a greatest or least value of $f$ among the points with $g = 0$. If there is one at a point where $Dg$ is not $0$, then $Df$ is a multiple of $Dg$ there.
   - *Leads to* [What does complex differentiability say about directions?](#holomorphic): The same condition with complex linear maps.
   - *Leads to* [What must a construction do to maps?](categories.md#same-everywhere): By the chain rule the derivative turns a composite into a composite. It also turns the identity into the identity. This alone shows: if a differentiable map has a differentiable inverse, its derivatives are invertible, so both spaces have the same dimension.
   - *For the writer:* Begin with the matrix and let the reader sort the terms before the definition comes. Say at once that $Df(a)$ acts on shifts, and that $f'(a)=Df(a)1$ in one variable. The proofs are those of one variable, and the page should ask at each step what has replaced the product of numbers. For the inverse it is quoted that among the bounded linear maps of a complete normed space to itself, our matrices included, those with a bounded inverse form an open set on which the inverse is continuous, [[ana.contract.perturbation]], and for the square root near $1$ the inverse function theorem, [[ana.contract.inverse-function]]. At the reflection $S$ the derivative of the square kills some directions, and a whole curve of square roots of $1$ runs there. The inner product in the examples is the one of [[lin.rail.inner]]. Problems: x.ana.linearise.lengths, and part (a) of x.ana.linearise.power. Part (b) of the latter belongs to the next reading, and part (c) to the last. Pictures: a small grid and its image under $z\mapsto z^2$, with the image of the linear approximation laid over it, and the ridge over the parabola with the lines through the origin.
2. **How far apart can two maps with the same derivative be?** **Exists:** `dev.ana.linearise.antiderivatives.two-altimeters`. 2 atoms.
   - *Answer:* On a non-empty connected open set they differ by a constant. So the maps with a given derivative, if there are any, form an affine space over the constants, and one value picks out one of them. The reason is a bound along segments. A map moves no farther than its derivative allows.
   - *Opening:* You know the velocity of a train at every moment, but not where it started. Then you do not know where it is, but you know how far it has come. Two people who assume different starting points disagree about every place and agree about every distance. If the record of the velocity has a gap in time, one starting point is not enough.
   - *Afterwards the reader can* bound the distance of two values by the derivative along the segment
   - *Afterwards the reader can* prove that a map with derivative zero on a connected open set is constant
   - *Afterwards the reader can* describe all antiderivatives when one is known, and explain the constant of integration as a choice of origin
   - *Afterwards the reader can* find the mistake in "all antiderivatives of $\frac1x$ are $\ln|x|+c$"
   - *Needs* [What takes the place of the slope?](#best-linear): The derivative between normed spaces and the chain rule.
   - *Needs* [What does the sign of a slope say?](#derivative-first): A bound for the speed bounds the distance, also for vector values.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The integral of a continuous real function on an interval gives an antiderivative.
   - *Needs* [What can one do with points when none of them is zero?](geometry.md#affine): Affine spaces, where points have differences and no zero.
   - *Helped by* [What does one solution of a linear equation tell about all the others?](linear.md#adding-scaling): If a linear equation has a solution, all its solutions are this one plus the solutions for the right side zero. For the equation $Df = g$ on a connected open set the solutions for zero are the constants.
   - *Leads to* [What can integrals of differential forms detect?](topology.md#cohomology): Prescribe two continuously differentiable functions $p$ and $q$ on an open set of the plane as the partial derivatives of an unknown function. Then $\partial_y p = \partial_x q$ is necessary. If this holds, there is an antiderivative near each point. If there is none on the whole set, the holes of the set are the reason.
   - *Leads to* [When does a law of change fix the future?](#contraction): If the derivative depends on the value too, one value still decides, under a condition.
   - *Leads to* [What does an invertible derivative give?](#implicit): The bound with a linear map subtracted is what makes the inverse function theorem work.
   - *For the writer:* The reader has used "$+c$" since school. Say that the antiderivatives form a torsor under the constants, in the words of affine spaces, and that for a continuous function on an interval a definite integral is a difference of two values of any antiderivative, so that the choice cancels. The mean value theorem as an equation fails for a motion in the plane, as [[ana.deriv.false-vector]] shows, and only the inequality survives. Say in words what a connected open set is. Picture: the graphs of all antiderivatives of one function, as one curve shifted up and down, and beside it the graphs for a set in two pieces with two independent shifts.
3. **Is it enough to know how a map changes along the axes?** **Exists:** `dev.ana.linearise.partials.fog-on-the-mountain`. 1 atoms.
   - *Answer:* Not at one point. Both partial derivatives of a function may exist everywhere although it is not continuous. It is enough if all partial derivatives exist near the point and are continuous at the point. Then the way to a nearby point can be made along the axes, one coordinate at a time, and the errors are small on each piece.
   - *Opening:* A landscape is known only from two walks through one point, one going north and one going east. Both paths are level at this point. Is the ground level there? Along the diagonal there might be a gorge that neither walk has met.
   - *Afterwards the reader can* compute the derivative of a map from its partial derivatives, and say when this is allowed
   - *Afterwards the reader can* give a function with partial derivatives everywhere that is not continuous
   - *Afterwards the reader can* prove the theorem by changing one coordinate at a time
   - *Needs* [What takes the place of the slope?](#best-linear): The derivative and derivatives along lines.
   - *Needs* [How far apart can two maps with the same derivative be?](#best-linear): A bound for the derivative bounds the change.
   - *Leads to* [Does it matter in which direction one differentiates first?](#best-linear): Differentiate twice, along two axes.
   - *Leads to* [What does complex differentiability say about directions?](#holomorphic): Four partial derivatives and two equations between them.
   - *For the writer:* Compare with the ridge over the parabola from the first reading. There all lines were not enough, here two are not. Let the reader find where the continuity of the partial derivatives enters, namely on the second edge, which does not begin at $a$. Picture: the box from $a$ to $a+h$ with the path along its edges, and the level lines of $\frac{xy}{x^2+y^2}$. Without the origin each of them is made of rays.
4. **Does it matter in which direction one differentiates first?** **Exists:** `dev.ana.linearise.symmetric.four-corners`. 1 atoms.
   - *Answer:* Not at a point where the derivative is itself differentiable. Then the second derivative is a symmetric bilinear map. It is a limit. Shrink the two sides of a parallelogram by the factor $t$, take the values at its four corners with alternating signs, and divide by $t^2$. The corners do not know which side came first. If only the two mixed partial derivatives exist, they may differ.
   - *Opening:* The change of a change. Walk east and see how the height of the ground changes, then ask how this change itself changes if you begin a little farther north. Now do it the other way round. Both questions compare the same four points. So must the answers agree?
   - *Afterwards the reader can* read the second derivative as a bilinear map
   - *Afterwards the reader can* prove its symmetry with the alternating sum over four corners
   - *Afterwards the reader can* compute a function whose mixed partial derivatives differ at a point, and say which hypothesis fails
   - *Afterwards the reader can* recognise the two orders of differentiation as two iterated limits
   - *Needs* [Is it enough to know how a map changes along the axes?](#best-linear): Partial derivatives.
   - *Needs* [How far apart can two maps with the same derivative be?](#best-linear): The bound along a segment, with a linear map subtracted.
   - *Needs* [Does it matter which limit is taken first?](#exchange): Two limits taken in two orders.
   - *Leads to* [What can integrals of differential forms detect?](topology.md#cohomology): For a rule $p\,h + q\,k$ in the plane one calls $\partial_xq - \partial_yp$ its derivative, as a differential form. If the rule is itself the derivative of a function with continuous second derivatives, this is $0$, by the symmetry.
   - *For the writer:* Say how a linear map with linear maps as values becomes a bilinear map. The proof shrinks both sides at the same pace, so that there is only one limit, and exchanging the sides changes nothing. The derivative of $Df$ at the one point $a$ bounds the errors at all points of the small parallelogram. The two iterated limits are compared with this one limit separately. No continuity of the second derivative is needed, which is more than the usual theorem in textbooks says. Picture: the parallelogram with the signs plus and minus at its corners, seen once from each side.
5. **How does a volume begin to change?** **Exists:** `dev.ana.linearise.determinant.percents-add`. 1 atoms.
   - *Answer:* At the rate of the trace. Near the identity the determinant is one plus the trace of the change, up to terms of second order, because a box changes first by one edge at a time. Along an exponential this rate stays proportional to the volume. So the determinant of $\exp(A)$ is $e^{\operatorname{tr}A}$.
   - *Opening:* Every point of a fluid moves with a velocity that depends linearly on its place. Mark a small box in it. It is stretched in one direction, squeezed in another, and becomes slanted. Will its volume grow?
   - *Afterwards the reader can* differentiate the determinant at an invertible matrix by changing one column at a time
   - *Afterwards the reader can* explain from the derivative of the determinant why the diagonal sum of a matrix does not depend on the basis
   - *Afterwards the reader can* compute the determinant of an exponential without computing the exponential
   - *Needs* [What takes the place of the slope?](#best-linear): The derivative of a map on a space of matrices.
   - *Needs* [What can one do in a space whose points are maps?](#operators): The exponential of a map.
   - *Needs* [How far apart can two maps with the same derivative be?](#best-linear): A map on an interval with derivative zero is constant.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The determinant and the trace of a linear map.
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): The stream with the velocity $Ax$ is a linear law of change, and $e^{tA}$ solves it. There one learns to find these solutions, and $\det(e^{tA}) = e^{t\operatorname{tr}A}$ appears again.
   - *Leads to* [What does a determinant do to volume?](#measure): The absolute value of the determinant as a factor for the size of every measurable set.
   - *For the writer:* The definition of the trace in [[lin.volume.trace]] changes one vector at a time, and the reader should recognise the product rule in it. This is the reason for that definition. Read the modules there as real or complex vector spaces. The terms with one $H$ are the diagonal sum in one basis, and the determinant does not depend on the basis, so neither does its derivative. Then the formula at an invertible map follows by moving to the identity. By [[ana.operators.exponential]] (d) a point $x_0$ of the fluid is at $\exp(tA)x_0$ at the time $t$, so $\exp(tA)$ moves the edges of the box. For drops of any shape the factor is quoted. Picture: a unit square that becomes a parallelogram under $1+\varepsilon H$, with the two thin strips and the tiny corner.

## The line and its limits

The source.

<a id="line-gaps"></a>

### What does it mean that the line has no gaps?

Sort the positive fractions into those whose square is less than 2 and the others. There is no last one on one side and no first one on the other, and nothing in between. The real numbers are what one gets if every such border is a number. This one demand gives roots, limits of rising sequences and points in nested intervals, and it can be said in several ways that amount to the same. Two ordered fields that meet it can be matched in exactly one way.

*What belongs here.* A reading belongs if it speaks about the order and the numbers themselves and uses neither series, except for the total length of a list of intervals, nor continuous functions, nor distances between points of other spaces in its theorems. What survives of the demand when only a distance is left is asked in *Near and complete*, and what continuous functions make of it in *What must a continuous function on an interval do?*

1. **What is missing between the fractions?** **Exists:** `dev.ana.line.supremum.the-missing-border`. 6 atoms.
   - *Answer:* Borders. The fractions with a square less than 2 have upper bounds among the fractions, but no least one. The gap has no width, and still something is missing. In the real numbers every set that is not empty and has an upper bound has a least one. From this alone it follows that there are square roots, that no number is infinitely large, that the fractions lie everywhere, that a rising sequence under a ceiling settles, and that closed intervals inside each other have a common point.
   - *Opening:* Halve a sheet of A4 paper, and you get a sheet of the same shape. So one is told. But 297 by 210 has the ratio $\frac{99}{70}$, and the half has $\frac{140}{99}$. The first is a little too long, and the second a little too short. Take any sheet with sides in whole millimetres that is less than twice as long as it is wide. Of the sheet and its half one is too long and the other too short. Halving throws it over a border at which no sheet stands.
   - *Afterwards the reader can* find a better fraction on the same side of the border, for the number 2 and for others
   - *Afterwards the reader can* find the least upper bound of a set, or show that there is none in a given system of numbers
   - *Afterwards the reader can* use a least upper bound in a proof, by showing that otherwise one could move it
   - *Afterwards the reader can* prove that a sequence has a limit before calculating it, and say why the calculation alone is not enough
   - *Afterwards the reader can* tell which nests of intervals must have a common point
   - *Helped by* [What can be said with distances alone?](#nearness): Limits. The page recalls what it needs.
   - *Helped by* [What do the quotients in Euclid's algorithm know?](numbers.md#approximations): The same sheet of paper, cut into squares.
   - *Leads to* [In how many ways can one say that the line has no gaps?](#line-gaps): Least upper bounds, rising sequences, nested intervals. Do they all say the same?
   - *Leads to* [Can what is missing be added?](#nearness): If only a distance is left, missing points can still be added, in essentially one way.
   - *Leads to* [What do fixed points know about the space?](#contraction): A problem finds a fixed point for a map that need not be continuous, with a least upper bound in the place of a contraction.
   - *Leads to* [How can every number be given a name in whole numbers?](numbers.md#approximations): The fractions on both sides of the border, found by cutting squares.
   - *For the writer:* One movement carries the page. Let $r=\frac pq>0$. Halving gives $\frac2r$, which is long side over short side only for $1\le r\le2$. *Growing* gives $\frac{p+2q}{p+q}=\frac{r+2}{r+1}$, and in whole numbers $(p+2q)^2-2(p+q)^2=-(p^2-2q^2)$. Both change the side. Growing and then halving gives $r'=\frac{2r+2}{r+2}$, which is the formula of [[ana.line.false-rational-supremum]]: it stays on its side and comes closer to the border, and since $r'^2-2=\frac{2(r^2-2)}{(r+2)^2}$ is less than half of $r^2-2$ in size, repeating it comes as close as one likes. From 1 by 1, growing gives 3/2, 7/5, 17/12, 41/29, 99/70, so A4 is the fifth. Backwards, growing means to cut off two squares, one of each size, and if a sheet had exactly the ratio $\sqrt2$, this would give smaller and smaller sheets in whole millimetres without end. So one movement shows, backwards, that the border is empty, and forwards, that nobody stands next to it. This proof is not among those of [[nt.approx.root-two]], and the page gives it in full. In the real numbers the same $r'$ shows that the least upper bound has the square 2. For $a>1$ take $r'=\frac{a(r+1)}{r+a}$; then $r'-r=\frac{a-r^2}{r+a}$ and $r'^2-a=\frac{a(a-1)(r^2-a)}{(r+a)^2}$. For $0<a<1$ take the root of $\frac1a$, and $0$ and $1$ are their own roots. The existence of the real numbers is assumed and the page says so. Define an ordered field in words: one can calculate and compare as usual. Say what convergence means in a margin note. The square of a fraction below 2 is meant for positive fractions. Problem: x.ana.line.monotone-map. Pictures: the sheet and its half laid over each other; the two heaps on the line, with the sheets jumping; a nest of intervals between a sheet and its half.
2. **In how many ways can one say that the line has no gaps?** **Exists:** `dev.ana.line.equivalent-forms.six-promises`. 7 atoms.
   - *Answer:* In at least six, and for ordered fields they amount to the same: least upper bounds, limits of rising sequences, common points of nested intervals, limits of Cauchy sequences, convergent subsequences of bounded sequences, and finitely many out of any covering of a closed interval by open sets. Two of them need the addition that no number is infinitely large. Each uses only a part of the structure: an order, a distance, or only open sets. So they can be carried to other spaces, and there not all of them agree. There is at most one ordered field that has these properties. That there is one is assumed here.
   - *Opening:* Take the sheets that begin with a square and come closer and closer to the right shape, and their halves on the other side. Among the fractions this one family breaks six promises at once. The ratios have no least upper bound. They rise under a ceiling and do not settle, although they settle among themselves. No selection of them settles. The intervals between a sheet and its half have no common point. And the rays that end at the sheets and at the halves cover everything from 1 to 2, but no finite number of them does. Is that six faults, or one?
   - *Afterwards the reader can* go from any one of the six forms to any other along a map of proofs
   - *Afterwards the reader can* prove a statement about an interval by halving, and by creeping from the left
   - *Afterwards the reader can* say which form still makes sense in a space with a distance only, or with open sets only
   - *Afterwards the reader can* show that intervals of small total length cannot cover a longer interval, and that the fractions can be covered so
   - *Afterwards the reader can* explain why it does not matter how the real numbers were made
   - *Needs* [What is missing between the fractions?](#line-gaps): Least upper bounds, and what follows from them.
   - *Helped by* [What can be said with distances alone?](#nearness): Cauchy sequences, for any distance.
   - *Helped by* [What does a product know of its factors?](categories.md#uniqueness): The real numbers are known by what they promise, as a product is known by the arrows into it. Two ordered fields without gaps can be matched in exactly one way that respects sums and products.
   - *Leads to* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Cauchy sequences need a distance only. What does the property say in a space without an order?
   - *Leads to* [When are there enough opens to tell points apart?](topology.md#opens): If open sets cover an interval with both its ends, finitely many of them already cover it. A set with this property, in any space of open sets, is called compact. In a Hausdorff space each compact set is closed.
   - *Leads to* [What is always larger?](logic.md#sizes): No list contains all real numbers, because short intervals round the listed numbers cannot cover a long one. Cantor's diagonal needs no line: no map from a set to the set of its subsets reaches every subset.
   - *Leads to* [What must a rule leave unchanged if it respects an order?](logic.md#order-laws): On the line, sets that are not empty and have an upper bound have a least one. If in an ordered set every subset has a least upper bound, each map of it to itself that keeps the order has a fixed point.
   - *For the writer:* The sheets of the page before are the thread: $r_n=1,\frac43,\frac75,\frac{24}{17},\ldots$ with the halves $\frac2{r_n}$. The length of coverings is a second scene. Open an umbrella over every fraction between 0 and 1 metre, the first 1 millimetre wide and each next one half as wide. No fraction gets wet, but every stretch longer than 2 millimetres contains a point that does. Do not call [[ana.line.length-cover]] a seventh form. It follows from the property, and the fractions violate it, but there are fields with gaps in which it holds. The atom [[ana.line.equivalent-forms]] has four forms. That the two others are equivalent to them in every ordered field is argued on the page and needs its own certificates: from nested intervals to subsequences by halving; from subsequences to Cauchy sequences, since a convergent subsequence draws all the terms along; from least upper bounds to coverings by creeping; and from coverings to least upper bounds: if a set $S$ with $a\in S$ and an upper bound $b$ has no least one, the rays below the elements of $S$ and the rays above the upper bounds of $S$ cover $[a,b]$. Of finitely many of them take the ends that lie in $S$, and $a$; the largest of these lies in none of them. Neither of the two needs the addition about infinitely large numbers. The proof map has one room for each form and one strut for each step. Say that in other spaces the forms part, and only name the place where it is shown. The remark that Cauchy sequences alone do not suffice is quoted from the atom. Uniqueness: a number is known by the fractions below it. That there is a complete ordered field is assumed; no atom makes one. Pictures: the sheets and halves with their rays; umbrellas; the map of the six forms.

<a id="series"></a>

### When does an infinite sum have a value, and may its terms be moved?

An infinite sum is the limit of its finite beginnings. If no term is negative, there are only two cases: the beginnings stay below a bound, and then there is a value, or they pass every bound. Which of the two it is can be found by comparing blocks of terms. If the sum of the sizes is finite, the terms may be moved and multiplied as in a finite sum. If it is not, a value can still exist, but it belongs to the order in which one adds, and another order gives another value.

*What belongs here.* A reading belongs if it asks for the value of one series of numbers, or whether there is one, by means of its partial sums. Tables of numbers and series of functions are added in *Two limits, one after the other*. Series that are only calculated with, without asking for a value, stand with the counting of choices and in *Series as a memory*. The comparison of a sum with an area needs the integral and is made in *Adding up what changes*

1. **How can one see whether an infinite sum has a value?** **Exists:** `dev.ana.series.blocks.over-the-edge`. 6 atoms.
   - *Answer:* Cut it into blocks. If no term is negative, the series has a value exactly if its partial sums stay below a bound, and for falling terms it is enough to look at the terms number 1, 2, 4, 8 and so on, each counted as often as its block is long. So $\sum\frac1n$ passes every bound, and $\sum\frac1{n^s}$ does not for $s>1$. A series whose terms shrink by a fixed factor lies under a geometric one. There is no slowest divergent series, so comparing with one of them does not find all the others.
   - *Opening:* Lay a book on the edge of a table and push it out until it is about to fall, half a book. Put another below it and push both. With enough books, can the top one lie wholly beyond the edge? Four are enough. And two whole books beyond? Three? How far can it go? With $n$ books, one on another, it is $\frac12\bigl(1+\frac12+\frac13+\cdots+\frac1n\bigr)$.
   - *Afterwards the reader can* say what the value of an infinite sum is, and find it for sums that collapse and for geometric ones
   - *Afterwards the reader can* show with blocks that a sum passes every bound, and say about how many terms are needed
   - *Afterwards the reader can* decide by comparison, by doubling blocks or by ratios whether a series of positive numbers has a value
   - *Afterwards the reader can* give a divergent series whose terms tend to 0, and a slower one for any that is given
   - *Afterwards the reader can* use a series with a finite sum of sizes although its signs are not known
   - *Needs* [What is missing between the fractions?](#line-gaps): A rising sequence under a ceiling has a limit.
   - *Helped by* [In how many ways can one say that the line has no gaps?](#line-gaps): Cauchy sequences of numbers. The page recalls what it needs.
   - *Helped by* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): The same statement on short steps, for any complete space.
   - *Leads to* [May the terms of an infinite sum be moved?](#series): Terms with different signs can help each other to a value. If the series has a value but the sum of the sizes is infinite, the order matters.
   - *Leads to* [What is $e$?](#series): One series that a geometric one bounds, and the number it defines.
   - *Leads to* [May one add infinitely many numbers in any order?](#exchange): All the numbers in an endless table are added.
   - *Leads to* [Which areas can be calculated?](#riemann-integral): The blocks become areas under a curve.
   - *Leads to* [Are the primes many or few?](numbers.md#primes-first): The sum of the reciprocals of all primes passes every bound, and so there are infinitely many primes.
   - *Leads to* [Does it depend on the dimension?](probability.md#walks): Whether a random walk comes back again and again is decided by the sum of the chances to be back after $n$ steps.
   - *For the writer:* The books are the thread of the page. The centre of gravity is the only physics that is used, and it should be said in one sentence: a pile falls if its common centre lies beyond the edge that holds it. The $k$-th book from the top gives $\frac1{2k}$. Four books give $\frac{25}{24}$ of a book. For two whole books one needs 31, for three 227, and for ten 272,400,600. All this holds for one book in each layer. With counterweights fewer are enough, three for one length, and the page must say so. Ask before the answer whether the reach has a bound. The blocks of Oresme and the test of Cauchy are one proof, and the test should be found from the sum and not announced. The comparison test for terms of any sign uses Cauchy's criterion, or the splitting into positive and negative parts. The test with ratios must name one fixed number $q<1$ such that from some place on the sizes of all ratios are at most $q$. The ratios of $\frac1n$ are less than 1 too, but come as close to 1 as one likes. The proof by odd and even terms is the second proof, and the map of the page joins the two with the tests. Problem: x.ana.series.missing-digit (without the digit 9 the sum of the reciprocals is at most 80). Pictures: the pile of books; the blocks as rectangles of area one half.
2. **May the terms of an infinite sum be moved?** **Exists:** `dev.ana.series.rearrangement.the-head-start`. 5 atoms.
   - *Answer:* Yes, if the sizes of the terms have a finite sum. Then every order gives the same value, and two such series can be multiplied by taking every term of the one with every term of the other. If a series of real numbers has a value but its sizes do not have a finite sum, then for every real number there is an order that gives this number. The positive terms alone pass every bound, and so do the negative ones, and one can steer between them.
   - *Opening:* Take 1 and give back a half, take a third and give back a quarter, and so on. In the end you hold a certain amount, between a half and one. Now do the same with the same numbers, but take twice before you give back once: 1 and a third, then minus a half, a fifth and a seventh, then minus a quarter. Every number comes once, as before. In the end you hold exactly one and a half times as much.
   - *Afterwards the reader can* show that a series with alternating signs and terms that fall to 0 has a value, and bound the error of a partial sum
   - *Afterwards the reader can* prove that a series with a finite sum of sizes may be rearranged
   - *Afterwards the reader can* steer a series that converges only by its signs to any given number
   - *Afterwards the reader can* multiply two series that have values, prove that it is enough if one of them has a finite sum of sizes, and say why the values alone do not guarantee that the product has one
   - *Afterwards the reader can* tell which step fails if a statement about finite sums is carried over to infinite ones
   - *Needs* [How can one see whether an infinite sum has a value?](#series): Series with positive terms, and comparison.
   - *Leads to* [May one add infinitely many numbers in any order?](#exchange): A table has many orders, by rows, by columns or by growing squares. The same condition makes all of them agree.
   - *Leads to* [What does a power series do at its border?](#series): Series that have a value only by their signs stand at the border of the circle.
   - *Leads to* [How does one converge without counting?](topology.md#convergence): If a sum has the same value in every order, take its finite parts as stages. Any two have a common later one, their union. The sums of these parts form a net that converges to the value, although nobody numbers the stages.
   - *Leads to* [What happens to objects when their series are multiplied?](combinatorics.md#series-memory): The rule $c_n = a_0b_n + a_1b_{n-1} + \cdots + a_nb_0$ multiplies two sums. It also counts pairs of objects of total size $n$, if $a_i$ and $b_i$ count the objects of size $i$. For this nothing has to converge.
   - *For the writer:* The opening is the witness of [[ana.series.false-rearrangement]]. Let the reader add the first terms before any proof. The value of the first order is $\ln2$, which is not needed and is named only in the margin. The theorem of Lévy and Steinitz is stated for the plane, with one example, and is not proved: in the plane the possible sums form a point, a line or the whole plane. Say that *absolutely convergent* means a finite sum of the sizes. Problem: x.ana.second-proofs.p-and-q-signs, whose solution compares with a logarithm; give the comparison. Picture: the walk of the partial sums that is steered to a given number, with its steps getting shorter.
3. **What does a power series do at its border?** **Exists:** `dev.ana.series.abel.fading-weights`. 5 atoms.
   - *Answer:* Inside its circle a power series converges with a finite sum of sizes, and outside its terms are not bounded. (The circle may be a point or the whole plane.) On the circle it may converge at every point, at none, or at some. If the series has a value at a point of the border, then the function tends to this value along the radius. The reverse is false, as $1-1+1-1+\cdots$ shows, where the function tends to one half. It is true again if the terms are small enough.
   - *Opening:* Switch a lamp on, after half a minute off, after another quarter on, after an eighth off, and so on. Is it on or off after one minute? Grandi asked in 1703 for the value of $1-1+1-1+\cdots$ and found 0, and 1, and one half. The partial sums know no answer. But $1-x+x^2-x^3+\cdots$ has the value $\frac1{1+x}$ for every $x$ just below 1, and this tends to one half.
   - *Afterwards the reader can* find the circle of convergence of a power series, and test single points of its border
   - *Afterwards the reader can* show that averages of a convergent sequence converge, and that the reverse is false
   - *Afterwards the reader can* prove Abel's theorem with a weighted average of the partial sums
   - *Afterwards the reader can* find the value of a series at the border from a function inside
   - *Afterwards the reader can* say which extra condition leads from a value of the function back to a value of the series
   - *Needs* [How can one see whether an infinite sum has a value?](#series): Comparison with a geometric series.
   - *Needs* [May the terms of an infinite sum be moved?](#series): Series that converge only by their signs.
   - *Helped by* [What is a number that turns the plane?](logic.md#quarter-turns): The size of a complex number, and the plane in which the border is a circle.
   - *Helped by* [Does it matter which limit is taken first?](#exchange): The limit along the radius and the limit of the partial sums are taken in two orders.
   - *Leads to* [How far can a divergent series be summed?](#series): If averages are allowed, more series have a value. How many, and is it always the same value?
   - *Leads to* [May one differentiate a limit?](#exchange): Inside the circle a power series may be differentiated term by term.
   - *For the writer:* One idea carries the page: a weighted average of the partial sums in which every single one loses its weight. For Cesàro the weights are $\frac1n$, for Abel $(1-x)x^n$. Say this before the second proof and draw both rows of weights. The lamp is a picture and has no answer in mathematics; do not claim that it is half on. The circle is meant in the plane of the complex numbers, and the page recalls that $|z|$ is the distance from 0. Pictures: the weights for three values of $x$; the border circle with points where the series converges.
4. **What is $e$?** **Exists:** `dev.ana.series.e.the-generous-bank`. 4 atoms.
   - *Answer:* The number that one coin becomes in a year at an interest of one hundred per cent, if the interest is paid at every moment. It is the limit of $\bigl(1+\frac1n\bigr)^n$, which rises, and of $\bigl(1+\frac1n\bigr)^{n+1}$, which falls. It is also $1+1+\frac12+\frac16+\frac1{24}+\cdots$, and after the term $\frac1{n!}$ so little is missing that $e$ cannot be a fraction.
   - *Opening:* A bank pays one hundred per cent a year. One coin becomes two. If it pays fifty per cent twice a year, the coin becomes two and a quarter. With a twelfth every month it is 2.61, and every day 2.71. Every second, how much? The bank pays more and more often, and still the coin never becomes three.
   - *Afterwards the reader can* show with the inequality of the means that the two sequences rise and fall
   - *Afterwards the reader can* pass from the power to the series, and say where a limit is taken term by term
   - *Afterwards the reader can* calculate $e$ to a given number of places and bound the error
   - *Afterwards the reader can* prove that $e$ is not a fraction, and find other sums for which the same proof works
   - *Afterwards the reader can* use $1+x\le e^x$
   - *Needs* [What is missing between the fractions?](#line-gaps): A rising sequence under a ceiling has a limit.
   - *Needs* [How can one see whether an infinite sum has a value?](#series): Comparison with a geometric series.
   - *Helped by* [May one add infinitely many numbers in any order?](#exchange): The limit of the powers is a limit taken in every term of a series.
   - *Leads to* [What can one do in a space whose points are maps?](#operators): The same series with a matrix in the place of the number.
   - *Leads to* [When does a law of change fix the future?](#contraction): The function that grows as fast as it is large.
   - *For the writer:* The proof with the means is the one to discover: the bank adds one more day on which it pays nothing, and spreading the interest evenly gives more. The inequality of the means is recalled and linked. The sum is bounded by $1+1+\frac12+\frac14+\cdots=3$. Do not use a logarithm or a derivative before the last section. Say first that $e^x$ is defined by its series. [[ana.ineq.exponential-tangent]] gives only the inequality $e^x \ge 1+x$ and says when both sides are equal. Picture: the staircase of a coin that is paid interest $n$ times, for several $n$, under the curve.
5. **How far can a divergent series be summed?** *(tangent)* **Exists:** `dev.ana.tauberian.methods.doubling-for-ever`. 7 atoms.
   - *Answer:* As far as one gives up something else. A method of averages is a table of weights, with one row for each average. It gives every convergent series its old value, if the sums of the sizes of the weights in the rows have a common bound, the weights in each column go to 0, and the sums of the rows go to 1. The arithmetic means of the partial sums reach fewer series than Abel's method, which uses power series. Whether one can go back, from a value by averages to a value of the series, depends on how small the terms are, or how far apart those that are not 0.
   - *Opening:* What is $1+2+4+8+\cdots$? Call it $s$. Then $2s$ is the same without the first term, so $2s=s-1$, and $s=-1$. Everybody sees that this is nonsense. But $\frac1{1-x}$ has the value $-1$ at $x=2$. Which part of the calculation can be saved, and for which series?
   - *Afterwards the reader can* decide whether a table of weights keeps all limits
   - *Afterwards the reader can* sum a series by arithmetic means of its partial sums, and by powers, and compare
   - *Afterwards the reader can* give a series that powers can sum and arithmetic means cannot
   - *Afterwards the reader can* quote a theorem that leads back to convergence, and say what its condition on the terms prevents
   - *Needs* [What does a power series do at its border?](#series): Averages of partial sums, and Abel's theorem.
   - *Leads to* [How does analysis return to counting?](numbers.md#pnt): Tauber's theorem goes back from a function at its border to the sum of a series. Newman's theorem does so for an integral. With the zeta function, which has no zeros on its border line, it gives the prime number theorem.
   - *Leads to* [What happens if the digits go on to the left?](numbers.md#approximations): A method that respects multiples and the removal of the first term, and that gives $1 + 2 + 4 + 8 + \cdots$ a value at all, must give $-1$. In numbers with endless digits to the left it is an ordinary limit. In base two the partial sums are $1, 11, 111, \dots$, and $\dots 111$ is the number $-1$.
   - *For the writer:* The page proves the easy direction of [[ana.tauberian.toeplitz]] and Frobenius' theorem, and quotes the ways back. Borel's method uses an integral over a ray, so this page waits for the integral if it shows more than the geometric series. The theorem on Dirichlet series is only named, as the step that leads to the prime numbers.

<a id="growing"></a>

### What have growing and turning in common?

One rule: what happens in two spans of time together is the product of what happens in each. A growing quantity that obeys it is $a^x$, and there is one such function for every positive value at $1$. Its inverse, the logarithm, turns products into sums and measures an area under $\frac1x$. A point that runs on a circle with speed $1$ obeys the same rule in the plane. Its coordinates are the cosine and the sine, they are found from two infinite sums without any drawing, and together they are $e^{it}$.

*What belongs here.* A reading belongs if it makes one of the functions that everybody uses, the exponential, the logarithm, the cosine and the sine, and proves its first laws. The number $e$ itself belongs with series, linear laws in several variables with exponential, waves with fourier-series, and the winding of a path round a point with loops-first.

1. **Which functions turn sums into products?** **Exists:** `dev.ana.exp.powers.lilies-at-noon`. 2 atoms.
   - *Answer:* Among the functions that never fall or never rise there is exactly one for each positive value $a$ at $1$, and it is called $a^x$. The value at $1$ decides the values at all fractions, and because the function keeps the order, nothing is left open in between. The infinite sum $1+x+\frac{x^2}2+\frac{x^3}6+\cdots$ obeys the rule as well, for complex $x$ too, so on the line it is $e^x$. Without the demand on the order there are other functions, and nobody can draw them.
   - *Opening:* Lilies cover one square metre of a pond, and the area doubles every day. After one day there are two square metres, after two days four. How much is it after half a day? One and a half? And what is meant by the area after $\sqrt2$ days?
   - *Afterwards the reader can* find the value of an exponential law at any time from two measurements
   - *Afterwards the reader can* explain why $a^{1/2}$ must be the root of $a$, and what $2^{\sqrt2}$ means
   - *Afterwards the reader can* prove that the exponential series turns sums into products
   - *Afterwards the reader can* say which assumption excludes the wild solutions
   - *Needs* [What is missing between the fractions?](#line-gaps): A number is found between two sets of fractions, because the line has no gaps.
   - *Needs* [What is $e$?](#series): The number $e$, and the limit of compound interest as a sum.
   - *Needs* [May the terms of an infinite sum be moved?](#series): The terms of an absolutely convergent series may be put in another order.
   - *Helped by* [Why is $m + n = n + m$?](logic.md#numbers): The rule $a^{m+n}=a^ma^n$ for whole numbers.
   - *Helped by* [Why is no value skipped?](#continuity): Roots of positive numbers.
   - *Leads to* [What turns products into sums?](#growing): If sums become products, the way back makes sums from products.
   - *Leads to* [Why is an imaginary power a turn?](#growing): The series may be fed with complex numbers. What does it do there?
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): The same series for a matrix solves laws of change in several variables.
   - *For the writer:* The rule comes from the pond: equal spans of time bring equal factors. Show first that half a day must bring $\sqrt2$, since two such halves make a day. Then all fractions follow. For the other numbers use the order: the values at the smaller fractions lie below the values at the larger ones, and the gap closes since $a^{1/n}\to1$. For the series take a table of products $\frac{x^j}{j!}\frac{y^k}{k!}$ and add along the diagonals. The binomial theorem does the rest. This fills what the page on $e$ took for granted. The wild solutions are $2^{g(x)}$ with an additive $g$ that is not a multiple. Tell what they cost and link the proof.
2. **What turns products into sums?** **Exists:** `dev.ana.exp.logarithm.two-strips`. 2 atoms.
   - *Answer:* The inverse functions, the logarithms. All of them are multiples of one, the natural logarithm, whose slope at $x$ is $\frac1x$. So the logarithm of $x$ is the area under $\frac1x$ from $1$ to $x$, and one sees in the picture why areas add when numbers are multiplied. The logarithm grows without bound and more slowly than every power of $x$ with a positive exponent.
   - *Opening:* Two strips of paper with marks lie beside each other. Push the $1$ of the upper strip to the $2$ of the lower one. Now under the $3$ of the upper strip stands a $6$, under the $4$ an $8$, under the $5$ a $10$. For more than three hundred years people calculated like this. Where must the marks stand?
   - *Afterwards the reader can* calculate with logarithms in any base
   - *Afterwards the reader can* find the number of digits of a large power
   - *Afterwards the reader can* explain why the area under $\frac1x$ turns products into sums
   - *Afterwards the reader can* compare the growth of logarithms, powers and exponentials
   - *Needs* [Which functions turn sums into products?](#growing): The function $a^x$, its laws and the series.
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): The slope of a function and of its inverse.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The area as a function of its right end has the height as its slope.
   - *Helped by* [What does an isomorphism keep?](groups.md#homs): The logarithm shows that multiplying positive numbers and adding real numbers are the same thing under two names.
   - *Leads to* [Why is an imaginary power a turn?](#growing): Has a number of the plane a logarithm? It has too many.
   - *Leads to* [How is uncertainty measured?](probability.md#entropy): To measure surprise one needs a function that makes a sum from a product of chances.
   - *Leads to* [How is a sum compared with an integral?](#riemann-integral): The sum of the first reciprocals follows the logarithm at a bounded distance.
   - *For the writer:* The strips are the tool, and the reader slides them. First find the place of the $2$ if the $10$ stands at $1$. From $2^{10}=1024$ it is a little more than $\frac3{10}$. The slope comes from the rule alone: $L(x+xh)-L(x)=L(1+h)$, so the slope at $x$ is the slope at $1$ divided by $x$. The picture for the area is a piece from $1$ to $a$ that is stretched $b$ times to the side and pressed down to a $b$-th of its height. Squeeze with $1+x\le e^x$. Say how the logarithm is written: $\log$ for the natural one here, $\ln$ elsewhere. History only with a source: Napier's table appeared in 1614.
3. **How are sine and cosine found without drawing?** **Exists:** `dev.ana.exp.circle.no-circle-inside`. 1 atoms.
   - *Answer:* From the motion. A point that runs on the circle with speed $1$ has as velocity its own place, turned by a right angle. So the slope of the cosine is minus the sine and the slope of the sine is the cosine, and this decides all the coefficients of two infinite sums. If one begins with the sums and forgets the circle, one gets the circle back: the sums of the squares are $1$, the speed is $1$, and the first zero of the cosine is a quarter of the way round. It is called $\frac\pi2$.
   - *Opening:* Type $\sin 20^\circ$ into a calculator. It answers $0.3420201\ldots$ at once. There is no small circle inside, no ruler and no angle. What does it do?
   - *Afterwards the reader can* calculate a sine to six digits by hand, and say how large the error is
   - *Afterwards the reader can* explain why angles are measured by the length of the arc
   - *Afterwards the reader can* derive the slopes of sine and cosine from the motion on a circle
   - *Afterwards the reader can* say how $\pi$ is defined without a drawing
   - *Needs* [Why do angles add when numbers are multiplied?](logic.md#quarter-turns): The cosine and the sine are the coordinates of a turned point, and the formulas for a sum.
   - *Needs* [What does the sign of a slope say?](#derivative-first): A function whose slope is $0$ everywhere on an interval is constant, and one with negative slope falls.
   - *Needs* [How well does a polynomial follow a function?](#derivative-first): The polynomials of Taylor, and their error.
   - *Needs* [What is $e$?](#series): The series with factorials.
   - *Helped by* [Which functions turn sums into products?](#growing): The series converges for all numbers, and its slope is itself.
   - *Helped by* [Why is no value skipped?](#continuity): The cosine passes through $0$.
   - *Leads to* [Why is an imaginary power a turn?](#growing): The two sums are the two halves of one, and it is the sum for $e^x$.
   - *Leads to* [How much of each wave is in a function?](#fourier-series): Sine and cosine are the waves from which others are built.
   - *Leads to* [Which tones does an uneven string have?](#two-ends): A string obeys the law $f''=-c^2f$, and only some of its waves fit between the ends.
   - *For the writer:* Two halves. In the first the drawing is trusted and gives the slopes. In the second the drawing is thrown away and the sums alone give everything back. Say clearly why the second is needed: the first half assumes that the length of an arc is known. The tool draws the path of the two polynomials. It follows the circle for a while and then runs away, later with every term. For $20^\circ$ three terms give six digits. The zero lies between $0$ and $2$, because the cosine series is negative at $2$ and the sine series is positive on the way. A path with speed $1$ on the circle covers an arc of the length $t$, so the sums are the cosine and the sine of school. With degrees each slope would carry a factor $\frac\pi{180}$.
4. **Why is an imaginary power a turn?** **Exists:** `dev.ana.exp.euler.imaginary-interest`. 1 atoms.
   - *Answer:* Because interest that is paid at a right angle to the capital does not make it longer. The coin moves sideways at every moment, and so it runs round a circle. In formulas $e^{it}=\cos t+i\sin t$. Hence the exponential turns sums into products on the whole plane, repeats itself after $2\pi i$, and reaches every number but $0$. A complex number therefore has infinitely many logarithms, and the rule $(e^a)^b=e^{ab}$ is lost.
   - *Opening:* A strange bank pays imaginary interest. Whoever has the coin $1$ gets $i$ times a hundred per cent, spread over the year. If it is paid once, the coin becomes $1+i$. If it is paid twice, it becomes $\left(1+\frac i2\right)^2=\frac34+i$. What does one own if it is paid at every moment? Does one get rich?
   - *Afterwards the reader can* write a complex number as $re^{i\varphi}$ and calculate with it
   - *Afterwards the reader can* find formulas for the cosine of a multiple angle and for a sum of waves
   - *Afterwards the reader can* give all logarithms of a complex number
   - *Afterwards the reader can* find the mistake in a calculation with complex powers
   - *Needs* [Which functions turn sums into products?](#growing): The series turns sums into products, for complex numbers too.
   - *Needs* [How are sine and cosine found without drawing?](#growing): The series of the cosine and the sine.
   - *Needs* [Why do angles add when numbers are multiplied?](logic.md#quarter-turns): Lengths are multiplied and angles are added.
   - *Helped by* [What turns products into sums?](#growing): A positive number has one real logarithm.
   - *Helped by* [Which numbers come back to $1$?](logic.md#quarter-turns): The corners of a regular polygon.
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): Growing, turning and a third thing are all that a linear law can do.
   - *Leads to* [How much of each wave is in a function?](#fourier-series): The waves $e^{int}$ are easier to handle than cosines and sines.
   - *Leads to* [How does one measure the angle along a path?](topology.md#loops-first): One can choose a logarithm along a path. Back at the start it may have changed.
   - *Leads to* [What does complex differentiability say about directions?](#holomorphic): The exponential has a slope in the plane, and it is itself.
   - *For the writer:* The polygon of the payments is the picture, and the reader chooses the number of payments. Give the length and the angle of $\left(1+\frac{it}n\right)^n$ separately. The length lies between $1$ and $e^{t^2/2n}$. The angle is $n$ times the angle of $1+\frac{it}n$ and tends to $t$. That the same limit is the series is ana.exchange.eg-exponential. So there are two reasons for one formula, and they deserve a map of proofs. $e^{i\pi}=-1$ is then half a way round and no miracle. For the false rule take $e^{2\pi i}=1$ and raise it to the power $i$. Close with a sum of waves, x.ana.exp.many-waves, by a geometric sum.

<a id="continuity"></a>

### What does continuity force?

Continuity is a promise about each point and its surroundings: a small enough step in place makes only a small change of the value. On a closed bounded interval of the real line this promise about small places has large consequences. No value is skipped, there is a largest and a least one, and one tolerance is good enough for all points at once. On an interval a continuous function that never repeats a value goes only up or only down, and it can be undone by a continuous one. Continuity forces less than one may think in another direction. A continuous function need have no slope anywhere, and an increasing one that is not continuous may jump at every fraction.

*What belongs here.* A reading belongs if it speaks about one function of one real variable and asks what follows from continuity, from monotony or from the lack of them, with nothing but the line without gaps behind it. Slopes, integrals and sequences of functions have inquiries of their own: *How does a slope at every point control the whole function?*, *The Riemann integral* and *What survives when functions converge, and what is lost?* What remains when the line is replaced by any space is asked in topology, under *When is a space in one piece, and when can one walk across it?* and *What does compactness let one do?*

1. **Why is no value skipped?** **Exists:** `dev.ana.cont.universal-chord.kilometre-nobody-ran`. 4 atoms.
   - *Answer:* Suppose a continuous function on an interval is below $c$ at the left end and above $c$ at the right; otherwise turn it upside down. Take the least upper bound of the points where it is at most $c$. There it can be neither below $c$ nor above it, since it would stay so nearby. So it is $c$. Two things are used, that the function is continuous and that the line has no gaps, and without either the conclusion can fail. The art is to find a function to which this can be applied. Often it is a difference, and what one shows is that the difference cannot have the same sign everywhere.
   - *Opening:* She runs two and a half kilometres in twelve and a half minutes, and never stops. That is five minutes for a kilometre. So somewhere there is a kilometre that takes her exactly five minutes? No. If the half kilometres take her 2:54, 1:54, 2:54, 1:54 and 2:54, each at a steady speed, then every stretch of one kilometre, wherever it begins, contains one slow half and one fast half in all. So it takes 4:48. But if she runs three kilometres in fifteen minutes, there is such a kilometre, however she divides her strength. Why is three so different from two and a half?
   - *Afterwards the reader can* prove the intermediate value theorem with a least upper bound, and find the point by halving
   - *Afterwards the reader can* choose a difference that must change its sign, and so prove that something happens somewhere
   - *Afterwards the reader can* say for which lengths a journey with the average pace must contain a stretch with the average pace, and give a counterexample for the others
   - *Afterwards the reader can* show that a polynomial of odd degree has a real root
   - *Afterwards the reader can* tell what goes wrong if the function jumps, or if the line has gaps
   - *Needs* [What is missing between the fractions?](#line-gaps): Least upper bounds, and how one moves them in a proof. Nested intervals, for the way by halving.
   - *Helped by* [What can be said with distances alone?](#nearness): Continuity for any distance. The page defines it for the line.
   - *Leads to* [When can a function be undone?](#continuity): A runner who rests. The place is a continuous function of the time, and the time is not a continuous function of the place.
   - *Leads to* [Can a space be painted in two colours so that nobody lives at a border?](topology.md#connected): The proof that tears the interval apart does not mention numbers in the domain. It holds for every space that is in one piece.
   - *Leads to* [Is there a field where nothing is missing?](fields.md#adjoin): The fundamental theorem of algebra can be proved with groups. Of the real numbers that proof uses that polynomials of odd degree have roots and that positive numbers have square roots.
   - *Leads to* [What do fixed points know about the space?](#contraction): A continuous map of a closed bounded interval to itself has a fixed point, and may have many. A contraction has exactly one, and one finds it by repeating.
   - *For the writer:* The function is $T(x)$, the time at which she passes the point $x$, and the window is $T(x+1)-T(x)$. Begin with three kilometres and a wrong turn: cut the way into three kilometres. If none takes five minutes, one of them takes more and one takes less. So one is exact? No, all three can miss. The window has to slide from the one to the other, and on the way it passes five minutes. This is where the theorem is wanted. Prove it with the least upper bound, which the reader knows, and give the halving as the way to calculate. That $T$ is continuous is part of the model: assume a slowest pace $M$, so that $|T(y)-T(x)|\le M|y-x|$. For $n$ kilometres in $nm$ minutes let $g(x)=T(x+1)-T(x)-m$ for $0\le x\le n-1$. Then $g(0)+g(1)+\cdots+g(n-1)=0$, so $g$ has a zero. For a length $L=k+r$ with a whole number $k\ge1$ and $0<r<1$ run the first part $r$ of every kilometre at the pace $m+d$ and the rest at the pace $m-\frac{rd(1+1/k)}{1-r}$, with $d>0$ so small that this is positive. The whole takes $mL$ minutes, and every kilometre takes $m-\frac{rd}k$. For $k=2$, $r=\frac12$, $m=300$ and $d=48$ seconds this is the opening. The family needs a certificate. Then give the atom's words, [[ana.cont.universal-chord]], for a function with $f(0)=f(1)$. Define continuity in words first: whoever wants the value to within $\varepsilon$ is told how close to the point is close enough. State that sums, differences, quotients with a denominator that is never zero, and compositions of continuous functions are continuous, and that $x_n\to x$ gives $f(x_n)\to f(x)$, and quote it. Two warnings at the end. On the fractions the function $x^2-2$ changes its sign between 1 and 2 and is never 0. And skipping no value is not the same as being continuous: [[ana.cont.false-converse]], for which the reader needs the sine only as a wave. A step in time: she stops for a minute at a lamp post, and then $T$ jumps. Keep this for the next reading, and only say here that *never stops* and *never turns back* were used. Problems: x.ana.cont.opposite-points, and the walk up a mountain on one day and down on the next. Pictures: the graph of $T$ with a sliding window; the window's time over its starting point, crossing the line of five minutes; the race of two and a half kilometres with its constant window.
2. **What does a closed interval give?** **Exists:** `dev.ana.cont.extreme.fastest-kilometre`. 2 atoms.
   - *Answer:* A largest value, a least value, and one tolerance for all points. Come closer and closer to the best value, or to a failure of the tolerance. The points where this happens need not converge, but some of them gather at a point of the interval, and there continuity decides. If an end is missing, they can gather where the function is not defined. The same results follow from the other form of the property: finitely many of the neighbourhoods that continuity gives are enough to cover the interval, finitely many values have a largest one, and finitely many positive numbers have a smallest one.
   - *Opening:* She has run ten kilometres without a stop, and the watch shows her fastest kilometre. It may begin anywhere, not only at a marker. How does one know that one of them is the best, and not only that others are better and better without end? Now ask the watch for her fastest stretch of any length. If she starts slowly and becomes faster until the finish, there is none: whatever stretch it shows, a shorter one nearer to the finish is faster.
   - *Afterwards the reader can* prove that a best point exists before calculating it, and say why this is needed
   - *Afterwards the reader can* prove that a continuous function on a closed bounded interval has a largest value, by a sequence and by a covering
   - *Afterwards the reader can* say what uniform continuity adds to continuity, and test it with two points that come together
   - *Afterwards the reader can* find which part of the hypothesis fails when there is no best value or no common tolerance
   - *Needs* [In how many ways can one say that the line has no gaps?](#line-gaps): Bounded sequences have convergent subsequences, and finitely many out of a covering are enough.
   - *Needs* [Why is no value skipped?](#continuity): Continuous functions on the line.
   - *Helped by* [What can be said with distances alone?](#nearness): Uniformly continuous maps between any two spaces with a distance.
   - *Leads to* [Is there one margin for all points?](topology.md#compact): The proof of the largest value by a covering uses open sets only, and it holds wherever finitely many out of every covering are enough. The one tolerance for all points also needs a distance.
   - *Leads to* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): The unit vectors form a closed and bounded set. The vector at which a symmetric matrix gives the largest product is an eigenvector, and that there is one is the theorem of this page in more dimensions.
   - *Leads to* [How does one calculate with slopes, and what do they force?](#derivative-first): At a largest value inside the interval a derivative, if there is one, is zero. This begins the proof of the mean value theorem.
   - *Leads to* [Why are area and slope inverse to each other?](#riemann-integral): One tolerance for all points makes the sums of thin strips agree.
   - *Leads to* [Is there a best one at all?](#best-function): Among curves or functions a best one may be missing, although better and better ones exist.
   - *For the writer:* The first wrong turn is an old joke. Let $N$ be the largest whole number. Its square is not larger, so $N$ is 1. The argument is right, and what it lacks is $N$. The fastest kilometre is a least value of the window $T(x+1)-T(x)$ on $[0,L-1]$, where $L\ge1$ is the length of the race. She never stops, so $T$ is continuous; after a rest at the start there may be no fastest kilometre. For the fastest stretch of any length let the place at the time $t$ be $t^2$, for $0\le t\le1$. Between the times $u<v$ the average speed is $u+v<2$. It comes as near to 2 as one likes and is never 2. What is missing is the pair $(1,1)$, a stretch without length. Show the proof by sequences first, for the least value. The second wrong turn comes with the tolerance: *each point has its own $\delta$, so take the smallest*. Infinitely many positive numbers need not have a smallest one, and their greatest lower bound may be 0. Show it on $\frac1x$ over $(0,1]$, where the tolerance shrinks to nothing near 0. The covering repairs this. For the smallest radius to be good enough, cover with neighbourhoods of half the size. Show in full the sequences for the largest value and the covering for the tolerance; the other two proofs stand on a map or in a pause. For the watch uniform continuity means: to know the place at every moment to within ten metres, it is enough to look at regular times. Say that the largest value may be taken at many points. On all of $\mathbb R$ the function $x\mapsto x$ is uniformly continuous and has no largest value, and $x\mapsto x^2$ is neither uniformly continuous nor bounded. Pictures: the windows with better and better starting points that gather; the pairs $u<v$ as a triangle whose slanted side is missing; tolerances over an interval and over $(0,1]$.
3. **When can a function be undone?** **Exists:** `dev.ana.cont.injective-monotone.first-arrivals`. 3 atoms.
   - *Answer:* When it takes no value twice. A continuous function on an interval that takes no value twice goes only up or only down, since one pair of points can be moved to any other, and the two values never agree on the way. A function on an interval that goes only up has an inverse, and this inverse is continuous, even if the function itself jumps. The jumps of the one are the level pieces of the other. An increasing function can fail to be continuous only by jumping, and its jumps can be put in a list, although they may lie at every fraction.
   - *Opening:* Two kilometres in ten minutes. She runs steadily, four and a half minutes for each kilometre, and rests for one minute at the lamp post in the middle. The markers note when she *arrives*. From the start to the lamp post it is four and a half minutes, and from any other point to the point one kilometre further on it is five and a half. No kilometre takes five minutes, although five is the average. And yet in the first five minutes she covers exactly one kilometre. The place, as a function of the time, skips nothing. The time, as a function of the place, skips a minute. How can one of them be continuous and the other not, when they tell the same story?
   - *Afterwards the reader can* prove by moving a pair of points that a continuous function on an interval without repeated values goes only up or only down
   - *Afterwards the reader can* prove that the inverse of a function that goes only up on an interval is continuous, and so define roots of every degree
   - *Afterwards the reader can* read rests as jumps and jumps as rests when a function is turned over
   - *Afterwards the reader can* show that an increasing function has at most countably many jumps, and give one that jumps at every fraction
   - *Needs* [Why is no value skipped?](#continuity): Continuity, and the intermediate value theorem.
   - *Needs* [What is missing between the fractions?](#line-gaps): Least upper bounds, a fraction between any two numbers, and rising sequences under a ceiling.
   - *Helped by* [What fits into a list?](logic.md#sizes): Lists, and that the fractions can be put in one. The page recalls it.
   - *Helped by* [How can one see whether an infinite sum has a value?](#series): Sums without end. The page needs only that a half, a quarter, an eighth and so on add up to one.
   - *Leads to* [How bad can a function be?](#continuity): An increasing function can be bad only in a list of places. How bad can a function be without this restriction?
   - *Leads to* [What is left of distance when only the open sets are kept?](topology.md#opens): On a circle two points can change places without meeting, and on an interval they cannot. So no continuous function maps a circle to the line without repeating a value, and the two spaces are different.
   - *Leads to* [What does the sign of a slope say?](#derivative-first): The slope tells which functions go only up.
   - *Leads to* [Why is a cube not a square?](topology.md#dimension-top): No continuous function maps the plane to the line without repeating a value. For more dimensions the same question needs a deeper theorem.
   - *For the writer:* Let $s(t)$ be the place at the time $t$ and $T(x)$ the time of the first arrival at $x$. A rest is a level piece of $s$ and a jump of $T$; a rest at the finish gives no jump. We have $s(T(x))=x$, and $T(s(t))=t$ fails during a rest, so say *inverse* of $T$ only on the values of $T$. The centre of the page: if $f$ goes strictly up on an interval, then $f^{-1}$ is continuous on the set of values of $f$, whether $f$ is continuous or not. This is the third step of the atom's proof, which uses the order alone: the values $f(x_0\pm\varepsilon)$ are two barriers. It needs a certificate of its own. The domain has to be an interval: on $[0,1)\cup[2,3]$ the function that is $x$ on the first piece and $x-1$ on the second goes strictly up and is continuous, and its inverse jumps. Roots: $x\mapsto x^n$ on $[0,1+a]$, since $(1+a)^n\ge a$. The wrong turn: one tries to list the jumps from left to right. There may be no next one. Let $r_1,r_2,\ldots$ be the fractions in $(0,1)$ and let her rest $2^{-n}$ minutes at $r_n$. All rests together take one minute. The time is $T(x)=x+\sum_{r_n<x}2^{-n}$ for a steady pace of one minute. For $y>r_k$ we have $T(y)-T(r_k)>2^{-k}$, a jump. At any other $x$ choose $N$ with $2^{-N}<\frac\varepsilon2$ and stay away from $r_1,\ldots,r_N$; then the time changes by less than $\varepsilon$. The place $s(t)=\sup\{x:T(x)\le t\}$ is continuous on $[0,2]$, since $0\le s(t')-s(t)\le t'-t$ for $t\le t'$. This needs a certificate. The atom [[ana.cont.monotone-jumps]] speaks of functions on the whole line; continue a function on $[a,b]$ by constants. The proof with three points gives a problem: a function on an interval that skips no value *between any two points* and repeats none is continuous. It is not enough that all values of an interval are taken, as one sees by exchanging two values of $x\mapsto x$. Changing places is a tangent of one paragraph and a problem, with the circle and a picture of the siding; the atom proves the rest.
4. **How bad can a function be?** *(tangent)* **Exists:** `dev.ana.cont.continuous-at-irrationals.marks-everywhere`. 4 atoms.
   - *Answer:* Measure how much the values still differ in smaller and smaller neighbourhoods of a point. This number, the oscillation, is 0 exactly where the function is continuous. It can be positive at every fraction and 0 everywhere else. It cannot be the other way round, for a point where it is 0 can be caught between the fractions. And if a function respects addition, its oscillation is the same everywhere. So one calm point makes all of it calm, and then it is a multiplication. If there is no calm point, its graph comes close to every point of the plane.
   - *Opening:* On a ruler the marks for whole centimetres are long, those for halves shorter, and those for tenths shorter still. Go on, and give every fraction a mark: over $\frac pq$, in lowest terms, one of the height $\frac1q$. A place that is no fraction gets no mark, and there the height is 0. Now there are marks between any two places. And still, near a place without a mark the heights sink to 0. So the height is continuous exactly where the ruler has no mark. Is there a function that is continuous exactly at the fractions?
   - *Afterwards the reader can* find the oscillation of a function at a point, and see from it whether the function is continuous there
   - *Afterwards the reader can* prove that the height of the marks is continuous exactly at the places without a mark
   - *Afterwards the reader can* catch a point of continuity in a nest of intervals, and so show that no function is continuous exactly at the fractions
   - *Afterwards the reader can* prove that a function with $f(x+y)=f(x)+f(y)$ that is continuous at one point is a multiplication
   - *Needs* [What is missing between the fractions?](#line-gaps): Nested intervals, least upper bounds, and fractions and other numbers between any two numbers.
   - *Needs* [Why is no value skipped?](#continuity): Continuity at a point.
   - *Helped by* [What fits into a list?](logic.md#sizes): The fractions can be put in a list.
   - *Helped by* [Why is there always a basis?](linear.md#basis): For the wild function that respects addition.
   - *Leads to* [Can countably many thin sets fill the plane?](topology.md#baire): The nest that catches a point is the proof that small sets cannot fill a complete space, in its simplest case.
   - *Leads to* [How large is a set of measure zero?](#measure): A bounded function on a closed bounded interval has an integral in Riemann's sense exactly if its bad points can be covered by a sequence of intervals of a total length as small as one likes.
   - *Leads to* [Can one find a thing by showing that most things are like it?](topology.md#baire): The proof there does not point at a function without slopes. It shows that the others are too few.
   - *Leads to* [What can be reached from a few vectors?](linear.md#adding-scaling): Over the fractions the real numbers are a vector space, and there the wild function is linear.
   - *For the writer:* One number holds the page, the oscillation $\omega(x)$, and every step uses it. Allow $\omega(x)=\infty$, since the page works on the whole line and with functions that are not bounded; the atom assumes a bounded function on $[a,b]$. For the ruler the oscillation at a fraction $\frac pq$ is $\frac1q$. On a bounded stretch only finitely many marks are higher than $\varepsilon$. The wrong turn is to exchange the roles of the two kinds of numbers, since both lie everywhere. It breaks because the fractions can be listed. Suppose $f$ is continuous at every fraction. Every open interval contains a fraction other than $r_n$, there $\omega=0$, so around it there is a closed interval without $r_n$ on which the values differ by at most $\frac1n$. Put each interval into the *inside* of the one before, so that the common point is no end. It is no fraction, and $\omega=0$ there. Then a law: $f(x+y)=f(x)+f(y)$, a price list. Since $f(x+h)-f(x)=f(h)$, the oscillation is the same everywhere. One calm point makes all calm, $f(r)=rf(1)$ for fractions, and continuity does the rest. The atom's proof with a bound on an interval is for a problem. That a wild one exists uses the axiom of choice, and the page says so. [[ana.second-proofs.nowhere]] stands at the end as an outlook of a few lines without its proof: calm everywhere is still not smooth. Link the page where it is proved, and explain what *most* means there. Do not say that the set of bad points is closed: for the ruler it is the set of fractions. The points with $\omega(x)\ge\varepsilon$ form a closed set; say it in words, that what they come close to is one of them. Pictures: the ruler, with a line at the height $\varepsilon$ and only a few marks above it; the nest; the wild graph as dust over the plane, and the straight line.

<a id="function-limits"></a>

### What survives when functions converge, and what is lost?

1. **Why is uniform convergence the right notion?** 3 atoms.
   - *Needs, traced:* [Why are area and slope inverse to each other?](#riemann-integral)
2. **Can polynomials imitate every function?** 5 atoms.

<a id="contraction"></a>

### When does repeating a step lead to a solution?

When the step brings any two points closer by one common factor below 1, and the space is not empty and nothing is missing from it. Then there is exactly one point that the step leaves alone, every start leads to it, and one knows how far one still is. The points need not be numbers. For functions the same theorem says that a law of change and a starting point fix what follows, at least for a while, if the speed is continuous and changes with the place at most in proportion to the change of place.

*What belongs here.* A reading belongs if it solves an equation by repeating a map and proves from distances alone that this must work. Compactness belongs here where it lets us ask only that different points come closer, without a common factor. Fixed points found by compactness, convexity or topology alone belong elsewhere.

1. **When does repeating a step lead to a solution?** **Exists:** `dev.ana.contract.banach.repeating-a-step`. 1 atoms.
   - *Answer:* When one factor $q < 1$ serves for all pairs of points and the space is complete and not empty. The steps shrink like a geometric series, so the walk settles, and completeness gives it a place to settle on. If every two points come closer, but with no common factor, there may be no fixed point.
   - *Opening:* Halve a number and add 1, again and again. Wherever you begin, you are drawn to 2. Double and subtract 2, and the solution is again 2. But from every other start each step doubles your distance from it.
   - *Afterwards the reader can* decide whether a map is a contraction, by two points or by an argument for all pairs
   - *Afterwards the reader can* prove the theorem in two ways, and say where completeness and where the common factor are used
   - *Afterwards the reader can* bound the error of an approximate solution without knowing how it was found
   - *Afterwards the reader can* build a step for a given equation
   - *Leads to* [When does a law of change fix the future?](#contraction): The points become functions, and the step becomes an integral.
   - *Leads to* [What do fixed points know about the space?](#contraction): One asks whether the hypotheses can be weakened, and what the theorem says about the space.
2. **What do fixed points know about the space?** **Exists:** `dev.ana.contract.converse.what-fixed-points-know`. 3 atoms.
   - *Answer:* Whether something is missing from it. If every contraction of every nonempty closed subset has a fixed point, the space is complete. On a non-empty compact space it is enough that any two different points come closer, because then some point moves least. On a non-empty complete space it is enough that some power of the map is a contraction.
   - *Opening:* The map $x + \frac1x$ on the numbers from 1 on brings any two points closer and has no fixed point. On a bounded closed interval no such map can be found. What does the interval have that the half-line lacks?
   - *Afterwards the reader can* find the point that moves least, and prove that it does not move
   - *Afterwards the reader can* build a contraction without a fixed point from a Cauchy sequence without a limit
   - *Afterwards the reader can* pass from a fixed point of a power to one of the map
   - *Needs* [When does repeating a step lead to a solution?](#contraction): The theorem whose hypotheses are examined.
   - *Leads to* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Fixed points can tell whether a space is complete. What else does completeness say, and how does one decide it?
   - *Leads to* [When does a law of change fix the future?](#contraction): A map of functions may need many steps before it brings them closer, and then a power of it is a contraction.
   - *Leads to* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): Here the point that moves least does not move at all. There, for a symmetric matrix $T$, a unit vector $v$ for which the product of $Tv$ with $v$ is largest is an eigenvector. Both exist because a space is compact.
3. **How does Newton's method find a root?** **Exists:** `dev.ana.deriv.newton.what-was-dropped`. 3 atoms.
   - *Answer:* It replaces the curve by its tangent and solves that instead. Let a real function have a continuous second derivative near a zero, and let its first derivative there not be 0. From a start near enough the new error is at most a constant times the square of the old one, so the number of correct digits at least roughly doubles. A start that is not near may lead elsewhere or nowhere. For a quadratic polynomial over the complex numbers with two different roots one can say which start leads where.
   - *Opening:* To find $\sqrt2$, take the mean of $x$ and $\frac2x$, and repeat. From 1 you get $\frac32$, then $\frac{17}{12}$, then $\frac{577}{408}$, whose square is off by less than 0.00001.
   - *Afterwards the reader can* carry out the method and bound its error
   - *Afterwards the reader can* tell a step that divides the error from one that squares it
   - *Afterwards the reader can* find a coordinate in which the method for a complex quadratic polynomial with two different roots is squaring, and see that for a double root it halves the error
   - *Afterwards the reader can* lift a simple root from one modulus $p$ to all powers of $p$
   - *Needs* [When does repeating a step lead to a solution?](#contraction): What a fixed factor gives, so that one sees what squaring the error adds.
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): The walk from 3 closes in on a square root of 2 modulo all powers of 7. What kind of number is that?
   - *Leads to* [How many theorems is one contraction?](#contraction): Let the derivative be continuous, and not 0 at the root. If one keeps the slope of a starting point near enough to the root, the step is a contraction on a small closed interval around the root.
   - *Leads to* [What inside a ring shows that it is a product?](rings.md#split-ring): The last problem finds numbers that equal their own square modulo powers of $10$, such as $625$ modulo $10^4$. Such a number splits the ring of remainders modulo $10^4$ into the remainders modulo $2^4$ and those modulo $5^4$.
   - *For the writer:* The last statement measures nearness by powers of a prime. Say so before using it, and give one worked case, such as a square root of 2 modulo powers of 7.
4. **When does a law of change fix the future?** **Exists:** `dev.ana.contract.picard.one-future`. 6 atoms.
   - *Answer:* When the speed is continuous and depends on the place at most in proportion: $|F(t,x) - F(t,y)| \le L|x - y|$. Then a start has one future, for a time that one can name, and two futures part at most exponentially. If the speed is only continuous, there is a future, but there may be many.
   - *Opening:* Let the speed at the place $x$ be $3x^{2/3}$, and start at 0. One may stay at 0 for ever. One may also stay for a while, for as long as one likes, and then leave.
   - *Afterwards the reader can* turn a differential equation with a starting value into a fixed point problem
   - *Afterwards the reader can* check the hypothesis of the theorem, or find where it fails
   - *Afterwards the reader can* bound how far two solutions can part
   - *Needs* [When does repeating a step lead to a solution?](#contraction): The theorem, used for a space of functions.
   - *Helped by* [What do fixed points know about the space?](#contraction): A power that contracts is what works for Volterra's equation.
   - *Leads to* [What can one do in a space whose points are maps?](#operators): For a law $x' = Ax$ with one linear map $A$ for all times the corrections add up to one series, the exponential of $tA$.
   - *Leads to* [What is an arbitrary action made of?](groups.md#coset-actions): Let the law not depend on the time, and let every start have exactly one solution for all times, past and future. Then time acts on the states, and the solutions run along the orbits.
   - *Leads to* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): The space of functions had no holes, with the largest distance. With other distances it has.
   - *Leads to* [What does a recurrence know about its solutions?](combinatorics.md#series-memory): If each term of a sequence is the sum of the two before it, one term does not fix the next, but two neighbours do. So the pair is the state, like place and speed for the swing. Here every future has a formula.
5. **How many theorems is one contraction?** *(bridge)* **Exists:** `dev.ana.contract.banach.one-proof-many-spaces`. 5 atoms.
   - *Answer:* Many. Choose the space and the step, and the same proof gives the inverse of a matrix near the identity, the local inverse of a continuously differentiable map of $\mathbb R^n$ to itself at a point where the derivative can be inverted, a root in the $p$-adic integers, and a set made of smaller copies of itself. What changes is what a point is and what near means.
   - *Opening:* Copy a drawing at half size, paste three copies on one sheet, and do it again and again. A cat, a letter and a dot all turn into the same picture. The machine forgets what it was given.
   - *Afterwards the reader can* name the space, the distance, the step and the factor in each of the theorems
   - *Afterwards the reader can* judge whether a new equation can be brought into this form
   - *Needs* [When does repeating a step lead to a solution?](#contraction): The one theorem that is used each time.
   - *Helped by* [How does Newton's method find a root?](#contraction): The step is a simplified form of Newton's.
   - *Helped by* [When does a law of change fix the future?](#contraction): The first case in which the points are functions.
   - *Leads to* [How many ways are there to say how large a fraction is?](numbers.md#hasse): Modulo each power of $7$ exactly one solution of $x^2 = 2$ has the remainder $4$ modulo $7$. These solutions fit together, and all of them at once are one number of a new kind, a $7$-adic root of $2$.
   - *Leads to* [What can one do in a space whose points are maps?](#operators): Matrices were points here. Bounded linear maps of any normed space can be.
   - *Leads to* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Why nothing was missing had a different reason each time.
   - *Leads to* [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory): Call two power series close if many first coefficients agree. Then $C \mapsto 1 + X C^2$ is a contraction, for it makes one more coefficient agree. Its only fixed point counts the ways to put brackets into a product, and the walk finds these numbers.
   - Joins: [When can an equation be solved for some of its variables?](#implicit) · [What can be solved in power series that could not be solved before?](rings.md#completion) · [What dimension has a set that repeats itself?](dynamics.md#fractals) · [Can an answer be trusted when every step was rounded?](computation.md#numerics)
   - *For the writer:* Of the statement on self-similar sets only the existence and uniqueness of the set belong here, not its dimension.

## The derivative

The first channel.

<a id="derivative-first"></a>

### What does the derivative know about the function?

At one point it knows the best straight line. Knowing the slope at every point of an interval, one knows the function up to a constant. The step from the points to the interval is the mean value theorem: every average slope is a slope somewhere. From it one reads where a function rises, how it bends and how far it can get. Several derivatives at one point give a polynomial that stays close to the function near this point, and if there is one derivative more on the way, the error has a formula. All derivatives at one point together need not know the function.

*What belongs here.* A reading belongs if it draws a conclusion about a function of one real variable from its derivatives, or finds derivatives by rules. Derivatives between spaces with a length stand in *The best linear map*. Equations that contain the derivative stand in *Repeating a step*, and areas in *Adding up what changes*

1. **How does one calculate with slopes, and what do they force?** **Exists:** `dev.ana.deriv.mean-value.two-cameras`. 5 atoms.
   - *Answer:* A function has the slope $c$ at a point if its change is $c$ times the step, up to an error that is small compared with the step. If one calculates with such errors, the rules for products and composites come out in one line each. That is why the slope of a composite is a product: two enlargements, one after the other. The rule that leads from single points to a whole interval is of another kind. A smooth path that returns to its height is level somewhere on the way, and so on every way the average slope is the slope at some moment.
   - *Opening:* Two cameras hang over a motorway, ten kilometres apart. A car passes the first at noon and the second four minutes later. Nobody has measured its speed at any moment. The driver is fined for 150 kilometres an hour all the same. Must the needle have stood at 150 at some moment, exactly? And would the same proof work for two hikers, or for a train of thought?
   - *Afterwards the reader can* find the slope of a function at a point by writing down the error
   - *Afterwards the reader can* derive the rules for products, composites and inverses from calculations with small errors
   - *Afterwards the reader can* tell where the usual short proof of the chain rule divides by zero, and repair it
   - *Afterwards the reader can* prove that at a highest point inside an interval the slope, if there is one, is 0, and Rolle's theorem from it
   - *Afterwards the reader can* use the mean value theorem to bound a difference or to count the solutions of an equation
   - *Needs* [What is missing between the fractions?](#line-gaps): Least upper bounds. The page recalls that a continuous function on a closed interval has a highest point.
   - *Helped by* [How does Newton's method find a root?](#contraction): There the tangent is used before the rules are known.
   - *Leads to* [What does the sign of a slope say?](#derivative-first): If the slope is known everywhere, what is known about the function?
   - *Leads to* [What takes the place of the slope?](#best-linear): A step in a space has many directions. Then the slope is no longer a number but a linear map.
   - *Leads to* [Why are area and slope inverse to each other?](#riemann-integral): The average speed becomes the height of a rectangle.
   - *Leads to* [May one differentiate a limit?](#exchange): May one take the slope of an infinite sum term by term?
   - *Leads to* [When can two roots of an irreducible polynomial coincide?](fields.md#places-for-a-field): The formula for the slope of a polynomial makes sense over any field, without a limit.
   - *For the writer:* Two halves: calculating at a point, and passing from points to an interval. Say at the turn that the rules alone do not give the second half. The error is written $r(h)$ with $\frac{r(h)}h\to0$, and *small compared with the step* is the phrase of the page. The chain rule is found by putting one approximation into the other. Then show the short proof with its zero in the denominator, with $h^2\sin\frac\pi h$. Leibniz' rule for higher derivatives is an exercise: the same rule of counting as for $(a+b)^n$. The mean value theorem for two functions is the first exercise after the theorem, for a path in the plane that does not end where it began, the velocity is somewhere a multiple of the chord, perhaps zero. If the path is closed, the equation of the theorem holds but says nothing. Problem: x.ana.deriv.exponential-and-polynomial. Pictures: magnified pieces of a graph that become straight; the road with its chord and the parallel tangent. Map: rules on the left, highest point, Rolle and mean value on the right, the rules resting on the approximation, the others on it and on the highest point.
2. **What does the sign of a slope say?** **Exists:** `dev.ana.deriv.sign.under-your-feet`. 5 atoms.
   - *Answer:* If the slope is nowhere negative on an interval, the function never falls, and if it is 0 everywhere, the function is constant. At a single point the sign says much less: a function can have the slope 1 at a point and still go up and down as near to it as one likes. The slope of the slope says how the graph bends. A slope need not change continuously, but it cannot skip a value. If the values are vectors, there may be no moment with the average velocity, but a bound for the speed still bounds the distance.
   - *Opening:* You walk on a hilly path and at every moment you know only whether it goes up or down under your feet. In the end, do you know whether you are higher or lower than at the start? If it never went down, you are surely not lower. But why? At each single moment you know something only about this moment.
   - *Afterwards the reader can* prove that a function whose slope is 0 on an interval is constant, and say why the word interval is needed
   - *Afterwards the reader can* find the functions that are their own slope
   - *Afterwards the reader can* prove inequalities by comparing slopes, and recognise a convex function in four ways
   - *Afterwards the reader can* give a function with a positive slope at a point that does not rise around this point
   - *Afterwards the reader can* bound the way by the speed, also for a motion in the plane
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): The rules and the mean value theorem.
   - *Helped by* [What lies between two points, and between many?](geometry.md#positive-weights): Averages with weights that are not negative.
   - *Helped by* [In how many ways can one say that the line has no gaps?](#line-gaps): A proof that creeps from the left end of an interval to the right.
   - *Leads to* [How well does a polynomial follow a function?](#derivative-first): The bound for the error of a straight line, repeated.
   - *Leads to* [How far apart can two maps with the same derivative be?](#best-linear): On an interval two functions with the same slope differ by a constant. On a set with holes this is another question.
   - *Leads to* [May one differentiate a limit?](#exchange): The bound for the growth is what makes the exchange possible.
   - *Leads to* [When does a law of change fix the future?](#contraction): The function that is its own slope is the first example.
   - *For the writer:* Begin with why. The theorem needs a line without gaps: on the fractions a function can have the slope 0 at every point and still jump, 0 below the square root of 2 and 1 above. This example is not an atom and is a claim of the page with a certificate. Then the four uses. The motion on a circle returns to its start with constant speed, so there is no moment with average velocity 0. For vectors give the proof of [[ana.deriv.mean-inequality]] that creeps along with a little extra speed, and say that it is another proof, which needs no order among the values. Problem: x.ana.deriv.own-derivative. Pictures: the function $x+2x^2\sin\frac1x$ between two parabolas; the chord that turns from one tangent into the other.
3. **How well does a polynomial follow a function?** **Exists:** `dev.ana.deriv.taylor.wandering-centre`. 3 atoms.
   - *Answer:* The polynomial of degree at most $n$ that has the same value and the same first $n$ derivatives at a point is the best one near this point. For $n\ge1$ its error is small compared with the $n$-th power of the distance. For $n=0$ the polynomial is a constant, and the error goes to 0 if the function is continuous at the point. If a real function has one derivative more on an open interval that contains both points, and the points are distinct, the error has the form of the next term, taken at a point in between. If this last derivative is also continuous, the same calculation gives the error as an integral over all points in between. For a fixed point and growing $n$ the error need not go to 0. There is a function that is not 0 and whose derivatives at a point are all 0. If on an open interval no derivative is negative at any point, the series at each of its points gives the function near this point.
   - *Opening:* Take a calculator that can only add, subtract, multiply and divide. How does it find the sine of one tenth? It writes $0.1-\frac{0.001}6$ and has nine correct digits after one more term. What must one know about the sine at the single point 0 to calculate it elsewhere, and how does one know which digits are right?
   - *Afterwards the reader can* find the polynomial of a function at a point, and explain why it has to have these coefficients
   - *Afterwards the reader can* give a bound for its error, and so calculate values with a guarantee
   - *Afterwards the reader can* prove the formula for the error with the mean value theorem, and with an integral
   - *Afterwards the reader can* give a function that differs from the sum of its Taylor series
   - *Afterwards the reader can* say which condition on the derivatives makes the series equal to the function
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): The mean value theorem for two functions.
   - *Needs* [What does the sign of a slope say?](#derivative-first): A bound for the slope bounds the growth.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The change of a function is the integral of its slope, if the slope can be integrated in the sense of Riemann.
   - *Needs* [Which areas can be calculated?](#riemann-integral): Integration by parts.
   - *Needs* [How can one see whether an infinite sum has a value?](#series): A geometric series and series under it.
   - *Helped by* [What does a power series do at its border?](#series): The circle in which a power series has a value.
   - *Leads to* [How is a sum compared with an integral?](#riemann-integral): The same integration by parts, done with sums.
   - *Leads to* [What does a circle know about its inside?](#holomorphic): For functions of a complex variable that have a slope at every point near by, the series always gives back the function near the point.
   - *Leads to* [What changes when the objects have names?](combinatorics.md#series-memory): The derivatives at one point can also be the answers to a question of counting.
   - *Leads to* [How many theorems is the theorem on remainders?](rings.md#split-ring): If $f$ is a polynomial, its Taylor polynomial of degree at most $n$ at $a$ is the remainder on division by $(x - a)^{n + 1}$. To prescribe values at several points is to prescribe remainders for several divisors $x - a_i$. One theorem covers both.
   - *For the writer:* Move the centre: keep $x$ and let the centre $t$ walk from $a$ to $x$. The error as a function of $t$ has a derivative that collapses to one term. This one calculation gives both forms of the error, and the map shows them side by side. Say what each assumes. For the form by the mean value theorem the derivative of order $n+1$ exists. For the form by the integral it is also continuous, which is enough but not necessary. Then the function $e^{-1/x^2}$. Bernstein's theorem is the surprise at the end: signs alone decide. Pictures: the sine with its first four polynomials; the centre that walks and the error that is 0 at the end. On the way it need not shrink all the time.

<a id="implicit"></a>

### When can an equation be solved for some of its variables?

Near a known solution, when the derivative in the variables one is looking for can be inverted. Then one corrects a guess with the inverse of the derivative at one point, again and again, and the corrections come to rest. The solution is unique nearby, it depends differentiably on everything else, and its derivative is found without having a formula for it. The theorem speaks about a neighbourhood and nothing larger. Where the derivative cannot be inverted, solutions may meet, branch or end, and a small change of the data can cause a much larger one of the solution. Best points under a condition are found by asking for just this failure. If one could prescribe the value and the condition at the same time, the point would not be the best one.

*What belongs here.* A reading belongs if it starts from one solution of an equation between finitely many real numbers and asks what happens nearby. How one repeats a step until it comes to rest is asked in *When does repeating a step lead to a solution?*, and what a derivative is in *What is a derivative, if not a slope?* Spaces that are put together from such solutions are the subject of the manifolds in topology.

1. **What does an invertible derivative give?** 2 atoms.
   - *Answer:* An inverse of the map near the point, and it is differentiable as well. To solve $f(x)=y$ for $y$ near $f(a)$ begin with a guess $x$, look at the error $y-f(x)$, and correct the guess by $Df(a)^{-1}$ of the error. The derivative at the one point $a$ is good enough for all corrections nearby, since the derivative changes little there. So the correction is a contraction, and it has exactly one fixed point. The inverse has the inverse derivative. All this holds near the point only. A map of the plane can have an invertible derivative everywhere and still take the same value again and again.
   - *Opening:* Stretch out your arm, and bend it at the elbow. Two angles, at the shoulder and at the elbow, decide where the hand is. Now the hand is to follow a line that somebody draws on the table. Can the two angles always follow? Nobody solves equations for this. One sees how far the hand is off, and corrects. But hold the arm stretched, and try to pull the hand back by a millimetre, straight towards the shoulder.
   - *Afterwards the reader can* find out from a derivative at one point whether an equation $f(x)=y$ can be solved near a known solution
   - *Afterwards the reader can* solve it numerically by corrections with one fixed matrix, and say why they come to rest
   - *Afterwards the reader can* give the derivative of the inverse without a formula for the inverse
   - *Afterwards the reader can* explain with an example why the solution need not be unique far away, and what may happen where the derivative cannot be inverted
   - *Needs* [What takes the place of the slope?](#best-linear): The derivative as a linear map, and the chain rule.
   - *Needs* [How far apart can two maps with the same derivative be?](#best-linear): A bound for the derivative bounds the change of the map.
   - *Needs* [When does repeating a step lead to a solution?](#contraction): A contraction of a complete space has exactly one fixed point.
   - *Needs* [What can one do in a space whose points are maps?](#operators): Maps near an invertible one are invertible, and the inverse depends continuously on the map.
   - *Helped by* [How does Newton's method find a root?](#contraction): There the derivative is taken afresh at each step, which is faster. Here one matrix serves for all steps.
   - *Helped by* [When can a function be undone?](#continuity): The question in one variable, where a sign everywhere gives an inverse everywhere.
   - *Leads to* [When does an equation make one unknown a function of the others?](#implicit): Solve only for some of the unknowns, and keep the others as parameters.
   - *Leads to* [What does a linear map do to every volume?](linear.md#determinant): The derivative of the arm can be inverted unless its determinant, the sine of the angle at the elbow, is zero. The determinant says how much freedom of the hand a small freedom of the angles gives.
   - *Leads to* [What are the charts for?](topology.md#manifolds): Maps that can be undone smoothly are what one uses to change from one chart to another.
   - *Leads to* [When is a map, up to new names for the points, the same as its linear part?](dynamics.md#fixed): Near the point new coordinates turn the map into its linear part. Can one do this also for a step that is repeated, with the same coordinates before and after?
   - *For the writer:* One arm holds the page. Both parts have the length 1, the angle at the shoulder is $\alpha$ and the one at the elbow is $\beta$, so the hand is at $f(\alpha,\beta)=(\cos\alpha+\cos(\alpha+\beta),\,\sin\alpha+\sin(\alpha+\beta))$. The determinant of the derivative is $\sin\beta$; let the reader find it. At $\alpha=0$, $\beta=\frac\pi2$ the hand is at $(1,1)$, the derivative is $\begin{pmatrix}-1&-1\\1&0\end{pmatrix}$ and its inverse $\begin{pmatrix}0&1\\-1&-1\end{pmatrix}$. Move the hand to $(1.1,1)$ and correct three times with this one matrix, before anything is proved. The question then is why it works, and the bound $|\varphi(x)-\varphi(x')|\le\frac12|x-x'|$ answers it. In the proof keep the order: the correction does not lead out of the ball, there is exactly one solution in the ball, and the inverse is differentiable. The wrong turn: *the derivative can be inverted at $a$, so there is an inverse*, without saying where. The hand reaches almost every point with two positions of the elbow, and a full turn of the shoulder changes nothing. Then the stretched arm, $\beta=0$. The hand is at the distance $2\cos\frac\beta2$ from the shoulder, and to pull it back by $\varepsilon$ the elbow must turn by about $2\sqrt\varepsilon$: for a millimetre, with a forearm of 25 centimetres and so $\varepsilon=\frac1{250}$, this is about 7 degrees. And outwards nothing can be done at all. A derivative that cannot be inverted does not show that there is no inverse: $x^3$ has one, which is not differentiable at $0$. If the derivative is invertible at $a$ but not continuous, the claim fails: $x+2x^2\sin\frac1x$ with the value $0$ at $0$ has the slope 1 there and goes up on no interval around it; use it as a problem. Pictures: the arm in its two positions for the same hand; the corrections as points that come together on the target; the small square of angles and its image, once for a bent arm and once for a nearly stretched one.
2. **When does an equation make one unknown a function of the others?** 2 atoms.
   - *Answer:* Near a solution, if the derivative in that unknown is not zero, and for several unknowns if the derivative in them can be inverted. In the plane one sees it: just above the solution the function is positive, just below it is negative, and this remains so a little to the side. In general one adds the parameters to the values and inverts the larger map. The solution is a differentiable function of the parameters, and one finds its derivative by differentiating the equation. So the simple roots of a polynomial move smoothly with its coefficients, and the contour lines of a landscape are smooth curves except at the heights of peaks, pits, passes and other points where the ground is level.
   - *Opening:* On a hiking map each contour line joins the points of one height. Most of them are smooth curves. Follow the line of 1,200 metres, and at one place it crosses itself. What is there on the ground? And why does this not happen at the other places?
   - *Afterwards the reader can* decide where the solutions of $F(x,y)=0$ form the graph of a function, and in which variable
   - *Afterwards the reader can* calculate the slope of a curve that is given by an equation, without solving it
   - *Afterwards the reader can* derive the general theorem from the inverse of a map that remembers the parameters
   - *Afterwards the reader can* say how fast a simple root moves when a coefficient changes, and what a double root does
   - *Needs* [What does an invertible derivative give?](#implicit): The inverse of a map near a point.
   - *Needs* [Why is no value skipped?](#continuity): A continuous function that changes its sign has a zero.
   - *Needs* [Is it enough to know how a map changes along the axes?](#best-linear): Continuous partial derivatives give a derivative.
   - *Needs* [What does the sign of a slope say?](#derivative-first): A positive slope on an interval makes a function go up.
   - *Helped by* [When does a law of change fix the future?](#contraction): There, too, a solution depends on the data, and the solution is a whole function.
   - *Leads to* [What is a best point on a surface?](#implicit): Walk along a contour line of one function and look at another.
   - *Leads to* [Which points still come in when one direction pulls and another pushes?](dynamics.md#fixed): The points that come to rest at a saddle form a smooth curve. There the unknown of the equation is a whole sequence.
   - *Leads to* [What does the second derivative decide?](#second-order): What does a landscape look like at a point where the ground is level?
   - *Leads to* [What is true of almost every value?](topology.md#manifolds): For almost every height the contour lines have no crossing at all.
   - *For the writer:* The landscape carries the page. Begin with a round hill, $x^2+y^2=1$. At $(0,1)$ the curve is a graph over $x$, at $(1,0)$ it is not, but it is one over $y$. So the question is always *solved for what*. Then the elementary proof in the plane, with a picture of a small rectangle: positive along the upper side, negative along the lower side, strictly increasing upwards. It uses the theorem on values that are not skipped and gives existence and uniqueness in one stroke. For several unknowns there is no above and below, and this is why the general proof is a different one: $\Phi(x,y)=(x,F(x,y))$ and the inverse function theorem. Say this change of method aloud. The crossing: $F(x,y)=x^3+y^3-3xy$. Its zeros cross at $(0,0)$, where both partial derivatives vanish; elsewhere on the curve at least one of them does not. The wrong turn: *if $F_y=0$ there is no such function*. For $y^3-x=0$ there is one without a slope at $0$, and for $y^3-x^3=0$ even a smooth one. The theorem gives a sufficient condition. Second half: roots. Let $P(t)=t^n+c_{n-1}t^{n-1}+\cdots+c_0$ have a simple real root $r$. It moves with the coefficient $c_k$ at the speed $-\frac{r^k}{P'(r)}$. The double root of $t^2$ splits for $t^2-\varepsilon$ into $\pm\sqrt\varepsilon$, and for $t^2+\varepsilon$ there is no real root. This is the stretched arm of the last page again, in another dress; let the reader find that out. Do not call the solution *the* function without the two neighbourhoods. Pictures: contour lines with a crossing; the small rectangle with its signs; the roots of $t^2-c$ as a curve over $c$.
3. **What is a best point on a surface?** 2 atoms.
   - *Answer:* A point at which the derivative of what one wants to make large is a multiple of the derivative of the condition. Otherwise one could prescribe the two values near the point independently, keep the condition, and do better. The factor is Lagrange's multiplier, and it is a price: it says how much more one would gain if the condition were relaxed a little. This test finds candidates only. That there is a best point must come from elsewhere, and points where the derivative of the condition vanishes must be looked at separately. If the conditions are inequalities, each price is at least zero, and it is zero for a condition that is not used up. For convex functions the test then also suffices.
   - *Opening:* A path leads across a mountain, and it does not touch the summit. Where on the path is one highest? Look at the map. As long as the path crosses contour lines, one is still going up or down. At the highest point the path only touches a contour line.
   - *Afterwards the reader can* prove Lagrange's condition from the inverse function theorem
   - *Afterwards the reader can* find best points under a condition, and justify that there is one and that no candidate is missing
   - *Afterwards the reader can* read the multiplier as a price
   - *Afterwards the reader can* state the conditions for inequalities, and prove that for convex functions they are enough
   - *Needs* [What does an invertible derivative give?](#implicit): A map to the plane with an invertible derivative takes all values nearby.
   - *Needs* [What takes the place of the slope?](#best-linear): The derivative as a linear map to the numbers.
   - *Helped by* [When does an equation make one unknown a function of the others?](#implicit): The points that satisfy the condition form a smooth curve or surface where the derivative of the condition is not zero.
   - *Helped by* [What does a closed interval give?](#continuity): Why a largest value exists; for more variables the same is true on closed bounded sets.
   - *Helped by* [When does a wall fit between two sets?](geometry.md#positive-weights): A wall between two convex sets gives the prices when the conditions are inequalities.
   - *Leads to* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): On the sphere the condition for the largest value of $\langle Ax,x\rangle$ is $Ax=\lambda x$. The multiplier is an eigenvalue.
   - *Leads to* [What equation must a best function satisfy?](#best-function): The same question when the unknown is a whole curve.
   - *Leads to* [What does convexity give for nothing?](#inequalities-ana): Many inequalities say where a function under a condition is largest.
   - *Leads to* [What does the slope promise?](#optimise): How one finds a lowest point when no equation can be solved.
   - *Missing, statement:* Let $f$ and $g_1,\ldots,g_m$ be continuously differentiable on an open set of $n$-space, and let $f(a)$ be the largest or the least value of $f$ on the set where all $g_i$ vanish. If the derivatives $Dg_1(a),\ldots,Dg_m(a)$ are linearly independent, then $Df(a)$ is a linear combination of them. The library has one condition only. With several, one sees what the linear dependence means, and the proof is the same with a map to a space of dimension $m+1$.
   - *For the writer:* The path and the contour lines carry the page. First the picture, then the proof that needs no picture: if $Df(a)$ and $Dg(a)$ are linearly independent, the map $(f,g)$ takes every pair of values near $(f(a),0)$, so it takes $(f(a)+\varepsilon,0)$. This proof is short because the last page but one did the work. Calculated example: the largest $x+2y$ on the circle $x^2+y^2=5$, and then $\langle Ax,x\rangle$ on the sphere for a symmetric matrix, as a joy that costs one line. Three wrong turns. *Every solution of the equations is a best point*: on the circle one of the two is the worst. *There is a best point, since the equations have a solution*: on $xy=1$ the function $x+y$ has the candidates $(1,1)$ and $(-1,-1)$ and neither a largest nor a least value. And the cusp $y^2=x^3$, where the least $x$ is at a point that no $\lambda$ finds, because the derivative of the condition is zero there. The price: suppose that for each $c$ near $0$ there is a best point $a(c)$ for the condition $g=c$, and that $a(c)$ is differentiable. Then the slope of $f(a(c))$ is $Df(a(c))\,a'(c)=\lambda(c)\,Dg(a(c))\,a'(c)=\lambda(c)$, because $g(a(c))=c$. On the circle $x^2+y^2=c$ the best value is $\sqrt{5c}$, its slope at $c=5$ is $\frac12$, and $\lambda=\frac12$. For inequalities take convex functions only. Show in full that the conditions suffice, which takes three lines, and tell the other direction as a map, with a wall between two convex sets and the point $x_0$ that satisfies all conditions with something to spare. Pictures: the path touching a contour line; the cusp; a permitted region with one fence that is used and one that is not.

<a id="inequalities-ana"></a>

### Which inequalities are worth knowing by heart?

1. **What does convexity give for nothing?** 7 atoms.
   - *Needs, traced:* [What does the sign of a slope say?](#derivative-first) · [What is $e$?](#series)
2. **How is a product of sums bounded?** 8 atoms.
   - *Needs, traced:* [What does convexity give for nothing?](#inequalities-ana)
3. **What does a derivative control?** *(tangent)* 8 atoms.
   - *Needs, traced:* [How is a product of sums bounded?](#inequalities-ana) · [What does convexity give for nothing?](#inequalities-ana) · [May one integrate in either order?](#limit-integral)
4. **How many inequalities are Jensen's in disguise?** *(bridge)* 5 atoms.
   - Joins: [How far can a message be squeezed?](probability.md#entropy)

## Measure and integral

The second channel.

<a id="riemann-integral"></a>

### What does an integral add up?

Values, each counted as long as it lasts. If a quantity changes all the time, one cuts the time into pieces and encloses the total between a sum that is not too large and one that is not too small. If the two can be brought as close as one likes, exactly one number lies between all the lower and all the upper sums, and this is the integral. The total, seen as a function of its end, has as its slope the quantity itself, wherever this is continuous. So an area can be found by guessing a function with a given slope. The rules for slopes, read backwards, become rules for areas, and a sum over whole numbers can be compared with an integral, with corrections that come only from the two ends, and a rest for which there is a formula.

*What belongs here.* A reading belongs if it encloses, calculates or uses the integral of a function on a closed interval of real numbers, or a limit of such integrals. Sets that are no intervals, and limits under the integral in general, belong to *What can be measured, and what cannot?* and the inquiry after it. Integrals along paths in the plane belong to the functions of a complex variable.

1. **Why are area and slope inverse to each other?** **Exists:** `dev.ana.integral.fundamental-one.broken-milometer`. 6 atoms.
   - *Answer:* Let the right end of a region under a graph move. In a short step the area grows by a strip, and this strip is about as high as the graph at this place. So the slope of the area is the height. The other direction adds up small changes: the change of a function on a short piece is its slope somewhere on the piece, times the length of the piece. For the first it is enough that the function is continuous at this place. For the second it is enough that the slope exists everywhere and can be integrated. So every continuous function is the slope of another one, and two such functions differ by a constant.
   - *Opening:* The milometer of a car is broken, but the needle for the speed works. A passenger writes down the lowest and the highest speed of every minute. At the end of the trip, do they know how far they have come? Not exactly. But they can say a number that is surely not too large, and one that is surely not too small. Now they do it for every second.
   - *Afterwards the reader can* enclose an area between lower and upper sums and make the difference small
   - *Afterwards the reader can* give a bounded function that has no integral, and one with infinitely many discontinuities that has one
   - *Afterwards the reader can* prove both halves of the theorem that joins area and slope, and say what each of them assumes
   - *Afterwards the reader can* find an antiderivative of any continuous function, and say which of them has a given value at a given point
   - *Afterwards the reader can* estimate an integral without calculating it
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): The derivative as a best line, and the mean value theorem.
   - *Needs* [What does the sign of a slope say?](#derivative-first): A function with the slope 0 on an interval is constant.
   - *Needs* [What is missing between the fractions?](#line-gaps): Least upper and greatest lower bounds.
   - *Helped by* [In how many ways can one say that the line has no gaps?](#line-gaps): On a closed interval a continuous function varies little on all short pieces at once.
   - *Leads to* [Which areas can be calculated?](#riemann-integral): The rules for slopes, read backwards.
   - *Leads to* [How well does a polynomial follow a function?](#derivative-first): Repeat the theorem on the slope of the slope, and so on.
   - *Leads to* [May one differentiate a limit?](#exchange): May a limit be taken under the integral?
   - *Leads to* [How far apart can two maps with the same derivative be?](#best-linear): All functions with one slope form a set without a preferred member.
   - *Leads to* [When does a law of change fix the future?](#contraction): A law of change is written as an integral, and then it is a contraction on a short time, if the law is tame enough.
   - *Leads to* [What is length for a complicated set?](#measure): The function that is 1 on the fractions has no integral here. With another idea of length it has one.
   - *For the writer:* Lower and upper sums are the two numbers of the passenger. Show that a further point in the partition never makes the lower sum smaller, because any lower sum lies below any upper sum for this reason only. In the same way a further point never makes the upper sum larger, and two partitions have a common refinement. For a rising function and pieces of equal length the gap is one stack of boxes, height of the whole rise times one width: the picture that carries the proof, and it needs no theorem on continuity. The two halves of the main theorem are two readings of one picture, the strip. The map shows which of the two needs the mean value theorem and which does not. Say that a function that grows by its slope needs an integrable slope, and that slopes exist that are not. Pictures: the stack of boxes; the strip. The meeting of area, slope and border in higher dimensions is only named.
2. **Which areas can be calculated?** **Exists:** `dev.ana.integral.gaussian.under-the-bell`. 4 atoms.
   - *Answer:* The integral of every integrable function for which one can guess an antiderivative, and more. The product rule and the chain rule, read backwards, turn one integral into another. An area that is symmetric can be known without an antiderivative. A volume can be cut in two directions, and the two results agree. In this way even the area under the bell curve $e^{-x^2}$ is found, which is the square root of $\pi$, although this function has no elementary antiderivative. Often a comparison is enough. If a function on $[1,\infty)$ is falling and never negative, the sum of its values at the whole numbers has a value exactly if the areas under the curve have a common bound.
   - *Opening:* Archimedes proved that the number $\pi$ is a little less than twenty-two sevenths. He used a polygon with ninety-six sides. Here is a proof in one line. The function $\frac{x^4(1-x)^4}{1+x^2}$ is positive between 0 and 1. Its area is exactly $\frac{22}7-\pi$.
   - *Afterwards the reader can* turn an integral into a simpler one by parts or by a change of the variable
   - *Afterwards the reader can* find an integral from a symmetry
   - *Afterwards the reader can* change the order of two integrations, and say why this is allowed for continuous functions
   - *Afterwards the reader can* find the area under the bell curve in two ways and compare the ideas
   - *Afterwards the reader can* decide with an area whether a sum has a value
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The integral, and how it is found from an antiderivative.
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): The product rule and the chain rule.
   - *Needs* [How can one see whether an infinite sum has a value?](#series): Sums and blocks.
   - *Helped by* [Does it matter which limit is taken first?](#exchange): Two limits may change places if one of them is uniform.
   - *Leads to* [How is a sum compared with an integral?](#riemann-integral): The sum and the area differ by a number that settles down. How can the difference be calculated?
   - *Leads to* [May one integrate in either order?](#limit-integral): The same exchange for functions that are not continuous, and where it fails.
   - *Leads to* [Which definite integrals fall to residues?](#residues): Some areas on the line are found by a walk through the complex plane.
   - *Leads to* [How many cycles has a permutation on average?](groups.md#cycles): The sum $1 + \frac12 + \dots + \frac1n$ is the average number of cycles of a permutation of $n$ things. With Euler's constant one can now say how many that is. For a million things it is about $\ln 1\,000\,000 + 0.577$, or $14.39$.
   - *For the writer:* The bell curve is the centre. Give the proof by a parameter in full, because it stays on the line and uses only what the reader has. The proof by polar coordinates uses areas in the plane that are not yet founded; show its picture, say what is missing, and let the map show that both come from the same triangle. Integrals over the whole line are limits, and the page defines them in a sentence. The change of the order needs only that a continuous function on a rectangle varies little on all small boxes. Problem: x.ana.integral.mirror. Pictures: the staircase of a falling function; the hill over the plane, cut in slices and in rings.
3. **How is a sum compared with an integral?** **Exists:** `dev.ana.series.stirling.pack-of-cards`. 5 atoms.
   - *Answer:* Add the values of a function with a continuous slope at the whole numbers from $a$ to $b$, and count the two ends with half their weight. This sum minus the integral is the integral of the slope times a saw. Integrating by parts again and again, one finds, if the function has enough derivatives, corrections that depend only on the two ends, and a rest that can be bounded. The corrections contain one sequence of fractions, the numbers of Bernoulli, and the same numbers give the formulas for the sums of powers. With $\ln$ in the place of the function one finds how large $n!$ is: about $\bigl(\frac ne\bigr)^n\sqrt{2\pi n}$. The number under the root comes from a product that Wallis found.
   - *Opening:* How many digits has the number of orders of a pack of 52 cards? Multiplying takes time. A little formula gives 68 at once, and gives the number itself with an error of less than two in a thousand. In it stand $e$ and $\pi$. What have cards to do with a circle?
   - *Afterwards the reader can* compare a sum with an integral and bound the difference
   - *Afterwards the reader can* find formulas for sums of powers with the Bernoulli numbers
   - *Afterwards the reader can* calculate a slowly converging sum to many digits from its first few terms
   - *Afterwards the reader can* derive the growth of $n!$ and say where $\pi$ enters
   - *Needs* [Which areas can be calculated?](#riemann-integral): Integration by parts, and the integral test.
   - *Needs* [How well does a polynomial follow a function?](#derivative-first): Errors that have the form of an integral.
   - *Needs* [What is $e$?](#series): The number $e$ as a limit.
   - *Leads to* [What is the Gamma function?](#continuation): A function that has the value $n!$ at $n+1$.
   - *Leads to* [How does analysis return to counting?](numbers.md#pnt): The sum of $\ln k$ over all $k \le n$ is close to an integral. The prime number theorem concerns the sum over primes only: it says that the sum of $\ln p$ over the primes $p \le x$, divided by $x$, goes to $1$.
   - *Leads to* [Does it depend on the dimension?](probability.md#walks): By Stirling's formula, a walk on the line that goes one step left or right with equal chances is back at its start after $2n$ steps with a chance of about $\frac{1}{\sqrt{\pi n}}$. The sum of these chances is the expected number of visits, and it passes every bound. If the chance $r$ of ever returning were less than $1$, the expected number would be $\frac1{1-r}$, since each return is a new start. So the walk returns with probability $1$. In space it may not.
   - *For the writer:* Begin with the saw: $\{x\}-\frac12$ is an antiderivative of 1 on each piece, chosen with mean 0. Choose the next antiderivative again with mean 0, and so on. The $n$th function in this row is $B_n(x)/n!$ on each piece, where $x$ runs from 0 to 1. So the polynomials of Bernoulli are found, up to the factor $n!$, and not defined first. The series of corrections does not converge in general. Say that a bound for the rest decides where to stop. In examples in which the corrections first become smaller this is often near the smallest one. The corrections alone do not tell: for $M\cos(2\pi x)$ on $[0,1]$ all of them are 0, and the rest is $M$. The proof of Stirling's formula by the falling quotients uses no Bernoulli number and finds the constant with Wallis. The proof in the cluster of the Gamma function ends with the bell curve. It uses the theorem on dominated convergence, which comes later, so it is only an outlook here. The map has both ways. Check that the page asks for the constant before it gives it. Problem for later: x.ana.gamma.raabe, whose solution uses the reflection formula of the Gamma function. Pictures: the saw and its smooth relatives; the gap between the staircase and the curve, pushed together into one box.

<a id="measure"></a>

### What can be measured, and what cannot?

Cover a set with countably many intervals, and take the greatest lower bound of the total lengths of such covers as its outer length. On the sets that cut every other set without loss it adds up along sequences of disjoint sets, and there it is called the length. All sets that arise from intervals by complements and countable unions are among them, a dust without a single interval of positive length too. The same construction makes a measure from prices for an algebra of simple sets, if the empty set costs 0, no price is negative, and the prices add up whenever a sequence of disjoint simple sets has a simple set as its union. If the whole is a countable union of simple sets with finite prices, these prices determine the measure on all sets that arise from the simple ones by complements and countable unions. So for the Borel sets in space there is only one volume that is finite for cubes and does not change when a set is moved, up to the choice of a unit, and a linear map must multiply it by one factor. Not all sets can take part. And among those of length zero there are still differences, which a dimension can measure.

*What belongs here.* A reading belongs if it asks which size a set has, or whether it has one. Functions and their integrals belong to *When may a limit pass through an integral?*, and what small balls know about a set or a function belongs to *When is a function recovered from its averages?* Chances are measures too; where they come from is asked in *What is a chance?*

1. **What is length for a complicated set?** **Exists:** `dev.ana.length.dust.half-a-stick`. 6 atoms.
   - *Answer:* The greatest lower bound of the total lengths of all sequences of intervals that cover it. This is its outer length, and no cover need reach it. With finitely many intervals the prices of two parts need not add up to the price of the whole. With sequences they do, at least for all sets that cut each test set without loss, and these are closed under complements and countable unions. So a dust in a stick of length 1, without any interval of positive length, has the length that its gaps leave to it.
   - *Opening:* Take a stick of length 1 and cut a piece of length $\frac14$ out of its middle. From each of the two rests cut $\frac1{16}$ out of the middle, from each of the four rests $\frac1{64}$, and go on for ever. Together the pieces cut out have the length $\frac12$. What is left is a dust. Between any two of its grains there is a gap, so no interval of positive length has survived. And still half of the stick must be there. Where?
   - *Afterwards the reader can* find the outer length of a set by giving a cheap cover and by showing that no cover is cheaper
   - *Afterwards the reader can* say why sequences of intervals are needed, and show what goes wrong with finitely many
   - *Afterwards the reader can* prove that a set cuts every test set without loss, and get new such sets from old ones
   - *Afterwards the reader can* calculate the length of a set that is a limit of simpler ones, and say when this may be done
   - *Afterwards the reader can* make a dust of any length between 0 and 1
   - *Needs* [In how many ways can one say that the line has no gaps?](#line-gaps): Finitely many of the open intervals that cover a closed and bounded one are enough. This is why such an interval has no cheaper cover.
   - *Needs* [May one add infinitely many numbers in any order?](#exchange): Sums of numbers that are not negative may be taken in any order and in groups.
   - *Helped by* [What fits into a list?](logic.md#sizes): Countable sets. The page says in the margin what is meant.
   - *Helped by* [Why are area and slope inverse to each other?](#riemann-integral): The integral by lower and upper sums, which has no value for the function on $[0,1]$ that is 1 on the dust and 0 elsewhere.
   - *Helped by* [What is left of distance when only the open sets are kept?](topology.md#opens): Open and closed sets. On the line the page needs only that an open set is a union of countably many intervals.
   - *Leads to* [How few sets decide a measure?](#measure): Two measures that give each bounded interval its length agree on all Borel sets. Why?
   - *Leads to* [Which sets have no length?](#measure): Is there a set that cuts some test set with a loss?
   - *Leads to* [What if one cuts the values and not the domain?](#limit-integral): The function on $[0,1]$ that is 1 on the dust and 0 elsewhere has no integral by lower and upper sums. With lengths of sets it has the integral $\frac12$.
   - *Leads to* [What do small averages say?](#averages): The dust contains no interval of positive length, but around almost every one of its grains it fills nearly all of each interval that is small enough.
   - *Leads to* [Can countably many thin sets fill the plane?](topology.md#baire): The dust is small in another sense, for it is closed and contains no interval of positive length. The line is not a union of countably many such sets, and still it is the union of a set of length zero with countably many of them.
   - *Leads to* [How can something happen that has the chance zero?](probability.md#chance-means): Toss a fair coin for ever, each toss independent of all the tosses before it. The chance of an event about the tosses is the length of a set of numbers between 0 and 1, those whose binary digits show the event.
   - *For the writer:* The dust carries the inquiry, so its picture stands at the opening, five steps deep, beside the Cantor set with gaps $3^{-n}$. The wrong turn is to cover with finitely many intervals. It breaks when the gaps are measured: they are dense, so finitely many intervals that cover them cover the whole stick up to finitely many points, price 1, and the dust has the price $\frac12$. Together that is more than the stick. Then the price with sequences. First show with umbrellas that the fractions get the price 0, so that the reader fears that everything may be free. Only then comes the one place with real work, that $[a,b]$ costs $b-a$, and it comes from the promise *Cover* of the earlier page. Do dimension one in the text, and say in a margin note what a box is. Carathéodory's condition has to be found and not given. Ask what a set $A$ must do so that prices add up, first for the test set $[0,1]$, then for all $T$, since after one cut the pieces are cut again. Step 2 of the proof is the heart: with a sequence of disjoint measurable sets one cuts $T$ by one after the other. Show that a half line cuts well, because it cuts each interval of a cover into two of the same total length. The theorem on closed and open sets comes at the end, for readers who find the test sets strange: a set is measurable exactly if there are open sets around it for which the outer length of what they contain beyond the set is as small as one likes. State it, prove (1) to (2) for finite outer measure, and leave the rest to the atom. Problem: x.ana.length.two-kinds-of-small.
2. **How few sets decide a measure?** 4 atoms.
   - *Answer:* A system of simple sets is enough if with two sets it contains what they have in common. Two finite measures that agree on it, and on the whole, agree on everything that arises from it by complements and countable unions. If the simple sets even form an algebra, the empty set has the value 0, no value is negative, and the values add up whenever a sequence of disjoint simple sets has a simple set as its union, there is always a measure with these values. So a measure on the Borel sets of the line that does not change under translations is known as soon as one knows its value for one bounded interval of positive length, if this value is finite.
   - *Opening:* Four boxes hold one kilogram of sand together. You may weigh the first two boxes together, and then the second and the third together. Each time the scales show half a kilogram. Do you know how much is in the second box? No. Each box may hold a quarter. Or the second and the fourth hold half a kilogram each, and the others nothing. You have weighed two sets, and you do not know what they have in common.
   - *Afterwards the reader can* prove a statement about all Borel sets from the same statement about intervals
   - *Afterwards the reader can* decide whether a system of sets determines a measure, and give two measures if it does not
   - *Afterwards the reader can* build a measure from its values on simple sets, and say which condition needs work
   - *Afterwards the reader can* show that a measure is the usual volume by testing translations and one cube
   - *Afterwards the reader can* show that events are independent by testing simple events
   - *Needs* [What is length for a complicated set?](#measure): Measures, outer measures, and the limit of a rising sequence of sets.
   - *Helped by* [What does a set of elements generate?](groups.md#subgroups): The smallest subgroup that contains given elements is the intersection of all that do. The smallest system of sets closed under some operations is found in the same way.
   - *Leads to* [What does a determinant do to volume?](#measure): For an invertible linear map the volume of the image does not change either when the set is translated. So it is the old volume times one factor.
   - *Leads to* [May one integrate in either order?](#limit-integral): Two ways to measure a set in the plane by its slices agree for rectangles, and so for all Borel sets.
   - *Leads to* [What does new information do to a chance?](probability.md#independence): If each of two systems contains with two events what they have in common, the independence of the systems passes to all events made from them, by this theorem used twice.
   - *Leads to* [How does one take the mean over infinitely many elements?](groups.md#compact-groups): On a compact group the regular measure that no translation changes, with the value 1 for the group, is unique too. There one has no cubes, and the proof takes averages over the group.
   - *For the writer:* The sand returns from the pages on chances. The wrong turn is the plan "the sets on which the two measures agree are closed under everything". Let the reader test it operation by operation: complements, disjoint unions and rising unions go well, intersections do not, and the four boxes show it. So one may ask for intersections only from the simple sets. That they then come for free for the smallest system is the proof to show in full, step 1 of [[ana.measure.generator.proof]]; it fixes one set and moves the other, twice. Name the trick, since it returns with independent events and with Fubini. The finiteness is needed where a difference is taken; the counting of fractions once and twice shows what happens without it. Then the existence in general, as a repetition of the page before with simple sets in the place of intervals; the reader should write it. The uniqueness of volume is the reward, with the picture of a cube cut into $2^n$ cubes. Regularity shows the same method with another property: prove it for closed sets, and show that the property is kept. Leave its part (c) for averages and differences. Problem: x.ana.length.independent-systems.
3. **Which sets have no length?** 5 atoms.
   - *Answer:* Put two numbers into one class if their difference is rational, and choose from each class one number in $[0,1)$. If the chosen set had a length, countably many disjoint copies of it, each turned on a circle of length 1, would fill the circle, and neither zero nor a positive number can be the length of each copy. The second half can also be seen from a single copy. A set of positive length has two points at each small enough distance, and here no distance except 0 is rational. So the length could only be 0, and the copies exclude this. By the same thought every set of positive length has a part without a length. The proof makes infinitely many choices at once and gives no rule for them.
   - *Opening:* Cut a circle into infinitely many pieces that one can number $1,2,3,\dots$, all of the same shape, each one a turned copy of the first. How long is one piece? If the length is zero, the whole circle has the length zero. If it is positive, the circle is infinitely long. So there can be no such cut. But there is one.
   - *Afterwards the reader can* prove that no length for all sets gives the unit interval the length 1, adds up along sequences of disjoint sets and is unchanged by translations
   - *Afterwards the reader can* show that a set of positive length contains all small distances, and use this for other sets than the one of the page
   - *Afterwards the reader can* show that an additive function that is measurable is a multiple of the variable
   - *Afterwards the reader can* say which of the four demands on a length can be kept together, and which one the theory gives up
   - *Needs* [What is length for a complicated set?](#measure): Outer length, and measurable sets with an open set around them and a Borel set inside.
   - *Needs* [How few sets decide a measure?](#measure): Lengths of Borel sets are approximated by open sets.
   - *Helped by* [What does a choice function give?](logic.md#maps): What a choice from infinitely many sets at once means.
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): The classes are the cosets of the fractions in the additive group of the numbers.
   - *Leads to* [How can a ball be cut into two balls?](groups.md#amenable): If only sums of finitely many pieces are asked for, the length on the line can be extended to all sets, with values that no motion changes. In space no such values for all sets give the unit ball a finite positive volume, for a ball can be cut into finitely many pieces from which two balls of the same size are made. The group of motions decides it.
   - *Leads to* [What does choice make that nobody can show?](logic.md#choice): The proof makes a set by infinitely many choices at once. What would be lost without this right?
   - *Leads to* [How bad can a function be?](#continuity): Functions with $f(x+y)=f(x)+f(y)$ that are not multiples of $x$ exist by a choice of a basis over the fractions. By the theorem on distances none of them is measurable.
   - *Leads to* [What do small averages say?](#averages): The crowded interval is a first case of a theorem on almost all points of a set.
   - *For the writer:* The four demands are: every set has a length, the unit interval has the length 1, translations do not change it, and lengths add up along sequences of pairwise disjoint sets. Any three of them can be kept. Without the first there is the length of measurable sets, without the second the value 0 for all sets, without the third the value 1 for sets that contain 0 and 0 for the others, and without the last the outer length. The wrong turn is to give the set $V$ its outer length and to go on. It breaks at the sum over the copies. The circle of the opening is $[0,1)$ with addition modulo 1; say it at once. Use each rational turn $q$ with $0\le q<1$ once. To turn $V$ by $q$, cut it at $1-q$ and translate the lower part by $q$ and the upper part by $q-1$. So a length that translations do not change is not changed by a turn either. The proof that teaches most is the one with the crowded interval, with the picture of two sets that each fill more than three quarters of nearly the same interval and must meet. It is a pigeonhole argument for lengths. The proof with the overlap $|A\cap(A+t)|$ is told in five lines and compared: it needs no crowded interval, only a set of finite positive length and that a small translation changes such a set little. This second fact comes from finite unions of intervals. Then the second look at Vitali's set. The set that is measurable and no Borel set uses the staircase, which is met properly only in the inquiry on averages. Tell it as a tangent at the end of the page, with a picture, and send the reader to the atom for the details. Problem: x.ana.length.two-dusts, whose part (c) says that a set can have all small distances and the length zero. The other problem is x.ana.measure.additive.
4. **What does a determinant do to volume?** 1 atoms.
   - *Answer:* Its absolute value is the factor by which a linear map of space to itself multiplies every volume. For an invertible map there is one factor for all Borel sets, however ragged, and this comes from the uniqueness of volume. That the factor is the absolute value of the determinant can then be tested on simple maps. Or use the ball for orthogonal maps and the cube for diagonal ones, and write each matrix as an orthogonal one, then a diagonal one, then an orthogonal one. A map without an inverse sends the whole space to a set of volume zero.
   - *Opening:* Push the top of a stack of paper sideways. The rectangle that one sees from the side becomes a slanted figure, longer and thinner, and its area is the same. If the top is moved by at most the width of the stack, one can cut off a triangle and put it back on the other side. But now draw a cat on the side of the stack. After the push the cat is slanted. Has its area changed? Nobody can cut a round cat into finitely many triangles.
   - *Afterwards the reader can* find the volume of an ellipsoid, a simplex and any linear image of a known set
   - *Afterwards the reader can* find the factor of an invertible linear map from one Borel set of finite positive volume and its image
   - *Afterwards the reader can* explain in two ways why the factor is the absolute value of the determinant, and say what each explanation needs
   - *Afterwards the reader can* count with a volume the cosets of a lattice of full rank in the points with whole coordinates
   - *Needs* [How few sets decide a measure?](#measure): A measure on the Borel sets of space that is finite for cubes and unchanged by translations is a multiple of the volume.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The determinant of a map, and that it is multiplicative.
   - *Needs* [Why does every road lead to the same reduced matrix?](linear.md#elimination): Every invertible matrix is a product of simple ones.
   - *Helped by* [Which axes does a map prefer?](linear.md#svd): Every matrix is an orthogonal one, then a diagonal one, then an orthogonal one. The second proof uses this.
   - *Helped by* [How does a volume begin to change?](#best-linear): How the factor changes when the map moves away from the identity.
   - *Leads to* [How does a bent map move volume?](#averages): A map with continuous derivatives is nearly linear near each point. Its factor there is the absolute value of the determinant of the derivative, and it can change from place to place.
   - *Leads to* [What does volume force?](geometry.md#lattice-points): The index of a lattice of full rank in the points with whole coordinates is a volume, by a comparison of two tiles. The same comparison shows that a set with more volume than one tile contains two different points whose difference lies in the lattice.
   - *Leads to* [Why the ball?](geometry.md#isoperimetric): Volumes and linear maps are the first tools there.
   - *For the writer:* The wrong turn is to cover the cat with small squares and to follow each one. It leads to a proof, but slanted squares are no boxes, and one has to compare covers of two kinds. The page takes the way round: do not calculate, ask what the new volume $\lambda(AE)$ still satisfies. For an invertible $A$ it is unchanged by translations of $E$, so there is one number $c(A)$. Now $c(AB)=c(A)c(B)$ is free, and for each kind of map one test set is enough, a Borel set of finite positive volume. This is the thought to take along, and the page should say so: uniqueness is a way to calculate. Give the proof with elementary matrices in full, the shear by at most one width by cutting a cube, and larger shears from it by a change of scale. Then the ball: every orthogonal map keeps the distance to the origin and so the ball, whether it is a rotation, a reflection or composed of such maps. So $c=1$ without a picture and without a calculation. A diagonal map is tested on the cube, and the decomposition into an orthogonal, a diagonal and an orthogonal map gives all others. Then the ellipsoid. The first proof needs from linear algebra only that $\det$ is multiplicative, what it is for simple matrices, and that these make all invertible ones. The second needs that decomposition. The sign is lost here; say where it lives, on the page on area with a sign. Drills on simplices and on the index. Problems: x.ana.length.simplex and x.ana.length.count-by-volume. Pictures: the cat before and after; the sheared cube cut and refilled; two tiles for one lattice.
5. **How large is a set of measure zero?** *(tangent)* 4 atoms.
   - *Answer:* Give a small piece not its diameter as price, but a power of it, with an exponent $s\ge0$, and use finer and finer covers. For $s=0$ each piece that is not empty costs 1, also a single point, and the empty set always costs 0. For each set there is one place, its dimension: for a smaller $s$ the total price is infinite, and for a larger $s$ it is zero. At the place itself it can be zero, positive or infinite. For a set made of smaller copies of itself one can guess the place from an equation. To prove that the dimension is not smaller, find a mass on the set of which no small piece carries too much, since such a mass speaks about all covers at once.
   - *Opening:* Make a photograph of a line segment three times as large, and it consists of three copies. A square gives nine, a cube twenty-seven: $3^1$, $3^2$, $3^3$. Now make the Cantor set three times as large. One gets two copies of it. So which dimension has it, if $3^s=2$?
   - *Afterwards the reader can* find an upper bound for the dimension by a cover and a lower bound by a mass
   - *Afterwards the reader can* calculate the dimension of a self-similar set, and check the condition under which the formula holds
   - *Afterwards the reader can* use maps that do not stretch too much to compare dimensions
   - *Afterwards the reader can* say why the guess in the opening is no proof
   - *Needs* [What is length for a complicated set?](#measure): Outer measures, and the Cantor set.
   - *Needs* [How few sets decide a measure?](#measure): A mass on the dust is given by its values on the pieces of each step.
   - *Helped by* [When does a law of change fix the future?](#contraction): A compact set made of smaller copies of itself is the fixed point of a contraction, on a space whose points are the compact sets that are not empty.
   - *Helped by* [How can something happen that has the chance zero?](probability.md#chance-means): The mass on the Cantor set is the law of a random number whose digits in base three are 0 or 2, by independent tosses of a fair coin.
   - *Leads to* [Can one see how large a dust is from its shadows?](#measure): Is there always a mass that proves the lower bound?
   - *Leads to* [What happens when it starts again?](probability.md#brownian): With probability one the times at which a Brownian path on the line is at zero form a closed set of length zero without an isolated point, so again a dust that cannot be counted.
   - *For the writer:* The wrong turn is the calculation of the opening, $H^s(3C)=3^sH^s(C)=2H^s(C)$, so $3^s=2$. It assumes that $H^s(C)$ is neither $0$ nor infinite. Ask what the same calculation says about the set of the finite decimal fractions in $[0,1)$, multiplied by ten: it consists of ten copies, so the equation gives $s=1$, but the set is countable and has the dimension 0. The upper bound comes from one cover for each fineness. The lower bound speaks about all covers. This contrast is the idea of the page, and the mass resolves it. The coin gives the mass. Show the proof for the Cantor set in full and the theorem of Moran and Hutchinson as a statement with the idea of cutting all branches at one scale. The theorem that Borel sets are measurable for $H^s$ is shown with its picture of rings, because it answers why $H^s$ is a measure on the Borel sets. The curve of dimension $\frac{\ln4}{\ln3}$ is a good drill. Problems: x.ana.fractals.triangle, x.ana.fractals.connected.
6. **Can one see how large a dust is from its shadows?** *(tangent)* 3 atoms.
   - *Answer:* In almost every direction one can, as long as the dimension is at most one. If a compact set has a positive measure of dimension $s$, then it carries a mass that is spread out as $s$ asks. Such a mass has a finite energy for each exponent $t$ with $0<t<s$. If also $t<1$, the average over all directions of the energies of its shadows is finite, so in almost every direction the energy is, and the shadow has at least the dimension $t$. Now let a compact plane set have the dimension $d>0$. For each positive $t$ smaller than $d$ and 1 there is an $s$ with $t<s<d$, and for this $s$ the measure is infinite, so there is a mass. Take a sequence of such $t$ that tends to the smaller one of $d$ and 1. A shadow never has a larger dimension than the set. So in almost every direction the shadow of a compact plane set has the dimension of the set, or one if this is smaller. Single directions can be exceptions.
   - *Opening:* Take all points of the plane whose two coordinates are in the Cantor set. If the light comes from above, the shadow on the floor is a Cantor set, a dust again. Now turn the light by forty-five degrees. The shadow has no gap at all.
   - *Afterwards the reader can* count boxes, and say when this gives too large a dimension
   - *Afterwards the reader can* find a spread mass on a set by moving mass away from places that have too much
   - *Afterwards the reader can* prove a statement for almost all directions by averaging
   - *Needs* [How large is a set of measure zero?](#measure): Dimension, and the bound from a mass.
   - *Needs* [May one integrate in either order?](#limit-integral): The energies of the shadows are integrated over the angle, and two integrals are exchanged.
   - *Helped by* [Why is the largest flow the smallest cut?](combinatorics.md#network): On a finite tree the largest mass that respects a bound at each branch is as large as the smallest cut. The proof here moves mass in a similar way and then takes a limit.
   - *Leads to* [What do small averages say?](#averages): Which part of a small ball does a set fill? For a Borel set and the usual volume the part tends to 1 at almost every one of its points.
   - *Leads to* [When does a polynomial have a nonzero value?](combinatorics.md#algebra-counts): Over a finite field a set that contains a line in each direction must have at least a share of the space that depends only on the number of coordinates. This is proved there with polynomials.
   - *For the writer:* The two shadows are the picture. That the shadow at forty-five degrees is full is part (a) of x.ana.length.two-dusts, up to the scale: the sums of two points of the Cantor set fill $[0,2]$. The wrong turn is to count boxes that all have the same size, smaller and smaller. It gives the fractions between 0 and 1 the dimension one. The proof that teaches most is the average over the angles, step 3 of [[ana.fractals.projections.proof]]. Show there why $t<1$ is needed: the integral of $|\cos\theta|^{-t}$ over the angles is finite only then. The lemma of Frostman may be stated with the picture of the tree and proved in a fold. This page waits for the exchange of integrals.

<a id="limit-integral"></a>

### When may a limit pass through an integral?

Cut the values of a function and not its domain. Then the integral of a measurable function that is not negative is approached by sums of values times lengths, and it follows increasing limits. If such functions converge at almost every point and the integral of the limit is smaller than the limit of the integrals, mass has escaped: upwards on smaller and smaller sets, sideways to infinity, or by becoming flat over a long distance. One integrable bound for all functions stops all three ways. On a space of finite measure one can say exactly what must be stopped. For $p\ge1$ the measurable functions for which $|f|^p$ is integrable form complete spaces, if functions that are equal almost everywhere count as one, in which almost everywhere, in the mean and in measure are three different ways to converge. Let two spaces be countable unions of pieces of finite measure, and let a function be measurable for the product. Then the two integrals may be exchanged if the function is not negative or has an integrable absolute value.

*What belongs here.* A reading belongs if it asks what happens to an integral when the function changes along a sequence, or what the limits of functions are. What has a length at all belongs to *How long is a set?*, and what averages over small balls tell belongs to *When is a function recovered from its averages?*

1. **What if one cuts the values and not the domain?** **Exists:** `dev.ana.measure.monotone.sorted-coins`. 6 atoms.
   - *Answer:* Then even wild functions can be integrated, since one only has to know how large the set is on which the function has a value close to a given number. The integral of a measurable function that is not negative is the least upper bound of the integrals of the simple functions under it. A simple function here is measurable and has only finitely many values, all of them finite and not negative. For such functions it follows every increasing limit. From this come sums and series, and on a closed and bounded interval the integral agrees with the old one wherever the old one exists.
   - *Opening:* Empty your purse on a table and count the money. One person takes the coins in the order in which they lie there and adds: two, ten, two, fifty, two, and so on. Another one first sorts them: seven coins of two cents, three of ten, one of fifty. Both get the same amount. Now take a function on an interval in the place of the coins. The first way cuts the interval into small pieces and asks for one value on each. But the function that is 1 on the dust and 0 beside it takes the value 0 in every piece, however small, so from below one counts nothing. The second way asks how long the set is on which the value is 1, and finds $\frac12$.
   - *Afterwards the reader can* calculate the integral of a function with finitely many or countably many values from the sizes of its sets
   - *Afterwards the reader can* show that a function is measurable, also if it is a limit of others
   - *Afterwards the reader can* explain why the simple functions are taken from below only
   - *Afterwards the reader can* pass from sets to simple functions to all functions in a proof
   - *Afterwards the reader can* decide whether a function has an integral by lower and upper sums
   - *Needs* [What is length for a complicated set?](#measure): Measurable sets, and the rule that the lengths of increasing sets tend to the length of their union.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The integral by lower and upper sums, with which the new one is compared.
   - *Helped by* [May one add infinitely many numbers in any order?](#exchange): A series of numbers that are not negative is an integral for the counting of points.
   - *Helped by* [What do maps to two points say?](topology.md#opens): Inverse images of open sets. The page calculates only with the sets $\{f>t\}$.
   - *Leads to* [What are the three theorems?](#limit-integral): For functions that are not negative increasing limits are safe. What if the functions do not increase?
   - *Leads to* [May one integrate in either order?](#limit-integral): Cut the region under the graph of a measurable function that is not negative into layers or into columns. Both give its size.
   - *Leads to* [How does a bent map move volume?](#averages): A measurable map carries a measure along. Why does it carry integrals along at once?
   - *Leads to* [Whose average is it?](probability.md#chance-means): The average of a random number is an integral, and if the number is never negative, the layers are the chances to exceed a given value.
   - *Leads to* [Which areas can be calculated?](#riemann-integral): Where the old integral exists, the new one agrees with it, so the rules of calculation remain there.
   - *For the writer:* The purse carries the page. Sort by value, count, multiply. The wrong turn is to define the integral from above as well, like the old one. It breaks at $\frac1{\sqrt x}$ on $(0,1]$, for no simple function lies above it: its finitely many values are finite, and still the area is 2. So from below only. The price is that additivity is no longer clear, for a simple function under $f+g$ need not split. Let the reader feel this gap before the theorem on increasing limits closes it. Prove that theorem in full: take a simple measurable $s$ with $0\le s\le f$ and a number $c$ with $0<c<1$, and watch the sets $\{f_n\ge cs\}$ grow to everything. This is the heart, and it is the rule for increasing sets once more. Then additivity in three lines. Then the comparison with lower and upper sums, with the dust as the function that only the new integral reaches. State the criterion with the null set, and prove here only what the comparison gives. Layers at the end, as the picture turned by a quarter: the area under a graph from strips lying one on another. Join: the average of a whole number that is not negative is the sum of the chances to be at least 1, at least 2, and so on.
2. **What are the three theorems?** **Exists:** `dev.ana.measure.dominated.moving-block`. 4 atoms.
   - *Answer:* All functions here are measurable. For increasing functions that are not negative the integral of the limit is the limit of the integrals. If functions that are not negative converge at almost every point, mass can be lost in the limit and never gained. If functions converge at almost every point and one integrable function lies over all their absolute values, nothing is lost. The third theorem lets one differentiate under an integral with a parameter $t$ in an open interval. For this the function of $x$ must be integrable for each $t$, and for all $x$ outside one null set it must have a slope at every $t$ of the interval, with one integrable function of $x$ over the absolute values of all these slopes.
   - *Opening:* Take a block of area 1 and move it. Make it narrower and higher, $n$ on the interval $(0,\frac1n)$. Or push it to the right, $1$ on $[n,n+1]$. Or press it flat, $\frac1n$ on $[0,n]$. Each time the area is 1 for every $n$. Now look at one point and wait. The value there tends to 0, in all three cases. The limit function is 0, and its area is 0. Where did the block go?
   - *Afterwards the reader can* find the way in which the mass of a sequence of functions escapes
   - *Afterwards the reader can* decide which of the three theorems applies, and find a bound that is integrable
   - *Afterwards the reader can* give a sequence that shows why a condition cannot be dropped
   - *Afterwards the reader can* differentiate an integral with a parameter, and say what must be checked
   - *Needs* [What if one cuts the values and not the domain?](#limit-integral): The integral of functions that are not negative, and increasing limits.
   - *Helped by* [Does it matter which limit is taken first?](#exchange): Limits of functions and the uniform kind, which saves the integral on a bounded interval.
   - *Helped by* [What does the sign of a slope say?](#derivative-first): The mean value theorem, which carries a bound for slopes to a bound for quotients.
   - *Helped by* [May one differentiate a limit?](#exchange): The same question for sums of functions, with uniform bounds.
   - *Leads to* [How close is almost everywhere to everywhere?](#limit-integral): On a space of finite measure convergence at almost every point becomes uniform if a small set is left out.
   - *Leads to* [What fills the gaps between functions?](#limit-integral): An integrable bound is enough. What exactly is needed on a space of finite measure?
   - *Leads to* [How is a function recovered from its transform?](#fourier-transform): The transform is an integral with a parameter. If $f(x)$ and $xf(x)$ are integrable, its slopes are integrals too.
   - *Leads to* [Why does the average of coins converge?](probability.md#averages-settle): If the average of $e^{tX}$ is finite for all $t$ near 0, the moments of the random number $X$ are the derivatives of this average at $t=0$.
   - *Leads to* [How does heat spread?](#heat-wave): The solution is an integral with two parameters, and one differentiates under it.
   - *For the writer:* The block that escapes upwards, sideways and by becoming flat stands at the opening as three small pictures, and it stays the test for every sentence. Ask after each theorem which of the three moves it forbids. An integrable function over all blocks: over $n$ on $(0,\frac1n)$ it would have to be at least about $\frac1x$, over the blocks that move right at least 1 on a half line, over the flat ones at least about $\frac1x$ at infinity. None of the three is integrable. So one word stops all. Fatou from increasing limits, by taking the greatest lower bound of all later functions. Then the third theorem by applying Fatou to $2g-|f_n-f|$, which is not negative and tends to $2g$. This is the turn of the page: the inequality that loses mass, used on what is left under the bound, says that $|f_n-f|$ keeps no mass, so $\int|f_n-f|\to0$. The absolute value of the difference of the integrals is at most this, also for complex values. Then the parameter. The wrong turn is $t^3e^{-t^2x}$, where every integral exists and the exchange is false at one point. Show the hill getting flatter as $t$ goes to 0. Problem: x.ana.integrate.arctangent.
3. **How close is almost everywhere to everywhere?** 3 atoms.
   - *Answer:* As close as one likes, if a small set may be left out. On a space of finite measure let measurable functions converge to a finite limit at almost every point. Then they converge uniformly outside a set as small as one likes. A Borel function on the line, restricted to a suitable closed set that misses as little as one likes, is continuous. But in general the set that is left out cannot have measure zero. And if the measures of a sequence of sets have a finite sum, almost every point lies in only finitely many of them.
   - *Opening:* The function that is 1 at the fractions and 0 elsewhere is continuous nowhere. Close to every point it has both values. Now cover the fractions with umbrellas, open intervals of total length one millionth, and look only at the points that stay dry. There the function is 0 and nothing else. Restricted to these points it is continuous, and what was given away has at most the length of one millionth.
   - *Afterwards the reader can* find a small set outside which a given sequence converges uniformly
   - *Afterwards the reader can* explain what continuous on a set means, and why it says less than continuous at the points of the set
   - *Afterwards the reader can* use the sum of the sizes of events to show that almost all points lie in only finitely many
   - *Afterwards the reader can* give an example where a theorem fails on a space of infinite measure
   - *Needs* [What is length for a complicated set?](#measure): Closed and open sets that come close to a Borel set, and limits of decreasing sets.
   - *Helped by* [Does it matter which limit is taken first?](#exchange): Convergence at each point and uniform convergence.
   - *Helped by* [What if one cuts the values and not the domain?](#limit-integral): Measurable functions are limits of functions with finitely many values.
   - *Leads to* [What fills the gaps between functions?](#limit-integral): If only the size of the bad set counts, a third kind of convergence appears.
   - *Leads to* [Which events of the far future are certain?](probability.md#averages-settle): Which events about endless independent trials have the chance 0 or 1 because only the far future decides them?
   - *Leads to* [Can one find a thing by showing that most things are like it?](topology.md#baire): Most points in the sense of length and most points in the sense of closeness are different.
   - *Leads to* [If one turns again and again by the angle of $a+bi$, does one ever look in the first direction again?](rings.md#gaussian): How well can fractions come close to a number? Fix $\varepsilon>0$. For almost all numbers $x$ only finitely many fractions satisfy $|x-\frac pq|<q^{-2-\varepsilon}$.
   - *For the writer:* Follow $x^n$ on $[0,1]$. It converges at every point and not uniformly, but uniformly on $[0,1-\varepsilon]$ if $0<\varepsilon<1$. The theorem says that this is typical. The proof sorts the points by how late they become good: for each accuracy $\frac1k$ almost all points are good from some place on, and one gives away $\varepsilon2^{-k}$. Point to this budget, it is the same as for the umbrellas. Then take a Borel function with finitely many values on a bounded interval. Inside each set on which it is constant choose a closed set that misses little. Restricted to the union of these finitely many disjoint closed sets the function is continuous. For a general Borel function with real values approximate its positive and its negative part by simple functions and subtract. The differences are Borel functions with finitely many real values and tend to the function, so the step just done applies to each of them, with losses whose sum is small, and keep the points that lie in all their closed sets. By the first theorem the convergence is uniform on a set that misses little, and this set contains a closed one that misses little more. On what both have in common the limit is continuous. For the line do this on each interval $[k,k+1]$ with $k$ in $\mathbb Z$, again with losses whose sum is small. The union of the closed pieces is closed, and the function is continuous on it, since near each point only finitely many pieces matter. Say loudly that the function restricted to the set is continuous, and that at the points of the set the function on the whole line may still be discontinuous. The function of the opening is the case. Close with fractions that come very near to a number. The problem fixes the exponent $2+\varepsilon$ first. For all $\varepsilon$ at once take $\varepsilon=1,\frac12,\frac13,\dots$, since countably many null sets make a null set. Problem: x.ana.integrate.few-good-fractions.
4. **What fills the gaps between functions?** 4 atoms.
   - *Answer:* Measurable functions for which $|f|^p$ has a finite integral, with $1\le p<\infty$. Functions that are equal almost everywhere count as one. The continuous functions on $[0,1]$ with the distance in the mean have gaps, like the fractions. The new spaces have none, and on the line the continuous functions that are 0 outside a bounded interval come close to every element. A sequence that converges in the mean converges almost everywhere along some subsequence, but not always itself. For $p=1$ and a space of finite measure one knows exactly what convergence in the mean asks beyond convergence in measure: the large values of all the functions together may carry only little.
   - *Opening:* A block of height 1 runs over the interval $[0,1]$. In the first round it is as long as the interval. In the second round it is half as long and stands first left, then right. Then it is a quarter as long and takes four steps, and so on. Its area tends to 0. But stand at any point and wait. In every round the block passes over you. The functions become small, and at no point do the values settle.
   - *Afterwards the reader can* decide in which of three senses a sequence of functions converges
   - *Afterwards the reader can* find a subsequence that converges almost everywhere
   - *Afterwards the reader can* show that a normed space is complete by adding up a series of absolute values
   - *Afterwards the reader can* approximate a function in the mean by continuous ones
   - *Afterwards the reader can* test whether the large values of a family carry little
   - *Needs* [What are the three theorems?](#limit-integral): The theorem on a common bound, and the lemma that mass is never gained.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): Sequences whose members come close to each other, and complete spaces.
   - *Needs* [When does a distance come from a length?](#nearness): Norms.
   - *Helped by* [Can what is missing be added?](#nearness): The abstract way to fill gaps. Here the new points turn out to be functions.
   - *Helped by* [How is a product of sums bounded?](#inequalities-ana): The inequality for the norm of a sum with exponent $p$. For $p=1$ it is clear, and for $p=2$ it comes from a scalar product.
   - *Helped by* [How close is almost everywhere to everywhere?](#limit-integral): Almost every point lies in only finitely many sets whose sizes have a finite sum.
   - *Leads to* [Can a function hide from all waves?](#fourier-series): On the circle the functions with an integrable square correspond to their coefficients, and these are all sequences with a finite sum of squares of the absolute values.
   - *Leads to* [What do small averages say?](#averages): Continuous functions are recovered from small averages. They are dense, and this is nearly enough for all.
   - *Leads to* [What is the length of a vector if a subspace counts as zero?](#operators): Functions that differ on a set of length 0 are treated as one.
   - *Leads to* [What is a weak derivative worth?](#distributions): Ask for derivatives in the mean, and complete spaces with derivatives appear.
   - *Leads to* [Why does the average of coins converge?](probability.md#averages-settle): The weak law speaks about measure, the strong law about almost every point.
   - *For the writer:* The running block is the picture of the page, with one marked point under it and the row of zeros and ones that this point sees. The wrong turn is the hope that small in the mean means small at the points. Mend it: jump from round to round. The subsequence theorem comes from sets whose sizes add up to a finite number. Then completeness. Take a sequence that comes close to itself so fast that the distances add up, and form the series $G$ of the absolute values of the steps. By the triangle inequality the norms of its partial sums are at most the sum of the distances, so by the theorem on increasing limits, used for the powers with exponent $p$, $\int G^p$ is finite. So $G$ is finite almost everywhere, and the limit exists at almost all points. The same bound for the rest of the series shows that it is also the limit in the norm. A general sequence whose members come close to each other has such a subsequence, and it follows the subsequence. Say what is bought: before, a gap; now a function. Say what is paid: for length on the line a value at a single point has no meaning any more. For a finite Borel measure on a metric space bounded continuous functions come close to every element. For the line choose $R$ so large that little of the norm lies outside $[-R,R]$. Approximate on $[-R-1,R+1]$, and multiply by a continuous function with values between 0 and 1 that is 1 on $[-R,R]$ and 0 at both ends of the larger interval and beyond. The error is at most the error of the approximation and what lies outside $[-R,R]$. The theorem with exactly when comes last, and it is for $p=1$. Put the three moves of the block from the earlier page beside it. On a space of finite measure only the move upwards is left, and it is just what condition (2) forbids: the least upper bound over all $n$ of $\int_{\{|f_n|>M\}}|f_n|$ must tend to 0 as $M$ grows. For another $p$ one asks this of $|f_n|^p$, and $\sqrt n$ on $(0,\frac1n)$ shows why: it passes the test for $p=1$ and fails it for $p=2$. Cut all functions at the height $M$; the cut ones converge, and the caps are small together. Say that the running block satisfies the condition with $M=1$.
5. **May one integrate in either order?** 2 atoms.
   - *Answer:* Yes, if the function is measurable for the product and not negative, or measurable with an absolute value whose double integral is finite. Assume throughout that each of the two spaces is a countable union of pieces of finite measure. Without this assumption the general result can fail. The proof begins with rectangles, where it is a product, and few sets are enough to decide a measure. If the function changes its sign and its absolute value has an infinite double integral, the two orders can give different numbers.
   - *Opening:* Take $\frac{x^2-y^2}{(x^2+y^2)^2}$ for $0<x\le1$ and $0<y\le1$. Integrate first over $y$ and then over $x$. The result is $\frac\pi4$. Now integrate first over $x$ and then over $y$. There is no mistake in the calculation, and the result is $-\frac\pi4$. A volume under a surface cannot depend on the direction in which one cuts it into slices. What went wrong?
   - *Afterwards the reader can* decide whether two integrals may be exchanged, and check the absolute value first
   - *Afterwards the reader can* calculate an integral by adding a second one and changing the order
   - *Afterwards the reader can* find the volume of a set from its slices
   - *Afterwards the reader can* give examples that show why each condition is there
   - *Needs* [What if one cuts the values and not the domain?](#limit-integral): The integral of functions that are not negative, and increasing limits.
   - *Needs* [How few sets decide a measure?](#measure): Two finite measures that agree on enough simple sets are equal.
   - *Helped by* [May one add infinitely many numbers in any order?](#exchange): The same question for double sums, and an array with two different totals.
   - *Helped by* [What does a determinant do to volume?](#measure): Volume in the plane and in space.
   - *Leads to* [What does volume force?](geometry.md#lattice-points): Integrate the number of points with whole coordinates in a moving Borel set over all positions in one unit cube, in the other order. The average is the volume of the set.
   - *Leads to* [How does a bent map move volume?](#averages): Slices in the direction of the radius need another factor.
   - *Leads to* [What happens to objects when their series are multiplied?](combinatorics.md#series-memory): Multiply two integrals and collect the terms along lines with $x+y$ fixed.
   - *Leads to* [What characterises it?](probability.md#gaussian-vectors): The integral of $e^{-x^2}$ over the line has no elementary antiderivative, but its square is an integral over the plane.
   - *Leads to* [May one add infinitely many numbers in any order?](#exchange): A double sum is a double integral for the counting of points.
   - *For the writer:* Let the reader calculate both orders before any theorem. The inner antiderivative is $\frac y{x^2+y^2}$. Then look at the picture: positive below the diagonal, negative above it, and both volumes infinite near the corner. In each slice the function has a finite integral, $\frac1{1+x^2}$ for fixed $x$ and $-\frac1{1+y^2}$ for fixed $y$, since gains and losses cancel within the slice, in one direction differently from the other. But the double integrals of the positive and of the negative part are both infinite, so their difference has no meaning. Cut the points with $x^2+y^2<r^2$ or the square $x,y<r$ out of the corner, and both orders give 0, since exchanging $x$ and $y$ changes the sign. Prove the theorem for finite measures. Look at the sets for which the size of the slice is a measurable function in both directions and both orders agree. They contain all rectangles with measurable sides. For one such set inside another the finite sizes may be subtracted, and for increasing unions the theorem on increasing limits applies. This is what the theorem on few sets asks. Then fill the product with an increasing sequence of rectangles of finite size, then simple functions, then increasing limits. For signs subtract, and see where the finite absolute value is used: a difference of infinities has no meaning. The diagonal of a square, measured by length one way and by counting points the other way, is the last example: 1 and 0, for a function that is not negative. Here the counting cannot be cut into countably many finite pieces. Problem: x.ana.integrate.quarter-of-pi.

<a id="averages"></a>

### When is a function recovered from its averages?

Almost everywhere, if the function is measurable and integrable on every ball, and the averages are taken over balls around the point whose radii tend to zero. The reason is one inequality: disjoint balls cannot hold more than there is. So for a finite Borel measure on space the ratios of mass to volume tend at almost every point to the density of one part of the measure, and the rest sits on a set of volume zero. A function on a closed interval is its value at the left end plus the integral of an integrable derivative exactly if it is absolutely continuous: small total length allows only a small sum of absolute changes. And if a one-to-one map and its inverse have continuous derivatives, then for cubes that shrink around a point the ratio of the volume of the image to the volume of the cube tends to the absolute value of the determinant of the derivative there, so that integrals can be calculated in other coordinates.

*What belongs here.* A reading belongs if it compares a function or a measure with what small sets see of it. Averages over long times or many trials belong to other inquiries. How an integral is built and when it follows a limit belongs to *When may a limit pass through an integral?*

1. **What do small averages say?** 5 atoms.
   - *Answer:* Let a measurable function be integrable on every ball. Then at almost every point the averages over smaller and smaller balls around it tend to the value there. For continuous functions this is clear. To pass from continuous functions to all, take a large ball in $\mathbb R^n$, a continuous function close to the given one in the mean on it, and let $h$ be their difference on the ball and 0 elsewhere. For every $t>0$ the points around which some ball has an average of $|h|$ larger than $t$ form a set of volume at most $\frac{3^n}t\int|h|$. So a Borel set fills nearly everything near almost all of its points, and nearly nothing near almost all others.
   - *Opening:* Go back to the dust, a set of length $\frac12$ in the stick of length 1 that contains no interval of positive length. Stand on one of its grains and look around with a magnifying glass. You always see gaps, however strong the glass is. How much of the picture is dust? The answer is the same at almost every grain: the stronger the glass, the closer it comes to all.
   - *Afterwards the reader can* find the limit of averages of a function at a given point, and say when it is not the value
   - *Afterwards the reader can* choose disjoint balls among many that still catch a fixed part
   - *Afterwards the reader can* bound the size of the set on which some average is large
   - *Afterwards the reader can* prove a claim for almost all points from continuous functions and one inequality
   - *Afterwards the reader can* use a point of density to show that a set contains a certain pattern
   - *Needs* [What is length for a complicated set?](#measure): The dust, and open sets around a measurable set that are hardly longer.
   - *Needs* [What fills the gaps between functions?](#limit-integral): Continuous functions come close to every integrable function in the mean.
   - *Helped by* [Why are area and slope inverse to each other?](#riemann-integral): The slope of the area under a continuous function is the function.
   - *Helped by* [Is there one margin for all points?](topology.md#compact): Finitely many balls are enough to cover a compact set.
   - *Helped by* [How few sets decide a measure?](#measure): For a finite measure closed sets come as close as one likes to a Borel set from inside. In a closed ball they are compact.
   - *Leads to* [When has one measure a density for another?](#averages): Average a measure instead of a function. What do small balls find then?
   - *Leads to* [When is a function the integral of its derivative?](#averages): On the line averages are slopes. Which functions are recovered from their slopes?
   - *Leads to* [Does the average along one single orbit converge?](dynamics.md#ergodic): Averages over long times converge at almost all points, by an inequality of the same kind.
   - *Leads to* [What does the partial sum see?](#fourier-converge): Partial sums of waves are averages too, but their weights take both signs.
   - *Leads to* [Which sets have no length?](#measure): A set of positive length has all small numbers as differences. So a group with a gap at 0 is small.
   - *For the writer:* Calculate for the dust first. After $n$ steps there are $2^n$ equal pieces, each of length $\frac{1+2^{-n}}{2^{n+1}}$, and each contains the share $\frac1{1+2^{-n}}$ of dust. The share tends to 1. This is true for all pieces at once, so for the pieces around a grain. The theorem says that for every Borel set this happens at almost all of its points, with balls around the point. The wrong turn: take a large ball $B$ and a continuous $g$ that is close to $f$ in the mean on $B$. Let $h$ be $f-g$ on $B$ and 0 elsewhere, so that $h$ is integrable on the whole space. One hopes that the averages of $|h|$ over small balls are small because the integral of $|h|$ is. A narrow high tower breaks it near its foot. So let $t>0$ and ask how large the set of points can be around which some ball has an average of $|h|$ larger than $t$. Each bad point is the centre of a ball on which the integral of $|h|$ is more than $t$ times the volume. If the balls were disjoint, there would be at most the integral divided by $t$ of them in volume. The bad points form an open set. Take a compact part of it, which finitely many of the balls cover. Choose the largest of these balls, throw away what meets it, and go on: three times the radius covers what was thrown away. The bound is the same for every compact part, so it holds for the whole set. This is the heart, and it needs a picture with circles. Then the theorem in five lines. Say that the inequality with $t$ cannot be replaced by a bound of the integral: for a block of area 1 the largest averages behave like $\frac1x$ far away. Problem: x.ana.density.many-periods.
2. **When has one measure a density for another?** 5 atoms.
   - *Answer:* Let both measures be finite, on the same measurable sets. The first has a density for the second exactly if it gives nothing to every set to which the second gives nothing. In general the first splits in one way into a part with a density for the second and a part that lives on a null set of the second. For the sum of both measures the density is the vector that represents integration for the first measure, in the space of real functions with an integrable square. The density for the second is calculated from it. For volume in space small balls find it. Two coins with different chances, neither of them 0 or 1, have densities for each other for finitely many independent throws, and none for endless throws.
   - *Opening:* One of two coins is fair, and the other shows heads with the chance $\frac35$. Somebody has thrown one of them ten times, each throw independent of the others, and shows you the list with seven heads. Which coin was it? You cannot know, but you can say how much better one coin explains the list: $\frac{0.6^7\cdot0.4^3}{0.5^{10}}\approx1.8$. Now let the list be endless. Then the part of heads tends to the chance of one of the two coins, and almost surely this tells you which one it was. And the number that weighed one coin against the other has disappeared.
   - *Afterwards the reader can* find the density of one measure for another, or show that there is none
   - *Afterwards the reader can* split a measure into a part with a density and a singular part
   - *Afterwards the reader can* explain why comparing with the sum of both measures makes the search bounded
   - *Afterwards the reader can* give a measure without mass at single points and without a density
   - *Afterwards the reader can* split a measure with signs into gains and losses
   - *Needs* [What fills the gaps between functions?](#limit-integral): Functions with an integrable square form a complete space.
   - *Needs* [What do small averages say?](#averages): The inequality for disjoint balls, and limits of averages.
   - *Helped by* [Do measurements see all of a vector?](#operators): Continuous linear measurements of vectors. In a complete space with a scalar product each of them is the product with one vector, by ana.measure.riesz.
   - *Helped by* [Can one fair coin imitate every chance?](probability.md#chance-means): Endless tosses of one coin, and their digits.
   - *Helped by* [Why does the average of coins converge?](probability.md#averages-settle): The part of heads tends to the chance, for almost all endless lists.
   - *Leads to* [When is a function the integral of its derivative?](#averages): On the line the question for measures becomes one for increasing functions.
   - *Leads to* [When does evidence count against a hypothesis?](probability.md#statistics): Let two laws be given, with densities $p_0$ and $p_1$. A most powerful test compares $p_1$ with $k\,p_0$ for a number $k$, and where they are equal it may have to throw a coin.
   - *Leads to* [What does a random variable forget?](probability.md#chance-means): The law of a variable is the image of a measure. So one can ask whether a law has a density.
   - *Leads to* [What does the spectral theorem say for all of them?](#spectral-ana): A self-adjoint operator is represented by measures on the line. Which of them have a density for length?
   - *Leads to* [What is an integral along it?](probability.md#brownian): Brownian paths with a constant drift and paths without one have densities for each other, over a finite time.
   - *For the writer:* The two coins carry the page. The throws are independent, and $p$ is neither 0 nor 1 nor $\frac12$. For $n$ throws the density is $2^np^k(1-p)^{n-k}$. Ask what it does for large $n$ if the fair coin was thrown: it tends to 0 for almost all lists, although its average is always 1. So the mass escapes upwards on rarer and rarer lists, as in the earlier page on three theorems. Endless lists: two sets, each with probability 1 for one coin and probability 0 for the other. The question then: is it always one of the two or a mixture? Suppose that $\nu$ has a density $h$ for $\mu$. It may be unbounded and need not have an integrable square, and this makes the search hard. For the sum $\mu+\nu$ the density of $\nu$ is then $\frac h{1+h}$, less than 1. Now turn this round. Let $\mu$ and $\nu$ be any two finite measures. In the space of real functions whose square is integrable for $\mu+\nu$, integration for $\nu$ is a continuous linear measurement. So one vector $u$ represents it: $\int g\,d\nu=\int gu\,d(\mu+\nu)$. This is the density of $\nu$ for $\mu+\nu$, and one can choose it with $0\le u\le1$. Let the reader see that $\mu$ gives nothing to the set where $u=1$. There the singular part sits, and elsewhere $h=\frac u{1-u}$. So one proof gives both, the density and the singular part. The wrong turn is to think that a measure without mass at points must have a density. Coins that decide digits 0 or 2 in base three break it. Small balls at the end: the inequality for disjoint balls shows that the singular part leaves no trace at almost all points. The volume of the whole space is not finite. So first give it a positive weight with a finite integral. The signed case is short, as the search for a set of largest value. Problem: x.ana.density.two-coins.
3. **When is a function the integral of its derivative?** 4 atoms.
   - *Answer:* Exactly if it is absolutely continuous. The integral is then added to the value at the left end. Absolutely continuous means: for every $\varepsilon>0$ the absolute changes over finitely many disjoint intervals have a sum less than $\varepsilon$, as soon as the total length of the intervals is small enough. For a continuous increasing function it says that no set of length zero carries any of the growth. Every continuous increasing function has a slope at almost every point, and the same holds for all continuous functions that travel a finite way. But for an increasing function the integral of the slope may be less than the growth, and the rest is grown on a set of length zero.
   - *Opening:* There is a staircase that rises from 0 to 1 and has no step. It is continuous, and yet it is level almost everywhere: the level pieces have the total length 1. Somebody who walks along it is on level ground all the time, except for a set of moments of length zero, and arrives one metre higher. The integral of the slope is 0. When does the slope tell the whole story?
   - *Afterwards the reader can* build the staircase and calculate its values from digits
   - *Afterwards the reader can* prove that a continuous increasing function has a slope almost everywhere, with the sun from the right
   - *Afterwards the reader can* decide whether a function is absolutely continuous
   - *Afterwards the reader can* split the growth of a function into the part that the slope tells and the rest
   - *Afterwards the reader can* decide whether a function has finite variation
   - *Needs* [What do small averages say?](#averages): The integral of a function has the function as its slope, almost everywhere.
   - *Needs* [When has one measure a density for another?](#averages): A finite measure that gives nothing to the null sets of another one has a density for it.
   - *Helped by* [Why are area and slope inverse to each other?](#riemann-integral): The theorem for continuous slopes.
   - *Helped by* [What does the sign of a slope say?](#derivative-first): If the slope exists everywhere and is 0, the function is constant.
   - *Helped by* [How large is a set of measure zero?](#measure): The Cantor set with gaps of a third, on which the staircase grows.
   - *Leads to* [How does a bent map move volume?](#averages): On the line the slope tells how lengths change. In space it is the absolute value of a determinant.
   - *Leads to* [What is a self-adjoint operator when it is not bounded?](#spectral-ana): On $[0,1]$ start with the absolutely continuous functions whose slope has an integrable square. Which conditions at the ends make $-i$ times the slope a self-adjoint operator?
   - *Leads to* [What is a weak derivative worth?](#distributions): A function on a bounded interval with an integrable weak derivative is equal almost everywhere to an absolutely continuous one.
   - *Leads to* [What is an integral along it?](probability.md#brownian): Almost surely a Brownian path has infinite variation on every interval of positive length. So another integral is needed.
   - *Leads to* [Does the steering wheel know the road?](geometry.md#curves): A curve has a finite length exactly if its coordinates have finite variation.
   - *For the writer:* Draw the staircase from its first four steps. Values from digits: write a point of the Cantor set in base three without the digit 1, change 2 into 1, and read in base two. The two ends of a gap have the same value, and the staircase has this value on the whole gap. Then the question of the title, with the words of the hiker. If the slope is 0 at every point, the function is constant, by the mean value theorem. Here only one word is changed, almost. So a null set can do all the work. The rising sun: the sun shines horizontally from the right on a range of hills, and the points in the shade form valleys whose left end is not higher than the right one. Let $f$ be continuous and increasing and $0<r<R$. Look at the points where the lower slope to the left is less than $r$ and the upper slope to the right is larger than $R$. The shade of $f(x)-rx$ covers them, with the sun from the left. Inside each of its valleys the shade of $f(x)-Rx$ covers them again, with the sun from the right. The total length of the second valleys is at most $\frac rR$ times that of the first. Repeat this. The function $-f(-x)$ gives the other inequality. State the bound and prove one of the two shadows on the page. Then the theorem. From a continuous increasing function make a measure, the growth over a set. Absolutely continuous says that this measure gives nothing to null sets. So it has a density, and small averages show that the density is the slope. Finite variation last: way and way minus position. The example $x^2\sin\frac1{x^2}$ on $[0,1]$, with the value 0 at 0, has a slope everywhere and no finite variation. It carries sets of length zero to sets of length zero. So for functions that go up and down this alone is not enough.
4. **How does a bent map move volume?** 4 atoms.
   - *Answer:* Let it be one to one between open sets, and let it and its inverse have continuous derivatives. Near each point it is almost linear. So for cubes that shrink around the point the ratio of the volume of the image to the volume of the cube tends to the absolute value of the determinant of the derivative there. Cut the domain into small cubes, and the errors vanish together. So for every Borel function that is not negative, and for every integrable function, the integral over the image is an integral over the domain with this factor. A measure can be carried along every measurable map: ask for the measure of the preimage. A factor appears only when the image is compared with the volume that is already there. If one carries along the volume of the domain itself, its density at a point $y$ of the image is the absolute value of the determinant for the inverse map at $y$. If one first gives the volume of the domain the factor of the map as a density, the image is the plain volume.
   - *Opening:* Choose a random point in a round field like this. Choose a distance from the centre, evenly between 0 and the radius. Then choose a direction, evenly around the circle and independently of the distance. Do this a thousand times and look at the points. They crowd in the middle. On average five hundred of them lie in the inner disc with half the radius, and this disc has only a quarter of the area. Each choice was fair. Why is the result not?
   - *Afterwards the reader can* carry a measure along a map and calculate integrals for the image
   - *Afterwards the reader can* change variables in an integral, and check that the map is one to one
   - *Afterwards the reader can* find the density of a random point from the density of its coordinates
   - *Afterwards the reader can* calculate volumes and integrals in polar coordinates, in any dimension
   - *Afterwards the reader can* find a measure that a group of motions leaves alone
   - *Needs* [What does a determinant do to volume?](#measure): A linear map multiplies volume by the absolute value of its determinant.
   - *Needs* [What takes the place of the slope?](#best-linear): The derivative in several variables is the linear map that comes closest.
   - *Needs* [What if one cuts the values and not the domain?](#limit-integral): From sets to simple functions to all functions.
   - *Helped by* [How does a volume begin to change?](#best-linear): The first order change of a volume under a flow.
   - *Helped by* [May one integrate in either order?](#limit-integral): Slices, here with radius and direction.
   - *Helped by* [When has one measure a density for another?](#averages): Densities.
   - *Leads to* [What do angles determine?](geometry.md#hyperbolic): Which area do the motions of the upper half plane leave alone? It is $\frac{dx\,dy}{y^2}$, and then angles determine areas.
   - *Leads to* [What characterises it?](probability.md#gaussian-vectors): In polar coordinates the bell curve can be integrated at once.
   - *Leads to* [How does one take the mean over infinitely many elements?](groups.md#compact-groups): Is there a volume on a group that no multiplication changes?
   - *Leads to* [What is the space of lattices?](dynamics.md#lattices-flow): The shapes of the lattices in the plane, up to scaling and rotation, form a space with a finite area.
   - *Leads to* [Why does everything come back and yet look as if it did not?](physics.md#heat): The motion of a mechanical system without friction, written with Hamilton's equations, does not change volume in the space of positions and momenta.
   - *For the writer:* The crowded field carries the page. Rings of the same width have the same chance, but the outer ones have more area. So in a field of radius 1 the density for the area is $\frac1{2\pi r}$ at the distance $r$ with $0<r\le1$. Turn the question round: how must one choose the distance so that the field is filled evenly? Take the square root of an even choice. Separate the two steps, for this is where readers stumble. Carrying a measure along a measurable map costs nothing, and the formula with the composition is a tautology for sets. The factor comes from comparing with the volume of the target, and there are two directions to keep apart. The substitution carries $|\det D\varphi(x)|\,dx$ to $dy$. Carrying $dx$ itself gives $|\det D(\varphi^{-1})(y)|\,dy$. Show both with $\varphi(x)=2x$: intervals become twice as long, so the length that was carried along is spread out with density $\frac12$. The heart is one small cube. If the derivative differs from that at the centre by at most $\varepsilon$ in the right sense, the image of the cube lies in a parallelepiped that is larger by the factor $(1+c\varepsilon)^n$. An open set is a union of countably many disjoint half-open cubes whose closures lie in it. Add these cubes: the volume of the image of an open set is at most the integral of $|\det D\varphi|$ over it. For a Borel set the cubes inside are not enough, for the dust contains no interval of positive length. So go from outside. Where $|\det D\varphi|$ is bounded and the volume finite, open sets around the Borel set come as close as one likes for the measure $|\det D\varphi(x)|\,dx$. Then exhaust the domain by such pieces. So the bound holds for every Borel set. So $\int_Vg\,dy\le\int_Ug(\varphi(x))\,|\det D\varphi(x)|\,dx$ for every Borel function $g\ge0$, first for sets, then for simple functions, then for limits. Wrong turn: one expects to need the bound from below as well, with pictures of what is inside the image. No: apply the same inequality to the inverse map and the function $g(\varphi(x))\,|\det D\varphi(x)|$. The two determinants cancel, and the two inequalities together leave no room. Now the ratio for a small cube is the average of the continuous function $|\det D\varphi|$ over it, so it tends to the value at the point. Join: a matrix with real entries and determinant 1 moves the upper half plane, and its factor is $|cz+d|^{-4}$, while the height is multiplied by $|cz+d|^{-2}$. So $\frac{dx\,dy}{y^2}$ does not change. Problem: x.ana.density.disc.

## One complex variable

The third channel.

<a id="holomorphic"></a>

### Why does one complex derivative on an open set give all the others?

Because a complex derivative allows only one kind of map in the small, and this makes walks round a triangle cost nothing, if the function has a derivative at every point of the triangle and its inside. A map of the plane that is differentiable for complex steps follows, near each point, a turn with a stretch, or $0$, and never a squeeze to an ellipse. So its integral round a very small triangle is small even in comparison with the length of the edge times the diameter. Follow the worst of smaller and smaller triangles of the same shape, and every triangle that lies in the open set with its inside gives $0$. Take a circle that lies there with its inside. Then the value at the centre is the average of the values on the circle, every other value inside is a weighted average, and the weights depend on the point through $\frac1{w-z}$ only. This can be differentiated as often as one likes, so the function can be, too. Such functions are rigid. On a connected open set little of one of them decides the whole, and its absolute value has no peaks unless it is constant.

*What belongs here.* A reading belongs if its theorems hold for every function with a complex derivative at each point of an open set of the plane and need nothing but discs and triangles. What a loop round a hole picks up is asked in *What does an integral round a loop pick up?* Continuation along paths, functions with given zeros, and maps of whole regions have inquiries of their own.

1. **What does complex differentiability say about directions?** **Exists:** `dev.ana.complex.cauchy-riemann.square-every-point`. 3 atoms.
   - *Answer:* That they are all treated alike. Near a point a map of the plane with a derivative follows $h\mapsto ah+b\bar h$ with two complex numbers $a$ and $b$. The first part turns and stretches, the second reflects as well. Together they press a circle into an ellipse, which may be as thin as a segment, or a single point. A complex derivative exists when there is no second part, and then small circles stay nearly round and angles are kept wherever the derivative is not $0$. Sums of powers have it.
   - *Opening:* Square every point of the plane. The line of all $1+iy$ becomes a parabola, and so does the line of all $x+i$. The two lines cross at a right angle in $1+i$. So do the two parabolas in $2i$. But they cross a second time, in $-2i$, again at a right angle, and there the two lines were far apart. Is this luck?
   - *Afterwards the reader can* write any real linear map of the plane as $ah+b\bar h$ and read off whether it is complex linear
   - *Afterwards the reader can* decide where a formula in $x$ and $y$, or in $z$ and $\bar z$, has a complex derivative
   - *Afterwards the reader can* explain why the two equations between partial derivatives are not enough at a single point
   - *Afterwards the reader can* say which angles a holomorphic function keeps, and what happens where its derivative is $0$
   - *Afterwards the reader can* differentiate a power series inside its disc
   - *Needs* [Why do angles add when numbers are multiplied?](logic.md#quarter-turns): Multiplying by a complex number turns and stretches.
   - *Needs* [What takes the place of the slope?](#best-linear): A derivative is the linear map that a map follows near a point.
   - *Needs* [Is it enough to know how a map changes along the axes?](#best-linear): Partial derivatives, and why they may exist without a derivative.
   - *Needs* [What does a power series do at its border?](#series): A power series converges inside a disc.
   - *Needs* [What can one do in a space whose points are maps?](#operators): Multiplication by $i$ is a quarter turn, and $e^{it}$ is a turn by $t$.
   - *Helped by* [Why is an imaginary power a turn?](#growing): The exponential function in the plane.
   - *Helped by* [What does an eigenvalue depend on?](linear.md#invariant): The quarter turn and the number $i$.
   - *Leads to* [When does a round trip cost nothing?](#holomorphic): The part with $\bar h$ comes back as the area that a loop encloses.
   - *Leads to* [Why can every simply connected region become a disc?](#conformal): Which regions can be carried onto each other without squeezing small circles?
   - *Leads to* [What does an orthogonal map look like?](linear.md#spectral): A real matrix that commutes with the quarter turn is a turn with a stretch, or $0$.
   - *Leads to* [Why are holes filled automatically?](#several-complex): The same condition in two complex variables.
   - *For the writer:* The opening is explained by $(-z)^2=z^2$: the point $-1+i$ on the second line and the point $1-i$ on the first have the same square, and the image of the second line near $-1+i$ is that of the line of all $x-i$ near $1-i$, which does cross the first. Give both, the calculation and the reason. The number $a$ is $\frac12(A(1)-iA(i))$ and $b=\frac12(A(1)+iA(i))$. Half axes of the ellipse are $|a|+|b|$ and $\bigl||a|-|b|\bigr|$. The wrong turn is to check the two axes only: [[ana.plane.false-axes]]. Say that a complex derivative at one point is worth little ($|z|^2$ has one at $0$ only), so the condition is asked on an open set. The estimate for power series is that of the atom; the reader has differentiated real series term by term, but there the proof went through real intervals, so say why it must be done again. Problem: which holomorphic functions have the form $u(x)+iv(y)$? Pictures: the two families of parabolas; a small circle and its ellipse as the sum of two arrows that turn against each other.
2. **When does a round trip cost nothing?** **Exists:** `dev.ana.complex.goursat.round-trip`. 3 atoms.
   - *Answer:* Along a path one can add up the values of a function, each multiplied by the step. If the function is the derivative of another one, only the two ends count, and a round trip gives $0$. Conversely, if a function on a disc is continuous and every triangle gives $0$, it is a derivative there. If a function has a complex derivative at every point of an open set, all triangles that lie in the set with their inside give $0$: cut one into four again and again and follow the worst part. It shrinks to a point, and near a point the function is almost $c+az$, which costs nothing.
   - *Opening:* Walk round the triangle with the corners $0$, $4$ and $3i$. Take steps, multiply each step by the place where you are, and add everything up. If the length of the longest step tends to $0$, the result tends to $0$. Now multiply each step by the mirror image $\bar z$ of the place instead. The results tend to $12i$. The triangle has the area $6$. With another triangle, somewhere else, one again finds $2i$ times the area in the limit, if one walks round it counterclockwise.
   - *Afterwards the reader can* compute an integral along a path from the definition or from an antiderivative
   - *Afterwards the reader can* bound such an integral by $M$ times the length of the path, if $|f|\le M$ on it
   - *Afterwards the reader can* explain what the integral of $\bar z$ measures, and why its value does not depend on where the triangle lies
   - *Afterwards the reader can* prove that a holomorphic function has the integral $0$ round each triangle, without assuming that the derivative is continuous
   - *Afterwards the reader can* say why every closed path in a disc costs nothing if every triangle does
   - *Afterwards the reader can* compute what $\frac1z$ gives round a circle, and say why it has antiderivatives on small discs and none on the plane without $0$
   - *Needs* [What does complex differentiability say about directions?](#holomorphic): Near a point such a function is $c+ah$ up to a small error.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The integral, and how it is found from an antiderivative.
   - *Needs* [In how many ways can one say that the line has no gaps?](#line-gaps): Closed intervals, each inside the one before, have a common point. For the triangles of the page use this for each coordinate.
   - *Helped by* [How far apart can two maps with the same derivative be?](#best-linear): Two antiderivatives on a disc differ by a constant.
   - *Leads to* [What does a circle know about its inside?](#holomorphic): On a circle round a point one can now compute what $\frac{f(w)}{w-z}$ gives.
   - *Leads to* [How can an integral take only whole numbers as values?](#residues): Round trips past the hole at $a$ give whole multiples of $2\pi i$ for $\frac1{z-a}$.
   - *Leads to* [What can integrals of differential forms detect?](topology.md#cohomology): If a region has no holes, every loop costs nothing for every holomorphic function. If it has holes, some functions notice them.
   - *For the writer:* The wrong turn: cut the triangle into very many small ones and say that each has a very small error. How small the parts must be depends on the point, and no reason is given that one size serves for all. Following one worst part needs the derivative at one point only. The idea returns: a quantity that is additive for triangles and at every point small compared with the area is $0$. Show the theorem without the exceptional point $p$ first; the next page needs the exceptional point and may take it from the atom, so end this page with it as a drill or a pause: a triangle with $p$ in it is cut into many, and only the few at $p$ can have a value. Problem: all continuous functions on a disc whose integral round every triangle, run through counterclockwise, is its area. Pictures: four triangles with arrows that cancel; the nest of triangles.
3. **What does a circle know about its inside?** **Exists:** `dev.ana.complex.cauchy-formula.four-points`. 4 atoms.
   - *Answer:* Everything. The value at the centre is the average of the values on the circle. For another point $z$ inside a circle round $a$, the values are weighted by $\frac{w-a}{w-z}$, and this is Cauchy's formula. The circle must lie in the open set with its inside. The point $z$ stands only in the weight, and the weight is a geometric series in $\frac{z-a}{w-a}$. So the function is the sum of a power series in every disc that fits into its open set. It has derivatives of all orders, although only one was asked for. And a uniform limit of such functions is one again.
   - *Opening:* Take $z^3-2z+5$ at the four points $1,i,-1,-i$. The values are $4$, $5-3i$, $6$, $5+3i$. Their average is $5$, and $5$ is the value at the centre. Try it with other polynomials of degree at most $3$, or for degree $10$ with eleven points that divide the circle evenly. It never fails. So a few points on a circle know what happens in the middle, if there are more of them than the degree.
   - *Afterwards the reader can* compute the value at a point inside from the values on the circle
   - *Afterwards the reader can* derive the power series and bound its coefficients
   - *Afterwards the reader can* say in which disc a series must converge without looking at its coefficients
   - *Afterwards the reader can* show for some continuous functions on a circle that they are not the border of a holomorphic function
   - *Afterwards the reader can* show that a uniform limit of holomorphic functions is holomorphic, and explain why this fails on the line
   - *Needs* [When does a round trip cost nothing?](#holomorphic): Triangles and closed paths in a disc cost nothing.
   - *Needs* [May one differentiate a limit?](#exchange): The integral of a uniform limit is the limit of the integrals.
   - *Helped by* [How well does a polynomial follow a function?](#derivative-first): On the line a function can have all derivatives and still not be the sum of its series.
   - *Helped by* [Why has a cyclic group one subgroup for each divisor?](groups.md#cyclic): The $n$-th roots of unity are a cyclic group.
   - *Leads to* [How much of such a function decides all of it?](#holomorphic): A function that is a power series near each point cannot be changed in one place only.
   - *Leads to* [How much of each wave is in a function?](#fourier-series): On the unit circle the terms $z^n$ are the pure waves, and the coefficients of the power series are their shares.
   - *Leads to* [What happens near a hole?](#residues): What if the function is not defined at one point inside?
   - *Leads to* [What can one read off a denominator?](combinatorics.md#generating): How fast a counting sequence grows can often be read off from the nearest point at which its function breaks down.
   - *For the writer:* Begin with polynomials: for degree less than $n$ the values at the $n$-th roots of unity give all values, with the weight $\sum_{k<n}(z/\omega)^k$. This is $\frac{1-z^n}{1-z/\omega}$ for $z\ne\omega$, and $n$ for $z=\omega$. For $|z|<1$ and growing $n$ the weight tends to $\frac{w}{w-z}$ and the average to an integral. This finds the formula. The proof for all holomorphic functions is that of the atom. The wrong turn: so any values on the circle give a function inside. For continuous values the formula always gives a holomorphic function inside, but its values near the border need not be the given ones: for $\bar w$ it gives $0$. The proof of the formula uses the triangle theorem with one exceptional point. Say that the radius of convergence is now visible: $\frac1{1+x^2}$ has a series only up to $1$, and the line does not show why. Pictures: the weights on the circle for the centre and for a point near the border.
4. **How much of such a function decides all of it?** **Exists:** `dev.ana.complex.identity.halving-each-time`. 3 atoms.
   - *Answer:* Very little. If a holomorphic function on a connected open set is known at infinitely many points that crowd at a point of the set, it is known everywhere. For near each point it is either $0$ or $(z-a)^m$ times something that is not $0$ there, so its zeros stand apart, unless it is $0$ everywhere. And a holomorphic function on the whole plane that stays bounded is constant. On the line none of this is true.
   - *Opening:* Is there a function near $0$ that takes the value $2^{-n}$ at $\frac1n$ for every $n$? On the line it is easy to give a very smooth one: $2^{-1/x}$ for $x>0$, and $0$ for the other $x$. It has derivatives of all orders. Among the functions with a complex derivative near $0$ there is none.
   - *Afterwards the reader can* find the order of a zero and take out the factor
   - *Afterwards the reader can* use the identity theorem to carry a formula from the line to the plane
   - *Afterwards the reader can* check whether points crowd inside the set or only at its edge
   - *Afterwards the reader can* prove that bounded holomorphic functions on the whole plane are constant, in two ways
   - *Afterwards the reader can* show that a condition on a function leaves only a short list
   - *Needs* [What does a circle know about its inside?](#holomorphic): Near each point the function is a power series, and circles bound its coefficients.
   - *Needs* [Which sets lie all around a point?](topology.md#without-distance): Open sets.
   - *Helped by* [What is the length of a vector if a subspace counts as zero?](#operators): A statement that holds up to a subspace.
   - *Helped by* [How far apart can two maps with the same derivative be?](#best-linear): What a connected open set is, and how agreement spreads in it.
   - *Leads to* [Where can such a function be largest?](#holomorphic): The zeros are where the landscape of $|f|$ touches the ground.
   - *Leads to* [When do two paths continue a function to the same value?](#continuation): If one disc decides everything, how far can one go from it?
   - *Leads to* [What does double periodicity force?](#elliptic-functions): A function that repeats in two directions and is holomorphic everywhere is constant.
   - *Leads to* [What is a prime, and what is only irreducible?](rings.md#unique-factorisation): The holomorphic functions that vanish at $a$ are the multiples of $z-a$, as with polynomials.
   - *For the writer:* The function $2^{-1/x}$: all derivatives at $0$ are $0$, which the reader knows for $e^{-1/x}$ or $e^{-1/x^2}$. If $f(\frac1n)=2^{-n}$ near $0$, then $f(0)=0$, the order $m$ is finite, and $|f(\frac1n)|\ge cn^{-m}$ for large $n$. The wrong turn: infinitely many zeros are enough. $\sin\frac\pi z$ vanishes at all $\frac1n$, and they crowd at $0$, where the function is not defined. In Liouville's theorem the proof with two large discs is the one to draw; with circles instead of discs it fails, because two different circles have at most two points in common. Problem: for which $\alpha,\beta$ is there a holomorphic function on the plane with $f(z+1)=f(z)+\alpha$ and $f(z+i)=f(z)+\beta$?
5. **Where can such a function be largest?** **Exists:** `dev.ana.complex.open-mapping.pins-on-a-table`. 4 atoms.
   - *Answer:* Nowhere inside a connected open set, unless it is constant there. Think of $|f|$ as the height of a landscape, for a function that is not constant. The value $f(a)$ is the average of the values of $f$ on each small circle round $a$, so the height at $a$ is at most the average of the heights there. This excludes peaks. More is true: with each value the function also takes all values close to it. And the same thought for $\frac1f$ says that the only hollows are zeros. For a polynomial that is not constant this gives a root, since far away the landscape rises on all sides. For a function from the disc to itself that keeps the centre it says that no point moves outwards, and so all holomorphic maps of the disc onto itself with an inverse are known.
   - *Opening:* Put one or more pins on the edge of a round table of radius $1$, as you like, several in one hole if you wish. For a point of the table multiply its distances to all pins. In the centre the product is $1$. Can you place the pins so that the product is at most $1$ on the whole edge? You cannot. For every arrangement there is a point on the edge where it is at least $2$.
   - *Afterwards the reader can* use averages over a circle, or over the corners of a regular polygon, to find a point with a large value and to exclude a largest one inside
   - *Afterwards the reader can* prove that every polynomial that is not constant has a root, and say what the landscape has to do with it
   - *Afterwards the reader can* explain why $|f|$ can have a least value and where it must be
   - *Afterwards the reader can* apply Schwarz's lemma, after moving points to the centre
   - *Afterwards the reader can* describe all holomorphic maps of the disc onto itself with an inverse
   - *Needs* [What does a circle know about its inside?](#holomorphic): The value in the centre is the average over the circle.
   - *Needs* [How much of such a function decides all of it?](#holomorphic): The zeros of a holomorphic function on a connected open set stand apart, unless it is $0$ everywhere. At a zero at $0$ one can divide by $z$.
   - *Needs* [In how many ways can one say that the line has no gaps?](#line-gaps): Every bounded sequence of real numbers has a convergent subsequence. That a continuous real function has a largest value on a closed disc is quoted from [[ana.contract.compact]].
   - *Leads to* [Why can every simply connected region become a disc?](#conformal): Every region without holes that is neither empty nor the whole plane can be carried onto the disc, and the holomorphic symmetries of the disc say in how many ways.
   - *Leads to* [What does an eigenvalue depend on?](linear.md#invariant): Over the complex numbers every operator on a space of finite dimension that is not $0$ has an eigenvalue, because its characteristic polynomial has a root.
   - *Leads to* [Is every transitive action an action on cosets?](groups.md#coset-actions): The holomorphic symmetries of the disc carry every point to every other, and those that keep the centre are the rotations. So the points of the disc are the cosets of the rotations.
   - *Leads to* [How many zeros can a bounded function have?](#zeros): How many zeros may a function on the disc have if it stays below $1$?
   - *For the writer:* The pins: [[x.ana.plane.far-value]], by averaging over the solutions of $z^n=p(0)$. Give it at the end; the maximum principle first gives a value above $1$, unless the polynomial is constant. The wrong turn: the average excludes a hollow as well. It excludes a least value of $|f|$ only where $f\ne0$, because one must divide; and this turns into the proof of the fundamental theorem. Show the way down as a picture. That the page needs a least value on a large disc is compactness. Keep the other proofs of the theorem to one margin note with a link to the comparison. Problem: a holomorphic map of the disc into itself with two different fixed points is the identity. Pictures: the landscape of a polynomial of degree $3$ by contour lines, with three different roots, pits at the roots and passes at those zeros of the derivative that are not roots; a point and where Schwarz's lemma lets it go.

<a id="residues"></a>

### What does an integral round a loop pick up?

Only what sits in the holes. Take an open set that contains with each of its points the segment to a fixed centre, and in it a function that is holomorphic but for finitely many poles. The integral round a loop there, made of finitely many smooth pieces and without a pole on it, is $2\pi i$ times a sum with one number for each pole, multiplied by how often the loop runs round it. This number is a single coefficient, the one of $\frac1{z-a}$; every other power has an antiderivative and costs nothing. So integrals can be computed without integrating. And because the way round a hole is counted in whole numbers, integrals can count: zeros, turns, and even differences of dimensions.

*What belongs here.* A reading belongs if a loop and a point that it surrounds are essential. What a holomorphic function is, and what a circle knows about its inside, is taken from *What is forced by one complex derivative?* How far a function can be continued, and what happens if one comes back with another value, belongs to *How far can a function be continued beyond its power series?*

1. **What happens near a hole?** **Exists:** `dev.ana.complex.removable.mended-by-a-square`. 2 atoms.
   - *Answer:* One of three things, for a function $f$ that is holomorphic on a disc without its centre $a$. If $f$ is bounded near the hole, there was no hole: one value makes it holomorphic. If $f$ is not bounded, but $(z-a)^kf(z)$ is for some whole number $k\ge1$, the function is a sum of finitely many negative powers and a holomorphic function, and its size tends to infinity. Otherwise it comes near every number, on every small disc round the hole. In the second case one walk round a small circle, counterclockwise, costs $2\pi i$ times the coefficient of $\frac1{z-a}$, and nothing else.
   - *Opening:* The function $\sin\frac1x$ stays between $-1$ and $1$. Yet no value at $0$ makes it continuous. On the line a bounded function can have a hole that cannot be mended. In the plane this never happens to a holomorphic function. And $\sin\frac1z$? It is holomorphic for $z\ne0$, and it is bounded on the line.
   - *Afterwards the reader can* decide which of the three cases holds
   - *Afterwards the reader can* mend a bounded function with a square
   - *Afterwards the reader can* find the residue at a pole, simple or not
   - *Afterwards the reader can* compute the integral round a disc with several poles
   - *Afterwards the reader can* explain why only one coefficient counts
   - *Needs* [How much of such a function decides all of it?](#holomorphic): A zero has a whole order, and one can divide by $(z-a)^m$.
   - *Needs* [When does a round trip cost nothing?](#holomorphic): With an antiderivative only the ends count.
   - *Needs* [What does a circle know about its inside?](#holomorphic): The function $\frac1{z-a}$ costs $2\pi i$.
   - *Leads to* [How does an integral count zeros?](#residues): The quotient $\frac{f'}f$ has a pole at each zero, and its residue is a whole number.
   - *Leads to* [What can one read off a denominator?](combinatorics.md#generating): For a quotient of polynomials the poles nearest to $0$, their orders and what they give together tell how a sequence grows and swings.
   - *Leads to* [Why are $e$, $e^2$, $e^3$ and $\pi$ irrational?](numbers.md#irrational): Integrals that pick up whole numbers are a tool for such proofs (a likeness only).
   - *For the writer:* The proof of the first case is the best of the page: $h(z)=(z-a)^2f(z)$ with $h(a)=0$ has the slope $0$ at $a$, so its power series begins with the square, and one divides. One multiplication makes the function tame, and the theorem on power series does the rest. The wrong turn: $\sin\frac1z$ is bounded on the line, so it is bounded near $0$. On the imaginary axis it grows like $\frac12e^{1/|y|}$. So the direction from which one comes decides, and by the third case it comes near every number. For the third case: if $f$ keeps away from $c$, then $\frac1{f-c}$ is bounded and can be mended. The residue theorem is proved for a disc by taking the negative powers away. First example: $\int_0^{2\pi}\frac{dt}{2+\cos t}=\frac{2\pi}{\sqrt3}$. Problem: the average of $\frac1{2+\cos t}$ over the $n$-th roots of unity, compared with the integral. Pictures: $|f|$ near the three kinds of hole, by level curves; a disc with three holes and small circles round them.
2. **How does an integral count zeros?** **Exists:** `dev.ana.complex.argument.dog-on-a-leash`. 3 atoms.
   - *Answer:* Let $f$ be holomorphic on an open set that contains a disc with its edge, and without zeros on the edge. Walk once round the edge, counterclockwise, and watch the value $f(z)$. It runs round $0$ as often as $f$ has zeros in the disc, each counted with its order. The integral of $\frac{f'}f$, divided by $2\pi i$, counts these turns. So if the function changes continuously, the number of zeros can only change if a zero crosses the edge. If $g$ is holomorphic there, too, and $|g|<|f|$ all along the edge, $f$ and $f+g$ have equally many zeros inside.
   - *Opening:* Somebody walks round a lamp post in the park, with a dog on a leash. The leash is always shorter than the distance from the walker to the post. At the end both are back where they began. The walker went round the post three times. How often did the dog go round? And what has this to do with the five roots of $z^5+3z+1$, of which exactly one is less than $1$ away from $0$?
   - *Afterwards the reader can* count the zeros in a disc by the turns of the values on its edge
   - *Afterwards the reader can* find how many roots of a polynomial lie in a given disc or ring
   - *Afterwards the reader can* choose the part of the function that wins on the edge
   - *Afterwards the reader can* show that zeros move little if the function changes little
   - *Afterwards the reader can* explain why a whole number that changes continuously does not change
   - *Needs* [What happens near a hole?](#residues): The integral picks up the residues.
   - *Needs* [How much of such a function decides all of it?](#holomorphic): A zero has a whole order.
   - *Needs* [Why is no value skipped?](#continuity): A continuous function on an interval takes every value between two of its values. So it is constant if all its values are whole numbers.
   - *Helped by* [How does one measure the angle along a path?](topology.md#loops-first): The angle along a path.
   - *Leads to* [How can an integral take only whole numbers as values?](#residues): Where else does an integral give only whole numbers?
   - *Leads to* [How many zeros can a bounded function have?](#zeros): How the number of zeros in growing discs is bound to the growth of the function.
   - *Leads to* [What does an eigenvalue depend on?](linear.md#invariant): The eigenvalues of a matrix move only a little if the entries do, because roots do.
   - *Leads to* [Why can every simply connected region become a disc?](#conformal): A limit of injective holomorphic functions on a connected open set is injective or constant, if the convergence is uniform on every closed disc in the set.
   - *For the writer:* The dog is the theorem of Rouché: the walker is $f(z)$, the dog $f(z)+g(z)$, the post $0$. Solve it first without integrals, by looking from the walker, and then prove it with the integral. The wrong turn: compare the sizes at the centre, or at one point of the edge. It must hold along the whole edge; $f=1$ and $g=4z(z-1)$ show what happens otherwise. At $0$ and at $1$ we have $g=0$, and $f+g=(2z-1)^2$ has a double zero in the disc, while $f$ has none. On $|z|=1$ use $3z$, on $|z|=2$ use $z^5$ (problem x.ana.complex.zeros-in-discs). The fundamental theorem of algebra falls out in one line, with the number of roots. Hurwitz: let holomorphic functions on a connected open set converge uniformly on every closed disc in it, and let the limit not be $0$ everywhere. Then near each zero of the limit all late functions have zeros. The functions $\frac1n$ show why the limit must not be $0$ everywhere. On the line the statement is false: $x^2+\frac1n$ has no zero and its limit has one. Pictures: the path of the values for a function with three zeros in the disc; walker, dog and post.
3. **Which definite integrals fall to residues?** *(tangent)* **Exists:** `dev.ana.complex.residue-paths.beside-the-line`. 2 atoms.
   - *Answer:* Those for which the line, or the piece of it, can be closed to a loop at little cost. The large arc must contribute nothing in the end, or a known multiple of what one looks for. So the art is to choose the function and the way. Then the value is read off from finitely many points that the line does not even contain. In the same way one finds sums over all whole numbers. Take a function with a pole at each of them. The integral round a large circle gives a partial sum together with the residues at the other poles, and one shows that this integral tends to $0$.
   - *Opening:* The area under $\frac1{1+x^4}$ over the whole line is $\frac\pi{\sqrt2}$. To find it one may look for an antiderivative, and it is long. Or one looks at the two points $\frac{1+i}{\sqrt2}$ and $\frac{-1+i}{\sqrt2}$, which lie beside the line, and adds two numbers. How can a point that is not on the line know the area?
   - *Afterwards the reader can* close a line by a half circle, and estimate the arc
   - *Afterwards the reader can* choose an exponential that is small in the upper half plane
   - *Afterwards the reader can* use a sector on whose second edge the function returns
   - *Afterwards the reader can* sum a series over the whole numbers with a cotangent
   - *Afterwards the reader can* notice an impossible result by a rough estimate
   - *Needs* [What happens near a hole?](#residues): Residues at poles.
   - *Needs* [Which areas can be calculated?](#riemann-integral): Integrals over the whole line as limits.
   - *Helped by* [How is a sum compared with an integral?](#riemann-integral): A rough size for an integral before one computes it.
   - *Leads to* [How is a function recovered from its transform?](#fourier-transform): The integral of $\frac{e^{itx}}{1+x^2}$ is the transform of a function, and it falls like $e^{-|t|}$ because the poles are at the distance $1$ from the line.
   - *Leads to* [What is the Gamma function?](#continuation): The integrals over sectors, for all fractions, give $\Gamma(x)\Gamma(1-x)=\frac\pi{\sin\pi x}$ for $0<x<1$.
   - *Leads to* [What does the partial sum see?](#fourier-converge): The same sums over whole numbers, found from a Fourier series.
   - *For the writer:* The wrong turn: for $\int\frac{\cos x}{1+x^2}dx$ take $\frac{\cos z}{1+z^2}$ and the half circle. The residue at $i$ gives $\pi\cosh1\approx4.85$. But $|\cos x|\le1$, so the integral is at most $\int\frac{dx}{1+x^2}=\pi$. The arc does not disappear, because $\cos z$ grows like $\frac12e^{|\operatorname{Im}z|}$. With $e^{iz}$ one finds $\frac\pi e\approx1.16$. Give the reader the rough estimate first, so that the mistake is noticed. The keyhole is one paragraph with a link. Problem: $\int_0^\infty\frac{x^{m-1}}{1+x^n}dx=\frac{\pi/n}{\sin(\pi m/n)}$ for whole numbers $0<m<n$ by a sector (x.ana.complex.wedge is the case $m=1$), and what it tends to for $m=1$ and $n\to\infty$. With $u=x^n$ this gives $\int_0^\infty\frac{u^{s-1}}{1+u}du=\frac\pi{\sin\pi s}$ for $s=\frac mn$, and by continuity for $0<s<1$. Pictures: the half circle with the two points; the sector.
4. **How can an integral take only whole numbers as values?** *(bridge)* **Exists:** `dev.ana.complex.winding.never-a-half`. 6 atoms.
   - *Answer:* Because it measures how far one has gone on a circle, and at the end one is back where one began. Going round in the plane without $0$, the angle changes continuously, forwards or backwards, and the total is a whole number of turns. The integral of $\frac{dz}{2\pi iz}$ finds it. It does not change if the loop is bent without touching $0$, for a whole number cannot change a little. Every smooth closed form on the plane without $0$ is $c\alpha+du$, where $\alpha$ is the real form of the opening, $c$ a number and $u$ a function, and it gives whole numbers for all loops exactly if $c$ is whole. And the same number appears far away, with the sign changed: as the difference of two dimensions that belong to an operator on functions on the circle.
   - *Opening:* An integral is a sum of very many very small numbers. It can have any value at all. Now take a closed wire in the plane that does not touch the point $0$, made of finitely many smooth pieces and bent in any way, and integrate $\frac{x\,dy-y\,dx}{2\pi(x^2+y^2)}$ along it. The result is, for example, $0$, or $1$, or $-1$, or $2$. It is never $\frac12$. What rounds it?
   - *Afterwards the reader can* compute a winding number by an integral, by a lift of the angle and by counting crossings of a ray
   - *Afterwards the reader can* prove that the integral is whole
   - *Afterwards the reader can* explain why it does not change if the loop is bent without touching the point
   - *Afterwards the reader can* say in which sense the angular form is the only one, up to a factor
   - *Afterwards the reader can* recognise the winding number in the index of an operator
   - *Needs* [How does an integral count zeros?](#residues): The number of zeros as an integral.
   - *Helped by* [How does one measure the angle along a path?](topology.md#loops-first): The angle can be followed along a path, and loops on a circle are counted by whole numbers.
   - *Helped by* [What does the index count?](#compact-operators): The index of an operator.
   - *Helped by* [What can integrals of differential forms detect?](topology.md#cohomology): What integrals of forms measure.
   - *Leads to* [How often does a map cover a sphere?](topology.md#degree): The same count for maps of spheres.
   - *Leads to* [What can integrals of differential forms detect?](topology.md#cohomology): One hole, one form up to a factor and antiderivatives.
   - *Leads to* [What does the index count?](#compact-operators): For Fredholm operators in general the two dimensions can jump together, and their difference stays the same.
   - Joins: [What does a loop remember after it is deformed?](topology.md#loops-first) · [What is gained by measuring cycles instead of counting them?](topology.md#cohomology) · [Which operators on a Hilbert space have enough eigenvectors?](#compact-operators)
   - *For the writer:* Three proofs that it is whole: let $\phi(t)$ be the integral of $\frac{\gamma'}{\gamma-a}$ from the start to $t$. Then $(\gamma-a)e^{-\phi}$ has the slope $0$ on each smooth piece, so $e^{\phi}$ returns to $1$; the angle can be lifted, and both ends lie over the same point; for the image of a circle, run through once counterclockwise, under a function that is holomorphic on the closed disc and has no zeros on the edge, it counts zeros. The third covers only such loops, and never a negative number. Say what each of them uses. That the first two give the same number is one line. The wrong turn: a form without local cost has no cost at all; the angular form is closed. The bridge to operators: on the closed span of $1,z,z^2,\dots$ in $L^2$ of the circle multiply by $z^n$ and project back. For $n\ge0$ nothing goes to $0$ and $n$ dimensions are missing in the image. For $n<0$ the image is everything and $-n$ dimensions go to $0$. The index, the dimension of what goes to $0$ minus the number of missing dimensions, is $-n$ in both cases. A continuous function without zeros on the circle is bent to $z^n$ through such functions, with $n$ its winding number, and the index stays the same on the way. State this with a link and prove only the case $z^n$. Pictures: a bent loop with the ray and its crossings; the lifted angle as a graph.

<a id="continuation"></a>

### How far can a function be continued beyond its power series?

1. **What do functions with given zeros and poles look like?** 6 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](#holomorphic)
2. **What is the Gamma function?** 5 atoms.
3. **Why has the zeta function a symmetry?** 3 atoms.
   - *Needs, traced:* [What do the shares know about smoothness?](#fourier-series) · [What if one cuts the values and not the domain?](#limit-integral) · [How is a sum compared with an integral?](#riemann-integral) · [Which areas can be calculated?](#riemann-integral)
4. **Can a holomorphic function be imitated by polynomials?** *(tangent)* 1 atoms.
   - *Needs, traced:* [When does a round trip cost nothing?](#holomorphic) · [What happens near a hole?](#residues)
5. **When do two paths continue a function to the same value?** 1 atoms.
   - *Needs, traced:* [How much of such a function decides all of it?](#holomorphic) · [Why do loops form a group?](topology.md#loops-first)

<a id="conformal"></a>

### When can one region be carried onto another without changing angles?

1. **When do families of functions have limits?** 3 atoms.
   - *Needs, traced:* [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [How much of such a function decides all of it?](#holomorphic) · [What does a circle know about its inside?](#holomorphic) · [Where can such a function be largest?](#holomorphic) · [How does an integral count zeros?](#residues)
2. **Why can every simply connected region become a disc?** 2 atoms.
   - *Needs, traced:* [When do families of functions have limits?](#conformal) · [What do functions with given zeros and poles look like?](#continuation) · [Where can such a function be largest?](#holomorphic)
3. **What can a function omit?** 3 atoms.
   - *Needs, traced:* [When do families of functions have limits?](#conformal) · [What do functions with given zeros and poles look like?](#continuation) · [What does a circle know about its inside?](#holomorphic) · [How does an integral count zeros?](#residues)
4. **How distorted can the image of a disc be?** 7 atoms.
   - *Needs, traced:* [When do families of functions have limits?](#conformal) · [What does a circle know about its inside?](#holomorphic) · [Where can such a function be largest?](#holomorphic)
5. **How are all injective functions grown?** *(tangent)* 5 atoms.
   - *Needs, traced:* [How distorted can the image of a disc be?](#conformal) · [When do families of functions have limits?](#conformal) · [What does a circle know about its inside?](#holomorphic) · [Where can such a function be largest?](#holomorphic)

<a id="zeros"></a>

### What do the zeros of a function say about it as a whole?

1. **How many zeros can a bounded function have?** 4 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](#continuation) · [How much of such a function decides all of it?](#holomorphic) · [What does a circle know about its inside?](#holomorphic) · [Where can such a function be largest?](#holomorphic) · [What are the three theorems?](#limit-integral)
2. **How does a function in the disc factor?** 4 atoms.
   - *Needs, traced:* [What do small averages say?](#averages) · [When has one measure a density for another?](#averages) · [What does convergence of laws mean?](probability.md#bell) · [What do functions with given zeros and poles look like?](#continuation) · [What happens if each wave fades at its own rate?](#fourier-series) · [May one integrate in either order?](#limit-integral) · [What fills the gaps between functions?](#limit-integral) · [What are the three theorems?](#limit-integral) · [What remains of all this when the dimension is infinite?](linear.md#spectral) · [How many zeros can a bounded function have?](#zeros)
3. **What do boundary values allow?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](#continuation) · [Where can such a function be largest?](#holomorphic) · [How does a function in the disc factor?](#zeros) · [How many zeros can a bounded function have?](#zeros)
4. **How much of an entire function do its zeros and its growth decide?** 1 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](#continuation) · [How many zeros can a bounded function have?](#zeros)

<a id="several-complex"></a>

### What changes with a second complex variable?

1. **Why are holes filled automatically?** 3 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](#holomorphic) · [What does complex differentiability say about directions?](#holomorphic)
2. **What is known from the linear part?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](#holomorphic) · [Where can such a function be largest?](#holomorphic) · [How does an integral count zeros?](#residues) · [What happens near a hole?](#residues) · [Why are holes filled automatically?](#several-complex)

<a id="elliptic-functions"></a>

### Which functions repeat in two directions?

1. **What does double periodicity force?** 5 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](#continuation)
2. **How did Gauss compute a length with two means?** *(bridge)* 1 atoms.
   - *Needs, traced:* [What does convexity give for nothing?](#inequalities-ana)

## Waves

Taking a function apart into frequencies.

<a id="fourier-series"></a>

### Of which pure waves is a function made?

Think of a function that repeats after every full round of a circle. Among such functions the waves $e^{2\pi inx}$ are singled out, because a shift changes each of them only by a factor. They are perpendicular to each other, so the share of each wave in a function is found by a shadow, and it does not depend on which other waves one allows. No continuous function but $0$ hides from all of them: averages of the partial sums give it back. The smoother the function, the smaller are the shares of the fast waves. And every complex-linear map that commutes with all shifts acts on each wave by itself, so some hard questions about functions become questions about whole numbers.

*What belongs here.* A reading belongs if its theorems hold for continuous periodic functions and can be proved with the integral of continuous functions. When the partial sums themselves come back to the function at a point is asked in *When does a Fourier series give the function back?* The whole line, where the frequencies are no longer whole numbers, belongs to *What becomes of the waves on the whole line?*

1. **How much of each wave is in a function?** **Exists:** `dev.ana.fourier.bessel.the-constant-stays`. 2 atoms.
   - *Answer:* As much as its shadow in the direction of the wave. The waves $e_n(x)=e^{2\pi inx}$ are perpendicular to each other and have length $1$, if one measures with the integral over a round. So the best approximation by the waves with frequencies up to $N$ takes from each wave the share $\hat f(n)$, the average of $f(x)e^{-2\pi inx}$. If one allows more waves later, the shares found before stay as they are. The squares of the sizes of all shares have a sum of at most the mean square of $f$. And why these waves? They are the only continuous functions with this period, up to factors, that every shift merely multiplies by a number.
   - *Opening:* Which constant is closest to $x^4$ between $-1$ and $1$, in the mean square? It is $\frac15$. Now allow also a multiple of $x^2$. The best is $\frac67x^2-\frac3{35}$, and the constant has changed even its sign. Allow a multiple of $\cos\pi x$ instead, and the constant remains $\frac15$. What has $\cos\pi x$ that $x^2$ lacks?
   - *Afterwards the reader can* compute the shares of simple functions, and see from a symmetry which are $0$
   - *Afterwards the reader can* find the best approximation by given waves and its error
   - *Afterwards the reader can* explain why later waves do not change the earlier shares, and what is special about the waves here
   - *Afterwards the reader can* say what the sum of squares shows and what it does not show
   - *Afterwards the reader can* find all continuous functions that a half-turn, or every shift, multiplies by a number
   - *Needs* [Why is an imaginary power a turn?](#growing): The waves $e^{int}$ and how they are multiplied.
   - *Needs* [How is the shadow of a vector computed?](linear.md#nearest): The nearest point of a subspace, and an orthonormal basis.
   - *Needs* [What does positivity add?](linear.md#nearest): The length that belongs to a positive form, and the inequality of Cauchy and Schwarz.
   - *Needs* [Which areas can be calculated?](#riemann-integral): Integrals of continuous functions, and integration by parts.
   - *Needs* [What can one do in a space whose points are maps?](#operators): $e^{it}$ is a turn by $t$.
   - *Helped by* [Which lines does a map keep?](linear.md#invariant): A wave is an eigenvector of every shift.
   - *Helped by* [Which maps keep distances?](geometry.md#plane-motions): Shifts of the circle.
   - *Leads to* [Can a function hide from all waves?](#fourier-series): So far we only know that the squares of the sizes of the shares add up to at most the mean square. Are the two equal if one takes all waves?
   - *Leads to* [What is the same in every Fourier transform?](#fourier-transform): On the line and on each finite commutative group the waves are the continuous homomorphisms to the circle.
   - *Leads to* [How many characters has a finite abelian group?](groups.md#duality-ab): The same waves for finitely many points on a circle.
   - *Leads to* [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral): Shifts keep lengths and commute, and they have common eigenvectors.
   - *For the writer:* The period is $1$, so that a round is $x$ from $0$ to $1$, and the integral over a round is an average. Say once that $f$ has complex values, and that real functions have $\hat f(-n)=\overline{\hat f(n)}$, so that the waves $n$ and $-n$ together are a cosine with a shift. The page on Gram and Schmidt has met the parabola; here it is the contrast. $x^2-\frac13$ would do as well as the cosine, because its mean is $0$. The wrong turn is at the end: infinitely many perpendicular directions are surely enough. Leave out $e_1$: the proofs about the best approximation go through word for word, and $e_1$ itself has at least the distance $1$ from every sum of the others. So nothing on this page shows that the waves suffice. Problem: a sum of waves with whole coefficients that is nowhere larger than $1$ in absolute value is $0$ or $\pm e_n$. Pictures: a function and its shadows for growing $N$; the shares as bars.
2. **Can a function hide from all waves?** **Exists:** `dev.ana.fourier.unique.invisible-to-powers`. 4 atoms.
   - *Answer:* Not if it is continuous. If all its shares are $0$, it is $0$. The reason is a rule that gives the function back: take the average of the first $N$ partial sums. This is at each point a mean of the values of $f$, with weights that are never negative and crowd at the point as $N$ grows. So the averages come uniformly close to $f$. It follows that two continuous functions with the same shares are equal, that the squares of the sizes of the shares add up to the whole mean square, and that the partial sums come close to $f$ in the mean.
   - *Opening:* The function $e^{-s}\sin s$ with $s=x^{1/4}$, for $x\ge0$, is not zero. Multiply it by $x^n$ and integrate from $0$ to infinity. The result is $0$, for $n=0,1,2$ and every other whole number $n\ge0$. So infinitely many measurements can all miss a function. Can that happen with waves?
   - *Afterwards the reader can* write partial sums and their averages as means with a weight, and compare the two weights
   - *Afterwards the reader can* come uniformly close to a continuous function with sums of waves
   - *Afterwards the reader can* prove uniqueness from the averages, and also with a detector that is large near one point
   - *Afterwards the reader can* use the identity of Parseval to compute sums
   - *Afterwards the reader can* explain which step from "all shares are $0$" to "the function is $0$" needs a proof
   - *Afterwards the reader can* bound from below how often a real function that is not $0$ and has no slow waves changes its sign
   - *Needs* [How much of each wave is in a function?](#fourier-series): The shares, the best approximation, and the bound for the squares.
   - *Needs* [In how many ways can one say that the line has no gaps?](#line-gaps): A continuous function on a circle varies little on all short pieces at once.
   - *Needs* [Does it matter which limit is taken first?](#exchange): Uniform convergence.
   - *Helped by* [How far can a divergent series be summed?](#series): Averages of partial sums can converge when the sums do not.
   - *Helped by* [Do measurements see all of a vector?](#operators): Which measurements see all of a vector?
   - *Leads to* [What do the shares know about smoothness?](#fourier-series): The shares hold everything about the function. Where in them is its smoothness?
   - *Leads to* [What does the partial sum see?](#fourier-converge): The averages always come back. And the partial sums themselves?
   - *Leads to* [How is evenness tested?](numbers.md#spread): To test whether points are spread evenly over a circle it is enough to test the waves.
   - *Leads to* [Which measurements read off the coordinates?](linear.md#dual): In finite dimension as many independent measurements as coordinates are enough. Here one must ask.
   - *For the writer:* The integral in the opening: put $x=u^4$. The result is the imaginary part of $4\int_0^\infty u^{4n+3}e^{-(1-i)u}du=\frac{4(4n+3)!}{(1-i)^{4n+4}}$, and $(1-i)^4=-4$ is real. The reader may take the integral from the atom. The wrong turn: all shares are $0$, so the series is $0$, so $f=0$. This assumes that $f$ is the sum of its series, and so far there is only an inequality. The weight of the averages is a square, $F_N(t)=\frac1N\bigl|\sum_{k<N}e_k(t)\bigr|^2$; the weight of the partial sums has negative parts for $N\ge1$. Do not claim more than that here. The proof by peaks is the second route. The theorem on changes of sign needs another detector. Let $f\ne0$ be real and continuous, and let all shares with $|n|\le N$ be $0$. If $f$ changed its sign only $2k\le2N$ times on the circle, a product of $2k$ shifted sines, each $\sin\pi(x-a_j)$ with a place $a_j$ where $f$ changes its sign, has frequencies up to $k$ only and would change its sign at the same places. Pictures: the weights $F_N$ for a few $N$, beside $D_N$; the detector.
3. **What do the shares know about smoothness?** **Exists:** `dev.ana.fourier.smooth.same-waves-moved`. 3 atoms.
   - *Answer:* Almost everything. A derivative multiplies the share of the wave $n$ by $2\pi in$. So if $f$ has $k$ continuous derivatives, $n^k\hat f(n)$ tends to $0$, and if the sum of all $|n|^k|\hat f(n)|$ is finite, $f$ has $k$ continuous derivatives. Between the two there is a gap of about one whole power of $n$, and there are functions that live in it. (The squares of the sizes say more: for $k$ continuous derivatives the sum of all $|n|^{2k}|\hat f(n)|^2$ must be finite, and it is enough that the sum of all $|n|^{2k+1+\varepsilon}|\hat f(n)|^2$ is finite for some $\varepsilon>0$.) A function is smooth of all orders exactly if its shares fall faster than every power.
   - *Opening:* Add up $\sin(2\pi kx)$ and add up $\cos(2\pi kx)$, each time with the weights $1,\frac12,\frac13,\frac14,\dots$ The same waves in the same amounts, each only moved by a quarter of its own length. The first sum stays below $1.86$ however far one goes, at every $x$. The second grows beyond all bounds at $x=0$. So the amounts alone do not say how large a sum is. What do they say?
   - *Afterwards the reader can* compute the shares of a derivative
   - *Afterwards the reader can* tell from the rate of the shares how often a function can be differentiated, with the loss that this costs
   - *Afterwards the reader can* compute the shares of a saw and of a function with one corner, and say what the jump and the corner leave in them
   - *Afterwards the reader can* find sums like $1+\frac14+\frac19+\cdots$ from one function
   - *Afterwards the reader can* give a function whose shares fall faster than $\frac1n$ and that has no continuous derivative
   - *Needs* [Can a function hide from all waves?](#fourier-series): The shares determine the function, and the squares add up.
   - *Needs* [May one differentiate a limit?](#exchange): When a series may be differentiated term by term.
   - *Needs* [Which areas can be calculated?](#riemann-integral): Integration by parts.
   - *Helped by* [How can one see whether an infinite sum has a value?](#series): The sums of $\frac1n$ and of $\frac1{n^2}$, and blocks of doubling length.
   - *Leads to* [Why does a circle enclose the largest area?](#fourier-series): The derivative has become a factor, and inequalities between a function and its slope become inequalities between whole numbers.
   - *Leads to* [What happens at a jump?](#fourier-converge): The saw has a jump, and its shares fall only like $\frac1n$.
   - *Leads to* [Why has the zeta function a symmetry?](#continuation): The sums of $\frac1{n^2}$ and $\frac1{n^4}$ are values of one function, and waves show its symmetry.
   - *For the writer:* The bound $1.86$ is that of the first arch; it belongs to the next inquiry and is only quoted here. The parabola $x(1-x)$ gives $\frac{\pi^2}6$ and $\frac{\pi^4}{90}$ ([[x.ana.fourier.zeta]]). The wrong turn: $n\hat f(n)\to0$, so $f$ has a continuous derivative. The witness has waves only at the frequencies $2^j$ with the weight $\frac{2^{-j}}{\sqrt j}$; if it had a continuous derivative, the squares $\frac1j$ would have a finite sum. The proof of Bernstein's condition compares $f$ with its own shift, block by block. It is a condition on $|f(x)-f(y)|$ and not on the sizes of the shares. State it as another sharpening, and say that the exponent one half itself is not enough, without proof. Pictures: the shares of a saw, of a parabola and of a smooth bump, on a double logarithmic scale.
4. **Why does a circle enclose the largest area?** **Exists:** `dev.ana.fourier.isoperimetric.always-improve`. 2 atoms.
   - *Answer:* Because $n^2\ge n$ for every whole number. Take a closed curve with a continuous derivative, run through once in the time $1$ with constant speed. It is a periodic function with values in the plane, and its Fourier series converges uniformly to it. So it is a sum of circular motions, one for each frequency $n$, with radius $|c_n|$. The square of its length is $4\pi^2\sum n^2|c_n|^2$, and the area, counted with a sign, is $A=\pi\sum n|c_n|^2$. So $L^2-4\pi A$ is a sum of terms that are not negative. It is $0$ only if the frequencies $0$ and $1$ are alone, and that is a circle, run through once counterclockwise, or a single point.
   - *Opening:* Here is a proof that the circle encloses more than any other curve of the same length. Every closed curve that is not a circle can be improved. So the circle is best. In the same way, $1$ is the largest positive whole number, because every other one can be improved, to its square. What is missing?
   - *Afterwards the reader can* find the mistake in a proof that only shows how to improve
   - *Afterwards the reader can* read a closed curve as a sum of circular motions
   - *Afterwards the reader can* derive an inequality between integrals from one between whole numbers, and say when equality holds
   - *Afterwards the reader can* transfer the argument to polygons
   - *Needs* [What do the shares know about smoothness?](#fourier-series): The shares of a derivative.
   - *Needs* [Can a function hide from all waves?](#fourier-series): Parseval's identity, and equality from equal shares.
   - *Helped by* [In how many ways can one say that the line has no gaps?](#line-gaps): When there is a best among infinitely many.
   - *Leads to* [Why the circle?](geometry.md#isoperimetric): Other proofs of the same inequality.
   - *Leads to* [How does a string sound?](#heat-wave): The slowest wave that fits into a string gives its lowest possible tone. Which waves sound depends on how the string begins to move.
   - *Leads to* [How many characters has a finite abelian group?](groups.md#duality-ab): A polygon is a function on finitely many points, and its waves are the finite ones.
   - *For the writer:* The area is $\frac12\int\operatorname{Im}(\bar zz')$, and for a curve without crossings that runs counterclockwise it is the area enclosed: a case of Green's theorem, quoted. With crossings each part counts as often as the curve winds round it, with sign. The reader must see that no best curve is assumed to exist. Constant speed is no loss for curves with a continuous derivative that is never $0$; say so. Wirtinger's inequality comes first, since it is the same thought with $n^2\ge1$ and needs mean $0$. Problem: [[x.ana.waves.polygon]], the inequality for polygons with $\sin\frac{\pi j}n\sin\frac{\pi(j-1)}n\ge0$. Pictures: a curve as a sum of turning arrows, with the excess $(n^2-n)|c_n|^2$ of each; a dented curve and its improvement.
5. **What happens if each wave fades at its own rate?** **Exists:** `dev.ana.fourier.heat.fine-pattern-gone`. 2 atoms.
   - *Answer:* Warm a ring here and there and leave it alone. Then the wave of frequency $n$ fades like $e^{-4\pi^2n^2t}$. So each wave can be followed by itself, and the temperature at a later time is the sum. Because fast waves fade so quickly, the ring is smooth at once, however rough it was. That the sum comes back to the beginning for $t\to0$ cannot be read off from the waves; it follows because the highest temperature never rises. In the same way the values on the edge of a disc spread inwards, with the factor $r^{|n|}$ for each wave.
   - *Opening:* On a ring that is left alone, compare the temperature at a place with the average of the temperatures at the distance $h$ on both sides. Take this average minus the temperature at the place. The result, divided by $\frac{h^2}2$, tends to the second derivative for $h\to0$, and with suitable units this is the speed at which the place becomes warmer. So a wave keeps its form and only fades. A ring is warmed in the pattern of a wave with one crest, and on top of it lies a fine pattern with ten crests. While the large wave sinks to one half, the fine one sinks to $\frac1{2^{100}}$ of its height. Nothing of it is left that any thermometer could show. Why so much less?
   - *Afterwards the reader can* solve the heat equation on a ring for given waves, and predict which wave is seen last
   - *Afterwards the reader can* explain why the solution is smooth for $t>0$ and why its continuity at $t=0$ needs another argument
   - *Afterwards the reader can* use the maximum principle to show that there is only one solution
   - *Afterwards the reader can* write the harmonic function with given values on a circle as an average with positive weights
   - *Needs* [What do the shares know about smoothness?](#fourier-series): Shares that fall fast allow every derivative.
   - *Needs* [Can a function hide from all waves?](#fourier-series): Sums of waves come uniformly close to each continuous function.
   - *Needs* [May one differentiate a limit?](#exchange): When a series may be differentiated term by term.
   - *Helped by* [What can one do in a space whose points are maps?](#operators): An equation $x'=Ax$ is solved by $e^{tA}$. Here $A$ is the second derivative, and it is not bounded.
   - *Helped by* [What does a circle know about its inside?](#holomorphic): The values on a circle determine those inside.
   - *Leads to* [How does heat spread?](#heat-wave): Heat on a line, and why it is felt everywhere at once.
   - *Leads to* [What does the boundary know about the inside?](#heat-wave): Functions whose value is the average of the values around, in other regions than the disc.
   - *Leads to* [What does it forget last?](probability.md#chains): A walk on a ring of finitely many places, on which one sometimes stays where one is, forgets its start, wave by wave, each at its own rate.
   - *For the writer:* Derive the factors before the theorem: put a single wave with a changing height into the equation. The wrong turn: let $t\to0$ in each term. The bound that allowed it is lost at $t=0$, and the series of $f$ itself need not converge. The repair is a general one: show a bound that holds for all $f$ (here from the maximum principle), and approximate $f$ by sums of finitely many waves. Problem: [[x.ana.waves.hottest-point]]. The disc is the second half and shorter; its weight is positive everywhere. That of the averages is nowhere negative, but for $N\ge2$ it is $0$ at some places, such as $\frac1N$. Both have the integral $1$. Pictures: the bars of the shares beside the profile at three times; the weight of Poisson for three radii.

<a id="fourier-converge"></a>

### When does a Fourier series give the function back?

At a point where the function is only a little better than continuous, the partial sums come back to it. A slope is enough, and it is enough at this one point. Only the values near the point matter for this, although every share depends on the whole function. For a function with one jump in each period and a bounded slope between the jumps, the sums tend to the middle at the jump. Beside it they rise too high, and with more and more waves the excess tends to about nine hundredths of the jump. But continuity alone is not enough: there is a continuous function whose partial sums at one point are not bounded. The reason is always the same weight. Its integral over each interval stays small, and the integral of its absolute value does not.

*What belongs here.* A reading belongs if it asks what the partial sums themselves do. What the shares know, and what their averages give, belongs to *Of which pure waves is a function made?* The first four readings speak of continuous functions and of functions that are continuous but for finitely many jumps, and need no measure, except for one step in the theorem of Cantor, which is quoted there. The last one asks about almost every point, and there the integral of Lebesgue is needed.

1. **What does the partial sum see?** **Exists:** `dev.ana.fourier.pointwise.far-half-changed`. 5 atoms.
   - *Answer:* Of the whole function only the piece near the point, in the end. If two functions agree near $x$, the difference of their partial sums at $x$ tends to $0$. And if a function has a slope at $x$, its partial sums tend to its value there. The proof is short: move $x$ to $0$, subtract the value $f(x)$, and divide by $e_1-1$. Then the partial sum becomes a difference of two shares, and shares tend to $0$. In general it is enough that $f$ comes to its value fast enough on both sides for $\frac{|f(x+t)-f(x)|}{|t|}$ to have a finite integral over $-\frac12\le t\le\frac12$.
   - *Opening:* Take a function on a circle and change it on the far half of the circle, as wildly as you like, only keep it continuous. Every single share may change, since each is an integral over the whole circle. The partial sums at the point $x$ on our side are made from these shares. And yet: the old sums and the new ones come closer and closer to each other at $x$. How does the sum know what is near?
   - *Afterwards the reader can* prove convergence at a point where there is a slope, without any kernel
   - *Afterwards the reader can* decide from the behaviour near a point whether the series comes back there
   - *Afterwards the reader can* replace a function by a simpler one that agrees with it near the point
   - *Afterwards the reader can* find the value of a series by choosing a function and a point
   - *Afterwards the reader can* use that fast waves average out
   - *Needs* [Can a function hide from all waves?](#fourier-series): The partial sum is an average with a weight that has negative parts, as soon as $N\ge1$.
   - *Needs* [What do the shares know about smoothness?](#fourier-series): With a continuous derivative everywhere the partial sums come back uniformly.
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): A slope at one point, and how one calculates with slopes.
   - *Helped by* [Which areas can be calculated?](#riemann-integral): Integration by parts and substitution.
   - *Leads to* [What happens at a jump?](#fourier-converge): Where the function jumps, its values near the point do not come close to one value.
   - *Leads to* [What is left when almost everything cancels?](#large-parameter): Against a fast wave the parts of a function cancel in the limit. How fast, and what is left before the limit?
   - *Leads to* [What do functions with given zeros and poles look like?](#continuation): The series of $\cos2\pi ax$ at the point $\frac12$ is the cotangent as a sum over all its poles.
   - *For the writer:* The central step for $x=0$ and $f(0)=0$: let $g=\frac f{e_1-1}$, which is continuous if it gets the value $\frac{f'(0)}{2\pi i}$ at $0$. Then $\hat f(n)=\hat g(n-1)-\hat g(n)$, and $S_Nf(0)=\hat g(-N-1)-\hat g(N)$. The wrong turn: so continuity is surely enough, for $f(x+t)-f(x)$ is small near $x$. But the weight near $x$ is as large as $N$, and the quotient need not be integrable. State the condition of Dini for continuous functions, with an integral over both sides of the point that may be improper there. One side is not enough; the atom has the general form. Problem: for $a$ that is not a whole number take $\cos2\pi ax$ on $|x|\le\frac12$, continued with period $1$. Its shares are $\frac{(-1)^n\sin\pi a}{\pi}\cdot\frac a{a^2-n^2}$, and at $x=\frac12$ one gets $\pi\cot\pi a=\frac1a+\sum_{n\ge1}\frac{2a}{a^2-n^2}$. A second problem crosses to groups of rotations: the weight $D_N$ at $t$ is the trace of the rotation by the angle $2\pi t$ in the irreducible representation of dimension $2N+1$ (only mention it, if that page exists). Pictures: two functions that agree on one half, with their partial sums; the weight $D_N$ times a function with a slope.
2. **What happens at a jump?** **Exists:** `dev.ana.fourier.gibbs.getting-worse`. 2 atoms.
   - *Answer:* Take a function with one jump in each period and a slope that stays bounded between the jumps. At the jump the partial sums tend to the mean of the two limits, whatever value the function has there. Beside the jump they rise too high, and this does not stop. For the saw that jumps from $-\frac12$ to $\frac12$ the highest value tends to a number $G \approx 0.5895$, and the place where it is taken moves towards the jump. The number is $\frac1\pi\int_0^\pi\frac{\sin u}u\,du$, the first arch of one curve. Every function of this kind shows the same excess beside its jump, in proportion to the height. For a function that is only continuous between its jumps all this can fail.
   - *Opening:* Build a saw from waves. It should climb to $\frac12$ and never higher. With $5$ waves the sum reaches $0.504$. With more waves it should become better. With $10$ waves it reaches $0.543$, with $50$ waves $0.580$. It is getting worse! Does the sum tend to the saw or not?
   - *Afterwards the reader can* say when the partial sums tend to the middle of a jump
   - *Afterwards the reader can* explain how a sum can tend to a function at every point while its largest error does not become small
   - *Afterwards the reader can* compute the excess beside a jump by subtracting a saw, if what is left has a bounded slope
   - *Afterwards the reader can* see why the averages of the partial sums do not rise too high
   - *Afterwards the reader can* use the test for functions that rise and fall a limited amount
   - *Needs* [What does the partial sum see?](#fourier-converge): Convergence depends on the function near the point.
   - *Needs* [Does it matter which limit is taken first?](#exchange): Convergence at each point and uniform convergence.
   - *Needs* [What do the shares know about smoothness?](#fourier-series): The shares of the saw for $n\ne0$ are $\frac1{2\pi in}$. They do not fall faster than $\frac1n$.
   - *Helped by* [May the terms of an infinite sum be moved?](#series): Sums with changing signs and falling terms.
   - *Leads to* [What can go wrong?](#fourier-converge): The weight has a large absolute value. At a jump this costs nine hundredths. Can it cost more?
   - *Leads to* [What does a wavelet do?](#wavelets): Waves run over the whole circle, so a change on an interval, however short, can alter every share. Shorter building blocks feel it only nearby.
   - *Leads to* [How is a sum compared with an integral?](#riemann-integral): The value at the top of the first arch is a sum of rectangles for the area under $\frac{\sin u}u$.
   - *For the writer:* The saw is $w(x)=\frac12-x$ on $0<x<1$ and $w(0)=0$. Begin with the numbers, let the reader zoom in: at $x=\frac s{2N+1}$ the picture stands still as $N$ grows. The wrong turn: the sum tends to $w$ at every point, so its maximum tends to $\frac12$. It breaks at the word *point*: the place of the maximum is another one for each $N$. The exact value at $\frac1{2N+1}$ is a Riemann sum up to a term that tends to $0$. For the proof that nothing is higher than the first arch use the alternating pieces of the weight. The test of Jordan gives the middle of the jump for functions that near the point are a difference of two increasing ones; its proof cuts an increasing function into steps, and that is the only idea of it worth showing. The pieces are finitely many steps and a rest that is uniformly small, so that no integral over the heights is needed. Problem: one jump with a bounded slope elsewhere (x.ana.fourier-pointwise.jump). It gives the limit $\bigl(G-\frac12\bigr)J$ of the excess at $c+\frac1{2N+1}$, and it does not say that the highest value is taken there. Second problem: why does a loudspeaker or a compressed picture show ringing at an edge? Take care to claim only what is computed. Pictures: the saw with $5$, $10$ and $50$ waves; the same three curves with $x$ measured in units of $\frac1{2N+1}$.
3. **What can go wrong?** **Exists:** `dev.ana.fourier.divergence.half-of-a-small-sum`. 3 atoms.
   - *Answer:* For a continuous function the partial sums at one point can grow beyond all bounds. One can write such a function down, from pieces that hide a harmonic sum. And one can see without a formula that it must exist: the maps $f\mapsto S_Nf(0)$ are linear and continuous, and their norms grow like $\log N$. On a complete normed space continuous linear maps whose norms are not bounded together cannot all stay bounded at every vector. One thing does not go wrong. If a series of waves converges to $0$ at every point, all its coefficients are $0$, even if it was never the series of a function.
   - *Opening:* Take $\frac{e_{-1}}1+\frac{e_{-2}}2+\dots+\frac{e_{-n}}n$ and subtract $\frac{e_1}1+\frac{e_2}2+\dots+\frac{e_n}n$. The size of the result is never larger than $2\pi$, at any place and for any $n$. Now take away the second half. At $x=0$ there remains $1+\frac12+\dots+\frac1n$, which passes every bound. A small function can have large pieces. And a partial sum is a piece.
   - *Afterwards the reader can* build a continuous function whose Fourier series is not bounded at a point
   - *Afterwards the reader can* explain why the integral of the absolute value of the weight decides
   - *Afterwards the reader can* use the principle that continuous linear maps on a complete normed space have a common bound for their norms, if they are bounded at each vector
   - *Afterwards the reader can* tell a proof of existence from a construction, and say what each gives
   - *Afterwards the reader can* distinguish a Fourier series from a series of waves that converges
   - *Needs* [What does the partial sum see?](#fourier-converge): The weight $D_N$ and its bounded integrals.
   - *Needs* [What happens at a jump?](#fourier-converge): The bound for the sums of $\frac{\sin2\pi kx}k$.
   - *Needs* [How can one see whether an infinite sum has a value?](#series): The harmonic sum passes every bound.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](#nearness): A sequence whose steps are small enough has a limit, if the space is complete.
   - *Helped by* [What can one do in a space whose points are maps?](#operators): The norm of a linear map.
   - *Leads to* [What if most frequencies are missing?](#fourier-converge): The bad function uses blocks of neighbouring frequencies. What if there are no neighbours?
   - *Leads to* [Can one find a thing by showing that most things are like it?](topology.md#baire): In a sense that can be made exact, most continuous functions behave as badly.
   - *Leads to* [Does every solvable equation have a small solution?](#banach): The same principle, for all complete normed spaces.
   - *Leads to* [What is always larger?](logic.md#sizes): Cantor came to his sets from the question on how many points one may leave open in his theorem on series of waves.
   - *For the writer:* Multiply the sum of the opening by $e_{2n}$. Then its two halves have the frequencies from $n$ to $2n-1$ and from $2n+1$ to $3n$, and the partial sum $S_{2n}$ keeps exactly the first. Add these pieces for $n_j=2^{j^3}$ with the weights $\frac1{j^2}$. The wrong turn: one bad point is an accident of this formula. The second proof shows why it is not. That the norms grow at least like $\log N$ is in the library. That they grow no faster follows from $|D_N(t)|\le\min\bigl(2N+1,\frac1{2|t|}\bigr)$ for $0<|t|\le\frac12$, and $D_N(0)=2N+1$. The theorem of Cantor uses Riemann's idea of integrating twice, and [[ana.fourier-pointwise.second-differences]]; one step of its proof uses the integral of Lebesgue (the terms tend to $0$ at each point, so the coefficients do), and the page says so. If the page grows too long, give only the statement of Cantor and the idea. The historical sentence on Cantor needs a source. Pictures: the size of the piece and of its half; the partial sums at $0$.
4. **What if most frequencies are missing?** *(tangent)* **Exists:** `dev.ana.fourier.lacunary.weighing-with-powers-of-three`. 3 atoms.
   - *Answer:* Then nothing can go wrong, and nothing can be hidden. If the frequencies are positive and each is at least $q>1$ times the one before, a continuous function made of such waves has shares with a finite sum. The sum of their sizes is at most $C(q)\max|f|$, with a number $C(q)$ that depends on $q$ only. So the series converges uniformly. The waves behave almost as if they were independent of each other: for finitely many of the frequencies, with gaps that are large enough, and for given directions of the shares there is one function that is nowhere negative, has the integral $1$, and has half of each direction as its share. Other lists are cut into classes, with one such function for each class.
   - *Opening:* Use only the frequencies $1,3,9,27,\dots$ and give them the shares $1,\frac12,\frac13,\frac14,\dots$ The squares of these numbers have a finite sum. Is there a continuous function with these shares? If one may add other frequencies as one likes, there is one. With these frequencies alone there is none.
   - *Afterwards the reader can* recognise a set of frequencies with large gaps
   - *Afterwards the reader can* write a Riesz product and read off its shares
   - *Afterwards the reader can* use a weight that is nowhere negative and has the total $1$ to bound a sum of absolute values
   - *Afterwards the reader can* explain why repeated partial sums turn convergence of averages into convergence
   - *Needs* [Can a function hide from all waves?](#fourier-series): A positive weight with total $1$ gives an average, and the averages of the partial sums stay below the largest value.
   - *Needs* [What can go wrong?](#fourier-converge): What can happen if the frequencies lie close together.
   - *Helped by* [How far can a divergent series be summed?](#series): Averages of partial sums.
   - *Leads to* [Why does the average of coins converge?](probability.md#averages-settle): Waves with large gaps resemble coins that are thrown one after another. This is a likeness, and here only the theorem on the page is proved.
   - *Leads to* [When is the sparse solution the only one?](probability.md#sparse): Few frequencies, and a function that detects them all.
   - *For the writer:* The product is $\prod\bigl(1+\operatorname{Re}(u_ke_{\lambda_k})\bigr)$ with $|u_k|\le1$, over finitely many $k$. Its factors may be $0$ at some points. Multiply out for three factors and frequencies $1,3,9$: all numbers from $-13$ to $13$ occur exactly once, with shares that are not $0$ if no $u_k$ is $0$, which is the weighing with weights on both pans. Prove the theorem for quotients of at least $3$ and all frequencies in the list, and say how the general case is cut into classes. The wrong turn: large gaps make the function smooth. They do not: $\sum2^{-k}e_{2^k}$ is continuous and has a slope nowhere (quoted, if no page has it). That a continuous function with other frequencies and the given shares exists is a theorem that is not in the library; quote it with its source or leave the sentence out. Pictures: a Riesz product with three factors, its shares as bars.
5. **Does the series converge at almost every point?** **Exists:** `dev.ana.fourier.carleson.running-intervals`. 4 atoms.
   - *Answer:* For the averages of the partial sums yes, for every integrable function: they come back at almost every point. For the partial sums themselves it is a deep theorem, found only in 1966, if the square of the function is integrable. That a function is integrable is not enough: there is one whose partial sums converge at no point (quoted). All questions of this kind have one key: a bound for the size of the set where the largest partial sum is large.
   - *Opening:* A continuous function can have a Fourier series that runs away at a point. It can do so at very many points. Can it do so on a set that has a positive length? About 1915 Lusin conjectured that it cannot. For fifty years nobody could prove it, until Carleson did in 1966.
   - *Afterwards the reader can* say exactly what "almost every point" allows and what it does not
   - *Afterwards the reader can* prove convergence almost everywhere from a bound for the largest partial sum
   - *Afterwards the reader can* tell convergence in the mean from convergence at points
   - *Afterwards the reader can* say which part of the answer is proved here and which is quoted
   - *Needs* [What can go wrong?](#fourier-converge): A continuous function whose series is not bounded at a point.
   - *Needs* [What do small averages say?](#averages): At almost every point a function is the limit of its averages over small intervals.
   - *Needs* [How close is almost everywhere to everywhere?](#limit-integral): Convergence almost everywhere, and in the mean.
   - *Leads to* [How can one bound all cuts at once?](#fourier-converge): The bound for the largest partial sum, on which everything hangs.
   - *Leads to* [Does the average along one single orbit converge?](dynamics.md#ergodic): Averages along an orbit converge at almost every point, by a bound for the largest average.
   - *Leads to* [What does the simplest singular integral do?](#multipliers): To keep the frequencies from $-N$ to $N$ is the difference of two operations, to keep those from $-N$ on and to keep those from $N+1$ on. Up to shifts of the frequencies these two are one and the same for all $N$.
   - *Leads to* [Which events of the far future are certain?](probability.md#averages-settle): Statements that hold with probability one are proved by bounds for the largest deviation.
   - *For the writer:* Carleson's theorem is quoted, as the atom says. The dates and the question of Lusin need a source on the page. The proof to show is the one from the maximal bound. That the partial sums converge at almost every point follows from their oscillation: the set where the oscillation is larger than $t$ is the same for $f$ and for $f-u$ with a finite sum of waves $u$, and $\|f-u\|$ is as small as one likes. That the limit is $f$ needs one more line: $\limsup|S_Nf-f|\le S^*(f-u)+|f-u|$. This is the pattern *bound, easy case, approximation* of the page on heat, now for points. The wrong turn: convergence in the mean gives convergence at almost every point. It gives this only for a subsequence; the usual example of intervals that run round the circle and shrink slowly shows it. Pictures: these running intervals; the function $S^*f$, which is at least $|f|$ at almost every point.
6. **How can one bound all cuts at once?** *(tangent)* **Exists:** `dev.ana.fourier.tiles.cuts-that-move`. 9 atoms.
   - *Answer:* Build all cuts from one stock of pieces. A number written in powers of two says which blocks of frequencies lie below it, and this alone gives a bound with a logarithm, for all orthogonal functions. For waves a block of the length $L$ is known from one number for each time of the length $\frac1L$, so a function becomes a score of tiles with the area $1$. The tiles under one top contain a common frequency and behave like a single cut. Take the loud and the heavy tiles away first. The bounds of the layers rise like a geometric series and fall like one, and no logarithm is left.
   - *Opening:* Drop all waves from the frequency $N$ on. This costs nothing in the mean. Now let another $N$ be chosen at each point, as badly as possible. There are far too many choices to go through them.
   - *Afterwards the reader can* cut the frequencies below a number into dyadic pieces, and bound all partial sums of orthogonal functions with a logarithm
   - *Afterwards the reader can* read a function as a score of tiles, and say when two tiles are comparable
   - *Afterwards the reader can* explain how size and mass bound one tree, and why loud and heavy trees have few tops
   - *Afterwards the reader can* add bounds that rise and fall like geometric series
   - *Needs* [Does the series converge at almost every point?](#fourier-converge): One bound for the largest partial sum gives convergence at almost every point.
   - *Helped by* [What does it cost to be narrow?](#uncertainty): A short time needs many frequencies.
   - *Leads to* [What does a wavelet do?](#wavelets): Pieces that are short in time, without a choice of frequency.
   - *For the writer:* The wrong turn is to pay for every length of blocks the same price, which leaves the logarithm. The heart of it is that a line has only one height at each time, so tiles that do not meet cannot share a point of it. Quote the lemma for one tree and for loud trees, and prove the counting of heavy tiles without tails and the sum of the layers. The reader draws the line and sees its tiles and tops.

<a id="fourier-transform"></a>

### What becomes of the waves on the whole line?

On a circle the frequencies are whole numbers. On the line every real number is a frequency, and the list of shares becomes a function, $\hat f(\xi)=\int f(x)e^{-2\pi ix\xi}dx$. The way back has the same form with the other sign. So a function and its transform are equals: do it twice and one has the mirror image, four times and one is back. Shifts become factors, slopes become multiplications, and wide becomes narrow. The circle and the line are bound together by one formula. For a function that is smooth and falls fast, together with all its derivatives, the sum of its values at the whole numbers is the sum of the values of its transform there.

*What belongs here.* A reading belongs if the waves run over the whole line or if it compares the line with the circle and with finite groups. How a function and its transform limit each other belongs to *Why can a function and its frequencies not both be concentrated?* The way back and the sum over the whole numbers are proved first for functions that fall faster than every power, together with all their derivatives. For these the integrals of the function and of its transform converge, and no measure is needed. Sampling starts from a continuous density on $[-\frac12,\frac12]$, and for the examples with corners the convergence is checked one by one.

1. **How is a function recovered from its transform?** **Exists:** `dev.ana.transform.inversion.four-times-back`. 4 atoms.
   - *Answer:* By the same integral with the sign changed: $f(x)=\int\hat f(\xi)e^{2\pi ix\xi}d\xi$. One cannot prove it by putting one integral into the other, since the inner integral then has no value. Two ways lead through. One damps the integral with a wide bell, whose transform is a narrow bell, and lets the damping go. The other shows that going there and back is a complex-linear map which commutes with $x$ and with $\frac d{dx}$, and that only the multiples of the identity are such maps. The transform keeps lengths and angles, and it multiplies each Hermite function by a power of $-i$.
   - *Opening:* Here is an operation on functions. Whatever function you begin with, as long as it is smooth and falls fast enough, do it four times, and you have your function again. It is made of an integral over the whole line, and it changes nearly every function beyond recognition. But one it leaves alone: the bell $e^{-\pi x^2}$.
   - *Afterwards the reader can* compute transforms with the rules instead of integrals
   - *Afterwards the reader can* explain why the direct proof fails and how the bell repairs it
   - *Afterwards the reader can* prove that a complex-linear map of these functions which commutes with $x$ and with the derivative is a multiple of the identity
   - *Afterwards the reader can* use that the transform keeps the integral of $|f|^2$ to compute integrals
   - *Afterwards the reader can* find functions that are their own transform
   - *Needs* [Can a function hide from all waves?](#fourier-series): Shares, a way back by a positive weight, and the sum of squares.
   - *Needs* [What do the shares know about smoothness?](#fourier-series): A derivative becomes a factor.
   - *Needs* [Which areas can be calculated?](#riemann-integral): The integral of the bell over the line is $1$, integration by parts, and the exchange of two integrals over a rectangle.
   - *Needs* [May one add infinitely many numbers in any order?](#exchange): When two sums may be exchanged. The integrals follow the same pattern.
   - *Helped by* [Which lines does a map keep?](linear.md#invariant): Eigenvectors and eigenvalues.
   - *Helped by* [How is the shadow of a vector computed?](linear.md#nearest): Perpendicular functions.
   - *Leads to* [What does summing over the integers connect?](#fourier-transform): On the line all frequencies, on the circle only the whole ones. What does one know of the other?
   - *Leads to* [What does it cost to be narrow?](#uncertainty): What is made narrow becomes wide on the other side.
   - *Leads to* [How does heat spread?](#heat-wave): Each frequency fades at its own rate, now on the whole line, and the answer is an average with a bell.
   - *Leads to* [Why can position and momentum not both be sharp?](physics.md#measurement): Multiplication by $x$ and the derivative do not commute, and a complex-linear map that commutes with both is a multiple of the identity.
   - *For the writer:* Work with Schwartz functions; say in the margin that $\hat f$ is a Schwartz function, too, by the rules. So the integrals of $f$ and $\hat f$ exist, because $(1+x^2)|h(x)|$ is bounded for $h=f$ and for $h=\hat f$, and that with the damping the exchange is allowed because $|f(y)|e^{-\pi\varepsilon^2\xi^2}$ has a finite integral over the plane (exchange over a rectangle, and a bound for what lies outside). Without the damping it is not. The wrong turn: insert the definition, exchange, and meet $\int e^{2\pi i(x-y)\xi}d\xi$. Let the reader see that it has no value. For $x\ne y$ the integrals from $-R$ to $R$ swing for ever, and for $x=y$ they are $2R$. Physicists give it a name and calculate rightly with it; the damping is one way to say what they mean. The proof to linger on is the second one: a function that is $0$ at $a$ is $(x-a)$ times another one of the same kind, so $(Sf)(a)$ depends only on $f(a)$. The bell is its own transform because it solves $\gamma'=-2\pi x\gamma$, the transform solves the same equation, and both have the value $1$ at $0$. Hermite functions as the last section: the eigenvalues are $1,-i,-1,i$, so four times is back for each of them and for their finite sums. For all functions this follows from the inversion. That they are a basis is stated with a link. Only part (a) of Plancherel is proved. Problem: $\int\bigl(\frac{\sin\pi x}{\pi x}\bigr)^2dx=1$ (x.ana.transform.sinc) needs the box, which is no Schwartz function; use part (b), quoted, or take another example, such as $\int\frac{dx}{(1+x^2)^2}=\frac\pi2$ by the pair $e^{-2\pi|x|}$. This one has a corner, so it is no Schwartz function either. But the damping works for every continuous bounded $f$ if $f$ and $\hat f$ have finite integrals of the absolute value, and one exchange then gives the integral of $|f|^2$. Pictures: a wide bell and its narrow transform; the first four Hermite functions.
2. **What does summing over the integers connect?** **Exists:** `dev.ana.transform.poisson.almost-ten`. 5 atoms.
   - *Answer:* The line and the circle, and with them a Schwartz function and its transform: $\sum f(n)=\sum\hat f(k)$. For if one adds up all shifts of $f$ by whole numbers, one gets a function on the circle, and its shares are the values of $\hat f$ at the whole numbers. So a sum that converges slowly can become one that converges very fast. The same thought, read from the other side, gives a condition under which the values at the whole numbers determine a function on the line. It is enough that $f(x)=\int_{-1/2}^{1/2}g(\xi)e^{2\pi ix\xi}d\xi$ with a continuous $g$ on the line that is $0$ outside this interval.
   - *Opening:* Add up $e^{-\pi n^2/100}$ over all whole numbers $n$, positive and negative. About twenty terms are of a size that one notices. The sum is $10$. Not exactly: but the first $135$ digits after the point are all $0$. Such a thing is no accident. What is the reason?
   - *Afterwards the reader can* derive the summation formula by making a function periodic
   - *Afterwards the reader can* choose a function so that the formula speeds up a sum or finds its value
   - *Afterwards the reader can* explain why the sum in the opening is so near to $10$, and give the error
   - *Afterwards the reader can* say which frequencies cannot be told apart by values at the whole numbers
   - *Afterwards the reader can* rebuild a function from its samples, and say when this is allowed
   - *Needs* [How is a function recovered from its transform?](#fourier-transform): The transform, its rules, and the bell.
   - *Needs* [What do the shares know about smoothness?](#fourier-series): If $\sum|\hat f(n)|$ is finite for a continuous periodic function, its series converges to it uniformly.
   - *Helped by* [What is the length of a vector if a subspace counts as zero?](#operators): From the line to the circle one passes by counting whole numbers as nothing.
   - *Leads to* [What is the same in every Fourier transform?](#fourier-transform): A group, a subgroup, and the characters that are $1$ on it.
   - *Leads to* [Why has the zeta function a symmetry?](#continuation): The symmetry of $\theta$ becomes the symmetry of the zeta function.
   - *Leads to* [How many lattice points are there?](geometry.md#lattice-points): The same formula counts points of a lattice.
   - *Leads to* [In how many ways is a number a sum of two squares?](numbers.md#sums-squares): The square of $\theta$ counts the ways to write a number as a sum of two squares.
   - *For the writer:* The error in the opening: the sum is $10\sum_ke^{-100\pi k^2}$, so it exceeds $10$ by about $20e^{-100\pi}\approx7\cdot10^{-136}$. The wrong turn: a smooth function is surely determined by its values at the whole numbers, if one only asks that it is made of finitely many waves. But $\sin\pi x$ is $0$ at all of them, and $e^{2\pi ix}$ is $1$ like the constant. This is the wheel that seems to stand still in a film. For the sampling theorem let the density $g$ be continuous on the line and $0$ outside $[-\frac12,\frac12]$, so that the page needs no measure. The page proves uniform convergence for these; the atom has the general form, for a $g$ with finite $\int|g|^2$. The page shows only with pure waves that frequencies are confused; the general statement is linked. Why music is sampled a little faster than twice the highest frequency: at exactly this rate finitely many errors of the size $\varepsilon$ can add up at $x=\frac12$ to $\varepsilon$ times a part of $\sum\frac1{\pi|n-\frac12|}$, as long as one likes ([[ana.wavelets.false-sampling.witness]]). Above this rate another formula keeps the errors small ([[ana.wavelets.oversampling]]). Problem: $\sum\frac1{n^2+a^2}=\frac\pi a\coth\pi a$ for $a>0$ from the pair $e^{-2\pi a|x|}$; say which of the conditions of the formula must be checked again, since this is no Schwartz function. Pictures: a bell and its shifts adding up to an almost constant function; two waves through the same points.
3. **What is the same in every Fourier transform?** *(bridge)* 9 atoms.
   - *Answer:* Take a finite commutative group, the circle, the whole numbers or the line, each with its way to add or to integrate over it. The waves are the continuous homomorphisms from the group $G$ to the circle. They form a group again, the dual one. A function on $G$ whose absolute value has a finite sum or integral becomes a function on the dual group, a shift becomes a factor, and a convolution a product. If the sum or the integral of $|f|^2$ is finite, there is a transform in the mean square, and the sum of the squares of the sizes stays, up to a factor that depends only on how one adds: for a finite group $\sum|f|^2=\frac1{|G|}\sum|\hat f|^2$. The dual of a finite group is again finite, that of the circle is $\mathbb Z$, and that of the line is the line. A subgroup $H$ belongs to the waves that are $1$ on it. The average of $f$ over $H$ is, for a finite $G$, the sum of $\hat f$ over these waves, divided by $|G|$. This is Poisson's formula, and for $\mathbb Z$ in $\mathbb R$ and a Schwartz function it says $\sum f(n)=\sum\hat f(k)$.
   - *Opening:* Three formulas. One is for a list of $n$ numbers, one for a function on a circle, one for a function on the line. In the first one adds, and divides by $n$ on the way back, in the second one integrates and gets a list, in the third one integrates and gets a function on the line. Think of numbers round a clock, of heat on a ring, and of light that is bent at a slit. Cover the names and the signs of summation: it is one formula. What must a group have, so that this formula makes sense for it?
   - *Afterwards the reader can* find the waves of a finite commutative group, of the circle, of the whole numbers and of the line from the condition alone
   - *Afterwards the reader can* translate a statement between the three cases, and say which part needs a new proof
   - *Afterwards the reader can* find the subgroup of waves that belongs to a subgroup
   - *Afterwards the reader can* derive the summation formula for a finite group in two lines, and see the one on the line in it
   - *Afterwards the reader can* say what replaces the waves if the group is not commutative
   - *Needs* [What does summing over the integers connect?](#fourier-transform): The summation formula on the line.
   - *Needs* [How much of each wave is in a function?](#fourier-series): The waves are what every shift only multiplies.
   - *Needs* [How many characters has a finite abelian group?](groups.md#duality-ab): The characters of a finite commutative group.
   - *Helped by* [What are the orthogonality relations for?](groups.md#duality-ab): Characters are perpendicular to each other.
   - *Helped by* [What are the characters of the adeles?](numbers.md#adeles): A group that contains the rational numbers as $\mathbb R$ contains $\mathbb Z$.
   - *Leads to* [Why does the double dual give the group back?](groups.md#duality-ab): A finite commutative group is the dual of its dual. So two transforms give the function on the group again, with $x$ and $x^{-1}$ exchanged and multiplied by $|G|$.
   - *Leads to* [What are the characters of the adeles?](numbers.md#adeles): A summation formula for the rational numbers in the adeles.
   - *Leads to* [Why are characters orthogonal?](groups.md#characters): Without commutativity the waves are matrices. Each entry is a function, but it depends on a basis. The traces do not.
   - *Leads to* [What happens on a finite group?](#uncertainty): What is concentrated on few points is spread over many waves.
   - Joins: [What do its maps to the circle know about an abelian group?](groups.md#duality-ab) · [Of which pure waves is a function made?](#fourier-series) · [What is gained by looking at all places at once?](numbers.md#adeles)
   - *For the writer:* A table with four rows grows during the page: finite group, circle, whole numbers, line. All statements are about these four. For a finite group follow [[ana.finfourier.transform]]: add on the way there, divide by $|G|$ on the way back. Each column is a question: what are the waves, how does one add, how does one come back, what is the sum of squares. The reader fills the third row alone: the waves on $\mathbb Z$ are the points of the circle. The wrong turn: so everything can be proved once and for all from the finite case. The algebra can, the convergence cannot: on the circle continuous functions may have partial sums that run away, and on the line the way back by an integral at each point needs an integral that converges. In the mean square there is a way back without it. The adeles (the waves that are $1$ on $\mathbb Q$ in [[nt.adeles.characters]], the summation formula in [[nt.tate.poisson]]) and the theorem of Peter and Weyl for compact groups are stated with links and not explained. Say that $\hat G$ is defined with *continuous* homomorphisms, and that on the line there are others. Problem: for the subgroup of the multiples of $d$ in $\mathbb Z/n$ write out Poisson's formula. Number the waves of the whole group $\mathbb Z/n$ by $\mathbb Z/n$ again. Which lists that are $1$ on a subgroup $H$ and $0$ elsewhere does the transform only multiply by a number? (Those with $|H|^2=n$.) Pictures: the table; a subgroup of a clock and the waves that are $1$ on it.

<a id="uncertainty"></a>

### Why can a function and its frequencies not both be concentrated?

1. **What does it cost to be narrow?** 4 atoms.
   - *Needs, traced:* [When is a function the integral of its derivative?](#averages) · [Which operators are almost finite?](#compact-operators) · [How does one calculate with slopes, and what do they force?](#derivative-first) · [Can a function hide from all waves?](#fourier-series) · [How is a function recovered from its transform?](#fourier-transform) · [How is a product of sums bounded?](#inequalities-ana) · [What fills the gaps between functions?](#limit-integral) · [What are the three theorems?](#limit-integral) · [Which areas can be calculated?](#riemann-integral) · [Why are area and slope inverse to each other?](#riemann-integral) · [Where does a scaling function come from?](#wavelets)
2. **What happens on a finite group?** *(bridge)* 4 atoms.
   - *Needs, traced:* [How is a determinant computed cleverly?](linear.md#determinant) · [What if a prime divides almost all coefficients?](rings.md#polynomials)
   - Joins: [What do its maps to the circle know about an abelian group?](groups.md#duality-ab)

<a id="wavelets"></a>

### Is there a better alphabet than waves?

1. **What does a wavelet do?** 4 atoms.
   - *Needs, traced:* [Which operators are almost finite?](#compact-operators) · [Where does a scaling function come from?](#wavelets)
2. **Where does a scaling function come from?** 5 atoms.
   - *Needs, traced:* [Which operators are almost finite?](#compact-operators)

<a id="multipliers"></a>

### Which operations on frequencies are bounded?

1. **How does one operator bound follow from two others?** 7 atoms.
   - *Needs, traced:* [What do small averages say?](#averages) · [What if one cuts the values and not the domain?](#limit-integral) · [What do boundary values allow?](#zeros)
2. **What does the simplest singular integral do?** 3 atoms.
   - *Needs, traced:* [What do small averages say?](#averages) · [How is a function recovered from its transform?](#fourier-transform) · [How is a product of sums bounded?](#inequalities-ana) · [What fills the gaps between functions?](#limit-integral) · [How does one operator bound follow from two others?](#multipliers)
3. **How are bilinear forms bounded?** *(tangent)* 6 atoms.
   - *Needs, traced:* [How does a bent map move volume?](#averages) · [How is a product of sums bounded?](#inequalities-ana) · [What does convexity give for nothing?](#inequalities-ana) · [May one integrate in either order?](#limit-integral) · [How does one operator bound follow from two others?](#multipliers)
4. **How rough may a multiplier be?** 4 atoms.
   - *Needs, traced:* [How does one operator bound follow from two others?](#multipliers) · [What does the simplest singular integral do?](#multipliers)

<a id="oscillation"></a>

### What does curvature do to a wave?

1. **What remains when everything else cancels?** 5 atoms.
   - *Needs, traced:* [What are the three theorems?](#limit-integral) · [Which areas can be calculated?](#riemann-integral)
2. **Can a Fourier transform be restricted to a sphere?** 3 atoms.
   - *Needs, traced:* [How is a function recovered from its transform?](#fourier-transform) · [How does one operator bound follow from two others?](#multipliers) · [What remains when everything else cancels?](#oscillation)

## Infinitely many dimensions

Linear algebra with limits.

<a id="banach"></a>

### What goes wrong in infinitely many dimensions, and what holds?

Three things that one takes for granted fail. A bounded sequence need not have a convergent subsequence, a continuous function need not have a largest value on the ball, and two convex sets need not have a wall between them. In place of the vectors one looks at their measurements, the continuous linear functions. There are always enough of them, because a measurement of a part can be extended to the whole. A sequence that converges nowhere can converge for every single measurement. In this weaker sense balls become compact again, best points exist again in many spaces, and compact convex sets have corners. The other help is completeness. By itself it turns "solvable" into "solvable at a bounded price", and it gives continuity for nothing.

*What belongs here.* A reading belongs if a normed space of any dimension is studied by means of its continuous linear functions, or if its completeness forces a bound. That linear maps have a norm, and that the dual space sees every vector, is taken from the inquiry on spaces of maps. Hilbert spaces with their nearest points belong to linear algebra. Operators that are almost finite, and the counting of solutions, belong to the inquiry on compact operators.

1. **What may a new measurement show?** **Exists:** `dev.ana.measure.hahn-banach.price-of-a-pear`. 2 atoms.
   - *Answer:* Every number between two bounds, and no other. The bounds come from what is already measured. The lower one never exceeds the upper one, because a sum costs at most as much as its parts. So one can always go on by one direction, and by Zorn's lemma to the whole space. The measurement is unique only if the two bounds always meet.
   - *Opening:* A dealer trades only in two kinds of baskets. A basket of $3$ apples and $1$ pear costs $10$, and the dealer takes it back for $9$. A basket of $1$ apple and $2$ pears costs $9.50$, and the dealer takes it back for $8$. You want to put a price on every apple and every pear so that nobody can earn money by going back and forth between you and the dealer. An apple costs $2$ with you. What may a pear cost?
   - *Afterwards the reader can* find the interval of possible values for one new vector, and say who earns if one leaves it
   - *Afterwards the reader can* prove the step by one direction from the inequality for sums alone
   - *Afterwards the reader can* say what Zorn's lemma adds, and what it does not tell
   - *Afterwards the reader can* decide in an example whether an extension is unique
   - *Needs* [Do measurements see all of a vector?](#operators): Honest measurements, and the theorem of Hahn and Banach as it was quoted there.
   - *Helped by* [In how many forms does choice appear?](logic.md#choice): Zorn's lemma, and how one uses it.
   - *Leads to* [How does one prove that nothing better exists?](#banach): If the measurement is told to be $0$ on a subspace, how much can it show at a point outside?
   - *Leads to* [What certifies that there is none?](linear.md#inequalities): For finitely many goods and baskets the two bounds are the two sides of the duality of linear programming.
   - *For the writer:* The page on what measurements see has done one step for a norm and quoted the rest. Do not repeat it. New here are the bound that is not symmetric, the whole interval, and the proof to the end. The wrong turn is that the price of the pear is fixed by the two baskets. Let the reader set a price outside the interval and lose money.
2. **How does one prove that nothing better exists?** **Exists:** `dev.ana.duality.distance.cart-in-one-second`. 1 atoms.
   - *Answer:* With one measurement. It is blind to everything that one may use freely, it never shows more than there is, and so what it shows at the target is a lower bound. The theorem says that the best lower bound of this kind is always reached, and that it is the distance.
   - *Opening:* A cart stands still. In one second it has to be one metre further on, and stand still again. How strong must the motor be, at least, if the cart weighs one kilogram and there is no friction? With $4$ newton it works: half a second forwards at full strength, half a second backwards. Can a cleverer driver do it with $3.9$?
   - *Afterwards the reader can* prove a lower bound by a measurement that is blind to a subspace
   - *Afterwards the reader can* compute the distance of a vector from a subspace on both sides
   - *Afterwards the reader can* decide whether a subspace is dense by asking for its blind measurements
   - *Needs* [What may a new measurement show?](#banach): Extend a measurement from a subspace.
   - *Needs* [What is the length of a vector if a subspace counts as zero?](#operators): The distance from a subspace as the length of a class.
   - *Leads to* [Why is uniform convergence the right notion?](#function-limits): The best polynomial of a given degree is proved to be best by such a measurement. It looks at finitely many places.
   - *Leads to* [Can every bounded sequence have a limit?](#banach): A subspace that stays away from the sequence of ones.
   - *For the writer:* The wrong turn is that a smooth ride needs less force than a hard one. For the shadow of a vector the reader knows a perpendicular; here the blind measurement takes its place, without any angle. Density by blind measurements is the second half; the moments of a continuous function are a good case.
3. **Can every bounded sequence have a limit?** **Exists:** `dev.ana.duality.banach-limit.never-settles`. 3 atoms.
   - *Answer:* Yes, if one gives up two wishes. The limit of a product is no longer the product of the limits, and for some sequences the value is a matter of choice. What cannot be chosen is told by long averages: the possible values fill the interval between the smallest and the largest average over long stretches, wherever they begin.
   - *Opening:* A lamp is off, on, off, on, and so on for ever. One is tempted to say that in the end it is half on. Suppose that you must give a number to every sequence of zeros and ones, and to every other bounded sequence, and that you promise to be fair: convergent sequences get their limit, sums get sums, and whoever begins to watch one second later gets the same number. Is this possible? And what do you say of a lamp that is off for $1$ second, on for $2$, off for $4$, on for $8$, and so on?
   - *Afterwards the reader can* derive the value of a periodic sequence from the rules alone
   - *Afterwards the reader can* find the interval of all possible values from averages over long stretches
   - *Afterwards the reader can* say why no such limit respects products
   - *Afterwards the reader can* give a measurement of bounded sequences that is no sum with fixed weights
   - *Needs* [What may a new measurement show?](#banach): The interval of values under a sublinear bound.
   - *Leads to* [How does one get compactness back?](#banach): The measurements of the bounded sequences are far more than the summable sequences. Those of the null sequences are exactly these.
   - *Leads to* [Can one draw a whole number, all with the same chance?](probability.md#chance-means): The value of a sequence of zeros and ones is a chance for whole numbers that shifts do not change. It adds up only for finitely many events.
   - *Leads to* [How far can a divergent series be summed?](#series): There one asks for one rule that computes. Here one asks for all rules at once.
   - *For the writer:* Do not prove the existence by a fixed point. The bound by long averages gives existence and all values in one stroke. The wrong turn is that the lamp with the growing blocks also gets one half.
4. **Is there always a wall between two convex sets?** **Exists:** `dev.ana.duality.separation.last-entry`. 1 atoms.
   - *Answer:* Not in infinitely many dimensions. There are convex sets that do not contain $0$ and yet lie on both sides of every wall through $0$. But if one of the two sets has some room, that is, if it is open, a wall exists. The proof asks how much a convex set must be blown up to reach a point, and this number is a sublinear bound to which the theorem of Hahn and Banach applies.
   - *Opening:* Take all lists of numbers that end with zeros for ever, and look at the last entry that is not $0$. Call a list *good* if this entry is positive. A sum of two good lists is good, and so is every point between them. The list of zeros is not good. In the plane one could now draw a line through $0$ with all good points on one side. Here you choose weights $f_1,f_2,f_3,\dots$ and hope that $f_1x_1+f_2x_2+\cdots$ is never negative for a good list. Which weights do you choose?
   - *Afterwards the reader can* compute the number by which a convex set must be blown up to reach a point
   - *Afterwards the reader can* prove that an open convex set can be separated from a point outside
   - *Afterwards the reader can* give convex sets without a wall between them, and say what they lack
   - *Needs* [What may a new measurement show?](#banach): Extension under a bound that is not symmetric.
   - *Needs* [How can one show that there is no common point?](geometry.md#helly): Walls between convex sets of finite dimension.
   - *Leads to* [What do ever finer stripes tend to?](#banach): A closed convex set is the set of the points that no measurement can tell from it.
   - *Leads to* [Must a convex set have corners?](#banach): The wall that touches a compact set finds a corner of it.
   - *For the writer:* Let the reader choose weights and let the machine find a good list on the wrong side, until only zeros are left. Locally convex spaces are named in the margin. On the page the space is normed.
5. **What do ever finer stripes tend to?** **Exists:** `dev.ana.duality.mazur.fine-stripes`. 4 atoms.
   - *Answer:* To grey, for everybody who measures with a fixed instrument, although at every moment the picture is black and white and as far from grey as at the beginning. This is weak convergence: every single measurement converges. Length can be lost in the limit and never gained. And averages of members of the sequence come near to the limit in the full sense.
   - *Opening:* A wall is painted with black and white stripes of the same width. Then the painter halves the width of the stripes, and halves it again, and so on. From the other side of the street the wall soon looks grey. Yet no point of it ever is grey. In which sense does the painter come nearer to a grey wall?
   - *Afterwards the reader can* decide whether a sequence converges weakly, and find its limit
   - *Afterwards the reader can* show that a weak limit is not longer than the members of the sequence, and say what is lost
   - *Afterwards the reader can* make a sequence that converges in the full sense by averages
   - *Needs* [Do measurements see all of a vector?](#operators): The measurements see everything.
   - *Needs* [What does compactness mean for a distance?](topology.md#compact): In infinitely many dimensions a closed ball is not compact.
   - *Needs* [Is there always a wall between two convex sets?](#banach): A closed convex set and a point outside have a wall between them.
   - *Needs* [If each point has its own bound, is there a common one?](topology.md#baire): A bound for each point gives one bound for a ball.
   - *Leads to* [How does one get compactness back?](#banach): Does every bounded sequence have a part that converges in this sense?
   - *Leads to* [Which operators are almost finite?](#compact-operators): Operators that turn weak limits into limits.
   - *Leads to* [What does the partial sum see?](#fourier-converge): The coefficients of a function tend to $0$. This says that the waves converge weakly to $0$.
   - *For the writer:* The wrong turn is that weak convergence to grey means that the values come nearer to grey. Squares show the opposite: the mean of the square stays. Schur's theorem is the surprise at the end: for summable sequences, one cannot hide.
6. **How does one get compactness back?** **Exists:** `dev.ana.duality.alaoglu.one-question-at-a-time`. 1 atoms.
   - *Answer:* By asking one question at a time. A bounded sequence of measurements has a part that converges at one vector, a part of this part that converges at a second one, and the diagonal of the parts converges at all vectors of a dense list, and so everywhere. Without a dense list this choice of a sequence can fail, and the ball is compact all the same.
   - *Opening:* Take the function that is $n$ on the interval from $0$ to $\frac1n$ and $0$ elsewhere, and use it to measure continuous functions $h$: multiply and integrate. The result is the mean of $h$ over a short interval at the beginning. For growing $n$ it tends to $h(0)$. But the functions themselves tend to nothing at all: they become higher and narrower without end. What do they tend to, and is there always something?
   - *Afterwards the reader can* carry out the choice of a diagonal sequence
   - *Afterwards the reader can* say on which sets of vectors it is enough to have convergence
   - *Afterwards the reader can* tell compactness from the existence of convergent subsequences
   - *Afterwards the reader can* find the limit of a sequence of densities as a measurement
   - *Needs* [What do ever finer stripes tend to?](#banach): Convergence for each measurement.
   - *Needs* [What does it cost that every product of compact spaces is compact?](topology.md#compact): A product of compact spaces is compact.
   - *Leads to* [When does a best one exist?](#banach): In which spaces has the ball itself this property?
   - *Leads to* [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces): There common bounds for the values and for the changes give a part that converges uniformly. Here nothing is asked but a bound, and the limit is weaker.
   - *For the writer:* The two convergences of measurements, at all vectors and for all measurements of measurements, must be kept apart. The refuted claim does it. On bounded sequences of numbers the coordinates $x\mapsto x_n$ have no convergent part at all.
7. **When does a best one exist?** **Exists:** `dev.ana.duality.reflexive.never-quite-one`. 2 atoms.
   - *Answer:* Always, if the space is reflexive, that is, if its measurements have no other measurements than the vectors. Then the ball is compact in the weak sense, and sets of almost best points, one inside the other, have a point in common. This is so for the sequences with a finite sum of $p$-th powers for $1<p<\infty$. It is not so for the continuous functions, the null sequences and the summable sequences.
   - *Opening:* A continuous function $h$ on the interval from $0$ to $1$ takes only values between $-1$ and $1$. You get the area under $h$ over the left half, and you pay the area over the right half. How much can you earn? Nearly $1$: let $h$ be $1$ on the left, $-1$ on the right, and fall steeply in the middle. Steeper is better. Exactly $1$ nobody can earn. If we want a best function, what do we have to change: the task, or the space?
   - *Afterwards the reader can* prove the existence of a nearest point in a closed convex set of a reflexive space
   - *Afterwards the reader can* give a measurement without a largest value, and a closed convex set without a shortest vector
   - *Afterwards the reader can* decide for the standard sequence spaces whether they are reflexive
   - *Needs* [How does one get compactness back?](#banach): The ball of a dual space is compact in the weaker sense.
   - *Needs* [Can every bounded sequence have a limit?](#banach): The measurements of the null sequences and of the summable sequences.
   - *Helped by* [What remains of all this when the dimension is infinite?](linear.md#spectral): In a Hilbert space the nearest point was found by the parallelogram.
   - *Leads to* [Is there a best one at all?](#best-function): The same plan for integrals of a function and its derivative.
   - *For the writer:* The null sequences without a largest value have been met on the page on what measurements see. So begin with continuous functions. State the four steps of the direct method once, clearly, and let the reader find which step fails.
8. **Does every solvable equation have a small solution?** **Exists:** `dev.ana.measure.open-mapping.half-and-half-again`. 3 atoms.
   - *Answer:* Between complete spaces, yes. If a continuous linear map reaches every right side, it reaches each with a cause whose size is at most a constant times the size of the right side. First one shows by Baire's theorem that this is so up to an error of one half. Then one solves for the error, and for the error of the error.
   - *Opening:* You have a machine that can only divide by $4$. With it you want to divide by $3$. Take a quarter of $1$. Three times this is $\frac34$, so $\frac14$ is missing. Take a quarter of what is missing, and so on: $\frac14+\frac1{16}+\frac1{64}+\cdots=\frac13$. A rough answer was enough, because it could be asked again. How rough may an answer be?
   - *Afterwards the reader can* turn approximate solutions with a bounded size into exact ones
   - *Afterwards the reader can* say where the completeness of each of the two spaces is used, and what fails without it
   - *Afterwards the reader can* compare two complete norms
   - *Afterwards the reader can* prove that something cannot always be solved because the price is not bounded
   - *Needs* [If each point has its own bound, is there a common one?](topology.md#baire): If countably many closed sets fill a complete space, one of them contains a ball.
   - *Needs* [When does repeating a step lead to a solution?](#contraction): Repeat a step that halves the error.
   - *Leads to* [When does continuity come for nothing?](#banach): The same theorem read for the graph of a map.
   - *Leads to* [What can go wrong?](#fourier-converge): The partial sums of a Fourier series are not bounded, and so some coefficients belong to no function.
   - *For the writer:* Give Baire's part and the halving part separately. The halving is the one that is used again and again. The wrong turn is that surjective means nothing about sizes.
9. **When does continuity come for nothing?** **Exists:** `dev.ana.measure.closed-graph.infinite-table`. 2 atoms.
   - *Answer:* If both spaces are complete, it is enough to exclude one kind of accident: that $x_n$ tends to $x$, and $Tx_n$ tends to something else than $Tx$. So one may assume that the images converge, which is usually the hard part. A linear map between complete spaces that is given by a reasonable formula on the whole space is therefore continuous.
   - *Opening:* An endless table of numbers $a_{ij}$ turns an endless list $x$ into a list $y$ with $y_i=a_{i1}x_1+a_{i2}x_2+\cdots$. Suppose that for every list $x$ with a finite sum of squares all these series converge, and that the squares of the results have a finite sum again. Nobody has promised a bound. Could it be that lists of length $1$ are turned into lists of length $10$, of length $100$, of any length?
   - *Afterwards the reader can* prove that a map is continuous by comparing two limits
   - *Afterwards the reader can* show that a symmetric operator that is not bounded cannot be defined everywhere
   - *Afterwards the reader can* name what is missing in examples of linear maps that are not continuous
   - *Needs* [Does every solvable equation have a small solution?](#banach): The inverse of a continuous bijection between complete spaces is continuous.
   - *Needs* [When is a linear map continuous?](#operators): Linear maps that are not continuous.
   - *Leads to* [What is a self-adjoint operator when it is not bounded?](#spectral-ana): Position and momentum are symmetric and not bounded. So they are defined only on a part of the space, and the choice of this part matters.
   - *For the writer:* Three things can be said about a sequence: $x_n\to x$, $Tx_n\to y$, $y=Tx$. Continuity gets the last two from the first, the theorem only asks for the third from the first two. Make this visible.
10. **Must a convex set have corners?** **Exists:** `dev.ana.duality.krein-milman.ball-without-corners`. 2 atoms.
   - *Answer:* A compact one must, and its corners know it completely: every point is a limit of averages of corners. The ball of a space need not be compact, and then it can be without corners. So counting corners shows that some spaces are not the dual space of any space.
   - *Opening:* A square has four corners, a disc has a whole circle of them: points that are not the middle of two other points of the set. Now take all endless lists that tend to $0$ and have no entry larger than $1$ in size. This is a ball. Look for a corner. The list $(1,1,1,0,0,\dots)$ is the middle of $(1,1,1,1,0,\dots)$ and $(1,1,1,-1,0,\dots)$. Try another one.
   - *Afterwards the reader can* find the corners of the balls of the standard spaces
   - *Afterwards the reader can* prove that a compact convex set has a corner, by faces of faces
   - *Afterwards the reader can* conclude from missing corners that a space is not a dual space
   - *Needs* [Is there always a wall between two convex sets?](#banach): A wall between a compact and a closed convex set.
   - *Needs* [How does one get compactness back?](#banach): The ball of a dual space is compact in the weaker sense.
   - *Needs* [Which points of a convex set do the walls find?](geometry.md#helly): Corners of compact convex sets of finite dimension.
   - *Leads to* [What does positivity do?](#operator-algebras): States are limits of averages of pure states, which are the corners of the set of states.
   - *Leads to* [When do almost all starts give the same average?](dynamics.md#ergodic): The probability measures that a continuous map of a compact space preserves form a compact convex set, and its corners are the ergodic ones.
   - *For the writer:* The page on corners in finite dimension proves the finite case by walls. Here the new points are the choice of a smallest face, the closure, and balls without corners. Averages of evaluations at points are the measures.

<a id="compact-operators"></a>

### Which operators on a Hilbert space have enough eigenvectors?

1. **Which operators are almost finite?** 4 atoms.
   - *Needs, traced:* [May one integrate in either order?](#limit-integral) · [What fills the gaps between functions?](#limit-integral) · [In how many ways can one say that the line has no gaps?](#line-gaps) · [What does the procedure of Gram and Schmidt give?](linear.md#nearest) · [What remains of all this when the dimension is infinite?](linear.md#spectral)
2. **What can be known about an operator by counting solutions?** 5 atoms.
   - *Needs, traced:* [Which operators are almost finite?](#compact-operators) · [What does an invertible derivative give?](#implicit) · [What remains of all this when the dimension is infinite?](linear.md#spectral)
3. **What does the index count?** *(tangent)* 6 atoms.
   - *Needs, traced:* [What can be known about an operator by counting solutions?](#compact-operators) · [Which operators are almost finite?](#compact-operators)

<a id="spectral-ana"></a>

### What replaces eigenvectors when there are none?

1. **Why is a spectrum never empty?** 4 atoms.
   - *Needs, traced:* [What can go wrong?](#fourier-converge) · [How much of such a function decides all of it?](#holomorphic) · [What does a circle know about its inside?](#holomorphic) · [What does an invertible derivative give?](#implicit) · [What if points come closer and closer, and there is nothing where they should meet?](#nearness)
2. **What is a function of an operator?** 3 atoms.
   - *Needs, traced:* [What does it cost that every product of compact spaces is compact?](topology.md#compact) · [Can polynomials imitate every function?](#function-limits) · [Why is a spectrum never empty?](#spectral-ana)
3. **What is a self-adjoint operator when it is not bounded?** 6 atoms.
4. **What does the spectral theorem say for all of them?** 3 atoms.
   - *Needs, traced:* [Which operators are almost finite?](#compact-operators) · [Why do unitary motions come from self-adjoint operators?](#evolution) · [Can a function hide from all waves?](#fourier-series) · [What fills the gaps between functions?](#limit-integral) · [What is a self-adjoint operator when it is not bounded?](#spectral-ana) · [What remains of all this when the dimension is infinite?](linear.md#spectral)
5. **In which fields can one measure size, take limits and solve all equations?** *(bridge)* 7 atoms.
   - Joins: [What does it mean to be near?](#nearness) · [When does an equation of degree two have a rational solution?](numbers.md#hasse) · [What does it cost to give a polynomial a root?](fields.md#adjoin)

<a id="operator-algebras"></a>

### When does an algebra of operators come from a space?

1. **When does an algebra come from functions?** 6 atoms.
   - *Needs, traced:* [Can polynomials imitate every function?](#function-limits) · [Why is a spectrum never empty?](#spectral-ana)
2. **What does positivity do?** 5 atoms.
   - *Needs, traced:* [When does an algebra come from functions?](#operator-algebras) · [What is a function of an operator?](#spectral-ana)
3. **What does one isometry generate?** 3 atoms.
   - *Needs, traced:* [Which operators are almost finite?](#compact-operators) · [Can a function hide from all waves?](#fourier-series) · [When does an algebra come from functions?](#operator-algebras) · [What is a function of an operator?](#spectral-ana) · [What remains of all this when the dimension is infinite?](linear.md#spectral)
4. **What do commutants see?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What does positivity do?](#operator-algebras) · [When does an algebra come from functions?](#operator-algebras) · [What remains of all this when the dimension is infinite?](linear.md#spectral)

## The equations

The delta: differential equations and best functions.

<a id="first-equations"></a>

### How does one read the future from a rule for the rate?

Often without a formula. If the rate depends on the state alone, one asks *when* a place is reached, and not where the thing is at a given time, and as long as the rate is not 0 the answer is an area. If the rate is a fixed positive multiple of the gap to surroundings that change, the state is an average of its beginning and of the past, in which recent times count more. And near a lowest point of a smooth energy with a positive second derivative the pull is nearly in proportion to the distance, so small swings of very different things are nearly alike. In each case one finds more than one motion. One finds what the beginning decides, and what is forgotten.

*What belongs here.* A reading belongs if one number, or a number and its rate, change by a rule, and if one can say what happens with first-year calculus. Systems with many numbers stand in *How is a linear law of change solved?* When a rule has exactly one future is settled in *Repeating a step*. Heat and waves have a rule for each point of a line and stand in *How does heat forget, and how does a wave remember?*

1. **What happens if the rate depends on the state alone?** **Exists:** `dev.ana.rates.travel-time.the-last-friday`. 2 atoms.
   - *Answer:* If the rate is not too steep a function of the state, there is no turning back on a line: the state rests, or it moves in one direction as long as the motion lasts. Where the rate is continuous and not 0, the time from one place to another is the integral of 1/f. If a motion heads for infinity, upwards or downwards, and this integral is finite in that direction, the future ends on a date.
   - *Opening:* In 1960 three researchers at the University of Illinois published in *Science* a day on which the number of people on Earth would approach infinity, if it went on growing as before: Friday, 13 November 2026. The day has passed, and we are finitely many. How can a law of growth have a last day at all?
   - *Afterwards the reader can* find the time between two states as an area, and tell whether it is finite
   - *Afterwards the reader can* read the direction of a motion from the signs of its rate, and ask the area how long it lasts
   - *Afterwards the reader can* tell exponential growth from growth that ends on a date, by looking at the reciprocal
   - *Afterwards the reader can* test such a law with data, and say where it stopped
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): An area with a moving end has the height as its slope.
   - *Needs* [What does the sign of a slope say?](#derivative-first): A slope of one sign means one direction.
   - *Helped by* [When does a law of change fix the future?](#contraction): Why a rule has only one future, and when it has more.
   - *Leads to* [How much of the past does a thing remember?](#first-equations): The rate may also depend on the time.
   - *Leads to* [How does a body know that it must turn back?](physics.md#law-of-force): The energy turns a law of force into a rule for the rate.
   - *Leads to* [How does a differential equation show at a resting point whether the motion dies out?](dynamics.md#fixed): Places of rest in more than one dimension.
   - *For the writer:* Data - von Foerster, Mora and Amiot, Science 132 (1960), 1291 to 1295, only reported from its title; population from Our World in Data. In that series the product of the population and the time that is left was between about 190 and 230 billion years from 1700 to 1990. We know no reason for it, and the page must give none. The quadratic law is our example. We have not read the paper and must not say what its formula is. The bucket of the witness is the one of the reading "one future", so point there and do not open with it.
2. **How much of the past does a thing remember?** 2 atoms.
   - *Answer:* If a thing is pulled towards its surroundings in proportion to the gap, its state is an average of its beginning and of what the surroundings have been since. The weight of the beginning, and of each past time, halves in equal times. If the surroundings go up and down in one wave, then after the beginning is forgotten the state follows a slow wave closely, and a quick one with little height and late, but always by less than a quarter of a period. Slow and quick are meant in comparison with the rate.
   - *Opening:* Go down into an old cellar in July, and it is cold. Go down in October, and it is warmer than in July, though outside the summer is long over. When is the cellar warmest, and what does it know of the hottest day of the year?
   - *Afterwards the reader can* solve a linear equation of first order by turning one side into one slope
   - *Afterwards the reader can* read the solution as an average with weights, and bound it without calculating it
   - *Afterwards the reader can* find the lag and the loss of height of a wave with one angle
   - *Afterwards the reader can* estimate the rate from a lag, or from a half-life
   - *Needs* [What happens if the rate depends on the state alone?](#first-equations): The case in which the surroundings do not change.
   - *Leads to* [How is a linear law of change solved?](linear.md#exponential): The same with many numbers and a matrix.
   - *Leads to* [How does a system answer a sudden push?](#to-algebra): The weights are the answer to one sudden push.
   - *Leads to* [How does heat spread?](#heat-wave): The ground above a cellar is not one number. There every depth has its own lag.
   - *For the writer:* Experiment - a thermometer in a glass of water that is carried from a warm room to a cold one, and the times at which the gap has halved. A real cellar lies under soil, in which heat spreads, and then the lag can be more than a quarter of a year. Say so on the page. The problem on doses (x.ana.rates.doses) belongs here, and no advice on medicines may be read from them.
3. **Why does nearly everything swing in the same way?** **Exists:** `dev.ana.rates.swing.the-shadow-of-a-wheel`. 2 atoms.
   - *Answer:* Near a lowest point of a smooth energy with a positive second derivative the pull is nearly in proportion to the distance. If it is exactly so, the motion is the shadow of a point that goes round on a circle, the period does not depend on the width, and the number 2π comes from the circle. The true period approaches this one when the swings get smaller and smaller.
   - *Opening:* A car on its springs, a ship, a wine glass, keys on a thread. Push any of them a little, and it goes to and fro. As long as the swings are small, twice the push makes them about twice as wide, but hardly slower. What do they have in common? And where does the 2π in the time of a swing come from, although nothing goes round?
   - *Afterwards the reader can* see a swing as the shadow of a rotation, and read width and beginning as an arrow
   - *Afterwards the reader can* prove with a sum of squares that place and velocity fix the motion
   - *Afterwards the reader can* find the period of small swings from a second derivative
   - *Afterwards the reader can* say what is not covered - wide swings, and lowest points with second derivative 0
   - *Needs* [What can be known of a swing without calculating it?](physics.md#before-forces): There the 2π was left open.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): A function with slope 0 is constant.
   - *Helped by* [When does a law of change fix the future?](#contraction): Place and velocity fix the future of such a motion.
   - *Leads to* [How can a breath move a hammer?](#first-equations): What happens if somebody goes on pushing.
   - *Leads to* [How do coupled things oscillate?](physics.md#conserved): Several swings at once.
   - *Leads to* [Which tones does an uneven string have?](#two-ends): Comparing the zeros of two equations is Sturm's idea.
   - *For the writer:* Experiment - a spoon or a ruler with a coin at the edge of a table, or keys on an elastic band, whose period one predicts from how far the band is stretched at rest. The rubber band is not exactly linear, which must be said. Problems x.ana.rates.taps and x.phys.force.tunnel.
4. **How can a breath move a hammer?** 2 atoms.
   - *Answer:* Because small pushes add up if they come in the rhythm of the thing itself. Take a thing that is pulled back in proportion to the distance and at first hangs at rest, and a push that goes up and down in one cosine wave. Without friction the width grows in proportion to the time if the wave has the rhythm of the thing, and stays bounded if it has another. With friction in proportion to the speed the beginning is forgotten, and what remains is a swing in the rhythm of the push, and near the rhythm of the thing its width shows how little friction there is.
   - *Opening:* Hang a heavy hammer on a string and blow at it. It hardly moves. Go on blowing, always when it swings away from you, and it swings further and further. You have not blown harder. How far can you bring it in a minute, only by choosing the moments?
   - *Afterwards the reader can* add taps as arrows, and find when they cancel
   - *Afterwards the reader can* solve the pushed swing in its own rhythm and in another
   - *Afterwards the reader can* use one complex number for the width and the delay of an answer
   - *Afterwards the reader can* find the friction from the width of the swing that remains, if the strength of the push for each unit of mass, its rhythm and the rhythm of the thing are known
   - *Needs* [Why does nearly everything swing in the same way?](#first-equations): The motion that is pushed.
   - *Needs* [How much of the past does a thing remember?](#first-equations): Friction makes a thing forget its beginning.
   - *Leads to* [What happens if each wave fades at its own rate?](#fourier-series): If a push is a sum of finitely many waves, one adds the answers to each. For infinitely many one has to show that the sum converges.
   - *Leads to* [How does a system answer a sudden push?](#to-algebra): The answer to one tap knows the answer to everything.
   - *For the writer:* Galileo speaks in the *Two New Sciences* of setting a heavy pendulum in motion by breath. Read the passage before it is quoted. Do not tell the collapse of the bridge at Tacoma as an example of resonance - the usual story is disputed by engineers. The experiment has not been done by us, so the page promises no width. A resonance has a peak only if the friction is small enough, so do not speak of the width of a peak without saying so. All this is for friction in proportion to the speed: dry friction can hold a thing in many places. Problem x.ana.rates.taps.

<a id="flux"></a>

### What does the edge know about the inside?

A sum over the edge, with its direction, counts something inside. On a line this is the theorem on slope and area. The work round a loop counts the curl of the field in the region inside, and what flows out through a closed surface counts the divergence in the space inside. The field must be smooth in all of the inside. So a field that looks the same from all sides can be found by counting what passes through a sphere. In a model of the Earth made of even shells, the Earth pulls everything outside as if all of it sat at its centre.

*What belongs here.* A reading belongs if it calculates something about a region from its border, or a border from its region, with arrows in the plane and in space. Forms on manifolds and what they detect stand in *What can integrals of differential forms detect?* Functions of a complex number stand in the inquiry on residues.

1. **When does the work depend on the way?** 2 atoms.
   - *Answer:* For a continuous field on an open region in one piece it does not if the arrows are the slope of a hill, and only then. Then every closed walk brings the work 0, and one can build the hill by walking. To look at each small piece is not enough: round a hole the pieces can all be right and the whole wrong.
   - *Opening:* Cycle round a lake and come back to your door. The road has gone up exactly as much as it has gone down. The wind owes you no such balance: with bad luck you have it in your face all the way round. What is the difference between the slope and the wind?
   - *Afterwards the reader can* calculate the work of a field along a path
   - *Afterwards the reader can* build the hill of a field, or show that there is none
   - *Afterwards the reader can* tell a condition on small pieces from a condition on closed ways
   - *Needs* [How does a body know that it must turn back?](physics.md#law-of-force): On a line every continuous force has a hill. There the force points downhill. Here the arrows are the slope itself and point uphill, so this hill is minus the energy.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The slope adds up to the change.
   - *Leads to* [What does a walk round a field know about its inside?](#flux): How much is missing on a closed way.
   - *Leads to* [What can integrals of differential forms detect?](topology.md#cohomology): What the holes of a region do to this question.
   - *For the writer:* Begin the definition of the integral along a path here. It is in no other reading.
2. **What does a walk round a field know about its inside?** 1 atoms.
   - *Answer:* Its area, for one thing. Walk once round a border that does not cross itself, with the inside on your left. If a field is smooth on the border and in all of the inside, the work is the sum of all the small circulations inside, because along every inner line two neighbours cancel. For a field whose curl is 1 everywhere this sum is the area. A planimeter uses this and measures an area by running along its border.
   - *Opening:* There is an instrument with two arms and a small wheel. You lead a pin once round a lake on a map, and the wheel shows the area of the lake. The pin has never been inside. How does the wheel know?
   - *Afterwards the reader can* calculate an area from its border, with a field of curl 1 such as (0, x)
   - *Afterwards the reader can* prove Green's theorem for a rectangle and pass to other regions
   - *Afterwards the reader can* explain a planimeter, and say where it may stand
   - *Needs* [When does the work depend on the way?](#flux): Work along a path.
   - *Leads to* [Why does the Earth pull as if it were a point?](#flux): The same one dimension higher.
   - *Leads to* [What can integrals of differential forms detect?](topology.md#cohomology): One theorem for all dimensions.
   - *Missing, statement:* Green's theorem for a region bounded by one simple closed curve of finitely many smooth pieces, run through with the inside on the left, and a field that is smooth near the region. The library proves it for a disc. The page needs rectangles, and the planimeter needs the border of a lake.
   - *Missing, example:* The polar planimeter measures the area of a region if its pole lies outside, the whole border is within reach and its two arms are never in one line. The opening promises it, and the page has to prove it. The travel of the wheel counts with its sign and a fixed factor.
   - *For the writer:* The reader can build a crude planimeter, the hatchet planimeter of Prytz, from a bent wire. It measures only approximately, so say how well. The field of the hole in the reading before has curl 0 wherever it is defined and still work round the circle, so the condition on the inside must be said with the theorem.
3. **Why does the Earth pull as if it were a point?** 2 atoms.
   - *Answer:* Because the pull that passes through a sphere depends only on the mass inside, and because all directions are alike, if the Earth is made of even shells round one centre. At each distance from the centre only the mass that is nearer to it counts, as if it sat at the centre. Outside that is the whole mass. In the empty inside of an even hollow ball there is no pull at all, and in a mine only the ball below counts.
   - *Opening:* An apple that comes loose high up in a tall tree falls about 4.9 metres in the first second, if the air hardly matters. The nearest stone of the Earth is some ten metres away from it, and the farthest nearly thirteen thousand kilometres. Newton calculated with the distance to the centre alone, about 6371 kilometres. By what right?
   - *Afterwards the reader can* find a field that looks the same from all sides by counting its flux
   - *Afterwards the reader can* calculate the pull in a mine, in a hollow ball and outside of a star
   - *Afterwards the reader can* tell what is proved from the symmetry and what is assumed
   - *Needs* [What does a walk round a field know about its inside?](#flux): Neighbours cancel, and the edge is left.
   - *Leads to* [How do four laws about edges give a wave?](#flux): The same counting for charges.
   - *Leads to* [What does the boundary know about the inside?](#heat-wave): A function without sources, a harmonic one, on a bounded region and continuous up to the edge is decided by its values on the edge.
   - *Leads to* [Why do planets move on ellipses?](physics.md#conserved): There the Sun is a point.
   - *For the writer:* Assumed are the law div g = -4πGρ and the symmetry. Counting alone does not find the field: a constant field can be added, and the symmetry excludes it. The atom has sources that push outwards, so gravity is -G times its field. On the way down the pull grows where the density is less than two thirds of the mean density of all that lies deeper. That the Earth is denser inside is not enough. For the real Earth cite a measured profile of its density. Newton's own theorem is in the *Principia*, book I, propositions 70 and 71. Read them before quoting. Problems x.ana.forms.point-charge and x.phys.force.tunnel.
4. **How do four laws about edges give a wave?** 1 atoms.
   - *Answer:* Each of Maxwell's laws says what a surface or a loop counts. In a region without charges and without currents the curl of each of the two fields gives the rate of change of the other, and each component obeys the equation of a wave. The speed in it is fixed by two numbers that are measured on a table with charges and currents, and it is the speed of light.
   - *Opening:* In 1862 one could measure the force between charges and the force between wires with a current. Two numbers, found with things that do not shine. Maxwell calculated a speed from them, and it was the speed of light. How can two numbers from a table know anything about light?
   - *Afterwards the reader can* read each of the four laws as a statement about an edge
   - *Afterwards the reader can* derive the equation of a wave where there are neither charges nor currents
   - *Afterwards the reader can* explain why a change of the electric field had to be added to one of the laws
   - *Needs* [Why does the Earth pull as if it were a point?](#flux): The flux through a closed surface.
   - *Needs* [What does a walk round a field know about its inside?](#flux): The work round a loop.
   - *Leads to* [Why do velocities not add?](physics.md#relativity): These equations have one speed in them, and no observer to whom it belongs.
   - *Leads to* [What does parallel transport measure?](physics.md#gauge): The same field as a curvature.
   - *Missing, statement:* Where the density of charge and the density of current are both 0, each component of a twice continuously differentiable solution of Maxwell's equations satisfies the wave equation with the speed c, where c² = 1/(ε₀μ₀). The library holds Maxwell's equations as forms with all constants 1, without the wave.
   - *Missing, statement:* For smooth fields the four differential laws are equivalent to four integral laws, for closed surfaces that bound a space and for fixed surfaces with a direction and the loops around them, with the direction that belongs to it. The page reads the laws as statements about edges, and the library has only the differential form.
   - *For the writer:* The laws themselves are measured and not proved. Without charges but with a current the fields need not be a wave, so name both conditions. If a loop moves, as a growing circle in a constant magnetic field, the law for it needs a further term. So keep the surfaces fixed. The date and the numbers are from memory and must be read in Maxwell's *On Physical Lines of Force* before the page is written.

<a id="heat-wave"></a>

### How does heat forget, and how does a wave remember?

1. **What does the boundary know about the inside?** 6 atoms.
2. **How does heat spread?** 3 atoms.
   - *Needs, traced:* [Does such a motion exist?](probability.md#brownian) · [Can a function hide from all waves?](#fourier-series) · [Why is uniform convergence the right notion?](#function-limits) · [What are the three theorems?](#limit-integral) · [Which areas can be calculated?](#riemann-integral)
3. **How does a string sound?** 3 atoms.
   - *Needs, traced:* [Can a function hide from all waves?](#fourier-series) · [Why are area and slope inverse to each other?](#riemann-integral)
4. **When does a smooth solution stop being smooth?** 6 atoms.
   - *Needs, traced:* [May one integrate in either order?](#limit-integral)
5. **What does a charge want?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What does the boundary know about the inside?](#heat-wave)

<a id="distributions"></a>

### What can it mean to solve an equation without differentiating?

1. **What is a distribution?** 5 atoms.
2. **What does one point source solve?** 3 atoms.
   - *Needs, traced:* [How does a bent map move volume?](#averages) · [What is a distribution?](#distributions) · [Why does the Earth pull as if it were a point?](#flux) · [What does the boundary know about the inside?](#heat-wave) · [What are the three theorems?](#limit-integral)
3. **What is a weak derivative worth?** 4 atoms.
   - *Needs, traced:* [What is a distribution?](#distributions) · [How is a product of sums bounded?](#inequalities-ana) · [Why the ball?](geometry.md#isoperimetric)
4. **When does a weak solution exist?** 3 atoms.
   - *Needs, traced:* [When has one measure a density for another?](#averages) · [Which operators are almost finite?](#compact-operators) · [When does repeating a step lead to a solution?](#contraction) · [What is a distribution?](#distributions) · [What is a weak derivative worth?](#distributions) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces)
5. **Why are some solutions smoother than anyone asked?** 4 atoms.
   - *Needs, traced:* [How does a bent map move volume?](#averages) · [What do small averages say?](#averages) · [What is a distribution?](#distributions) · [Why is uniform convergence the right notion?](#function-limits) · [What does the boundary know about the inside?](#heat-wave)

<a id="evolution"></a>

### When does an operator generate a motion?

1. **What is the exponential of an unbounded operator?** 4 atoms.
   - *Needs, traced:* [Why are area and slope inverse to each other?](#riemann-integral)
2. **What do these motions do in the long run?** 4 atoms.
   - *Needs, traced:* [When has one measure a density for another?](#averages) · [Does such a motion exist?](probability.md#brownian) · [What is the exponential of an unbounded operator?](#evolution) · [What remains of all this when the dimension is infinite?](linear.md#spectral)
3. **Why do unitary motions come from self-adjoint operators?** 1 atoms.
   - *Needs, traced:* [What is the exponential of an unbounded operator?](#evolution)

<a id="best-function"></a>

### When is there a best function?

1. **What equation must a best function satisfy?** 5 atoms.
   - *Needs, traced:* [Which areas can be calculated?](#riemann-integral)
2. **Is there a best one at all?** 3 atoms.
   - *Needs, traced:* [When is a function the integral of its derivative?](#averages) · [What do ever finer stripes tend to?](#banach) · [What equation must a best function satisfy?](#best-function) · [When does a law of change fix the future?](#contraction) · [Why is uniform convergence the right notion?](#function-limits) · [What does the slope promise?](#optimise)
3. **When does a continuous symmetry give a conserved quantity?** *(bridge)* 3 atoms.
   - *Needs, traced:* [What equation must a best function satisfy?](#best-function) · [Does it matter in which direction one differentiates first?](#best-linear) · [What takes the place of the slope?](#best-linear) · [When does a law of change fix the future?](#contraction) · [What does the sign of a slope say?](#derivative-first)
   - Joins: [What stays constant while everything moves?](physics.md#conserved) · [Why does a motion make its action stationary?](physics.md#action)

<a id="control"></a>

### How does one steer a system?

1. **What can be reached and what can be seen?** 6 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [What is the cheapest way?](#control) · [What do the powers of a matrix do in the long run?](linear.md#exponential)
2. **What is the cheapest way?** 3 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](#contraction) · [How is a linear law of change solved?](linear.md#exponential) · [What do the powers of a matrix do in the long run?](linear.md#exponential)
3. **What is the fastest way?** 3 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [Is there always a wall between two convex sets?](#banach) · [What can be reached and what can be seen?](#control) · [What does an equation with many derivatives ask?](linear.md#exponential) · [What are the three theorems?](#limit-integral)

<a id="optimise"></a>

### How fast can one walk downhill?

1. **What does the slope promise?** 4 atoms.
   - *Needs, traced:* [What can be reached from a few vectors?](linear.md#adding-scaling) · [What does a closed interval give?](#continuity) · [How is a product of sums bounded?](#inequalities-ana) · [How is a sum compared with an integral?](#riemann-integral) · [Why are area and slope inverse to each other?](#riemann-integral) · [What is the square root of a positive operator?](linear.md#spectral) · [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
2. **What can be done with noise?** *(tangent)* 2 atoms.
   - *Needs, traced:* [How well does a polynomial follow a function?](#derivative-first) · [What does the slope promise?](#optimise) · [What is $e$?](#series)
   - *For the writer:* End with the game in ana.optimisation.weights. If one player learns from experts and the other always gives a best answer, the minimax theorem geo.convex.minimax follows, with a way to compute the value.

<a id="orthogonal-polys"></a>

### Which polynomials belong to a weight?

1. **How does orthogonality make a recursion?** 6 atoms.
   - *Needs, traced:* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
2. **What do moments determine?** 3 atoms.
   - *Needs, traced:* [What does convergence of laws mean?](probability.md#bell) · [Can polynomials imitate every function?](#function-limits) · [How does orthogonality make a recursion?](#orthogonal-polys) · [Why are area and slope inverse to each other?](#riemann-integral)
3. **Where should one sample a function?** *(tangent)* 5 atoms.
   - *Needs, traced:* [Do its values determine a polynomial?](rings.md#polynomial-choices)

## When no formula helps

Equations and integrals with a very large or a very small number in them, and equations held at two ends.

<a id="second-order"></a>

### What does a function of several variables do where its derivative vanishes?

Its second derivative decides, if it does not vanish in some direction. It is a quadratic form, and near the point the function looks like this form: a pit if the form is positive in every direction, a peak if it is negative in every direction, a pass if both signs occur. If the form is zero in some direction and has not both signs, it does not decide. This is knowledge about a neighbourhood. For convex functions it becomes knowledge about the whole space: every lowest point nearby is the lowest of all. And on a closed surface the pits, passes and peaks cannot be chosen freely, for the number of pits minus the number of passes plus the number of peaks depends on the shape of the surface only.

*What belongs here.* A reading belongs if it asks about a real function of finitely many variables at or near its critical points. The critical points of functions of one variable belong to *What does the derivative know about the function?*, and what critical points say about the shape of a space in all dimensions belongs to *What do the critical points of a function say about its domain?* How one walks down to a lowest point is asked under optimisation.

1. **What does the second derivative decide?** 3 atoms.
   - *Answer:* At a critical point $a$ the function is $f(a)+\frac12D^2f(a)(h,h)$ with an error that is small even in comparison with $|h|^2$. If the form $D^2f(a)(h,h)$ is positive for all $h\ne0$, then it is at least $m|h|^2$ for some $m>0$, since the unit sphere is closed and bounded. This beats the error, and $a$ is a strict lowest point nearby. If the form is negative everywhere one gets a highest point, and if it takes both signs, neither. If it is only at least zero, everything is possible. It is not enough to look along the lines through the point one by one.
   - *Opening:* Somebody stands in a landscape at a level place and looks along a straight line. The ground rises on both sides. They turn a little and look along another line, and again it rises on both sides. They try every direction. So they are at the bottom of a hollow. Are they?
   - *Afterwards the reader can* derive the formula of second order from a bound for the derivative
   - *Afterwards the reader can* find the critical points of a function of two variables, and tell pits, peaks and passes apart by completing squares
   - *Afterwards the reader can* say why a positive form is bounded below on the unit sphere, and where this uses that the dimension is finite
   - *Afterwards the reader can* give a function that rises along every line from a point which is not a lowest point
   - *Needs* [Does it matter in which direction one differentiates first?](#best-linear): The second derivative as a symmetric form.
   - *Needs* [How far apart can two maps with the same derivative be?](#best-linear): A bound for the derivative bounds the change.
   - *Needs* [What does a form say without lengths?](linear.md#nearest): Quadratic forms and their matrices.
   - *Helped by* [How well does a polynomial follow a function?](#derivative-first): The formula in one variable.
   - *Helped by* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): In a basis of eigenvectors the form is a sum of squares with factors.
   - *Helped by* [Is there one margin for all points?](topology.md#compact): A continuous function on a closed bounded set of $n$-space has a least value.
   - *Leads to* [When is a lowest point nearby the lowest of all?](#second-order): A pit is a statement about a neighbourhood. When is it one about the whole space?
   - *Leads to* [What does a pass look like?](topology.md#morse): If the form is zero in no direction except $h=0$, one can bend the coordinates so that the function is exactly a sum of squares with signs.
   - *Leads to* [What does the slope promise?](#optimise): Near a pit the ratio of the largest to the least eigenvalue decides how long the walk down takes.
   - *Leads to* [What equation must a best function satisfy?](#best-function): For curves in the place of points the same question arises, and there the unit sphere is no longer compact.
   - *Missing, statement:* Let $U$ be an open set of a normed space, $f:U\to\mathbb R$ differentiable, and let $Df$ be differentiable at $a$. Then $f(a+h)=f(a)+Df(a)h+\frac12D^2f(a)(h,h)+r(h)$ with $\frac{r(h)}{|h|^2}\to0$ as $h\to0$. The library has the formula in one variable and the symmetry of the second derivative, but not this step between them.
   - *Missing, statement:* Let $f$ be a differentiable function on an open set of $n$-space with $Df(a)=0$, and let $Df$ be differentiable at $a$. If $D^2f(a)(h,h)>0$ for all $h\ne0$, then $f$ has a strict local minimum at $a$. If it is negative for all $h\ne0$, a strict local maximum, and if it takes both signs, neither. The test by the matrix of second derivatives is in every first course on several variables.
   - *Missing, refuted-claim:* If a function of two variables restricted to every line through a point has a strict local minimum there, then it has a local minimum at the point. The function $(y-x^2)(y-2x^2)$ refutes it. It shows why the test needs the least value on the whole sphere of directions.
   - *For the writer:* Begin with $f(x,y)=(y-x^2)(y-2x^2)$ and do not give it away. Along $y=mx$ with $m\ne0$ it is $x^2(m-x)(m-2x)$, along $y=0$ it is $2x^4$, along $x=0$ it is $y^2$. Each line has its own hollow, of its own width, and the widths shrink to nothing as the line turns towards the axis. Between the two parabolas the function is negative. This is the thought of the whole page: a common margin for all directions. The form of second order at $0$ is $y^2$ after halving, and it is zero in the direction of the axis. For a form that is zero in no direction the least value on the unit circle gives the common margin. The formula: let $r(h)$ be the error. Its derivative at $h$ is $Df(a+h)-Df(a)-D^2f(a)(h,\cdot)$, by the symmetry, and this is small in comparison with $|h|$ because $Df$ is differentiable at $a$; the bound for maps with a small derivative does the rest. Nothing more is assumed about the second derivative, not that it exists elsewhere. Then examples with completed squares: $x^2+4xy+y^2=(x+2y)^2-3y^2$ is a pass although both pure second derivatives are positive. That is the second wrong turn. The test by minors is quoted, and used for two variables only, where it is one completed square. The third wrong turn, *semidefinite is enough for a pit*: $x^2+y^3$, $x^2+y^4$ and $x^2-y^4$ have the same second derivative at $0$. In endless dimension positivity in each direction is not enough: on the sequences with $\sum x_n^2<\infty$ take $f(x)=\sum\bigl(\frac{x_n^2}n-x_n^3\bigr)$. Its form is positive for every $h\ne0$, and at $\frac2n$ times the $n$th unit vector the value is $-\frac4{n^3}$. Put this in a margin note or a problem. [[top.morse.lemma]] is told without proof. Pictures: the two parabolas with the signs between them and a line through the origin; contour lines of a pit, a pass and a level valley.
2. **When is a lowest point nearby the lowest of all?** 1 atoms.
   - *Answer:* Always, if the function is convex, that is, if its value between two points is never above the line between their values. If there were a lower point somewhere, the function would have to go down at once in its direction. Whether a function is convex can be seen from its second derivative: the form must be nowhere negative, at every point. Sums and largest values of convex functions are convex, and distances are, so many problems of planning are of this kind. Without convexity little is certain. A function of two variables can have only one critical point, a strict lowest point nearby, and still go down without end elsewhere.
   - *Opening:* Walk along a road that is level at one place only, and there it has a hollow. Then you are at the lowest place of the road. Now leave the road for a landscape. It has only one level place, and there it has a hollow. Are you at the lowest place of the land?
   - *Afterwards the reader can* prove that a local minimum of a convex function is a global one, and that the lowest points form a convex set
   - *Afterwards the reader can* decide from the second derivative whether a function on an open convex set is convex
   - *Afterwards the reader can* build convex functions from simpler ones, and use this to show that a problem has no false solutions
   - *Afterwards the reader can* give a function of two variables whose only critical point is a local but not a global minimum, and say why this is impossible in one variable
   - *Needs* [What does the second derivative decide?](#second-order): The form of second order.
   - *Needs* [What does the sign of a slope say?](#derivative-first): Slopes that go up, for functions of one variable.
   - *Needs* [What lies between two points, and between many?](geometry.md#positive-weights): Convex sets and points between points.
   - *Helped by* [When does a wall fit between two sets?](geometry.md#positive-weights): The points above the graph of a convex function form a convex set, and at each point a wall touches it from below.
   - *Helped by* [What does convexity give for nothing?](#inequalities-ana): What one inequality between two points gives for many.
   - *Leads to* [What does the slope promise?](#optimise): How many steps does it take to come down?
   - *Leads to* [What is a best point on a surface?](#implicit): With convex conditions the test with prices finds the best point, and not only candidates.
   - *Leads to* [Which solution is best when none exists?](linear.md#nearest): The sum of the squares of the errors is convex, so the equation for the best line has no false solutions.
   - *Leads to* [Is there a best one at all?](#best-function): Convexity says that a lowest point nearby is the lowest. It does not say that there is one.
   - *Missing, statement:* Let $f$ be a real function on an open convex set $U$ of $n$-space, twice differentiable at every point. Then $f$ is convex if and only if $D^2f(x)(h,h)\ge0$ for all $x\in U$ and all $h$. The test in one variable is here; the test in several is used by the pages on descent.
   - *Missing, refuted-claim:* If a differentiable function on the plane has exactly one critical point, and this is a strict local minimum, then it is the least value on the plane. The function $x^2+y^2(1-x)^3$ refutes it. In one variable the claim is true.
   - *For the writer:* The road and the land carry the opening. On the road the slope is zero at one place only. It cannot change its sign elsewhere, since a slope skips no value, even if it is not continuous; quote this from the page on slopes. In the land take $f(x,y)=x^2+y^2(1-x)^3$. Its derivative in $y$ is $2y(1-x)^3$ and in $x$ it is $2x-3y^2(1-x)^2$. So $x=1$ is impossible, $y=0$, and $x=0$. At the origin the form is $x^2+y^2$ after halving. And $f(5,1)=25-64=-39$. Ask the reader where one can escape from the hollow without passing a level place: the way out runs to infinity, and this is the point at which the intuition of a pass fails. Then the repair. Convexity on each segment reduces everything to one variable: $f$ is convex exactly if $t\mapsto f(x+th)$ is for every $x$ and $h$, and its second derivative is $D^2f(x+th)(h,h)$. Carry an example that has no formula for its solution: three villages and one well, with the sum of the distances as small as possible. Each distance is convex by the triangle inequality, so the sum is. Hence a point where three equal pulls balance is a best point, with angles of 120 degrees, if there is one inside; if an angle of the triangle is at least 120 degrees, the best point is that village. A convex function need not have a lowest point, as $e^x$ shows, and it may have many. The distance to a village is not differentiable there, and the definition of convexity does not need slopes. [[ana.optimisation.convex]] assumes continuous partial derivatives, so state the inequality for all functions first. Wrong turn: *convex in $x$ and convex in $y$ means convex*. The function $xy$ is a straight line in each and a pass in both. Pictures: the graph below its chord; the contour lines of $x^2+y^2(1-x)^3$ with the way out; the three strings that balance.
3. **What do peaks, passes and pits count together?** *(bridge)* 1 atoms.
   - *Answer:* On a closed surface the number of pits minus the number of passes plus the number of peaks is the same for every landscape, if one counts a pass at which three valleys meet twice, and so on. It is the Euler characteristic of the surface: 2 for a sphere, 0 for a ring. One lets the water rise. At each point that it reaches, the count of the flooded part changes by a number that can be read off nearby: a pit adds one, a peak adds one, a pass with two valleys takes one away, and all other points change nothing.
   - *Opening:* On an island there are seven summits and no lake or hollow. How many passes are there? One should think that it depends on the island. It is always six.
   - *Afterwards the reader can* count passes from peaks and pits on an island, a sphere and a ring
   - *Afterwards the reader can* prove the count by letting the water rise over a surface made of triangles
   - *Afterwards the reader can* explain what a pass does to the water below it and to the land above it
   - *Needs* [What does the second derivative decide?](#second-order): Pits, peaks and passes.
   - *Needs* [Why does the count not depend on the cutting?](topology.md#euler): The Euler characteristic of a surface made of triangles.
   - *Leads to* [How many critical points must there be?](topology.md#morse): In every dimension the shape of a space forces critical points on each function.
   - *Leads to* [What happens to the shape when a critical height is passed?](topology.md#morse): What the rising water does to the shape, and not only to the count.
   - *Leads to* [How does one tell two surfaces apart?](topology.md#surfaces): The count that peaks and passes give is the number that tells closed surfaces apart, together with one more question.
   - Joins: [What do the critical points of a function say about its domain?](topology.md#morse) · [What does an alternating sum know about a space?](topology.md#euler)
   - *For the writer:* The island is a sphere on which the sea is one pit: collapse the sea to one point. Then $1-\#\text{passes}+7=2$, so there are six passes, if no valley meets a third one at a pass; with such points one counts them twice. Begin with small numbers. Two summits: walk from the one to the other so that the lowest point of the walk is as high as possible, and there is the pass. This is the wrong turn as well: *each new summit brings one new pass, so it is clear*. Ask for the proof that there is no more than one, and for lakes: each lake or hollow brings one more pass. The proof on triangles: heights at the corners, all different. Add the corners in the order of their height, each with the edges and triangles that go down from it. The change is one minus the Euler characteristic of the lower neighbours. No lower neighbours, plus one. A closed ring of them, plus one. One connected piece, zero. Pieces to the number $r$, $1-r$. All of it is local, and the sum is a number that does not know the heights. This is why the count is the same for each landscape. For smooth landscapes the statement is told without proof, and only for functions whose second derivative at each critical point is zero in no direction. Without this a landscape may be level at whole curves. On a ring that stands upright there are one pit, two passes and one peak. Pictures: the rising water at a pit, a pass and a peak; the lower neighbours marked on the ring around a corner; the upright ring with its four points.

<a id="two-ends"></a>

### What if a motion is held at both ends?

Then it is no longer free to begin as it likes, and there may be one solution, none, or infinitely many. If a rope that is held at its ends cannot stand out by itself, one push at one place moves every place, and all loads are answered by adding pushes. The answer at one place to a push at another is the same as the other way round, however uneven the rope is. A swinging rope can stand out by itself, but only at certain speeds. These form a sequence, and the number of a tone can be read from the number of its still points. Every shape is a mixture of these tones. Where the rope has no pull, at the lower end of a chain, the equation breaks down. A condition is lost there, and that the motion stays bounded takes its place.

*What belongs here.* A reading belongs if a linear equation of second order on an interval is restricted at both ends, or if one asks what an end does at which the equation breaks down. That place and speed at one moment fix a motion belongs to *When does repeating a step lead to a solution?* Heat and waves, where space and time change together, belong to *How does heat forget, and how does a wave remember?* Operators that are not differential operators belong to *Which operators are almost finite?*

1. **What does a push at one place do everywhere?** 5 atoms.
   - *Answer:* Left of the push the rope has the shape that fits its left end, right of it the shape that fits its right end, and at the push it has a kink. The size of the kink fixes everything. So one function of two places, Green's function, answers every load: multiply by the load and integrate. It is symmetric, because two solutions of one equation exchange a constant quantity. All this holds if no shape can stand by itself without a load. If one can, a load has an answer only if it does no work on this shape, and then there are infinitely many answers.
   - *Opening:* A rope hangs in a stairwell from the ceiling to the floor. Its lower end is tied down with a pull of a seventh of its own weight. So the pull is a seventh of the weight at the bottom and eight sevenths at the top. Push it sideways at one seventh of its height, and measure how far it gives way at three sevenths. Now change the places: push at three sevenths and measure at one seventh. The first time you push where the rope is soft, the second time where it is stiffer, and the two shapes look quite different. Which of the two numbers is larger?
   - *Afterwards the reader can* find the answer to a push at one place for a given equation and given ends, and from it the answer to any load
   - *Afterwards the reader can* decide whether a problem with two ends has one solution, none or many
   - *Afterwards the reader can* test with one integral whether a load has an answer when a shape can stand by itself
   - *Afterwards the reader can* explain why pushing here and measuring there gives the same as the other way round
   - *Afterwards the reader can* give an example in which a push moves the place backwards
   - *Needs* [When does a law of change fix the future?](#contraction): Value and slope at one point fix a solution.
   - *Needs* [Why are area and slope inverse to each other?](#riemann-integral): The slope of an integral with a moving end.
   - *Needs* [Why must an area have a sign?](linear.md#determinant): Two vectors in the plane are dependent exactly if their determinant is 0.
   - *Helped by* [What is the adjoint of an operator?](linear.md#spectral): There too a system has a solution exactly if its right side is perpendicular to what the adjoint sends to 0.
   - *Leads to* [Which tones does an uneven string have?](#two-ends): A rope that is turned stands out by itself, but only at certain speeds. At which?
   - *Leads to* [How often does the walker come home?](probability.md#walks): A walker on the places 0 to N who stops at both ends visits s, on average, as often from x as x from s. The numbers are those of an even string that is pushed at one place.
   - *Leads to* [What is the adjoint of an operator?](linear.md#spectral): An equation with a matrix has a solution exactly if the right side is perpendicular to the kernel of the adjoint. Here the operator is its own adjoint, for suitable ends.
   - *Leads to* [What does one point source solve?](#distributions): What is a push at one point, if it is not a function?
   - *For the writer:* With length and weight 1 the pull is $p(x)=\frac17+x$ and the equation $-(pu')'=f$. The solutions without a load are $\alpha+\beta\ln(1+7x)$. So $u_1=\ln(1+7x)$, $u_2=\ln8-\ln(1+7x)$, $c=\ln8$, and $G(\frac17,\frac37)=\frac{\ln2\cdot\ln2}{\ln8}=\frac{\ln2}3\approx0.231$ both ways. Draw both shapes. An experiment that costs nothing: a washing line and a coat on a hanger. Say that we have not done it, and that the theorem needs a small sag, a line that is pulled much more strongly than the coat pulls, and a coat that changes the pull only a little. Order of the page: the rope, a guess. The equation from the balance of forces on a short piece. The even string first, where the shape is a triangle, and the reader finds $x(1-s)$. Then the push on the uneven rope: fit from the left, fit from the right, the kink. The surprise is that one factor $k$ serves for all places of the push, and this is the symmetry. Then add pushes and prove that the integral solves the problem. The wrong turn: two free constants and two conditions, so there is always one solution. It breaks for $-u''-\pi^2u=1$ with $u(0)=u(1)=0$: multiply by $\sin\pi x$ and integrate, and $0=\frac2\pi$. The picture for this is a rope that is turned like a skipping rope at just the right speed. State the assumption of small shapes: the outward pull is $\omega^2wu$. Then the alternative, with the short proof that begins at the left end and asks how it arrives at the right one. Do not say that a push always moves the rope forwards. With $q\ge0$ and held ends it does. For $-u''-\bigl(\frac{3\pi}2\bigr)^2u$ the middle moves back by $\frac1{3\pi}$ when it is pushed. Problems: x.ana.ends.against-the-push, x.ana.ends.free-ends, x.ana.ends.walk.
2. **Which tones does an uneven string have?** 3 atoms.
   - *Answer:* A sequence of tones that grows without a limit. The n-th tone has exactly n - 1 still points between the ends, and there is only one shape for each tone. To see all this at once, begin at the left end as the condition there demands, for any speed, and follow the angle of the point whose coordinates are the pull times the slope and the value. If the speed grows, the angle at the right end grows, and it fits there once in each half turn. Far up the uneven string sounds nearly like an even one: only the time counts that a short wave needs from one end to the other.
   - *Opening:* Shake a rope or a long spring at one end, slowly at first and then faster. For most rhythms nothing much happens. At one rhythm it swings in one large belly. Then, clearly faster, in two bellies with a still point between them, then in three. Why are there no shapes with two and a half bellies, and why does the number always go up by one? On an even string the rhythms are as 1 to 2 to 3. For the rope in the stairwell they are as 1 to 2.019 to 3.034. So the numbers are not simple any more, and yet the bellies are still counted 1, 2, 3.
   - *Afterwards the reader can* follow the angle of a solution and count its zeros with it
   - *Afterwards the reader can* prove that tones and still points belong together one to one
   - *Afterwards the reader can* calculate the tones of a given string by trial, by shooting from one end
   - *Afterwards the reader can* say which ends give two shapes for one tone, and why the theorem does not speak of them
   - *Afterwards the reader can* estimate high tones from the time of travel
   - *Needs* [How are sine and cosine found without drawing?](#growing): Sine and cosine, their slopes and their zeros.
   - *Needs* [What does a push at one place do everywhere?](#two-ends): What two solutions exchange, and one solution for each start.
   - *Needs* [What does the sign of a slope say?](#derivative-first): A slope with one sign means one direction.
   - *Helped by* [What does a closed interval give?](#continuity): A continuous function that starts below a value and ends above it takes it.
   - *Helped by* [When does a law of change fix the future?](#contraction): How a solution depends on the equation.
   - *Leads to* [Is every shape a mixture of tones?](#two-ends): Can every shape be put together from these tones?
   - *Leads to* [What does a fast wave do in a medium that changes slowly?](#large-parameter): What does the shape of a very high tone look like, and not only its number?
   - *Leads to* [What can be heard of a shape?](geometry.md#riemannian): On a square drum the shape $\sin x\sin3y$ has three pieces, and its tone is the fifth or the sixth, for two tones agree. In the plane still lines do not count the tones any more.
   - *Leads to* [What can a turning number prove?](topology.md#loops-first): There a loop is counted by its turns around a point. Here a curve that need not close is counted by its half turns.
   - *For the writer:* Calculated for the rope $p=\frac17+x$, $w=1$: $\lambda=5.0346$, $20.519$, $46.346$, and the ratios of the frequencies 1, 2.0188, 3.0341, 4.0482. The time of travel is $2\bigl(\sqrt{8/7}-\sqrt{1/7}\bigr)=1.3822$, and $\frac\pi{1.3822}=2.2730$, while $\frac{\sqrt{\lambda_n}}n$ is 2.2438, 2.2649, 2.2693 for $n=1,2,3$. The wrong turn: compare the rope with two even strings, one with the smallest pull and one with the largest. This gives $1.41<\lambda_1<11.28$ and $5.64<\lambda_2<45.12$. The ranges overlap, so one cannot tell the tones apart, and one learns nothing about their number. What helps is a quantity that grows steadily when $\lambda$ grows. The value $u(1,\lambda)$ is no such quantity, for it goes up and down. The angle is. Shooting comes first, as a play: a bench where the reader turns $\lambda$ and sees the shape miss the right end, or pictures for five values of $\lambda$. Then the angle. Its equation is $\theta'=\frac{\cos^2\theta}p+(\lambda w-q)\sin^2\theta$. The two facts that carry the page: at a multiple of $\pi$ the angle always goes up, so a zero that has come in from the right end never gets lost; and the angle at the right end grows with $\lambda$. Prove these two in full and give the two limits in short. The comparison of two equations in ana.ode.sturm is a step on the way and an old friend of the pendulum. Where the theorem ends: for a ring, $u(0)=u(1)$ and $u'(0)=u'(1)$, the equation $-u''=4\pi^2u$ has the two shapes $\sin2\pi x$ and $\cos2\pi x$. The conditions join the ends and are not of the kind treated here. The square drum: $\sin x\sin3y$ on the square of side $\pi$ has $\lambda=10$, and the tones are 2, 5, 5, 8, 10, 10, so it is the fifth or the sixth.
3. **Is every shape a mixture of tones?** 4 atoms.
   - *Answer:* Yes. In the mean every function with a finite integral of its square is the sum of its shares in the tones, and if it is smooth and fits both ends, the sum converges evenly. The reason is not found in the equation but in its inverse. The equation has tones without a limit and no greatest one. Its inverse is integration against Green's function, a compact operator that is its own adjoint, and for these the spectral theorem gives a basis. The sum of the reciprocals of all tones is a single integral, and nobody needs to know any of them for it.
   - *Opening:* Push the rope at each place with the same small force, and note each time how far this very place gives way. Add up these numbers along the rope: the result is $\frac97-\frac2{\ln8}$, about 0.3239. You have not heard a single tone. Yet this number is the sum of $\frac1{\lambda_n}$ over all tones of the rope, the ones that nobody has ever calculated included. Do the same with an even string, and out comes $1+\frac14+\frac19+\dots=\frac{\pi^2}6$. How can pushes know the tones?
   - *Afterwards the reader can* turn a differential equation with two ends into an integral operator, and find the tones as the reciprocals of its eigenvalues
   - *Afterwards the reader can* find the shares of a function in the tones, and say in which sense their sum is the function
   - *Afterwards the reader can* use the sum of the reciprocals to bound the lowest tone from below, and a trial shape to bound it from above
   - *Afterwards the reader can* find the sum of a series by an integral over the diagonal
   - *Afterwards the reader can* give a problem without any tone
   - *Needs* [What does a push at one place do everywhere?](#two-ends): Green's function.
   - *Needs* [Which tones does an uneven string have?](#two-ends): The tones and their shapes.
   - *Needs* [What remains of all this when the dimension is infinite?](linear.md#spectral): Compact operators that are their own adjoint, and their basis.
   - *Needs* [What fills the gaps between functions?](#limit-integral): The space of functions with an integrable square is complete.
   - *Helped by* [Can a function hide from all waves?](#fourier-series): The pure waves, the case of an even ring.
   - *Helped by* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): The same theorem for matrices.
   - *Leads to* [What do solutions do near a point where the equation breaks down?](#two-ends): What becomes of the tones if the rope has no pull at one end?
   - *Leads to* [How does a string sound?](#heat-wave): Each tone swings by itself. What does the mixture do?
   - *Leads to* [What does the sum of a diagonal know?](groups.md#characters): The sum of the diagonal of a matrix is the sum of its eigenvalues. Here the diagonal is the function $G(x,x)$, and an integral takes the place of the sum.
   - *Leads to* [What do functions with given zeros and poles look like?](#continuation): The numbers $n^2\pi^2$ are the zeros of $\frac{\sin\sqrt z}{\sqrt z}$, and the sum of their reciprocals can also be read from its power series.
   - *For the writer:* The wrong turn: for a symmetric matrix one finds the first eigenvector where the matrix stretches most. The shapes $\sin n\pi x$ are stretched by $n^2\pi^2$, so there is no greatest stretch. Turn the problem round. Where the equation has the lowest tone, the inverse has its greatest stretch, and it is reached. The step that the reader should see: the inverse is a mean over pushes, and it makes every function smoother. So it is compact. The spectral theorem is recalled, not proved. What has to be proved is that nothing is lost: if the inverse sends $g$ to 0, then $g=0$. Then uniform convergence, by dividing the work between the function and the kernel. The sum: $\sum\frac1{\lambda_n}=\int G(x,x)w\,dx$. For the rope $G(x,x)=\frac{t(\ln8-t)}{\ln8}$ with $t=\ln(1+7x)$. Then the squeeze of the lowest tone in x.ana.ends.squeeze: $3.08<\lambda_1<6.43$, and the true value 5.03. A failure: if value and slope are both held at the left end and nothing at the right one, only $0$ is a solution for every $\lambda$, so there is no tone at all. The inverse exists there too, $\int_0^x(\dots)$, but it is not its own adjoint. The drills need no measure theory beyond the words "in the mean".
4. **What do solutions do near a point where the equation breaks down?** 3 atoms.
   - *Answer:* If the equation breaks down mildly, there is a solution that is a power times a power series, and it is found by a recursion. A second one comes from the constant that two solutions exchange, and in general it needs a logarithm. For a hanging chain, whose lower end feels no pull, only one solution up to factors stays bounded. So the end need not be held: that the chain does not fly off to infinity is the second condition. The tones and the basis come as before, all from one function. If the equation breaks down more violently, the recursion may still give coefficients, but the series can converge nowhere.
   - *Opening:* Hold a thin chain, a necklace for instance, at its upper end and let it hang. Move your hand a little to and fro. In one rhythm the whole chain swings, much like a pendulum. In a rhythm more than twice as fast there is a still point in the lower part, and the end whips about. How long is the thread on which a small weight swings just as fast as the chain? For the first tone it is 0.692 of the chain, for the second 0.131, for the third 0.053. Add the threads of all tones, and they are exactly as long as the chain. At the lower end nothing is held. What decides the tones there?
   - *Afterwards the reader can* find the possible powers at a point where an equation breaks down, and the coefficients of the series
   - *Afterwards the reader can* find a second solution from a first one, and see whether it has a logarithm
   - *Afterwards the reader can* say which condition replaces a held end, and count the free constants that remain
   - *Afterwards the reader can* tell a mild breakdown from a violent one, and give a series that satisfies an equation and converges nowhere
   - *Afterwards the reader can* test the tones of a chain with a necklace and a thread
   - *Needs* [What does a push at one place do everywhere?](#two-ends): Two solutions of one equation exchange a constant.
   - *Needs* [Is every shape a mixture of tones?](#two-ends): The inverse, and why its eigenfunctions are a basis.
   - *Needs* [What does a power series do at its border?](#series): Power series and where they converge.
   - *Helped by* [Which tones does an uneven string have?](#two-ends): Still points and tones.
   - *Leads to* [Which place wins?](#large-parameter): The series with the factorials converges nowhere, and yet its first terms calculate a solution very well. How can that be?
   - *Leads to* [When do two paths continue a function to the same value?](#continuation): Follow the solutions of the chain once around the point 0 in the complex plane. The bounded one comes back unchanged, and the one with the logarithm comes back with a multiple of the bounded one added.
   - *Leads to* [What are the chains of a nilpotent operator?](linear.md#canonical): On the two solutions one turn around the point acts as a matrix. If there is a logarithm, the matrix has one eigenvalue and only one line of eigenvectors.
   - *Leads to* [Why are $e$, $e^2$, $e^3$ and $\pi$ irrational?](numbers.md#irrational): The function of the chain at the point $-1$ is $\sum\frac1{(n!)^2}$. Multiply by $(q!)^2$, and what is left over lies between 0 and 1. So this number is irrational, by the argument that works for $e$.
   - *For the writer:* The equation is $-(xu')'=\lambda u$ on $(0,1]$ with $u(1)=0$, $x$ the height above the lower end. $B(z)=\sum\frac{(-z)^n}{(n!)^2}$ has its first zeros at 1.4458, 7.6178, 18.7218, and the frequencies are as 1 to 2.295 to 3.598. The reciprocals are 0.6917, 0.1313, 0.0534. The wrong turn: look for two power series, since there should be two solutions. The recursion $(n+1)^2a_{n+1}=-\lambda a_n$ has one free constant only. Where is the other solution? The constant $x(yu'-y'u)=k$ says it: $\bigl(\frac uy\bigr)'=\frac k{xy^2}$, and the integral of $\frac1x$ is the logarithm. This is the best moment of the page. Move the nailed end of the rope from the first page: if the pull at the bottom is $\varepsilon$ and one moves the bottom by 1, the height 0.01 follows only by $1-\frac{\ln(1+0.01/\varepsilon)}{\ln(1+1/\varepsilon)}$, a third for $\varepsilon=10^{-6}$. So the nail loses its hold when $\varepsilon$ gets smaller. The general theorem next, with its recursion, and only the idea of the convergence: the divisor grows like $n^2$, so the coefficients grow at most like a power of $n$ times those of the given series. Then the tones of the chain. The zeros of the shapes come for free, since all shapes are one function stretched. The sum of the threads by $T=AA^*$ or, as the page prefers, from the integral of $-\ln x$, which is 1. The end: $x^2u''+(3x-1)u'+u=0$ with $\sum n!\,x^n$. Bernoulli treated the chain in 1733; check the date and the name at the source before they are printed. The experiment has not been done by us. Say that the chain should be thin, the swing small, and the hand almost still. Problems: x.ana.ends.harmonic-numbers.

<a id="to-algebra"></a>

### What turns a differential equation into algebra?

1. **What does a weighted sum over all times remember?** 0 atoms.
   - *Missing, statement:* Two continuous functions of at most exponential growth on the half-line with the same Laplace transform are equal. Lerch's theorem lets one calculate with transforms at all.
   - *Missing, statement:* The Laplace transform turns derivative into multiplication, with a term for the start, and convolution into product. The rules that solve linear equations with a source.
2. **How does a system answer a sudden push?** 1 atoms.
   - *Needs, traced:* [How is a linear law of change solved?](linear.md#exponential)
   - *Missing, statement:* The solution of a linear equation with constant coefficients that begins at rest is the convolution of the source with the answer to a unit impulse. It joins the transform to the variation of constants.

<a id="large-parameter"></a>

### What is left of an integral when a number in it grows?

Very little, and that is why it can be calculated. If the function under the integral is a large power, only the neighbourhood of its highest point counts, and there it looks like a bell, or like half a bell or a falling exponential function if the point stands at the end. If it is a fast wave, the parts cancel, except near the places where the wave stands still. In the complex plane one may choose the path so that the second case becomes the first. The corrections form a series in the powers of one over the large number. It often converges nowhere, and its first terms still calculate very well.

*What belongs here.* A reading belongs if a number in an integral, a sum or a differential equation tends to infinity and one asks what the leading part is and how good it is. That the limit may be exchanged with the integral is taken from the inquiry on limits and integrals. Which numbers a divergent series may be given in general belongs to the series. Waves in several dimensions, and operators made from them, belong to the inquiry on curvature and waves.

1. **Which place wins?** **Exists:** `dev.ana.asymptotics.laplace.copy-of-a-copy`. 1 atoms.
   - *Answer:* The highest point of the exponent. Everything else is smaller by a factor that falls exponentially. The size of the integral is the height there times a width, and the width shrinks like one over the root of the large number. How wide it is is told by the second derivative alone.
   - *Opening:* A copying machine makes grey darker: a place with the brightness $b$, between $0$ and $1$, gets the brightness $b^2$ on the copy. On a long strip under a lamp the brightness is $\frac1{1+t^2}$ at the distance $t$ from the middle. Copy the strip, copy the copy, and so on, and each time measure the whole light: $3.142$, $1.571$, $0.982$, $0.658$, $0.454$, $0.317$, $0.223$. The first copy has half of the light. But later copies keep $69$, $70$, $70.3$ per cent. Which number is this, and why does the lamp not matter?
   - *Afterwards the reader can* find the leading part of an integral of a large power from the height and the second derivative at the highest point
   - *Afterwards the reader can* explain why every other place, however wide, loses against the highest one
   - *Afterwards the reader can* see from the order of the first derivative that is not zero how fast the width shrinks
   - *Afterwards the reader can* find the growth of $n!$ from its integral
   - *Needs* [How well does a polynomial follow a function?](#derivative-first): Taylor's formula of order two, with the remainder as a value of the second derivative.
   - *Needs* [Which areas can be calculated?](#riemann-integral): The area under the bell curve.
   - *Needs* [What are the three theorems?](#limit-integral): Dominated convergence.
   - *Helped by* [How is a sum compared with an integral?](#riemann-integral): There $n!$ is found from a sum. Here it comes from an integral, and $\pi$ from the bell.
   - *Leads to* [What if the highest point stands at the edge?](#large-parameter): What changes if the highest point stands at the end of the interval?
   - *Leads to* [What if the highest point moves away as the number grows?](#large-parameter): The highest point of $x^ne^{-x}$ moves with $n$. A change of units brings it to rest. Does this always work?
   - *Leads to* [How can entropy count things that are not random?](probability.md#entropy): How many words have given shares of letters? The number is about $e^{nH}$, and $H$ is the highest value that remains when all else is forgotten.
   - *For the writer:* The wrong turn is that a wide hill can make up for a small lack of height. Two lamps, one wide with the height $0.99$, one narrow with the height $1$: the wide one leads at first and always loses. Let the reader guess the winner and the moment. The factor $\frac1{\sqrt2}$ is to be found by the reader from the enlargement $u=t\sqrt n$. The theorem needs an interval that is closed and bounded, so for the lamp cut the strip off and say why the rest does not matter. For $n!$ put $x=nt$. Then the exponent is $\ln t-t$ on $(0,\infty)$, and the far part needs its own bound. The flat top $e^{-\lambda t^4}$ is for the reader: the width is $\lambda^{-1/4}$.
2. **What if the highest point stands at the edge?** **Exists:** `dev.ana.asymptotics.edge.just-past-the-border`. 3 atoms.
   - *Answer:* Then only one side counts. If the exponent falls there with a slope, the integral is of the size one over the large number, smaller than in the middle, and all further terms can be read off from the behaviour of the other factor at the edge. This is Watson's lemma. If it begins level, one gets half of a bell.
   - *Opening:* Take a quantity that follows the bell curve, and suppose that somebody tells you that it has a value greater than $5$. How much greater than $5$ will it be, on average? It lies only $0.187$ higher. Beyond $10$ it is $0.098$. Whoever has passed the border by chance has hardly passed it. Why, and why is it nearly one over the border?
   - *Afterwards the reader can* decide from the slope at the end which power of the large number appears
   - *Afterwards the reader can* write down the expansion of $\int_0^\infty f(t)e^{-\lambda t}\,dt$ from the expansion of $f$ at $0$
   - *Afterwards the reader can* bound the tail of the bell curve from above and from below
   - *Needs* [Which place wins?](#large-parameter): The enlargement, and why the far part does not matter.
   - *Needs* [How well does a polynomial follow a function?](#derivative-first): The expansion of a function at a point with a bound for the remainder.
   - *Leads to* [Can a series that converges nowhere calculate a number?](#large-parameter): The series for the tail of the bell curve converges for no $x$. Then what is it good for?
   - *Leads to* [Is every shape a mixture of tones?](#two-ends): Heat after a long time is the same question in a sum. There the smallest eigenvalue wins.
   - *For the writer:* The wrong turn is that the edge gives half of what the middle gives. This is true only where the exponent begins level. Use the tail of the bell curve all the time, by $t=x+\frac sx$. The proof of Watson's lemma has one step that surprises: the terms are integrated to infinity although the expansion holds only near $0$. Close with x.ana.asymptotics.normal-tail.
3. **Can a series that converges nowhere calculate a number?** **Exists:** `dev.ana.asymptotics.watson.stop-in-time`. 1 atoms.
   - *Answer:* Yes, if one stops in time. For the integral of $\frac{e^{-\lambda t}}{1+t}$ the error is always smaller than the first term left out. The terms fall as long as their number is below $\lambda$, and then they grow without bound. At the smallest term the error is about as small as $e^{-\lambda}$, and it cannot be made smaller in this way.
   - *Opening:* What is $1-1+2-6+24-120+720-\cdots$, the sum of the factorials with changing signs? Euler asked this in all earnest and answered $0.5963$. No sum of these numbers comes near it and stays. But now give each term a power of ten: $0.1-0.01+0.002-0.0006+0.00024-\cdots$. The sums settle at $0.0915$, or so it seems. Go on adding, and after forty terms they are anywhere.
   - *Afterwards the reader can* derive the series with its remainder from a finite geometric sum
   - *Afterwards the reader can* decide where to stop, and say how small the error can be made
   - *Afterwards the reader can* tell a series that converges from one that is good for large values
   - *Needs* [What if the highest point stands at the edge?](#large-parameter): The expansion of a Laplace integral, term by term.
   - *Needs* [How can one see whether an infinite sum has a value?](#series): That a series whose terms do not tend to zero has no value.
   - *Needs* [How is a sum compared with an integral?](#riemann-integral): The size of $n!$, for the smallest term.
   - *Helped by* [How far can a divergent series be summed?](#series): There a divergent series gets one value by averaging. Here one keeps the partial sums and stops.
   - *Leads to* [What does an expansion know about its function?](#large-parameter): The error at the best place is about $e^{-\lambda}$. Is there something in the function that the series cannot see?
   - *Leads to* [How is a sum compared with an integral?](#riemann-integral): The corrections with the Bernoulli numbers form such a series too.
   - *For the writer:* The wrong turn is that more terms are always better. Let the reader choose the stop for $\lambda=5$ and $\lambda=10$ before any theory. The remainder is an integral with the same sign pattern, so the truth lies between two neighbouring sums. For the size of the smallest term use $n!\approx\sqrt{2\pi n}(\frac ne)^n$. The half of the last term is a better guess than the last sum, and the reader can find why: in the remainder the factor $\frac1{1+t}$ stands near $t=1$.
4. **What does an expansion know about its function?** **Exists:** `dev.ana.asymptotics.borel.what-falls-too-fast`. 1 atoms.
   - *Answer:* The function determines all coefficients, one after the other. The coefficients do not determine the function, because everything that falls faster than every power is invisible to them. Every list of coefficients occurs, however fast it grows. One may add, multiply and integrate expansions term by term, but not differentiate them without another reason.
   - *Opening:* Two functions are given by all their coefficients in powers of $\frac1x$. Every coefficient of the first agrees with the one of the second, infinitely many of them, and yet the functions are different everywhere. How can that be?
   - *Afterwards the reader can* calculate the coefficients of a function from limits, and prove that they are unique
   - *Afterwards the reader can* decide whether two functions have the same expansion
   - *Afterwards the reader can* construct a function with any given coefficients
   - *Afterwards the reader can* give a function whose expansion may not be differentiated
   - *Needs* [Can a series that converges nowhere calculate a number?](#large-parameter): The definition of an expansion, at work.
   - *Needs* [How well does a polynomial follow a function?](#derivative-first): The function $e^{-1/x}$, which is flat at $0$ and not $0$.
   - *Leads to* [How much of such a function decides all of it?](#holomorphic): A holomorphic function near a point is determined by its coefficients there. Here the point is infinity, and the function need not be holomorphic at it.
   - *Leads to* [What stands between light and dark?](#large-parameter): One differential equation has solutions with the same coefficients. Which one is meant must be said separately.
   - *For the writer:* The wrong turn is that infinitely many coefficients must be enough. The heart is Borel's trick: let each term begin so late that it is already small. Let the reader first try to repair $\sum k!\,\lambda^{-k}$ by cutting it at a place that depends on $\lambda$, which works and has jumps. Then the switches are made smooth.
5. **What if the highest point moves away as the number grows?** *(tangent)* **Exists:** `dev.ana.asymptotics.involutions.who-is-watching`. 1 atoms.
   - *Answer:* Then one goes with it. One finds the highest point for each $n$, enlarges there, and must follow its place so exactly that the error in the exponent tends to zero. In the count of the ways to form pairs this care gives a factor $e^{\sqrt n-1/4}$ that no rough estimate shows.
   - *Opening:* Twenty guests are at a party, and there is music. Some dance in pairs, the others watch. In how many ways can the evening look? For two guests there are $2$ ways, for three $4$, then $10$, $26$, $76$. For twenty there are $23\,758\,664\,096$. How does this number grow, and how many of the guests are watching in most of these pictures?
   - *Afterwards the reader can* find the leading part of an integral whose highest point depends on the large number
   - *Afterwards the reader can* follow an exponent up to an error that tends to zero
   - *Afterwards the reader can* turn a count into an integral by moments of the bell curve
   - *Needs* [Which place wins?](#large-parameter): The method for a highest point that stands still.
   - *Needs* [What comes after $1,2,4,8,16$?](combinatorics.md#count-first): Counting by looking at one person first gives the recursion.
   - *Leads to* [How many shapes are left when the names are taken away?](combinatorics.md#generating): The same numbers are coefficients of $e^{x+x^2/2}$. What can one read off that function?
   - *Leads to* [Which way leads through the pass?](#large-parameter): Coefficients are integrals over circles. There the method works without a trick for each count.
   - *For the writer:* The wrong turn is to put the highest point at $\sqrt n$. The exponent is then wrong by an amount that does not tend to $0$: with $r=\sqrt n$ in place of $\sqrt n-\frac12$ the value of the exponent changes by about $\frac14$. Let the reader see the factor $e^{1/4}$ in a table. About $\sqrt n$ guests watch, by $nI_{n-1}/I_n$.
6. **What is left when almost everything cancels?** **Exists:** `dev.ana.asymptotics.stationary-phase.thirteen-metres`. 1 atoms.
   - *Answer:* The places where the phase stands still. Elsewhere a fast wave cancels itself up to a term of the size one over the large number. At a place where the phase has the derivative zero and a second derivative, a part of the size one over the root is left, turned by an eighth of a full turn.
   - *Opening:* Walk at a steady pace of one metre in a second, and turn as you go: after one second you turn at a rate of one degree per second, after two seconds at two degrees per second, and so on. You will walk for ever, and yet you never get further than thirteen metres from your start. In the end you circle round a point that is exactly $\sqrt{90}$ metres away, in the direction of $45$ degrees. Where do the root and the $45$ degrees come from?
   - *Afterwards the reader can* tell from the phase alone which parts of an integral of a wave count
   - *Afterwards the reader can* calculate the leading part, with its turn by an eighth
   - *Afterwards the reader can* use integration by parts to bound what comes from the rest
   - *Needs* [Which place wins?](#large-parameter): The enlargement near one point.
   - *Needs* [What does the partial sum see?](#fourier-converge): That a fixed function against a fast wave tends to zero.
   - *Needs* [Which areas can be calculated?](#riemann-integral): Integration by parts, and the area under the bell curve.
   - *Needs* [How much of such a function decides all of it?](#holomorphic): Two holomorphic functions that agree on a half line are equal.
   - *Leads to* [How far can one get if one turns more and more?](#large-parameter): How much can be left if one does not know the wave, but only how it bends?
   - *Leads to* [What stands between light and dark?](#large-parameter): What happens when two places where the phase stands still move together?
   - *Leads to* [Is it enough to know how a map changes along the axes?](#best-linear): In several variables the phase stands still where all partial derivatives are zero together, and the second derivatives form a matrix.
   - *For the writer:* The wrong turn is that a wave that is nowhere small must have a large integral. Draw the integral as a walk: the arrows $e^{i\varphi}dt$ laid one after another. The tool is the walker. The eighth of a turn is the angle of $\sqrt i$. The proof with the holomorphic parameter is short; say plainly which half of the claim it gives. Close with x.ana.asymptotics.bessel.
7. **How far can one get if one turns more and more?** **Exists:** `dev.ana.asymptotics.van-der-corput.wheel-to-the-left`. 1 atoms.
   - *Answer:* Not far. If the direction of a walker with speed one turns at a rate that grows at least by $\mu$ in every unit of time, the walker never gets further than $8/\sqrt\mu$ from the start, however long the way is. That the rate is large is not enough: one who turns slowly eastwards and quickly westwards in each round can go as far as they like.
   - *Opening:* You drive at a steady speed and turn the wheel to the left, a little further in every second, and never back. How far from your start can you get in a day?
   - *Afterwards the reader can* bound an integral of a wave from the first or the second derivative of its phase, with a number that does not depend on the length of the interval
   - *Afterwards the reader can* cut an interval where the phase is slow and balance the two parts
   - *Afterwards the reader can* say why the rate of turning must be monotone
   - *Needs* [What is left when almost everything cancels?](#large-parameter): The walk that belongs to an integral of a wave.
   - *Needs* [How does one calculate with slopes, and what do they force?](#derivative-first): The mean value theorem.
   - *Leads to* [Does the steering wheel know the road?](geometry.md#curves): The steering wheel determines the road up to a motion. Here it is known only by a bound, and it still keeps the road in a disc.
   - *Leads to* [What is the same in every Fourier transform?](#fourier-transform): Bounds of this kind say how fast the transform of a curved thing falls.
   - *For the writer:* The wrong turn is the refuted claim. Let the reader steer first. The bound $3/\mu$ in part (a) has three pieces, two from the ends and one from the change, and the last is where monotone is used. In part (b) the slow stretch is bounded by its length and the rest by (a). The best cut is found by the reader. The number $8$ is not the best one.
8. **Which way leads through the pass?** **Exists:** `dev.ana.asymptotics.saddle.twenty-steps-home`. 2 atoms.
   - *Answer:* The integral of a holomorphic function does not change if the path is moved. So one leads it over the lowest pass of the absolute value. There is no cancelling near the pass, and the method of the highest point applies. In this way one finds the size of the coefficients of large powers.
   - *Opening:* Twenty times you may take one step to the left, one to the right, or stay. In how many of the $3^{20}$ ways do you end where you began? In $377\,379\,369$. A formula with one root gives this up to one per cent, and the way to it leads through the complex plane, over a pass between two mountains.
   - *Afterwards the reader can* write a coefficient as an integral over a circle, and choose the best radius
   - *Afterwards the reader can* find saddles, and check that the path stays below the pass elsewhere
   - *Afterwards the reader can* explain why a wrong radius gives a true formula that is useless
   - *Needs* [Which place wins?](#large-parameter): The highest point on a real interval.
   - *Needs* [When does a round trip cost nothing?](#holomorphic): The integral does not depend on the path.
   - *Needs* [Where can such a function be largest?](#holomorphic): The absolute value has no peak, and so a point where the derivative is zero is a pass.
   - *Needs* [What does a circle know about its inside?](#holomorphic): Coefficients as integrals over a circle.
   - *Leads to* [What stands between light and dark?](#large-parameter): A path with two passes, and what the eye sees of it in a rainbow.
   - *Leads to* [Does the walker on the line come home?](probability.md#walks): The number of ways home, divided by $3^n$, is about $\frac{0.49}{\sqrt n}$. The sum of these chances is infinite, and so the walker comes home again and again.
   - *For the writer:* The wrong turn is to look for the highest point of the absolute value in the plane. There is none. The tool shows a circle with a radius to choose, the absolute value along it, and the true answer as a level. At the best radius the largest value along the circle is smallest. The theorem on large powers allows other weights, and then the best radius is not one. Do the coefficient of $z^n$ in $(1+z+z^2)^n$ in full and leave the general case to the atom.
9. **What stands between light and dark?** *(tangent)* **Exists:** `dev.ana.asymptotics.airy.inside-the-rainbow`. 1 atoms.
   - *Answer:* Airy's function. On one side two places where the phase stands still give two waves that add up to stripes. On the other side there is none, and the light falls off faster than exponentially. At the border the two places meet, and one function, a solution of $y''=xy$, leads from one side to the other.
   - *Opening:* Look at the inner side of a bright rainbow. Often there are more bows, narrow ones, green and purple, close together. The usual drawing with the refracted rays has no place for them. It ends with a sharp border, bright on one side and dark on the other. What does the light really do at the border?
   - *Afterwards the reader can* find the leading part of Airy's function on both sides
   - *Afterwards the reader can* explain how two waves of equal size make stripes, and calculate where the dark ones are
   - *Afterwards the reader can* read off from an equation where its solutions swing and where they grow or fall
   - *Needs* [Which way leads through the pass?](#large-parameter): Paths over passes.
   - *Needs* [What is left when almost everything cancels?](#large-parameter): One place where the phase stands still, and its turn by an eighth.
   - *Leads to* [What does a fast wave do in a medium that changes slowly?](#large-parameter): Far from the border one can solve the equation by a clock that runs unevenly.
   - *Leads to* [How does a body know that it must turn back?](physics.md#law-of-force): A body turns back where its energy is used up. In the quantum world the wave goes on a little behind this place, and Airy's function says how.
   - *For the writer:* The wrong turn is that the border is sharp, or that the light is brightest at the border. It is brightest a little inside. The dark places are near $-\bigl(\frac{3\pi(4k-1)}8\bigr)^{2/3}$, which is $2.32$ for the first zero $2.338$. Say that the bow of a real drop is this function up to scale only for drops that are not too small, and that this is told and not proved. Airy's work is of 1838.
10. **What does a fast wave do in a medium that changes slowly?** **Exists:** `dev.ana.asymptotics.liouville-green.turning-the-peg`. 1 atoms.
   - *Answer:* It keeps the quotient of its energy and its frequency. Its deflection follows the stiffness to the power minus one quarter. One sees this with a clock that runs with the phase. In its time the equation has a constant stiffness, up to a term that does not grow with the frequency.
   - *Opening:* A string sounds, and while it sounds somebody turns the peg, slowly, until the tone has risen by an octave. Nobody plucks it again, and we neglect that the tone dies away. Does the string swing as widely as before? Has its energy grown? The width is divided by $\sqrt2$, and the energy is doubled, whatever the hand does on the way, if it is slow and does not jerk.
   - *Afterwards the reader can* write down two nearly exact solutions of a linear equation with a large parameter
   - *Afterwards the reader can* bound the error, uniformly in time
   - *Afterwards the reader can* say where the method ends, namely where the stiffness is zero
   - *Needs* [What does an equation with many derivatives ask?](linear.md#exponential): The equation with constant stiffness.
   - *Needs* [How is a linear law of change solved?](linear.md#exponential): Variation of constants.
   - *Needs* [Why does nearly everything swing in the same way?](#first-equations): The swing and its energy.
   - *Leads to* [What stands between light and dark?](#large-parameter): At a place where the stiffness is zero the formula breaks down, and Airy's function takes over.
   - *Leads to* [Which tones does an uneven string have?](#two-ends): If both ends are held, the clock tells which frequencies fit, up to a small error. An uneven string sounds, far up, nearly like an even one.
   - *For the writer:* The wrong turn is that the energy stays the same because nobody plucks. The hand does work against the tension. Let the reader first try $u=a(t)\cos(\lambda S(t))$ and see which condition makes the terms with $\lambda$ cancel. That is how the power $-\frac14$ is found. A jump of the stiffness breaks the claim: at the middle of the swing or at its end the result differs.

<a id="thin-layers"></a>

### What if the small term cannot be left out?

1. **Where does the solution hurry?** 0 atoms.
   - *Missing, statement:* For the linear problem with a small positive coefficient before the second derivative and a coefficient of the first derivative that is bounded below by a positive number, the solution is close to the reduced solution outside a thin layer at one end, and the layer has the width of the small coefficient. The simplest boundary layer that can be proved in full.
2. **What if a motion has two clocks?** 1 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](#contraction) · [What does the sign of a slope say?](#derivative-first)

<a id="cheapest-heap"></a>

### What is the cheapest way to move a heap?

1. **What do prices prove about the cheapest plan?** 2 atoms.
   - *Needs, traced:* [What certifies that there is none?](linear.md#inequalities) · [Everybody has a list of candidates. When can all choose at once, each a different one?](combinatorics.md#matching-c)
   - *Missing, statement:* Kantorovich's duality: for a continuous cost on compact metric spaces the least cost of a plan is the greatest value of a pair of prices. The infinite form of the duality of linear programs.
2. **How far apart are two heaps?** 0 atoms.
   - *Missing, statement:* On a compact metric space the least cost of transport, with the distance as cost, is a metric for the convergence of laws. It gives the space of probability measures a geometry.
   - *Missing, statement:* Brenier's theorem: for the square of the distance and a source with a density, the cheapest plan is the gradient of a convex function. The theorem that joins transport to convexity and to the Monge–Ampère equation.
3. **Is the spreading of heat a way downhill?** *(tangent)* 1 atoms.
   - *Needs, traced:* [What are the three theorems?](#limit-integral) · [Which areas can be calculated?](#riemann-integral)
   - *Missing, statement:* The heat equation is the steepest descent of the entropy in the metric of transport with squared distance (Jordan, Kinderlehrer and Otto). May have to be quoted.

<a id="solitons"></a>

### Which waves survive a collision?

1. **Why does a lonely wave keep its shape?** 0 atoms.
   - *Missing, statement:* The travelling waves of the Korteweg–de Vries equation that vanish at infinity with their derivatives, and their speed as a function of their height. A calculation that shows the balance between steepening and spreading.
2. **What stays constant in a pair of operators that move together?** 0 atoms.
   - *Missing, statement:* If a self-adjoint family satisfies Lax's equation with a skew-adjoint partner that generates a unitary propagator, its spectrum does not change. It explains the infinitely many conserved quantities.
