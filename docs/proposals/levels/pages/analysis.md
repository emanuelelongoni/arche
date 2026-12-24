<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Analysis

A river: one source, the line without gaps; three channels, the derivative, the integral and the complex variable; and a delta where the equations are.

## The line and its limits

The source.

<a id="line-gaps"></a>

### What does it mean that the line has no gaps?

1. **What is missing between the fractions?** 6 atoms.
2. **In how many ways can one say it?** 6 atoms.

<a id="series"></a>

### When does an infinite sum have a value, and may its terms be moved?

1. **Which tests decide?** 7 atoms.
2. **May the terms be moved?** 4 atoms.
   - *Needs, traced:* [When can a wall be put between?](geometry.md#helly) · [Which tests decide?](#series)
3. **What does a power series do at its border?** 5 atoms.
4. **What is $e$?** 4 atoms.
   - *Needs, traced:* [What is missing between the fractions, and how is it added?](logic.md#numbers)
5. **How far can a divergent series be summed?** *(tangent)* 7 atoms.
   - *Needs, traced:* [Can polynomials imitate every function?](#function-limits)

<a id="continuity"></a>

### What does continuity force?

1. **Why is no value skipped?** 4 atoms.
2. **What does a closed interval give?** 2 atoms.
   - *Needs, traced:* [In how many ways can one say it?](#line-gaps)
3. **How bad can a function be?** *(tangent)* 6 atoms.
   - *Needs, traced:* [In how many ways can one say it?](#line-gaps) · [What is missing between the fractions?](#line-gaps)

<a id="function-limits"></a>

### What survives when functions converge, and what is lost?

1. **Why is uniform convergence the right notion?** 3 atoms.
   - *Needs, traced:* [Why are area and slope inverse to each other?](#riemann-integral)
2. **Can polynomials imitate every function?** 5 atoms.

<a id="contraction"></a>

### When does repeating a step lead to a solution?

When the step brings any two points closer by one common factor below 1, and nothing is missing from the space. Then there is exactly one point that the step leaves alone, every start leads to it, and one knows how far one still is. The points need not be numbers. For functions the same theorem says that a law of change, if it depends on the place without sudden changes, and a starting point fix what follows, at least for a while.

*What belongs here.* A reading belongs if it solves an equation by repeating a map and proves from distances alone that this must work. Fixed points found by compactness, convexity or topology belong elsewhere.

1. **When does repeating a step lead to a solution?** **Exists:** `dev.ana.contract.banach.repeating-a-step`. 1 atoms.
   - *Answer:* When one factor $q < 1$ serves for all pairs of points and the space is complete and not empty. The steps shrink like a geometric series, so the walk settles, and completeness gives it a place to settle on. If every two points come closer, but with no common factor, there may be no fixed point.
   - *Opening:* Halve a number and add 1, again and again. Wherever you begin, you are drawn to 2. Double and subtract 2, and you run away from the solution, though it is again 2.
   - *Afterwards the reader can* decide whether a map is a contraction, by two points or by an argument for all pairs
   - *Afterwards the reader can* prove the theorem in two ways, and say where completeness and where the common factor are used
   - *Afterwards the reader can* bound the error of an approximate solution without knowing how it was found
   - *Afterwards the reader can* build a step for a given equation
   - *Leads to* [When does a law of change fix the future?](#contraction): The points become functions, and the step becomes an integral.
   - *Leads to* [What do fixed points know about the space?](#contraction): One asks whether the hypotheses can be weakened, and what the theorem says about the space.
2. **What do fixed points know about the space?** 3 atoms.
   - *Answer:* Whether something is missing from it. If every contraction of every nonempty closed subset has a fixed point, the space is complete. On a compact space it is enough that any two points come closer, because then some point moves least. And it is enough that some power of the map is a contraction.
   - *Opening:* The map $x + \frac1x$ on the numbers from 1 on brings any two points closer and has no fixed point. On a bounded closed interval no such map can be found. What does the interval have that the half-line lacks?
   - *Afterwards the reader can* find the point that moves least, and prove that it does not move
   - *Afterwards the reader can* build a contraction without a fixed point from a Cauchy sequence without a limit
   - *Afterwards the reader can* pass from a fixed point of a power to one of the map
   - *Needs* [When does repeating a step lead to a solution?](#contraction): The theorem whose hypotheses are examined.
3. **How does Newton's method find a root?** 3 atoms.
   - *Answer:* It replaces the curve by its tangent and solves that instead. Near a zero with nonzero derivative the new error is at most a constant times the square of the old one, so the number of correct digits roughly doubles. A start that is not near may lead elsewhere or nowhere. For a quadratic polynomial over the complex numbers one can say which start leads where.
   - *Opening:* To find $\sqrt2$, take the mean of $x$ and $\frac2x$, and repeat. From 1 you get $\frac32$, then $\frac{17}{12}$, then $\frac{577}{408}$, whose square is off by less than 0.00001.
   - *Afterwards the reader can* carry out the method and bound its error
   - *Afterwards the reader can* tell a step that divides the error from one that squares it
   - *Afterwards the reader can* find a coordinate in which the method for a quadratic polynomial is squaring
   - *Afterwards the reader can* lift a simple root from one modulus $p$ to all powers of $p$
   - *Needs* [When does repeating a step lead to a solution?](#contraction): What a fixed factor gives, so that one sees what squaring the error adds.
   - *For the writer:* The last statement measures nearness by powers of a prime. Say so before using it, and give one worked case, such as a square root of 2 modulo powers of 7.
4. **When does a law of change fix the future?** 6 atoms.
   - *Answer:* When the speed is continuous and depends on the place at most in proportion: $|F(t,x) - F(t,y)| \le L|x - y|$. Then a start has one future, for a time that one can name, and two futures part at most exponentially. If the speed is only continuous, there is a future, but there may be many.
   - *Opening:* Let the speed at the place $x$ be $3x^{2/3}$, and start at 0. One may stay at 0 for ever. One may also stay for a while, for as long as one likes, and then leave.
   - *Afterwards the reader can* turn a differential equation with a starting value into a fixed point problem
   - *Afterwards the reader can* check the hypothesis of the theorem, or find where it fails
   - *Afterwards the reader can* bound how far two solutions can part
   - *Needs* [When does repeating a step lead to a solution?](#contraction): The theorem, used for a space of functions.
   - *Helped by* [What do fixed points know about the space?](#contraction): A power that contracts is what works for Volterra's equation.
5. **How many theorems is one contraction?** *(bridge)* 5 atoms.
   - *Answer:* Many. Choose the space and the step, and the same proof gives the inverse of a matrix near the identity, the local inverse of a differentiable map, a root in the $p$-adic integers, and a set made of smaller copies of itself. What changes is what a point is and what near means.
   - *Opening:* To invert a number near 1 one can use $1 + a + a^2 + \cdots$ in place of $\frac1{1-a}$. Read $a$ as a matrix, and nothing in the proof changes.
   - *Afterwards the reader can* name the space, the distance, the step and the factor in each of the theorems
   - *Afterwards the reader can* judge whether a new equation can be brought into this form
   - *Needs* [When does repeating a step lead to a solution?](#contraction): The one theorem that is used each time.
   - *Helped by* [How does Newton's method find a root?](#contraction): The step is a simplified form of Newton's.
   - *Helped by* [When does a law of change fix the future?](#contraction): The first case in which the points are functions.
   - Joins: [When can an equation be solved for some of its variables?](#implicit) · [What can be solved in power series that could not be solved before?](rings.md#completion) · [What dimension has a set that repeats itself?](dynamics.md#fractals) · [What does rounding do to an answer?](linear.md#numerics)
   - *For the writer:* Of the statement on self-similar sets only the existence and uniqueness of the set belong here, not its dimension.

## The derivative

The first channel.

<a id="derivative-first"></a>

### What does the derivative know about the function?

1. **What are the rules?** 5 atoms.
2. **What does its sign say?** 5 atoms.
   - *Needs, traced:* [What are the rules?](#derivative-first)
3. **How well does a polynomial follow a function?** 3 atoms.
   - *Needs, traced:* [What are the rules?](#derivative-first) · [What can be calculated?](#riemann-integral) · [Why are area and slope inverse to each other?](#riemann-integral)

<a id="implicit"></a>

### When can an equation be solved for some of its variables?

1. **What does an invertible derivative give?** 4 atoms.
   - *Needs, traced:* [Why is no value skipped?](#continuity) · [When does repeating a step lead to a solution?](#contraction) · [What are the rules?](#derivative-first)
2. **What is a best point on a surface?** 2 atoms.
   - *Needs, traced:* [When can a wall be put between?](geometry.md#helly) · [What does an invertible derivative give?](#implicit) · [What does the slope promise?](#optimise)

<a id="inequalities-ana"></a>

### Which inequalities are worth knowing by heart?

1. **What does convexity give for nothing?** 7 atoms.
   - *Needs, traced:* [What does its sign say?](#derivative-first) · [What is $e$?](#series)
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

1. **Why are area and slope inverse to each other?** 6 atoms.
   - *Needs, traced:* [What does a closed interval give?](#continuity)
2. **What can be calculated?** 4 atoms.
   - *Needs, traced:* [What are the rules?](#derivative-first) · [In how many ways can one say it?](#line-gaps) · [What is missing between the fractions, and how is it added?](logic.md#numbers) · [Why are area and slope inverse to each other?](#riemann-integral)
3. **How is a sum compared with an integral?** 5 atoms.
   - *Needs, traced:* [What can be calculated?](#riemann-integral)

<a id="measure"></a>

### What can be measured, and what cannot?

1. **What is length for a complicated set?** 7 atoms.
2. **Which sets have no length?** 4 atoms.
   - *Needs, traced:* [What is length for a complicated set?](#measure)
3. **What does a determinant do to volume?** 3 atoms.
   - *Needs, traced:* [May one integrate in either order?](#limit-integral) · [What are the three theorems?](#limit-integral) · [What is length for a complicated set?](#measure)
4. **How large is a set of measure zero?** *(tangent)* 6 atoms.

<a id="limit-integral"></a>

### When may a limit pass through an integral?

1. **What are the three theorems?** 4 atoms.
   - *Needs, traced:* [What is length for a complicated set?](#measure)
2. **How close is almost everywhere to everywhere?** 4 atoms.
   - *Needs, traced:* [How bad can a function be?](#continuity) · [In how many ways can one say it?](#line-gaps) · [What is length for a complicated set?](#measure)
3. **May one integrate in either order?** 4 atoms.
   - *Needs, traced:* [Why do the coefficients determine the function?](#fourier-series) · [What does convexity give for nothing?](#inequalities-ana) · [What are the three theorems?](#limit-integral) · [What is length for a complicated set?](#measure)

<a id="averages"></a>

### When is a function recovered from its averages?

1. **What do small averages say?** 4 atoms.
   - *Needs, traced:* [May one integrate in either order?](#limit-integral) · [What is length for a complicated set?](#measure)
2. **When is a function the integral of its derivative?** 2 atoms.
   - *Needs, traced:* [What do small averages say?](#averages) · [May one integrate in either order?](#limit-integral) · [What are the three theorems?](#limit-integral)

## One complex variable

The third channel.

<a id="holomorphic"></a>

### Why does one complex derivative on an open set give all the others?

1. **What does complex differentiability say about directions?** 4 atoms.
   - *Needs, traced:* [What does a power series do at its border?](#series) · [Which tests decide?](#series)
2. **What does a circle know about its inside?** 5 atoms.
   - *Needs, traced:* [Why is uniform convergence the right notion?](#function-limits) · [What does complex differentiability say about directions?](#holomorphic)
3. **How rigid is such a function?** 5 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](#holomorphic)

<a id="residues"></a>

### What does an integral round a loop pick up?

1. **What happens near a hole?** 2 atoms.
   - *Needs, traced:* [How rigid is such a function?](#holomorphic) · [What does a circle know about its inside?](#holomorphic)
2. **How does an integral count zeros?** 3 atoms.
   - *Needs, traced:* [Why is no value skipped?](#continuity) · [How rigid is such a function?](#holomorphic) · [What happens near a hole?](#residues)
3. **Which definite integrals fall to residues?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](#continuation) · [What is the Gamma function?](#continuation) · [What does a circle know about its inside?](#holomorphic) · [What happens near a hole?](#residues)
   - *Missing, example:* Four integrals by residues: a rational function, a Fourier integral, a keyhole, a sum over integers. The reading exists to teach a method and has no worked cases.

<a id="continuation"></a>

### How far can a function be continued beyond its power series?

1. **What do functions with given zeros and poles look like?** 6 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](#holomorphic)
2. **What is the Gamma function?** 5 atoms.
3. **Why has the zeta function a symmetry?** 3 atoms.
   - *Needs, traced:* [What does smoothness do to coefficients?](#fourier-series) · [What are the three theorems?](#limit-integral) · [How is a sum compared with an integral?](#riemann-integral) · [What can be calculated?](#riemann-integral)
4. **Can a holomorphic function be imitated by polynomials?** *(tangent)* 1 atoms.
   - *Needs, traced:* [What does complex differentiability say about directions?](#holomorphic) · [What happens near a hole?](#residues)
5. **When do two paths continue a function to the same value?** 0 atoms.
   - *Missing, statement:* The monodromy theorem for analytic continuation along paths. The word "continued" in the question has no theorem.

<a id="conformal"></a>

### When can one region be carried onto another without changing angles?

1. **When do families of functions have limits?** 3 atoms.
   - *Needs, traced:* [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [How rigid is such a function?](#holomorphic) · [What does a circle know about its inside?](#holomorphic) · [How does an integral count zeros?](#residues)
2. **Why can every simply connected region become a disc?** 2 atoms.
   - *Needs, traced:* [When do families of functions have limits?](#conformal) · [What do functions with given zeros and poles look like?](#continuation) · [How rigid is such a function?](#holomorphic)
3. **What can a function omit?** 3 atoms.
   - *Needs, traced:* [When do families of functions have limits?](#conformal) · [What do functions with given zeros and poles look like?](#continuation) · [What does a circle know about its inside?](#holomorphic) · [How does an integral count zeros?](#residues)
4. **How distorted can the image of a disc be?** 7 atoms.
   - *Needs, traced:* [When do families of functions have limits?](#conformal) · [How rigid is such a function?](#holomorphic) · [What does a circle know about its inside?](#holomorphic)
5. **How are all injective functions grown?** *(tangent)* 5 atoms.
   - *Needs, traced:* [How distorted can the image of a disc be?](#conformal) · [When do families of functions have limits?](#conformal) · [How rigid is such a function?](#holomorphic) · [What does a circle know about its inside?](#holomorphic)

<a id="zeros"></a>

### What do the zeros of a function say about it as a whole?

1. **How many zeros can a bounded function have?** 4 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](#continuation) · [How rigid is such a function?](#holomorphic) · [What does a circle know about its inside?](#holomorphic) · [What are the three theorems?](#limit-integral)
2. **How does a function in the disc factor?** 4 atoms.
   - *Needs, traced:* [What do small averages say?](#averages) · [Are there enough continuous linear measurements?](#banach) · [What does convergence of laws mean?](probability.md#bell) · [What do functions with given zeros and poles look like?](#continuation) · [What can be built from waves?](#fourier-series) · [May one integrate in either order?](#limit-integral) · [What are the three theorems?](#limit-integral) · [How many zeros can a bounded function have?](#zeros)
3. **What do boundary values allow?** *(tangent)* 7 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [What do functions with given zeros and poles look like?](#continuation) · [How rigid is such a function?](#holomorphic) · [How does a function in the disc factor?](#zeros) · [How many zeros can a bounded function have?](#zeros)
4. **How much of an entire function do its zeros and its growth decide?** 0 atoms.
   - *Missing, statement:* Hadamard's factorisation of entire functions of finite order. Needed for the zeta function and for the sine; the library has Weierstrass products only.

<a id="several-complex"></a>

### What changes with a second complex variable?

1. **Why are holes filled automatically?** 3 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](#holomorphic) · [What does complex differentiability say about directions?](#holomorphic)
2. **What is known from the linear part?** *(tangent)* 2 atoms.
   - *Needs, traced:* [How rigid is such a function?](#holomorphic) · [What does a circle know about its inside?](#holomorphic) · [How does an integral count zeros?](#residues) · [What happens near a hole?](#residues) · [Why are holes filled automatically?](#several-complex)

<a id="elliptic-functions"></a>

### Which functions repeat in two directions?

1. **What does double periodicity force?** 5 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](#continuation) · [What does a circle know about its inside?](#holomorphic)
2. **How did Gauss compute a length with two means?** *(bridge)* 1 atoms.
   - *Needs, traced:* [What does convexity give for nothing?](#inequalities-ana)

## Waves

Taking a function apart into frequencies.

<a id="fourier-series"></a>

### Of which pure waves is a function made?

1. **Why do the coefficients determine the function?** 5 atoms.
   - *Needs, traced:* [What does a closed interval give?](#continuity)
2. **What does smoothness do to coefficients?** 4 atoms.
   - *Needs, traced:* [Why do the coefficients determine the function?](#fourier-series) · [Why is uniform convergence the right notion?](#function-limits) · [What can be calculated?](#riemann-integral)
3. **What can be built from waves?** 4 atoms.
   - *Needs, traced:* [What does a closed interval give?](#continuity) · [What does smoothness do to coefficients?](#fourier-series) · [Why do the coefficients determine the function?](#fourier-series) · [Why is uniform convergence the right notion?](#function-limits)

<a id="fourier-converge"></a>

### When does a Fourier series give the function back?

1. **What does the partial sum see?** 4 atoms.
   - *Needs, traced:* [Why do the coefficients determine the function?](#fourier-series) · [May one integrate in either order?](#limit-integral)
2. **What can go wrong?** 4 atoms.
   - *Needs, traced:* [What do small averages say?](#averages) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [What are the three theorems?](#limit-integral)
3. **What if most frequencies are missing?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does smoothness do to coefficients?](#fourier-series)
4. **Does the series converge at almost every point?** 0 atoms.
   - *Missing, statement:* Carleson's theorem (quoted), and the theorem of M. Riesz on convergence in $L^p$ (proved). The question's answer in the mean; the Hilbert transform is held.

<a id="fourier-transform"></a>

### What becomes of the waves on the whole line?

1. **How is a function recovered from its transform?** 5 atoms.
   - *Needs, traced:* [May one integrate in either order?](#limit-integral)
2. **What does summing over the integers connect?** 5 atoms.
   - *Needs, traced:* [Why do the coefficients determine the function?](#fourier-series) · [How is a function recovered from its transform?](#fourier-transform)
3. **What is the same in every Fourier transform?** *(bridge)* 9 atoms.
   - Joins: [What do its maps to the circle know about an abelian group?](groups.md#duality-ab) · [Of which pure waves is a function made?](#fourier-series) · [What is gained by looking at all places at once?](numbers.md#adeles)

<a id="uncertainty"></a>

### Why can a function and its frequencies not both be concentrated?

1. **What does it cost to be narrow?** 4 atoms.
   - *Needs, traced:* [When is a function the integral of its derivative?](#averages) · [Which operators are almost finite?](#compact-operators) · [Why do the coefficients determine the function?](#fourier-series) · [How is a function recovered from its transform?](#fourier-transform) · [May one integrate in either order?](#limit-integral) · [Where does a scaling function come from?](#wavelets)
2. **What happens on a finite group?** *(bridge)* 4 atoms.
   - *Needs, traced:* [How is a determinant computed cleverly?](linear.md#determinant)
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
   - *Needs, traced:* [What do small averages say?](#averages) · [May one integrate in either order?](#limit-integral) · [What are the three theorems?](#limit-integral) · [What do boundary values allow?](#zeros)
2. **What does the simplest singular integral do?** 3 atoms.
   - *Needs, traced:* [What do small averages say?](#averages) · [How is a function recovered from its transform?](#fourier-transform) · [How is a product of sums bounded?](#inequalities-ana) · [May one integrate in either order?](#limit-integral) · [How does one operator bound follow from two others?](#multipliers)
3. **How are bilinear forms bounded?** *(tangent)* 6 atoms.
   - *Needs, traced:* [How is a product of sums bounded?](#inequalities-ana) · [What does convexity give for nothing?](#inequalities-ana) · [May one integrate in either order?](#limit-integral) · [What does a determinant do to volume?](#measure) · [How does one operator bound follow from two others?](#multipliers)
4. **How rough may a multiplier be?** 0 atoms.
   - *Missing, statement:* The multiplier theorem of Mikhlin and Hörmander. The title question. The library has the Hilbert transform and Calderón–Zygmund's decomposition.

<a id="oscillation"></a>

### What does curvature do to a wave?

1. **What remains when everything else cancels?** 5 atoms.
   - *Needs, traced:* [What are the three theorems?](#limit-integral) · [What can be calculated?](#riemann-integral)
2. **How large are the coefficients of a large power?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What are the three theorems?](#limit-integral) · [What can be calculated?](#riemann-integral)
3. **Can a Fourier transform be restricted to a sphere?** 0 atoms.
   - *Missing, statement:* The restriction theorem of Stein and Tomas for the circle or sphere. The atlas's question about curvature; oscillating integrals prepare it.

## Infinitely many dimensions

Linear algebra with limits.

<a id="banach"></a>

### What goes wrong in infinitely many dimensions?

1. **What is no longer compact?** 4 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [What does compactness mean for a distance?](topology.md#compact) · [Why are products of compact spaces compact?](topology.md#compact) · [In how many ways can one say it?](#line-gaps)
2. **What does completeness force on a family of operators?** 3 atoms.
   - *Needs, traced:* [What exists because most things are like it?](topology.md#baire)
3. **Are there enough continuous linear measurements?** 8 atoms.
4. **What do convex compact sets look like?** 4 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [What is no longer compact?](#banach) · [What follows from the bare fact that a sphere cannot be shrunk to a point?](topology.md#homology)

<a id="compact-operators"></a>

### Which operators on a Hilbert space have enough eigenvectors?

1. **Which operators are almost finite?** 4 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [May one integrate in either order?](#limit-integral) · [How is the shadow of a vector computed?](linear.md#nearest)
2. **What can be known about an operator by counting solutions?** 5 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [Which operators are almost finite?](#compact-operators) · [What does an invertible derivative give?](#implicit)
3. **What does the index count?** *(tangent)* 6 atoms.
   - *Needs, traced:* [What can be known about an operator by counting solutions?](#compact-operators) · [Which operators are almost finite?](#compact-operators)

<a id="spectral-ana"></a>

### What replaces eigenvectors when there are none?

1. **Why is a spectrum never empty?** 4 atoms.
   - *Needs, traced:* [What can go wrong?](#fourier-converge) · [What does a circle know about its inside?](#holomorphic) · [What does an invertible derivative give?](#implicit)
2. **What is a function of an operator?** 3 atoms.
   - *Needs, traced:* [Why are products of compact spaces compact?](topology.md#compact) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [Why is a spectrum never empty?](#spectral-ana)
3. **What is a self-adjoint operator when it is not bounded?** 6 atoms.
4. **What does the spectral theorem say for all of them?** 3 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [Which operators are almost finite?](#compact-operators) · [Why do unitary motions come from self-adjoint operators?](#evolution) · [Why do the coefficients determine the function?](#fourier-series) · [May one integrate in either order?](#limit-integral) · [What is a self-adjoint operator when it is not bounded?](#spectral-ana)

<a id="operator-algebras"></a>

### When does an algebra of operators come from a space?

1. **When does an algebra come from functions?** 6 atoms.
   - *Needs, traced:* [Why is a spectrum never empty?](#spectral-ana)
2. **What does positivity do?** 5 atoms.
   - *Needs, traced:* [When does an algebra come from functions?](#operator-algebras) · [What is a function of an operator?](#spectral-ana)
3. **What does one isometry generate?** 3 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [Which operators are almost finite?](#compact-operators) · [Why do the coefficients determine the function?](#fourier-series) · [When does an algebra come from functions?](#operator-algebras) · [What is a function of an operator?](#spectral-ana)
4. **What do commutants see?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [What does positivity do?](#operator-algebras) · [When does an algebra come from functions?](#operator-algebras)

## The equations

The delta: differential equations and best functions.

<a id="heat-wave"></a>

### How does heat forget, and how does a wave remember?

1. **What does the boundary know about the inside?** 6 atoms.
2. **How does heat spread?** 3 atoms.
   - *Needs, traced:* [Does such a motion exist?](probability.md#brownian) · [Why do the coefficients determine the function?](#fourier-series) · [Why is uniform convergence the right notion?](#function-limits) · [What are the three theorems?](#limit-integral) · [What can be calculated?](#riemann-integral)
3. **How does a string sound?** 3 atoms.
   - *Needs, traced:* [Why do the coefficients determine the function?](#fourier-series) · [Why are area and slope inverse to each other?](#riemann-integral)
4. **When does a smooth solution stop being smooth?** 1 atoms.
   - *Needs, traced:* [What does an invertible derivative give?](#implicit)
   - *Missing, statement:* Weak solutions of a scalar conservation law: the jump condition, and why an entropy condition is needed. The last reading ends at the breaking and cannot go on.
5. **What does a charge want?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What does the boundary know about the inside?](#heat-wave)

<a id="distributions"></a>

### What can it mean to solve an equation without differentiating?

1. **What is a distribution?** 5 atoms.
2. **What does one point source solve?** 3 atoms.
   - *Needs, traced:* [What is a distribution?](#distributions) · [What does the boundary know about the inside?](#heat-wave) · [What are the three theorems?](#limit-integral) · [What does a determinant do to volume?](#measure)
3. **What is a weak derivative worth?** 4 atoms.
   - *Needs, traced:* [What is a distribution?](#distributions) · [How is a product of sums bounded?](#inequalities-ana) · [Why the ball?](geometry.md#isoperimetric)
4. **When does a weak solution exist?** 3 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](#banach) · [Which operators are almost finite?](#compact-operators) · [When does repeating a step lead to a solution?](#contraction) · [What is a distribution?](#distributions) · [What is a weak derivative worth?](#distributions) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces)
5. **Why are some solutions smoother than anyone asked?** 2 atoms.
   - *Needs, traced:* [What do small averages say?](#averages) · [What is a distribution?](#distributions) · [What does the boundary know about the inside?](#heat-wave) · [What does a determinant do to volume?](#measure)
   - *Missing, statement:* Interior regularity for weak solutions of the Laplace equation with a source in $H^k$. The last reading has the harmonic case only.

<a id="evolution"></a>

### When does an operator generate a motion?

1. **What is the exponential of an unbounded operator?** 4 atoms.
2. **What do these motions do in the long run?** 4 atoms.
   - *Needs, traced:* [Does such a motion exist?](probability.md#brownian) · [What is the exponential of an unbounded operator?](#evolution)
3. **Why do unitary motions come from self-adjoint operators?** 1 atoms.
   - *Needs, traced:* [What is the exponential of an unbounded operator?](#evolution)

<a id="best-function"></a>

### When is there a best function?

1. **What equation must a best function satisfy?** 5 atoms.
2. **Is there a best one at all?** 3 atoms.
   - *Needs, traced:* [When is a function the integral of its derivative?](#averages) · [What is no longer compact?](#banach) · [What equation must a best function satisfy?](#best-function) · [When does a law of change fix the future?](#contraction) · [Why is uniform convergence the right notion?](#function-limits) · [What does the slope promise?](#optimise)
3. **When does a continuous symmetry give a conserved quantity?** *(bridge)* 3 atoms.
   - *Needs, traced:* [What equation must a best function satisfy?](#best-function) · [When does a law of change fix the future?](#contraction)
   - Joins: [What stays constant while everything moves?](physics.md#conserved) · [Why does a motion make its action stationary?](physics.md#action)

<a id="control"></a>

### How does one steer a system?

1. **What can be reached and what can be seen?** 6 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [What is the cheapest way?](#control) · [What do the powers of a matrix do in the long run?](linear.md#exponential)
2. **What is the cheapest way?** 3 atoms.
   - *Needs, traced:* [When does a law of change fix the future?](#contraction) · [How is a linear law of change solved?](linear.md#exponential) · [What do the powers of a matrix do in the long run?](linear.md#exponential)
3. **What is the fastest way?** 3 atoms.
   - *Needs, traced:* [Why does an operator satisfy its own polynomial?](linear.md#annihilate) · [Are there enough continuous linear measurements?](#banach) · [What can be reached and what can be seen?](#control) · [How is a linear law of change solved?](linear.md#exponential) · [What are the three theorems?](#limit-integral)

<a id="optimise"></a>

### How fast can one walk downhill?

1. **What does the slope promise?** 4 atoms.
2. **What can be done with noise?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does the slope promise?](#optimise)

<a id="orthogonal-polys"></a>

### Which polynomials belong to a weight?

1. **How does orthogonality make a recursion?** 6 atoms.
   - *Needs, traced:* [Why has a symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
2. **What do moments determine?** 3 atoms.
   - *Needs, traced:* [What does convergence of laws mean?](probability.md#bell) · [Can polynomials imitate every function?](#function-limits) · [How does orthogonality make a recursion?](#orthogonal-polys) · [Why are area and slope inverse to each other?](#riemann-integral)
3. **Where should one sample a function?** *(tangent)* 5 atoms.
   - *Needs, traced:* [Which values determine a polynomial?](rings.md#polynomials)
