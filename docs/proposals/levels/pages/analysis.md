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

After: [What does it mean that the line has no gaps?](#line-gaps)

Together with: [What survives when functions converge, and what is lost?](#function-limits)

1. **Which tests decide?** 7 atoms.
2. **May the terms be moved?** 4 atoms.
3. **What does a power series do at its border?** 5 atoms.
4. **What is $e$?** 4 atoms.
5. **How far can a divergent series be summed?** *(tangent)* 7 atoms.

<a id="continuity"></a>

### What does continuity force?

After: [What does it mean that the line has no gaps?](#line-gaps)

1. **Why is no value skipped?** 4 atoms.
2. **What does a closed interval give?** 2 atoms.
3. **How bad can a function be?** *(tangent)* 6 atoms.

<a id="function-limits"></a>

### What survives when functions converge, and what is lost?

After: [What does an integral add up?](#riemann-integral) · [When does an infinite sum have a value, and may its terms be moved?](#series)

1. **Why is uniform convergence the right notion?** 3 atoms.
2. **Can polynomials imitate every function?** 5 atoms.

<a id="contraction"></a>

### When does repeating a step lead to a solution?

After: [What does an integral add up?](#riemann-integral) · [What does the derivative know about the function?](#derivative-first) · [When do the maps between two spaces form a space?](topology.md#function-spaces)

1. **Why has a contraction a fixed point?** 4 atoms.
2. **How does Newton's method find a root?** 3 atoms.
3. **When does a law of change fix the future?** 5 atoms.
4. **How many theorems is one contraction?** *(bridge)* 7 atoms.
   - Joins: [When can an equation be solved for some of its variables?](#implicit) · [What can be solved in power series that could not be solved before?](rings.md#completion) · [What dimension has a set that repeats itself?](dynamics.md#fractals) · [What does rounding do to an answer?](linear.md#numerics)

## The derivative

The first channel.

<a id="derivative-first"></a>

### What does the derivative know about the function?

After: [What does continuity force?](#continuity)

Together with: [What does an integral add up?](#riemann-integral)

1. **What are the rules?** 5 atoms.
2. **What does its sign say?** 5 atoms.
3. **How well does a polynomial follow a function?** 3 atoms.

<a id="implicit"></a>

### When can an equation be solved for some of its variables?

After: [When does repeating a step lead to a solution?](#contraction)

1. **What does an invertible derivative give?** 4 atoms.
2. **What is a best point on a surface?** 2 atoms.

<a id="inequalities-ana"></a>

### Which inequalities are worth knowing by heart?

After: [When does an infinite sum have a value, and may its terms be moved?](#series) · [When may a limit pass through an integral?](#limit-integral) · [What does the derivative know about the function?](#derivative-first)

1. **What does convexity give for nothing?** 7 atoms.
2. **How is a product of sums bounded?** 8 atoms.
3. **What does a derivative control?** *(tangent)* 8 atoms.
4. **How many inequalities are Jensen's in disguise?** *(bridge)* 5 atoms.
   - Joins: [How far can a message be squeezed?](probability.md#entropy)

## Measure and integral

The second channel.

<a id="riemann-integral"></a>

### What does an integral add up?

After: [What does continuity force?](#continuity) · [What does the derivative know about the function?](#derivative-first) · [What does it mean that the line has no gaps?](#line-gaps)

1. **Why are area and slope inverse to each other?** 6 atoms.
2. **What can be calculated?** 4 atoms.
3. **How is a sum compared with an integral?** 5 atoms.

<a id="measure"></a>

### What can be measured, and what cannot?

Together with: [When may a limit pass through an integral?](#limit-integral)

1. **What is length for a complicated set?** 7 atoms.
2. **Which sets have no length?** 4 atoms.
3. **What does a determinant do to volume?** 3 atoms.
4. **How large is a set of measure zero?** *(tangent)* 6 atoms.

<a id="limit-integral"></a>

### When may a limit pass through an integral?

After: [What can be measured, and what cannot?](#measure)

1. **What are the three theorems?** 4 atoms.
2. **How close is almost everywhere to everywhere?** 4 atoms.
3. **May one integrate in either order?** 4 atoms.

<a id="averages"></a>

### When is a function recovered from its averages?

After: [When may a limit pass through an integral?](#limit-integral) · [What can be measured, and what cannot?](#measure)

1. **What do small averages say?** 4 atoms.
2. **When is a function the integral of its derivative?** 2 atoms.

## One complex variable

The third channel.

<a id="holomorphic"></a>

### Why does one complex derivative on an open set give all the others?

After: [What survives when functions converge, and what is lost?](#function-limits) · [When does an infinite sum have a value, and may its terms be moved?](#series)

1. **What does complex differentiability say about directions?** 4 atoms.
2. **What does a circle know about its inside?** 5 atoms.
3. **How rigid is such a function?** 5 atoms.

<a id="residues"></a>

### What does an integral round a loop pick up?

After: [Why does one complex derivative on an open set give all the others?](#holomorphic)

Together with: [How far can a function be continued beyond its power series?](#continuation)

1. **What happens near a hole?** 2 atoms.
2. **How does an integral count zeros?** 3 atoms.
3. **Which definite integrals fall to residues?** *(tangent)* 2 atoms.
   - *Missing, example:* Four integrals by residues: a rational function, a Fourier integral, a keyhole, a sum over integers. The reading exists to teach a method and has no worked cases.

<a id="continuation"></a>

### How far can a function be continued beyond its power series?

After: [Why does one complex derivative on an open set give all the others?](#holomorphic) · [What does an integral add up?](#riemann-integral) · [Of which pure waves is a function made?](#fourier-series) · [What survives when functions converge, and what is lost?](#function-limits) · [When may a limit pass through an integral?](#limit-integral) · [What does an integral round a loop pick up?](#residues)

1. **What do functions with given zeros and poles look like?** 6 atoms.
2. **What is the Gamma function?** 5 atoms.
3. **Why has the zeta function a symmetry?** 3 atoms.
4. **Can a holomorphic function be imitated by polynomials?** *(tangent)* 1 atoms.
   - *Missing, statement:* The monodromy theorem for analytic continuation along paths. The word "continued" in the question has no theorem.

<a id="conformal"></a>

### When can one region be carried onto another without changing angles?

After: [Why does one complex derivative on an open set give all the others?](#holomorphic) · [What does an integral round a loop pick up?](#residues) · [How far can a function be continued beyond its power series?](#continuation) · [When does repeating a step lead to a solution?](#contraction) · [What can be measured, and what cannot?](#measure)

1. **When do families of functions have limits?** 3 atoms.
2. **Why can every simply connected region become a disc?** 2 atoms.
3. **What can a function omit?** 3 atoms.
4. **How distorted can the image of a disc be?** 7 atoms.
5. **How are all injective functions grown?** *(tangent)* 5 atoms.

<a id="zeros"></a>

### What do the zeros of a function say about it as a whole?

After: [How far can a function be continued beyond its power series?](#continuation) · [Why does one complex derivative on an open set give all the others?](#holomorphic) · [When may a limit pass through an integral?](#limit-integral) · [What goes wrong in infinitely many dimensions?](#banach) · [Which operators have perpendicular eigenvectors?](linear.md#spectral)

1. **How many zeros can a bounded function have?** 4 atoms.
2. **How does a function in the disc factor?** 4 atoms.
3. **What do boundary values allow?** *(tangent)* 7 atoms.
   - *Missing, statement:* Hadamard's factorisation of entire functions of finite order. Needed for the zeta function and for the sine; the library has Weierstrass products only.

<a id="several-complex"></a>

### What changes with a second complex variable?

After: [Why does one complex derivative on an open set give all the others?](#holomorphic)

1. **Why are holes filled automatically?** 3 atoms.
2. **What is known from the linear part?** *(tangent)* 2 atoms.

<a id="elliptic-functions"></a>

### Which functions repeat in two directions?

After: [How far can a function be continued beyond its power series?](#continuation) · [Why does one complex derivative on an open set give all the others?](#holomorphic)

1. **What does double periodicity force?** 5 atoms.
2. **How did Gauss compute a length with two means?** *(bridge)* 1 atoms.

## Waves

Taking a function apart into frequencies.

<a id="fourier-series"></a>

### Of which pure waves is a function made?

After: [What does continuity force?](#continuity) · [What survives when functions converge, and what is lost?](#function-limits)

1. **Why do the coefficients determine the function?** 5 atoms.
2. **What does smoothness do to coefficients?** 4 atoms.
3. **What can be built from waves?** 4 atoms.

<a id="fourier-converge"></a>

### When does a Fourier series give the function back?

After: [Of which pure waves is a function made?](#fourier-series) · [When may a limit pass through an integral?](#limit-integral)

1. **What does the partial sum see?** 4 atoms.
2. **What can go wrong?** 4 atoms.
3. **What if most frequencies are missing?** *(tangent)* 3 atoms.
   - *Missing, statement:* Carleson's theorem (quoted), and the theorem of M. Riesz on convergence in $L^p$ (proved). The question's answer in the mean; the Hilbert transform is held.

<a id="fourier-transform"></a>

### What becomes of the waves on the whole line?

After: [When may a limit pass through an integral?](#limit-integral) · [Of which pure waves is a function made?](#fourier-series)

1. **How is a function recovered from its transform?** 5 atoms.
2. **What does summing over the integers connect?** 5 atoms.
3. **What is the same in every Fourier transform?** *(bridge)* 9 atoms.
   - Joins: [What do its maps to the circle know about an abelian group?](groups.md#duality-ab) · [Of which pure waves is a function made?](#fourier-series) · [What is gained by looking at all places at once?](numbers.md#adeles)

<a id="uncertainty"></a>

### Why can a function and its frequencies not both be concentrated?

After: [What becomes of the waves on the whole line?](#fourier-transform) · [When is a function recovered from its averages?](#averages)

Together with: [Is there a better alphabet than waves?](#wavelets)

1. **What does it cost to be narrow?** 4 atoms.
2. **What happens on a finite group?** *(bridge)* 4 atoms.
   - Joins: [What do its maps to the circle know about an abelian group?](groups.md#duality-ab)

<a id="wavelets"></a>

### Is there a better alphabet than waves?

After: [Which operators on a Hilbert space have enough eigenvectors?](#compact-operators) · [What becomes of the waves on the whole line?](#fourier-transform) · [Why can a function and its frequencies not both be concentrated?](#uncertainty)

1. **What does a wavelet do?** 4 atoms.
2. **Where does a scaling function come from?** 5 atoms.

<a id="multipliers"></a>

### Which operations on frequencies are bounded?

After: [When may a limit pass through an integral?](#limit-integral) · [When is a function recovered from its averages?](#averages) · [Which inequalities are worth knowing by heart?](#inequalities-ana) · [What becomes of the waves on the whole line?](#fourier-transform) · [What can be measured, and what cannot?](#measure) · [What can it mean to solve an equation without differentiating?](#distributions)

1. **How does one operator bound follow from two others?** 7 atoms.
2. **What does the simplest singular integral do?** 3 atoms.
3. **How are bilinear forms bounded?** *(tangent)* 6 atoms.
   - *Missing, statement:* The multiplier theorem of Mikhlin and Hörmander. The title question. The library has the Hilbert transform and Calderón–Zygmund's decomposition.

<a id="oscillation"></a>

### What does curvature do to a wave?

After: [When may a limit pass through an integral?](#limit-integral) · [What does an integral add up?](#riemann-integral) · [Why does one complex derivative on an open set give all the others?](#holomorphic)

1. **What remains when everything else cancels?** 5 atoms.
2. **How large are the coefficients of a large power?** *(tangent)* 3 atoms.
   - *Missing, statement:* The restriction theorem of Stein and Tomas for the circle or sphere. The atlas's question about curvature; oscillating integrals prepare it.

## Infinitely many dimensions

Linear algebra with limits.

<a id="banach"></a>

### What goes wrong in infinitely many dimensions?

After: [When may a limit pass through an integral?](#limit-integral)

1. **What is no longer compact?** 4 atoms.
2. **What does completeness force on a family of operators?** 3 atoms.
3. **Are there enough continuous linear measurements?** 8 atoms.
4. **What do convex compact sets look like?** 4 atoms.

<a id="compact-operators"></a>

### Which operators on a Hilbert space have enough eigenvectors?

After: [What goes wrong in infinitely many dimensions?](#banach) · [When can an equation be solved for some of its variables?](#implicit) · [When may a limit pass through an integral?](#limit-integral)

1. **Which operators are almost finite?** 4 atoms.
2. **What can be known about an operator by counting solutions?** 5 atoms.
3. **What does the index count?** *(tangent)* 6 atoms.

<a id="spectral-ana"></a>

### What replaces eigenvectors when there are none?

After: [What goes wrong in infinitely many dimensions?](#banach) · [Which operators on a Hilbert space have enough eigenvectors?](#compact-operators) · [Why does one complex derivative on an open set give all the others?](#holomorphic) · [When can an equation be solved for some of its variables?](#implicit) · [When may a limit pass through an integral?](#limit-integral)

1. **Why is a spectrum never empty?** 4 atoms.
2. **What is a function of an operator?** 3 atoms.
3. **What is a self-adjoint operator when it is not bounded?** 6 atoms.
4. **What does the spectral theorem say for all of them?** 3 atoms.

<a id="operator-algebras"></a>

### When does an algebra of operators come from a space?

After: [What replaces eigenvectors when there are none?](#spectral-ana) · [Which operators on a Hilbert space have enough eigenvectors?](#compact-operators) · [When does every module fall into simple ones?](rings.md#semisimple) · [Which operators have perpendicular eigenvectors?](linear.md#spectral)

1. **When does an algebra come from functions?** 6 atoms.
2. **What does positivity do?** 5 atoms.
3. **What does one isometry generate?** 3 atoms.
4. **What do commutants see?** *(tangent)* 4 atoms.

## The equations

The delta: differential equations and best functions.

<a id="heat-wave"></a>

### How does heat forget, and how does a wave remember?

After: [When may a limit pass through an integral?](#limit-integral) · [What does an integral add up?](#riemann-integral)

1. **What does the boundary know about the inside?** 6 atoms.
2. **How does heat spread?** 3 atoms.
3. **How does a string sound?** 3 atoms.
4. **When does a smooth solution stop being smooth?** 1 atoms.
5. **What does a charge want?** *(tangent)* 7 atoms.
   - *Missing, statement:* Weak solutions of a scalar conservation law: the jump condition, and why an entropy condition is needed. The last reading ends at the breaking and cannot go on.

<a id="distributions"></a>

### What can it mean to solve an equation without differentiating?

After: [Which inequalities are worth knowing by heart?](#inequalities-ana)

1. **What is a distribution?** 5 atoms.
2. **What does one point source solve?** 3 atoms.
3. **What is a weak derivative worth?** 4 atoms.
4. **When does a weak solution exist?** 3 atoms.
5. **Why are some solutions smoother than anyone asked?** 2 atoms.
   - *Missing, statement:* Interior regularity for weak solutions of the Laplace equation with a source in $H^k$. The last reading has the harmonic case only.

<a id="evolution"></a>

### When does an operator generate a motion?

After: [What goes wrong in infinitely many dimensions?](#banach)

1. **What is the exponential of an unbounded operator?** 4 atoms.
2. **What do these motions do in the long run?** 4 atoms.
3. **Why do unitary motions come from self-adjoint operators?** 1 atoms.

<a id="best-function"></a>

### When is there a best function?

After: [When does repeating a step lead to a solution?](#contraction) · [What does an integral add up?](#riemann-integral)

1. **What equation must a best function satisfy?** 5 atoms.
2. **Is there a best one at all?** 3 atoms.
3. **When does a continuous symmetry give a conserved quantity?** *(bridge)* 3 atoms.
   - Joins: [What stays constant while everything moves?](physics.md#conserved) · [Why does a motion make its action stationary?](physics.md#action)

<a id="control"></a>

### How does one steer a system?

After: [What does it mean to take the exponential of an operator?](linear.md#exponential) · [What goes wrong in infinitely many dimensions?](#banach) · [Which polynomial equations does an operator satisfy?](linear.md#annihilate) · [When does repeating a step lead to a solution?](#contraction)

1. **What can be reached and what can be seen?** 6 atoms.
2. **What is the cheapest way?** 3 atoms.
3. **What is the fastest way?** 3 atoms.

<a id="optimise"></a>

### How fast can one walk downhill?

After: [When does an infinite sum have a value, and may its terms be moved?](#series)

1. **What does the slope promise?** 4 atoms.
2. **What can be done with noise?** *(tangent)* 2 atoms.

<a id="orthogonal-polys"></a>

### Which polynomials belong to a weight?

After: [Why does the bell curve appear?](probability.md#bell) · [How does one tell whether a polynomial factors?](rings.md#polynomials) · [What does an integral add up?](#riemann-integral) · [Which operators have perpendicular eigenvectors?](linear.md#spectral)

1. **How does orthogonality make a recursion?** 6 atoms.
2. **What do moments determine?** 3 atoms.
3. **Where should one sample a function?** *(tangent)* 5 atoms.
