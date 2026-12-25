<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Probability

A coin, tossed again and again; everything else is what one asks about it.

## Finite chance

Expectation, variance and independence.

<a id="independence"></a>

### What does it mean that two events know nothing of each other?

1. **What does new information do to a chance?** 3 atoms.
   - *Needs, traced:* [What is the Gamma function?](analysis.md#continuation) · [May one integrate in either order?](analysis.md#limit-integral)
2. **Why may expectations always be added?** 4 atoms.
3. **When may a gambler stop?** *(tangent)* 2 atoms.

<a id="averages-settle"></a>

### When do averages settle down?

1. **What does a variance promise?** 3 atoms.
   - *Needs, traced:* [Why may expectations always be added?](#independence) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [What is length for a complicated set?](analysis.md#measure)
2. **Why does the average of coins converge?** 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [What are the three theorems?](analysis.md#limit-integral)
3. **Which events of the far future are certain?** 2 atoms.
   - *Needs, traced:* [What is length for a complicated set?](analysis.md#measure)

<a id="bell"></a>

### Why does the bell curve appear?

1. **What does convergence of laws mean?** 3 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral)
2. **How many proofs has the central limit theorem?** 4 atoms.
   - *Needs, traced:* [What does convergence of laws mean?](#bell) · [What are the three theorems?](analysis.md#limit-integral)
3. **How large is the error, and when does it fail?** 4 atoms.
   - *Needs, traced:* [How many proofs has the central limit theorem?](#bell) · [What does convergence of laws mean?](#bell) · [What are the three theorems?](analysis.md#limit-integral)

<a id="rare"></a>

### How rare is a rare event?

1. **How fast do the chances of a coin decay?** 6 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral)
2. **What does a rare event look like?** 4 atoms.
   - *Needs, traced:* [How is uncertainty measured?](#entropy) · [What is a typical message?](#entropy)
3. **How does the rate move through a map?** 3 atoms.
   - *Needs, traced:* [What does the sign of a slope say?](analysis.md#derivative-first) · [How fast do the chances of a coin decay?](#rare)

## Processes

Chance in time.

<a id="walks"></a>

### Does a random walk return?

1. **Does it depend on the dimension?** 2 atoms.
   - *Needs, traced:* [How is a sum compared with an integral?](analysis.md#riemann-integral)
2. **What does the last zero know?** 2 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian) · [What happens when it starts again?](#brownian)

<a id="chains"></a>

### When does a random walk forget where it began?

1. **What is a chain?** 7 atoms.
2. **What does it look like backwards?** 4 atoms.
   - *Needs, traced:* [What is a chain?](#chains) · [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)
3. **How long does it take?** 7 atoms.
   - *Needs, traced:* [What does it look like backwards?](#chains) · [Why may expectations always be added?](#independence)
4. **How can one sample from what one cannot count?** 6 atoms.
   - *Needs, traced:* [How long does it take?](#chains) · [What does it look like backwards?](#chains)

<a id="fair-games"></a>

### Can a fair game be beaten?

1. **What is a martingale?** 4 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [May one integrate in either order?](analysis.md#limit-integral)
2. **When must it converge?** 4 atoms.
   - *Needs, traced:* [What is a martingale?](#fair-games) · [What are the three theorems?](analysis.md#limit-integral)
3. **When does a family die out?** 3 atoms.
   - *Needs, traced:* [When must it converge?](#fair-games)

<a id="brownian"></a>

### What does a random walk look like from far away?

1. **Does such a motion exist?** 5 atoms.
   - *Needs, traced:* [How close is almost everywhere to everywhere?](analysis.md#limit-integral)
2. **What happens when it starts again?** 5 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian) · [What are the three theorems?](analysis.md#limit-integral)
3. **What does it know about harmonic functions?** 3 atoms.
   - *Needs, traced:* [What happens when it starts again?](#brownian) · [What does the boundary know about the inside?](analysis.md#heat-wave) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
4. **What is an integral along it?** 3 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian) · [What is a martingale?](#fair-games) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
5. **Why do all walks have the same limit?** 0 atoms.
   - *Missing, statement:* Donsker's theorem: rescaled random walks converge to Brownian motion. The question of the inquiry is this theorem.

<a id="jumps"></a>

### What if chance waits before it acts?

1. **What are independent increments?** 4 atoms.
   - *Needs, traced:* [Why does the average of coins converge?](#averages-settle) · [How is a linear law of change solved?](linear.md#exponential) · [What are the three theorems?](analysis.md#limit-integral)
2. **How long is a queue?** *(tangent)* 1 atoms.
   - *Needs, traced:* [What are independent increments?](#jumps)

## Many small chances

Order from large numbers.

<a id="gaussian-vectors"></a>

### What is a Gaussian vector?

1. **What characterises it?** 4 atoms.
   - *Needs, traced:* [Why does the average of coins converge?](#averages-settle) · [What does convergence of laws mean?](#bell) · [Does such a motion exist?](#brownian) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [What is the square root of a positive operator?](linear.md#spectral)
2. **How are two of them compared?** 2 atoms.
   - *Needs, traced:* [What characterises it?](#gaussian-vectors) · [What are the three theorems?](analysis.md#limit-integral)
3. **What do its moments count?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does a large random matrix look like?](#concentration) · [Why does the count not depend on the cutting?](topology.md#euler) · [What characterises it?](#gaussian-vectors) · [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)

<a id="concentration"></a>

### Why is a function of many chances almost constant?

1. **How are single changes bounded?** 4 atoms.
   - *Needs, traced:* [What is a martingale?](#fair-games) · [Why may expectations always be added?](#independence) · [May one integrate in either order?](analysis.md#limit-integral)
2. **What is special about the Gaussian case?** 6 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral)
3. **What does a large random matrix look like?** 3 atoms.
   - *Needs, traced:* [How are single changes bounded?](#concentration) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [Why may expectations always be added?](#independence) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)

<a id="thresholds"></a>

### When does a small local chance change the whole?

1. **When does a random graph hold together?** 5 atoms.
2. **When does water get through?** 6 atoms.
3. **How is the critical point found?** 3 atoms.
   - *Needs, traced:* [When must it converge?](#fair-games) · [What is length for a complicated set?](analysis.md#measure)
4. **How regular is a random graph?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does a variance promise?](#averages-settle) · [How are single changes bounded?](#concentration)

<a id="spins"></a>

### Why does a small change of temperature change everything?

1. **What does a spin model describe?** 4 atoms.
   - *Needs, traced:* [What does a closed interval give?](analysis.md#continuity) · [Which triangles can be reached?](linear.md#invariant) · [What is length for a complicated set?](analysis.md#measure) · [Which inequalities order the spins?](#spins) · [Why is there a transition in the plane?](#spins)
2. **Why is there a transition in the plane?** 6 atoms.
   - *Needs, traced:* [Which inequalities order the spins?](#spins) · [When does water get through?](#thresholds)
3. **Which inequalities order the spins?** 3 atoms.
4. **Where are the zeros of the partition function?** *(tangent)* 2 atoms.

## Information and evidence

What data can say.

<a id="entropy"></a>

### How far can a message be squeezed?

1. **How is uncertainty measured?** 5 atoms.
2. **What is a typical message?** 5 atoms.
3. **How does entropy count?** 4 atoms.
   - *Needs, traced:* [How is uncertainty measured?](#entropy) · [What does Shannon promise?](#noisy)

<a id="noisy"></a>

### How can a message survive errors?

1. **What limits a code?** 6 atoms.
2. **What does Shannon promise?** 3 atoms.
   - *Needs, traced:* [How is uncertainty measured?](#entropy) · [Why may expectations always be added?](#independence) · [What limits a code?](#noisy)
3. **When is a secret perfect?** *(tangent)* 1 atoms.

<a id="statistics"></a>

### What does a sample say about the law it came from?

1. **How well can a parameter be estimated?** 5 atoms.
   - *Needs, traced:* [What are the three theorems?](analysis.md#limit-integral) · [When does evidence count against a hypothesis?](#statistics)
2. **When does evidence count against a hypothesis?** 4 atoms.
   - *Needs, traced:* [Why does the average of coins converge?](#averages-settle) · [What are the three theorems?](analysis.md#limit-integral) · [What is length for a complicated set?](analysis.md#measure)
3. **What should one believe after seeing the data?** 3 atoms.
   - *Needs, traced:* [What is the Gamma function?](analysis.md#continuation) · [Why may expectations always be added?](#independence) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [When does evidence count against a hypothesis?](#statistics)
4. **Can three unrelated guesses help each other?** *(tangent)* 2 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral)

<a id="learning"></a>

### When does an example teach a rule?

1. **What does a class of finite dimension allow?** 6 atoms.
   - *Needs, traced:* [Why may expectations always be added?](#independence) · [May one integrate in either order?](analysis.md#limit-integral)
2. **How are weak rules made strong?** 4 atoms.
   - *Needs, traced:* [How are single changes bounded?](#concentration) · [What does the sign of a slope say?](analysis.md#derivative-first) · [Why may expectations always be added?](#independence) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [May one integrate in either order?](analysis.md#limit-integral) · [What is $e$?](analysis.md#series)

<a id="sparse"></a>

### How few measurements determine a sparse signal?

1. **When is the sparse solution the only one?** 5 atoms.
2. **Why do random measurements work?** 4 atoms.
   - *Needs, traced:* [What does a large random matrix look like?](#concentration) · [What is special about the Gaussian case?](#concentration) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [When is the sparse solution the only one?](#sparse) · [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)

## Models drawn from data

A line, a chance, a price and a noisy motion, each with the question how far it can be trusted.

<a id="straight-line"></a>

### How sure is a line through a cloud of points?

1. **Why squares?** 1 atoms.
   - *Needs, traced:* [What is the adjoint of an operator?](linear.md#spectral)
   - *Missing, statement:* The theorem of Gauss and Markov: among the linear unbiased estimators, least squares has the least variance if the errors are uncorrelated with mean zero and equal variance. It says what the method of least squares is best at.
2. **How does one measure the noise with the same data?** 1 atoms.
   - *Needs, traced:* [What is the square root of a positive operator?](linear.md#spectral)
   - *Missing, statement:* For independent normal errors, the fitted values and the residual sum of squares are independent, and the latter divided by the variance has a chi-squared law. The theorem behind Student's t and Fisher's F.
3. **Which terms of the model are needed?** 0 atoms.
   - *Missing, statement:* Under the smaller of two nested normal linear models the quotient of mean squares has an F law. Analysis of variance as the theorem of Pythagoras.

<a id="chance-as-answer"></a>

### What if the answer is a chance and not a number?

1. **What have the common laws in common?** 2 atoms.
   - *Needs, traced:* [When does evidence count against a hypothesis?](#statistics)
   - *Missing, statement:* In a regular exponential family the derivatives of the logarithm of the normalising sum are the mean and the variance of the statistic, and the equation of maximum likelihood says that the observed mean equals the expected one. Exponential families unite the binomial, Poisson and normal laws.
2. **How can a line predict a chance?** 1 atoms.
   - *Missing, statement:* The logarithm of the likelihood of logistic regression is concave, and it has a maximum exactly if no linear predictor puts all the answers weakly on the right side and one of them strictly. It says when the most used model of all has an answer.

<a id="fair-price"></a>

### What is a promise worth today?

1. **What does it force that nobody wins for nothing?** 1 atoms.
   - *Needs, traced:* [What certifies that there is none?](linear.md#inequalities)
   - *Missing, statement:* In a one-period market with finitely many states there is no arbitrage exactly if there is a law with positive weights under which discounted prices are fair. The separation of convex sets, read as a statement about prices.
2. **Why does the growth of the share not matter?** 1 atoms.
   - *Needs, traced:* [Does such a motion exist?](#brownian)
   - *Missing, statement:* The price of a European call in the model of Black and Scholes, as the expectation under the fair law and as the solution of a heat equation. It needs the change of measure and shows what it is for.

<a id="driven-by-noise"></a>

### What does a law of motion mean if noise pushes at every moment?

1. **How can one add up along a path without a slope?** 3 atoms.
   - *Needs, traced:* [What is a martingale?](#fair-games) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
2. **Does the noise fix the path?** 1 atoms.
   - *Needs, traced:* [What is a martingale?](#fair-games) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral)
   - *Missing, statement:* A stochastic differential equation with Lipschitz coefficients of at most linear growth has one strong solution, up to events of probability zero. The contraction theorem on a space of processes.
3. **Why is a solution of an equation an average over paths?** 1 atoms.
   - *Needs, traced:* [What happens when it starts again?](#brownian) · [What does the boundary know about the inside?](analysis.md#heat-wave) · [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [What does the last zero know?](#walks)
   - *Missing, statement:* The formula of Feynman and Kac for the heat equation with a bounded continuous potential. It lets chance solve equations and equations find chances.
