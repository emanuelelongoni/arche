<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Numbers

A delta fed by all the others: congruences, squares, sizes of primes, ideals, and the places where a number can be looked at.

## Remainders

What can be decided by finitely many cases.

<a id="remainders"></a>

### What do remainders know about an equation?

After: [When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring?](rings.md#kill) · [What are the subgroups of a group with one generator?](groups.md#cyclic) · [What do the laws of a group already force?](groups.md#group-laws)

Together with: [What do sums of roots of unity count?](#gauss-sums)

1. **What do powers do modulo $n$?** 5 atoms.
2. **How many solutions must there be?** 4 atoms.
3. **What does a sum of $n$ of them know?** *(tangent)* 3 atoms.
4. **Which congruences hold better than they should?** *(tangent)* 2 atoms.

<a id="reciprocity"></a>

### Why do two primes know about each other?

After: [What does the shape of a permutation decide?](groups.md#cycles) · [What do the laws of a group already force?](groups.md#group-laws) · [What does the order of one element know?](groups.md#order-of-element)

1. **Which numbers are squares?** 5 atoms.
2. **How does one see the law of quadratic reciprocity?** 6 atoms.
3. **How far is the least nonsquare?** *(tangent)* 4 atoms.

<a id="gauss-sums"></a>

### What do sums of roots of unity count?

After: [What is the average of something irregular?](#arithmetic-functions) · [Why do two primes know about each other?](#reciprocity)

1. **What are Gauss and Jacobi sums?** 4 atoms.
2. **How many points has a curve modulo $p$?** 5 atoms.

## Sums and shapes

Equations of degree two and what follows.

<a id="diophantine"></a>

### What can be done with an equation in integers?

After: [What is the average of something irregular?](#arithmetic-functions)

1. **Which triples are Pythagorean?** 4 atoms.
2. **How do factors decide an equation?** 7 atoms.
3. **Which chains of solutions grow from one?** *(tangent)* 3 atoms.

<a id="hasse"></a>

### When does an equation of degree two have a rational solution?

After: [Why do two primes know about each other?](#reciprocity) · [What can be solved in power series that could not be solved before?](rings.md#completion) · [When are two quadratic forms the same?](linear.md#quadratic) · [What do remainders know about an equation?](#remainders) · [What remains of a form when its trivial planes are removed?](linear.md#witt)

1. **What is a $p$-adic number?** 5 atoms.
2. **When does an approximate root become a root?** 5 atoms.
3. **Do local solutions fit together?** 5 atoms.
4. **What do all places together know?** 3 atoms.
5. **Where does the principle fail?** *(tangent)* 2 atoms.

<a id="sums-squares"></a>

### Which numbers are sums of squares?

After: [When does an equation of degree two have a rational solution?](#hasse) · [What does a product over all powers know?](#partitions-q) · [What does a group of matrices do to projective space?](groups.md#gl)

1. **When is a prime a sum of two squares?** 6 atoms.
2. **Why do four squares suffice?** 4 atoms.
3. **What about three?** 3 atoms.
4. **In how many ways?** *(tangent)* 2 atoms.

<a id="binary-forms"></a>

### Which numbers does a binary quadratic form represent?

After: [Why do two primes know about each other?](#reciprocity) · [How do primes behave in larger rings of numbers?](#ideals) · [Which numbers are sums of squares?](#sums-squares)

1. **What are the first cases?** 3 atoms.
2. **How do forms and ideals correspond?** 3 atoms.
   - *Missing, statement:* Gauss's composition and genus theory: which classes a congruence can separate. The question for a general discriminant, and the reason congruences fail for $x^2 + 23y^2$.

## Fractions close to numbers

How well can a fraction imitate an irrational number?

<a id="continued"></a>

### How well can a fraction imitate an irrational number?

After: [How do primes behave in larger rings of numbers?](#ideals)

Together with: [How does one prove that a number is irrational?](#irrational)

1. **What does a continued fraction give?** 7 atoms.
2. **Which numbers resist?** 4 atoms.
3. **When does it repeat?** 5 atoms.
4. **What is the continued fraction of $e$?** 1 atoms.

<a id="irrational"></a>

### How does one prove that a number is irrational?

After: [What can be drawn with a ruler and a compass?](fields.md#constructible) · [When does an infinite sum have a value, and may its terms be moved?](analysis.md#series)

1. **Why is a root an integer or irrational?** 3 atoms.
2. **What about $e$ and $\pi$?** 3 atoms.
3. **Which numbers are not algebraic?** 5 atoms.
4. **What did Lindemann and Weierstrass prove?** 2 atoms.
5. **Why is $\zeta(3)$ irrational?** *(bridge)* 2 atoms.
   - *Missing, statement:* Apéry's theorem: $\zeta(3)$ is irrational. The library has the recurrence and the growth of the numbers and not the conclusion.

<a id="thue"></a>

### When does good approximation bound the number of solutions?

After: [How does one prove that a number is irrational?](#irrational)

1. **How is a polynomial made to vanish?** 4 atoms.
2. **Why are there finitely many solutions?** 5 atoms.

<a id="spread"></a>

### Where do the multiples of an irrational number fall?

After: [Of which pure waves is a function made?](analysis.md#fourier-series)

1. **Do they come near every place?** 5 atoms.
2. **How is evenness tested?** 4 atoms.
3. **How even can points be?** *(tangent)* 3 atoms.

## The primes

How many, how far apart, and in which classes.

<a id="primes-first"></a>

### How are the primes spread among the numbers?

After: [What do the laws of a group already force?](groups.md#group-laws) · [What does the order of one element know?](groups.md#order-of-element) · [When does an infinite sum have a value, and may its terms be moved?](analysis.md#series) · [What are the subgroups of a group with one generator?](groups.md#cyclic) · [What is left when a group has been taken apart as far as it will go?](groups.md#jordan-holder)

Together with: [What is the average of something irregular?](#arithmetic-functions)

1. **Why do they never end?** 5 atoms.
2. **What does a binomial coefficient know about primes?** 5 atoms.
3. **How many are there up to $x$?** 6 atoms.
4. **Which classes contain infinitely many?** 4 atoms.
5. **How large can a gap be?** *(tangent)* 3 atoms.

<a id="arithmetic-functions"></a>

### What is the average of something irregular?

After: [How are the primes spread among the numbers?](#primes-first) · [What does it take for factorisation to be unique, and what can be done when it is not?](rings.md#unique-factorisation)

1. **What does Möbius undo?** 7 atoms.
2. **How large is a typical value?** 7 atoms.

<a id="pnt"></a>

### Why is the prime number theorem true?

After: [What is the average of something irregular?](#arithmetic-functions) · [How are the primes spread among the numbers?](#primes-first) · [Why does one complex derivative on an open set give all the others?](analysis.md#holomorphic)

1. **What does the zeta function know?** 3 atoms.
2. **How does analysis return to counting?** 4 atoms.
3. **Can it be done without complex numbers?** *(tangent)* 3 atoms.
4. **What does the best known remainder say?** *(tangent)* 1 atoms.
   - *Missing, statement:* The explicit formula of von Mangoldt, and the equivalence of the Riemann hypothesis with the error $O(\sqrt{x}\log^2 x)$. The zeros are named in the reading and nothing links them to the count.

<a id="progressions"></a>

### How are the primes shared among the classes?

After: [Why does one complex derivative on an open set give all the others?](analysis.md#holomorphic) · [What do its maps to the circle know about an abelian group?](groups.md#duality-ab) · [Why is the prime number theorem true?](#pnt)

1. **What is a character for?** 3 atoms.
2. **Why is there no zero at one?** 3 atoms.

<a id="sieves"></a>

### How much can one count by striking out?

After: [Which inequalities are worth knowing by heart?](analysis.md#inequalities-ana) · [How are the primes shared among the classes?](#progressions) · [How are the primes spread among the numbers?](#primes-first)

1. **What does the simplest sieve give?** 4 atoms.
2. **How is a better sieve chosen?** 3 atoms.
3. **What do many moduli say at once?** 4 atoms.

<a id="additive"></a>

### What must a dense set contain?

After: [How well can a fraction imitate an irrational number?](#continued) · [What do its maps to the circle know about an abelian group?](groups.md#duality-ab)

1. **How does one find three in a row?** 5 atoms.
2. **What do few sums force?** 8 atoms.
3. **Which sums are all different?** *(tangent)* 4 atoms.
4. **Can sums and products both be few?** *(tangent)* 4 atoms.

## Larger rings of numbers

Ideals, units and the way primes behave.

<a id="ideals"></a>

### How do primes behave in larger rings of numbers?

After: [What happens to the primes when the ring is enlarged?](rings.md#integral) · [When must a convex body contain a lattice point?](geometry.md#lattice-points)

Together with: [When is every ideal a product of primes?](rings.md#dedekind)

1. **What are the integers of a field?** 4 atoms.
2. **What becomes of a prime number?** 4 atoms.
3. **How many classes of ideals are there?** 5 atoms.
4. **How many units?** 3 atoms.

<a id="cyclotomic"></a>

### What do the roots of unity teach?

After: [How do primes behave in larger rings of numbers?](#ideals) · [What does a field that contains the roots of unity know about its $n$th roots?](fields.md#kummer)

1. **What are the integers of a cyclotomic field?** 5 atoms.
2. **How did Kummer attack Fermat?** 2 atoms.

<a id="frobenius"></a>

### How often does a prime split completely?

After: [How do primes behave in larger rings of numbers?](#ideals) · [What happens to the primes when the ring is enlarged?](rings.md#integral)

Together with: [What does the zeta function of a field count?](#zeta-fields)

1. **What is the Frobenius element of a prime?** 4 atoms.
2. **How is a field known from its primes?** 3 atoms.
   - *Missing, proof:* Chebotarev's density theorem for every Galois extension, by reduction to cyclic and cyclotomic ones. nt.frobenius.density states it without proof; the cyclotomic case is proved.

<a id="zeta-fields"></a>

### What does the zeta function of a field count?

After: [How do primes behave in larger rings of numbers?](#ideals) · [When is every ideal a product of primes?](rings.md#dedekind) · [How are the primes shared among the classes?](#progressions) · [What do the roots of unity teach?](#cyclotomic) · [Why does one complex derivative on an open set give all the others?](analysis.md#holomorphic) · [What can be measured, and what cannot?](analysis.md#measure)

1. **How many ideals have a given norm?** 4 atoms.
2. **What does it give for quadratic and cyclotomic fields?** 6 atoms.

<a id="adeles"></a>

### What is gained by looking at all places at once?

After: [How do primes behave in larger rings of numbers?](#ideals) · [When is every ideal a product of primes?](rings.md#dedekind) · [When does an equation of degree two have a rational solution?](#hasse) · [What does compactness let one do?](topology.md#compact) · [When must a convex body contain a lattice point?](geometry.md#lattice-points)

1. **What is an adele?** 5 atoms.
2. **Why do finiteness theorems become compactness?** 3 atoms.
3. **What are the characters of the adeles?** *(tangent)* 2 atoms.
   - *Missing, statement:* Tate's functional equation for the zeta function of a number field. The family's natural summit; self-duality is held.

<a id="padic-analysis"></a>

### What is analysis when large powers of $p$ are small?

After: [When does an equation of degree two have a rational solution?](#hasse)

1. **What does it take for a series of $p$-adic numbers to converge?** 5 atoms.
2. **Where are the zeros?** 3 atoms.
3. **What do Bernoulli numbers know?** *(tangent)* 4 atoms.

<a id="local-global"></a>

### Can the abelian extensions of a local field be listed from within?

After: [What are the subgroups of a group with one generator?](groups.md#cyclic) · [Which finite fields are there, and how do they sit inside one another?](fields.md#finite-fields) · [What may go wrong when one adds and multiplies?](rings.md#first-rings) · [How do the fields in between match the subgroups?](fields.md#galois) · [When does an equation of degree two have a rational solution?](#hasse) · [What happens to the primes when the ring is enlarged?](rings.md#integral)

1. **What are all local fields?** 7 atoms.
2. **Which extensions are tame?** 8 atoms.
3. **What does a formal group generate?** 3 atoms.
   - *Missing, statement:* Local class field theory: the reciprocity map and the existence theorem (through Lubin–Tate extensions). The question itself.

## Curves and forms

Cubic curves and functions with many symmetries.

<a id="elliptic-curves"></a>

### How many rational points does a curve have?

After: [Why can the points of a cubic be added?](geometry.md#cubic-group)

1. **What is the group of a cubic?** 4 atoms.
2. **What are the points of finite order?** 3 atoms.
3. **Why do finitely many points generate all?** 3 atoms.
   - *Missing, statement:* Hasse's bound $|\#E(\mathbb{F}_p) - p - 1|\le 2\sqrt p$ for every elliptic curve. The library counts points for special curves; the general bound is what cryptography and modularity use.
   - *Missing, example:* The rank of three curves computed by descent: $0$, $1$ and $2$. The second and third reading prove finiteness and never compute a group.

<a id="modular-forms"></a>

### What do the coefficients of a modular form count?

After: [How far can a function be continued beyond its power series?](analysis.md#continuation) · [Why does one complex derivative on an open set give all the others?](analysis.md#holomorphic) · [What does a group of integer matrices inherit from the real matrices around it?](groups.md#integer-matrices) · [Which functions repeat in two directions?](analysis.md#elliptic-functions)

1. **What are all modular forms?** 5 atoms.
2. **Which identities follow from a small space?** 4 atoms.
3. **What do lattices have to do with it?** 3 atoms.
   - *Missing, statement:* On cusp forms for $\mathrm{SL}_2(\mathbb{Z})$ the Hecke operators commute and are self-adjoint, so there is a basis of eigenforms, and the series $\sum a_n n^{-s}$ of a normalised eigenform is a product over the primes. nt.modforms.hecke defines $T_p$ and proves the case of $\Delta$; the general theorem is absent.

<a id="partitions-q"></a>

### What does a product over all powers know?

After: [How do partitions count?](combinatorics.md#partitions) · [When does an infinite sum have a value, and may its terms be moved?](analysis.md#series)

1. **How is a product turned into a sum?** 6 atoms.
2. **How fast do partitions grow and which are divisible?** 3 atoms.
