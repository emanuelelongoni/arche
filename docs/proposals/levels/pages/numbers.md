<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Numbers

A delta fed by all the others: congruences, squares, sizes of primes, ideals, and the places where a number can be looked at.

## Remainders

What can be decided by finitely many cases.

<a id="remainders"></a>

### What do remainders know about an equation?

1. **What do powers do modulo $n$?** 5 atoms.
   - *Needs, traced:* [Which values determine a polynomial?](rings.md#polynomials)
2. **How many solutions must there be?** 4 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What does equal dimension buy?](linear.md#dimension) · [Why is there one field for every prime power?](fields.md#finite-fields) · [What are Gauss and Jacobi sums?](#gauss-sums) · [Which numbers are squares?](#reciprocity) · [What do powers do modulo $n$?](#remainders)
3. **What does a sum of $n$ of them know?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does one learn by counting the same thing twice?](combinatorics.md#counting-means)
4. **Which congruences hold better than they should?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does a prime see of a group action?](groups.md#fixed-points) · [What do powers do modulo $n$?](#remainders)

<a id="reciprocity"></a>

### Why do two primes know about each other?

1. **Which numbers are squares?** 5 atoms.
2. **How does one see the law of quadratic reciprocity?** 6 atoms.
   - *Needs, traced:* [Which numbers are squares?](#reciprocity)
3. **How far is the least nonsquare?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What does Möbius undo?](#arithmetic-functions) · [Why is there no zero at one?](#progressions) · [How does one see the law of quadratic reciprocity?](#reciprocity) · [Which numbers are squares?](#reciprocity) · [What do many moduli say at once?](#sieves)

<a id="gauss-sums"></a>

### What do sums of roots of unity count?

1. **What are Gauss and Jacobi sums?** 4 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [Which contains which?](fields.md#finite-fields) · [What does the derivative detect?](fields.md#separable)
2. **How many points has a curve modulo $p$?** 5 atoms.
   - *Needs, traced:* [What are Gauss and Jacobi sums?](#gauss-sums)

## Sums and shapes

Equations of degree two and what follows.

<a id="diophantine"></a>

### What can be done with an equation in integers?

1. **Which triples are Pythagorean?** 4 atoms.
2. **How do factors decide an equation?** 7 atoms.
3. **Which chains of solutions grow from one?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does Möbius undo?](#arithmetic-functions) · [How do factors decide an equation?](#diophantine)

<a id="hasse"></a>

### When does an equation of degree two have a rational solution?

1. **What is a $p$-adic number?** 5 atoms.
2. **When does an approximate root become a root?** 5 atoms.
   - *Needs, traced:* [What is a $p$-adic number?](#hasse)
3. **Do local solutions fit together?** 5 atoms.
   - *Needs, traced:* [What do all places together know?](#hasse) · [How is a form made diagonal?](linear.md#quadratic) · [When may a part be cancelled?](linear.md#witt)
4. **What do all places together know?** 3 atoms.
   - *Needs, traced:* [When does an approximate root become a root?](#hasse) · [How does one see the law of quadratic reciprocity?](#reciprocity) · [Which numbers are squares?](#reciprocity)
5. **Where does the principle fail?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does a group of automorphisms fix?](fields.md#galois) · [What is a $p$-adic number?](#hasse) · [When does an approximate root become a root?](#hasse) · [Which numbers are squares?](#reciprocity)

<a id="sums-squares"></a>

### Which numbers are sums of squares?

1. **When is a prime a sum of two squares?** 6 atoms.
2. **Why do four squares suffice?** 4 atoms.
   - *Needs, traced:* [Which are there over the real numbers?](fields.md#brauer) · [How many invertible matrices are there?](groups.md#gl)
3. **What about three?** 3 atoms.
   - *Needs, traced:* [Do local solutions fit together?](#hasse) · [What do all places together know?](#hasse) · [When does an approximate root become a root?](#hasse)
4. **In how many ways?** *(tangent)* 2 atoms.
   - *Needs, traced:* [Why has the zeta function a symmetry?](analysis.md#continuation) · [How rigid is such a function?](analysis.md#holomorphic) · [Which identities follow from a small space?](#modular-forms) · [How is a product turned into a sum?](#partitions-q)

<a id="binary-forms"></a>

### Which numbers does a binary quadratic form represent?

1. **What are the first cases?** 3 atoms.
   - *Needs, traced:* [Which primes stay prime?](rings.md#gaussian) · [Which numbers are squares?](#reciprocity) · [When is a prime a sum of two squares?](#sums-squares)
2. **How do forms and ideals correspond?** 3 atoms.
   - *Needs, traced:* [How do primes split in a larger ring?](rings.md#dedekind) · [How many classes of ideals are there?](#ideals) · [What are the integers of a field?](#ideals) · [What does volume force?](geometry.md#lattice-points) · [How does one see the law of quadratic reciprocity?](#reciprocity)
   - *Missing, statement:* Gauss's composition and genus theory: which classes a congruence can separate. The question for a general discriminant, and the reason congruences fail for $x^2 + 23y^2$.

## Fractions close to numbers

How well can a fraction imitate an irrational number?

<a id="continued"></a>

### How well can a fraction imitate an irrational number?

1. **What does a continued fraction give?** 7 atoms.
2. **Which numbers resist?** 4 atoms.
   - *Needs, traced:* [What does a continued fraction give?](#continued) · [Which digits are typical?](dynamics.md#ergodic)
3. **When does it repeat?** 5 atoms.
   - *Needs, traced:* [What does a continued fraction give?](#continued) · [Why is a root an integer or irrational?](#irrational)
4. **What is the continued fraction of $e$?** 1 atoms.
   - *Needs, traced:* [What does a continued fraction give?](#continued)

<a id="irrational"></a>

### How does one prove that a number is irrational?

1. **Why is a root an integer or irrational?** 3 atoms.
   - *Needs, traced:* [Why do they never end?](#primes-first)
2. **What about $e$ and $\pi$?** 3 atoms.
3. **Which numbers are not algebraic?** 5 atoms.
4. **What did Lindemann and Weierstrass prove?** 2 atoms.
   - *Needs, traced:* [Why is nothing lost in either direction?](fields.md#galois) · [What is an integral element?](rings.md#integral)
5. **Why is $\zeta(3)$ irrational?** *(bridge)* 2 atoms.
   - *Missing, statement:* Apéry's theorem: $\zeta(3)$ is irrational. The library has the recurrence and the growth of the numbers and not the conclusion.

<a id="thue"></a>

### When does good approximation bound the number of solutions?

1. **How is a polynomial made to vanish?** 4 atoms.
2. **Why are there finitely many solutions?** 5 atoms.

<a id="spread"></a>

### Where do the multiples of an irrational number fall?

1. **Do they come near every place?** 5 atoms.
2. **How is evenness tested?** 4 atoms.
   - *Needs, traced:* [What does a closed interval give?](analysis.md#continuity) · [Why do the coefficients determine the function?](analysis.md#fourier-series) · [Do they come near every place?](#spread)
3. **How even can points be?** *(tangent)* 3 atoms.

## The primes

How many, how far apart, and in which classes.

<a id="primes-first"></a>

### How are the primes spread among the numbers?

1. **Why do they never end?** 5 atoms.
2. **What does a binomial coefficient know about primes?** 5 atoms.
3. **How many are there up to $x$?** 6 atoms.
   - *Needs, traced:* [How large is a typical value?](#arithmetic-functions) · [What does a binomial coefficient know about primes?](#primes-first) · [What is $e$?](analysis.md#series)
4. **Which classes contain infinitely many?** 4 atoms.
   - *Needs, traced:* [What do adding, shuffling and turning have in common?](groups.md#group-laws) · [What do the pieces count?](groups.md#jordan-holder) · [When do the powers of an element come back?](groups.md#order-of-element) · [Why does the order of an element divide the order of a finite group?](groups.md#order-of-element) · [Why do they never end?](#primes-first) · [What does the derivative detect?](fields.md#separable)
5. **How large can a gap be?** *(tangent)* 3 atoms.
   - *Needs, traced:* [Which values determine a polynomial?](rings.md#polynomials) · [Why do they never end?](#primes-first)

<a id="arithmetic-functions"></a>

### What is the average of something irregular?

1. **What does Möbius undo?** 7 atoms.
2. **How large is a typical value?** 7 atoms.
   - *Needs, traced:* [What does Möbius undo?](#arithmetic-functions)

<a id="pnt"></a>

### Why is the prime number theorem true?

1. **What does the zeta function know?** 3 atoms.
   - *Needs, traced:* [What does a circle know about its inside?](analysis.md#holomorphic)
2. **How does analysis return to counting?** 4 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation) · [What are the three theorems?](analysis.md#limit-integral) · [What does the zeta function know?](#pnt) · [What does a binomial coefficient know about primes?](#primes-first)
3. **Can it be done without complex numbers?** *(tangent)* 3 atoms.
   - *Needs, traced:* [How large is a typical value?](#arithmetic-functions) · [What does Möbius undo?](#arithmetic-functions) · [How many are there up to $x$?](#primes-first)
4. **What does the best known remainder say?** *(tangent)* 1 atoms.
   - *Needs, traced:* [How large is a typical value?](#arithmetic-functions) · [Can it be done without complex numbers?](#pnt)
   - *Missing, statement:* The explicit formula of von Mangoldt, and the equivalence of the Riemann hypothesis with the error $O(\sqrt{x}\log^2 x)$. The zeros are named in the reading and nothing links them to the count.

<a id="progressions"></a>

### How are the primes shared among the classes?

1. **What is a character for?** 3 atoms.
   - *Needs, traced:* [How many characters has a finite abelian group?](groups.md#duality-ab) · [How rigid is such a function?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What does the zeta function know?](#pnt)
2. **Why is there no zero at one?** 3 atoms.
   - *Needs, traced:* [How does one measure the angle along a path?](topology.md#loops-first) · [How many are there up to $x$?](#primes-first) · [What is a character for?](#progressions)

<a id="sieves"></a>

### How much can one count by striking out?

1. **What does the simplest sieve give?** 4 atoms.
   - *Needs, traced:* [What does Möbius undo?](#arithmetic-functions) · [How many are there up to $x$?](#primes-first) · [Why is there no zero at one?](#progressions)
2. **How is a better sieve chosen?** 3 atoms.
   - *Needs, traced:* [How is a product of sums bounded?](analysis.md#inequalities-ana) · [What do many moduli say at once?](#sieves)
3. **What do many moduli say at once?** 4 atoms.
   - *Needs, traced:* [Why do the coefficients determine the function?](analysis.md#fourier-series) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [Why is there no zero at one?](#progressions)

<a id="additive"></a>

### What must a dense set contain?

1. **How does one find three in a row?** 5 atoms.
2. **What do few sums force?** 8 atoms.
3. **Which sums are all different?** *(tangent)* 4 atoms.
4. **Can sums and products both be few?** *(tangent)* 4 atoms.

## Larger rings of numbers

Ideals, units and the way primes behave.

<a id="ideals"></a>

### How do primes behave in larger rings of numbers?

1. **What are the integers of a field?** 4 atoms.
   - *Needs, traced:* [What is an integral element?](rings.md#integral) · [Which primes lie over a given one?](rings.md#integral) · [What does volume force?](geometry.md#lattice-points)
2. **What becomes of a prime number?** 4 atoms.
   - *Needs, traced:* [What are the integers of a field?](#ideals)
3. **How many classes of ideals are there?** 5 atoms.
   - *Needs, traced:* [What becomes of a prime number?](#ideals) · [What are the integers of a field?](#ideals) · [What does volume force?](geometry.md#lattice-points)
4. **How many units?** 3 atoms.
   - *Needs, traced:* [What does a continued fraction give?](#continued) · [When does it repeat?](#continued) · [What are the integers of a field?](#ideals) · [What does volume force?](geometry.md#lattice-points)

<a id="cyclotomic"></a>

### What do the roots of unity teach?

1. **What are the integers of a cyclotomic field?** 5 atoms.
   - *Needs, traced:* [What are the integers of a field?](#ideals) · [Which fields are made of roots of unity?](fields.md#kummer)
2. **How did Kummer attack Fermat?** 2 atoms.
   - *Needs, traced:* [What are the integers of a cyclotomic field?](#cyclotomic) · [Which rings have this property?](rings.md#dedekind) · [How do factors decide an equation?](#diophantine)

<a id="frobenius"></a>

### How often does a prime split completely?

1. **What is the Frobenius element of a prime?** 4 atoms.
   - *Needs, traced:* [Which primes lie over a given one?](rings.md#integral) · [Which fields are made of roots of unity?](fields.md#kummer) · [Why is there no zero at one?](#progressions) · [Which numbers are squares?](#reciprocity)
2. **How is a field known from its primes?** 3 atoms.
   - *Needs, traced:* [How many classes of ideals are there?](#ideals) · [What becomes of a prime number?](#ideals) · [What are the integers of a field?](#ideals) · [Which primes lie over a given one?](rings.md#integral) · [What does volume force?](geometry.md#lattice-points) · [How many ideals have a given norm?](#zeta-fields)
3. **How often does each symmetry occur as a Frobenius element?** 0 atoms.
   - *Missing, proof:* Chebotarev's density theorem for every Galois extension, by reduction to cyclic and cyclotomic ones. nt.frobenius.density states it without proof; the cyclotomic case is proved.

<a id="zeta-fields"></a>

### What does the zeta function of a field count?

1. **How many ideals have a given norm?** 4 atoms.
   - *Needs, traced:* [Which rings have this property?](rings.md#dedekind) · [What does a circle know about its inside?](analysis.md#holomorphic) · [How many units?](#ideals) · [What are the integers of a field?](#ideals) · [Which primes lie over a given one?](rings.md#integral) · [What are the three theorems?](analysis.md#limit-integral) · [What does a determinant do to volume?](analysis.md#measure)
2. **What does it give for quadratic and cyclotomic fields?** 6 atoms.
   - *Needs, traced:* [What are the integers of a cyclotomic field?](#cyclotomic) · [How do primes split in a larger ring?](rings.md#dedekind) · [What is a character for?](#progressions) · [How many ideals have a given norm?](#zeta-fields)

<a id="adeles"></a>

### What is gained by looking at all places at once?

1. **What is an adele?** 5 atoms.
   - *Needs, traced:* [Which rings have this property?](rings.md#dedekind) · [What are the integers of a field?](#ideals)
2. **Why do finiteness theorems become compactness?** 3 atoms.
   - *Needs, traced:* [What is an adele?](#adeles) · [Why are products of compact spaces compact?](topology.md#compact) · [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What are the integers of a field?](#ideals) · [What does volume force?](geometry.md#lattice-points) · [What do many coprime ideals give?](rings.md#split-ring)
3. **What are the characters of the adeles?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What is an adele?](#adeles) · [What is a $p$-adic number?](#hasse)
   - *Missing, statement:* Tate's functional equation for the zeta function of a number field. The family's natural summit; self-duality is held.

<a id="padic-analysis"></a>

### What is analysis when large powers of $p$ are small?

1. **What does it take for a series of $p$-adic numbers to converge?** 5 atoms.
   - *Needs, traced:* [What is a $p$-adic number?](#hasse)
2. **Where are the zeros?** 3 atoms.
   - *Needs, traced:* [What exists because most things are like it?](topology.md#baire) · [What is a $p$-adic number?](#hasse) · [Which primes lie over a given one?](rings.md#integral) · [What are the modules over a principal ideal domain?](rings.md#pid-modules) · [What do many coprime ideals give?](rings.md#split-ring)
3. **What do Bernoulli numbers know?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What is a $p$-adic number?](#hasse)

<a id="local-global"></a>

### Can the abelian extensions of a local field be listed from within?

1. **What are all local fields?** 7 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What is the characteristic?](rings.md#first-rings)
2. **Which extensions are tame?** 8 atoms.
   - *Needs, traced:* [What does a group of automorphisms fix?](fields.md#galois) · [What are all local fields?](#local-global) · [What does the derivative detect?](fields.md#separable)
3. **What does a formal group generate?** 3 atoms.
   - *Needs, traced:* [Why is there one field for every prime power?](fields.md#finite-fields) · [What is the characteristic?](rings.md#first-rings) · [What are all local fields?](#local-global) · [Which extensions are tame?](#local-global)
   - *Missing, statement:* Local class field theory: the reciprocity map and the existence theorem (through Lubin–Tate extensions). The question itself.

## Curves and forms

Cubic curves and functions with many symmetries.

<a id="elliptic-curves"></a>

### How many rational points does a curve have?

1. **What is the group of a cubic?** 4 atoms.
   - *Needs, traced:* [Which triples are Pythagorean?](#diophantine)
2. **What are the points of finite order?** 3 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [Which numbers are squares?](#reciprocity)
3. **Why do finitely many points generate all?** 3 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [What are the points of finite order?](#elliptic-curves)
   - *Missing, example:* The rank of three curves computed by descent: $0$, $1$ and $2$. The second and third reading prove finiteness and never compute a group.
4. **How many points are there modulo a prime?** 0 atoms.
   - *Missing, statement:* Hasse's bound $|\#E(\mathbb{F}_p) - p - 1|\le 2\sqrt p$ for every elliptic curve. The library counts points for special curves; the general bound is what cryptography and modularity use.

<a id="modular-forms"></a>

### What do the coefficients of a modular form count?

1. **What are all modular forms?** 5 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation) · [How rigid is such a function?](analysis.md#holomorphic)
2. **Which identities follow from a small space?** 4 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation) · [Why has the zeta function a symmetry?](analysis.md#continuation) · [How rigid is such a function?](analysis.md#holomorphic) · [What are all modular forms?](#modular-forms) · [How is a product turned into a sum?](#partitions-q)
3. **What do lattices have to do with it?** 3 atoms.
   - *Needs, traced:* [What does double periodicity force?](analysis.md#elliptic-functions) · [Why do the coefficients determine the function?](analysis.md#fourier-series) · [How rigid is such a function?](analysis.md#holomorphic) · [What are all modular forms?](#modular-forms)
4. **Which forms have multiplicative coefficients?** 0 atoms.
   - *Missing, statement:* On cusp forms for $\mathrm{SL}_2(\mathbb{Z})$ the Hecke operators commute and are self-adjoint, so there is a basis of eigenforms, and the series $\sum a_n n^{-s}$ of a normalised eigenform is a product over the primes. nt.modforms.hecke defines $T_p$ and proves the case of $\Delta$; the general theorem is absent.

<a id="partitions-q"></a>

### What does a product over all powers know?

1. **How is a product turned into a sum?** 6 atoms.
2. **How fast do partitions grow and which are divisible?** 3 atoms.
   - *Needs, traced:* [How is a product turned into a sum?](#partitions-q)
