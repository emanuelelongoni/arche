<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Numbers

A delta fed by all the others: congruences, squares, sizes of primes, ideals, and the places where a number can be looked at.

## First words

What the integers owe to division with remainder, which other numbers deserve to be called whole, and how a number is known from its approximations.

<a id="division"></a>

### What does division with remainder decide?

Far more than one expects of it. Repeated division finds the greatest common divisor and writes it as a combination of the two numbers. That equation decides which linear equations have integer solutions, shows that a prime dividing a product divides a factor, and so makes the factorisation into primes unique. If one keeps only the remainders, one can still add and multiply, and one knows exactly when one can divide. Raising to a power then returns to 1 after a number of steps that can be calculated.

*What belongs here.* A reading belongs if its statements are about the integers and its proofs come down to division with remainder, order and induction. The same theorems for other rings stand with the rings, and what remainders say about equations of higher degree has inquiries of its own.

1. **Which numbers can be reached from two?** 5 atoms.
   - *Answer:* With steps of $a$ and $b$ in both directions, exactly the multiples of $\gcd(a,b)$. Euclid's algorithm finds this number without factorising anything, and going back through it one finds the steps. All ways to reach a number differ by the ways to return to 0. If one may only step forwards, some small numbers are missing, and for coprime $a$ and $b$ exactly half of those below a bound.
   - *Opening:* You have many coins of value 3 and 5, and nobody gives change. You cannot pay 1, 2, 4 or 7. Which other amounts can you not pay? None. And if the values are 97 and 101? Then 4800 amounts cannot be paid, and the largest is 9599. How can one know this without a list?
   - *Afterwards the reader can* find a greatest common divisor by division, and write it as a combination of the two numbers
   - *Afterwards the reader can* decide whether $ax + by = c$ has integer solutions, and list all of them from one
   - *Afterwards the reader can* explain why one solution can serve as origin and none is preferred
   - *Afterwards the reader can* find the largest amount that two kinds of coins cannot pay
   - *Leads to* [What are the subgroups of the integers?](groups.md#cyclic): The numbers reached form a subgroup, and the same division shows that there are no other subgroups of the integers.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): Solutions form a torsor there too. In both places a group of shifts carries any solution to any other, and the same theorem on torsors applies.
   - *Leads to* [What do the quotients in Euclid's algorithm know?](#approximations): The quotients, which are thrown away here, are the subject there.
   - *For the writer:* The torsor is met here for the first time by a reader who begins with numbers. Do not send the reader to the general definition, which speaks of actions. Say in one paragraph what the group is (the solutions with right side 0), what it does (it shifts solutions) and what "exactly one" means. The picture is the grid of integer points with the parallel lines $3x + 5y = c$: each line meets the grid in equally spaced points, and the coins are the part in the first quadrant. A second picture is the rectangle of 1071 by 462 cut into squares. Problem: x.nt.division.hundred. The proof on coins is the hardest of the page and may stand behind the picture, in which the symmetry is a half turn.
2. **Why can a number not be factored in two ways?** 4 atoms.
   - *Answer:* Because a prime that divides a product divides one of the factors. This is not contained in the definition of a prime, and there are systems of numbers in which it fails. For the integers it follows from the equation $dx + ay = 1$. It can also be avoided: the least number with two factorisations would yield a smaller one by subtraction. Once the primes of a number are fixed, divisibility becomes a comparison of exponents.
   - *Opening:* Suppose that only the numbers 1, 5, 9, 13, 17, ... existed, which leave the remainder 1 on division by 4. You can still multiply. Now 9, 21 and 49 cannot be split any further, and $9 \cdot 49 = 21 \cdot 21$. What protects the ordinary numbers from this?
   - *Afterwards the reader can* prove unique factorisation in two ways, and name the property of the integers that each proof uses
   - *Afterwards the reader can* find the step of a proof that fails in a given system of numbers
   - *Afterwards the reader can* calculate with exponents of primes, for products, sums, greatest common divisors and least common multiples
   - *Afterwards the reader can* decide questions on powers and roots by comparing exponents
   - *Needs* [Which numbers can be reached from two?](#division): The equation $dx + ay = 1$ for coprime numbers, and what follows for a divisor of a product.
   - *Leads to* [Why do they never end?](#primes-first): Every number has prime factors. How many primes does that require?
   - *Leads to* [What happens if the digits go on to the left?](#approximations): The exponent of one prime becomes a measure of size.
   - *Leads to* [What becomes of a prime when more numbers are admitted?](#whole-numbers): The primes themselves may split when more numbers are admitted, and unique factorisation must be asked for again.
   - *For the writer:* The comparison mentions a third proof, from the theorem of Jordan and Hölder. One sentence is enough here: a number read as a group of that order has the primes as its pieces. Rings are not needed; say only that the first proof is the one that survives in other systems of numbers. For the proof with the least counterexample write $m$ out once with chosen primes. Show the irrationality of $\sqrt n$ by exponents. The picture: the divisors of $360 = 2^3 \cdot 3^2 \cdot 5$ as the points of a box with $4 \cdot 3 \cdot 2$ points, where dividing means going down along the edges, and gcd and lcm are the opposite corners of the box that two points span. Problem: x.nt.division.square-cube.
3. **What can one still do when only remainders are kept?** 4 atoms.
   - *Answer:* Add, subtract and multiply, because the remainder of a result depends only on the remainders of what went in. One can divide by $c$ exactly when $c$ and the modulus are coprime. Otherwise a factor can be cancelled only at the price of a smaller modulus. Two remainders for coprime moduli can be prescribed at will. Exponents follow another rule, which the next page finds.
   - *Opening:* Is $4271 \cdot 386 = 1648660$? You can see that it is not without multiplying: the alternating sums of the digits do not fit. Why does this work, and why does the sum of the digits not find the mistake?
   - *Afterwards the reader can* replace numbers by congruent ones in sums and products
   - *Afterwards the reader can* solve $cx \equiv b$ modulo $m$, and count the classes of solutions before finding them
   - *Afterwards the reader can* put remainders for coprime moduli together
   - *Afterwards the reader can* show that $x^2 = 4y + 3$ and similar equations have no integer solution, by trying the few classes of a modulus that one can read off
   - *Needs* [Which numbers can be reached from two?](#division): Linear equations in integers, and Euclid's lemma.
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): Multiplication by $c$ sends equally many classes to every class that it reaches. That is the reason for the number of solutions.
   - *Leads to* [When does a power return to 1?](#division): The right modulus for exponents.
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): The same theorem for ideals of any ring, which contains this one.
   - *Leads to* [When do blocks multiply?](groups.md#quotient-group): Classes can be multiplied here because of one line of algebra. For groups one asks which classes allow it.
   - *Leads to* [What do powers do modulo $n$?](#remainders): Equations of higher degree, looked at modulo $n$.
   - *For the writer:* The quotient is met here for a beginner in numbers: say that a class is a new object, and that a rule given by representatives must be checked once. The picture is the clock with $m$ points and the map $x \mapsto cx$ drawn as arrows: for $m = 15$ and $c = 6$ three arrows end at each point that is reached. The chosen proof of the Chinese remainder theorem calls the case of two moduli Theorem 1 and a fact on coprime numbers (E1): replace them by this: $x = x' + M't$ solves the last congruence exactly if $M't \equiv a_r - x'$ modulo $m_r$, and since $M'$ and $m_r$ are coprime, $t$ exists and is unique modulo $m_r$. Do the opening with numbers at once: the alternating sums give $3 \cdot 1$ on one side and 2 on the other, modulo 11. Problem: x.nt.division.endings, which prepares the ten-adic numbers.
4. **When does a power return to 1?** 4 atoms.
   - *Answer:* If the base is coprime to the modulus $m$, at the latest after $\varphi(m)$ steps, where $\varphi(m)$ is the number of classes that have an inverse. For a prime modulus this number is $p - 1$, and the product of all those classes is $-1$. The number $\varphi(m)$ follows from the prime factors of $m$. If the base shares a prime with the modulus, no power with a positive exponent is 1.
   - *Opening:* What are the last two digits of $7^{2027}$? The number has 1714 digits, and two small divisions are enough to find them. The first guess, to reduce the exponent modulo 100, gives a wrong answer.
   - *Afterwards the reader can* calculate $\varphi(m)$ and explain why it is multiplicative for coprime factors
   - *Afterwards the reader can* find a large power modulo $m$, also when the base and the modulus share a prime
   - *Afterwards the reader can* prove the theorems of Euler and Wilson by permuting and by pairing classes
   - *Afterwards the reader can* say which exponents may be exchanged for one another, and why the modulus itself is the wrong one
   - *Afterwards the reader can* explain why the converse of Fermat's theorem fails, and why a failed test still proves that a number is composite
   - *Needs* [What can one still do when only remainders are kept?](#division): Which classes have an inverse, and how remainders for coprime moduli are put together.
   - *Needs* [Why can a number not be factored in two ways?](#division): The value of $\varphi$ is calculated from the prime factors.
   - *Leads to* [Why does the order of an element divide the order of a finite group?](groups.md#order-of-element): The least exponent that works divides every other one. For groups this is the theorem of Lagrange, and it contains Euler's theorem.
   - *Leads to* [Why are the units modulo a prime cyclic?](groups.md#cyclic): For a prime modulus one class has all others as its powers.
   - *Leads to* [Which numbers are squares?](#reciprocity): Halfway to $p - 1$ the power is 1 or $-1$, and this tells squares from nonsquares.
   - *For the writer:* The ideas need no groups, but the older atoms are written in that language, so the page tells them again. Products of invertible classes are invertible, with the product of the inverses. If $a^k \equiv 1$ with $k \ge 1$, then $a^{k-1}$ is an inverse of $a$, so $a$ is coprime to the modulus. For Fermat's theorem multiply by $a$ to include the multiples of $p$. For Wilson's theorem every class except 1 and $-1$ differs from its inverse, the pairs multiply to 1, and $1 \cdot (-1)$ remains. The method for a base that shares a prime with the modulus: split the modulus, and note that one part gives 0 for large exponents. The picture is the clock modulo 7 with the arrows $x \mapsto 3x$: one cycle through all six classes, and three cycles of length two for $x \mapsto 6x$.

<a id="whole-numbers"></a>

### Which numbers are whole in a larger field?

1. **Which numbers deserve to be called whole?** 2 atoms.
   - *Needs, traced:* [What is an integral element?](rings.md#integral)
2. **What do ordinary integers know about a larger number?** 1 atoms.
   - *Needs, traced:* [Which primes lie over a given one?](rings.md#integral) · [What does volume force?](geometry.md#lattice-points)
3. **What becomes of a prime when more numbers are admitted?** 2 atoms.
   - *Needs, traced:* [Which primes stay prime?](rings.md#gaussian) · [What are the integers of a field?](#ideals) · [What does the content of a polynomial carry?](rings.md#polynomials) · [What is a prime, and what is only irreducible?](rings.md#unique-factorisation)

<a id="approximations"></a>

### How is a number known from its approximations?

1. **What do the quotients in Euclid's algorithm know?** 1 atoms.
2. **How can every number be given a name in whole numbers?** 2 atoms.
   - *Needs, traced:* [What do the quotients in Euclid's algorithm know?](#approximations) · [What does a continued fraction give?](#continued)
3. **What happens if the digits go on to the left?** 2 atoms.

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
   - *Needs, traced:* [What does Möbius undo?](#arithmetic-functions) · [What can one still do when only remainders are kept?](#division) · [Why is there no zero at one?](#progressions) · [How does one see the law of quadratic reciprocity?](#reciprocity) · [Which numbers are squares?](#reciprocity) · [What do many moduli say at once?](#sieves)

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
   - *Needs, traced:* [What can one still do when only remainders are kept?](#division) · [What do all places together know?](#hasse) · [How is a form made diagonal?](linear.md#quadratic) · [When may a part be cancelled?](linear.md#witt)
4. **What do all places together know?** 3 atoms.
   - *Needs, traced:* [When does an approximate root become a root?](#hasse) · [How does one see the law of quadratic reciprocity?](#reciprocity) · [Which numbers are squares?](#reciprocity)
5. **Where does the principle fail?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What can one still do when only remainders are kept?](#division) · [What does a group of automorphisms fix?](fields.md#galois) · [What is a $p$-adic number?](#hasse) · [When does an approximate root become a root?](#hasse) · [Which numbers are squares?](#reciprocity)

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
2. **How do forms and ideals correspond?** 5 atoms.
   - *Needs, traced:* [How do primes split in a larger ring?](rings.md#dedekind) · [What are the integers of a field?](#ideals)

## Fractions close to numbers

How well can a fraction imitate an irrational number?

<a id="continued"></a>

### How well can a fraction imitate an irrational number?

1. **What does a continued fraction give?** 7 atoms.
2. **Which numbers resist?** 4 atoms.
   - *Needs, traced:* [How can every number be given a name in whole numbers?](#approximations) · [What does a continued fraction give?](#continued) · [Which digits are typical?](dynamics.md#ergodic)
3. **When does it repeat?** 5 atoms.
   - *Needs, traced:* [What does a continued fraction give?](#continued) · [Why can a number not be factored in two ways?](#division)
4. **What is the continued fraction of $e$?** 1 atoms.
   - *Needs, traced:* [What does a continued fraction give?](#continued)

<a id="irrational"></a>

### How does one prove that a number is irrational?

1. **Why is a root an integer or irrational?** 3 atoms.
   - *Needs, traced:* [Why can a number not be factored in two ways?](#division)
2. **What about $e$ and $\pi$?** 3 atoms.
3. **Which numbers are not algebraic?** 5 atoms.
4. **What did Lindemann and Weierstrass prove?** 2 atoms.
   - *Needs, traced:* [Why is nothing lost in either direction?](fields.md#galois) · [What is an integral element?](rings.md#integral)
5. **Why is $\zeta(3)$ irrational?** *(bridge)* 4 atoms.
   - *Needs, traced:* [May one integrate in either order?](analysis.md#limit-integral) · [What are the three theorems?](analysis.md#limit-integral) · [How does analysis return to counting?](#pnt)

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
4. **What does the best known remainder say?** *(tangent)* 4 atoms.
   - *Needs, traced:* [How large is a typical value?](#arithmetic-functions) · [How rigid is such a function?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What does complex differentiability say about directions?](analysis.md#holomorphic) · [Can it be done without complex numbers?](#pnt) · [What does the zeta function know?](#pnt) · [What happens near a hole?](analysis.md#residues) · [How many zeros can a bounded function have?](analysis.md#zeros)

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
   - *Needs, traced:* [What do the quotients in Euclid's algorithm know?](#approximations) · [What does a continued fraction give?](#continued) · [When does it repeat?](#continued) · [What are the integers of a field?](#ideals) · [What does volume force?](geometry.md#lattice-points)

<a id="cyclotomic"></a>

### What do the roots of unity teach?

1. **What are the integers of a cyclotomic field?** 5 atoms.
   - *Needs, traced:* [Which fields are made of roots of unity?](fields.md#kummer) · [What do ordinary integers know about a larger number?](#whole-numbers)
2. **How did Kummer attack Fermat?** 2 atoms.
   - *Needs, traced:* [What are the integers of a cyclotomic field?](#cyclotomic) · [Which rings have this property?](rings.md#dedekind) · [How do factors decide an equation?](#diophantine)

<a id="frobenius"></a>

### How often does a prime split completely?

1. **What is the Frobenius element of a prime?** 4 atoms.
   - *Needs, traced:* [Which primes lie over a given one?](rings.md#integral) · [Which fields are made of roots of unity?](fields.md#kummer) · [Why is there no zero at one?](#progressions) · [Which numbers are squares?](#reciprocity)
2. **How is a field known from its primes?** 3 atoms.
   - *Needs, traced:* [How many classes of ideals are there?](#ideals) · [What becomes of a prime number?](#ideals) · [Which primes lie over a given one?](rings.md#integral) · [What does volume force?](geometry.md#lattice-points) · [What do ordinary integers know about a larger number?](#whole-numbers) · [How many ideals have a given norm?](#zeta-fields)
3. **How often does each symmetry occur as a Frobenius element?** 0 atoms.
   - *Missing, proof:* Chebotarev's density theorem for every Galois extension, by reduction to cyclic and cyclotomic ones. nt.frobenius.density states it without proof; the cyclotomic case is proved.

<a id="zeta-fields"></a>

### What does the zeta function of a field count?

1. **How many ideals have a given norm?** 4 atoms.
   - *Needs, traced:* [Which rings have this property?](rings.md#dedekind) · [What does a circle know about its inside?](analysis.md#holomorphic) · [How many units?](#ideals) · [Which primes lie over a given one?](rings.md#integral) · [What are the three theorems?](analysis.md#limit-integral) · [What does a determinant do to volume?](analysis.md#measure) · [What do ordinary integers know about a larger number?](#whole-numbers)
2. **What does it give for quadratic and cyclotomic fields?** 6 atoms.
   - *Needs, traced:* [What are the integers of a cyclotomic field?](#cyclotomic) · [How do primes split in a larger ring?](rings.md#dedekind) · [What is a character for?](#progressions) · [How many ideals have a given norm?](#zeta-fields)

<a id="adeles"></a>

### What is gained by looking at all places at once?

1. **What is an adele?** 5 atoms.
   - *Needs, traced:* [Which rings have this property?](rings.md#dedekind) · [What do ordinary integers know about a larger number?](#whole-numbers)
2. **Why do finiteness theorems become compactness?** 3 atoms.
   - *Needs, traced:* [What is an adele?](#adeles) · [Why are products of compact spaces compact?](topology.md#compact) · [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What does volume force?](geometry.md#lattice-points) · [What do many coprime ideals give?](rings.md#split-ring) · [What do ordinary integers know about a larger number?](#whole-numbers)
3. **What are the characters of the adeles?** *(tangent)* 5 atoms.

<a id="padic-analysis"></a>

### What is analysis when large powers of $p$ are small?

1. **What does it take for a series of $p$-adic numbers to converge?** 5 atoms.
2. **Where are the zeros?** 3 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations) · [What exists because most things are like it?](topology.md#baire) · [Which primes lie over a given one?](rings.md#integral) · [What are the modules over a principal ideal domain?](rings.md#pid-modules) · [What do many coprime ideals give?](rings.md#split-ring)
3. **What do Bernoulli numbers know?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations) · [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What is a $p$-adic number?](#hasse)

<a id="local-global"></a>

### Can the abelian extensions of a local field be listed from within?

1. **What are all local fields?** 7 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What is the characteristic?](rings.md#first-rings)
2. **Which extensions are tame?** 8 atoms.
   - *Needs, traced:* [What does a group of automorphisms fix?](fields.md#galois) · [What are all local fields?](#local-global) · [What does the derivative detect?](fields.md#separable)
3. **What does a formal group generate?** 6 atoms.
   - *Needs, traced:* [What are all local fields?](#local-global) · [Which extensions are tame?](#local-global)

## Curves and forms

Cubic curves and functions with many symmetries.

<a id="elliptic-curves"></a>

### How many rational points does a curve have?

1. **What is the group of a cubic?** 4 atoms.
   - *Needs, traced:* [Which triples are Pythagorean?](#diophantine)
2. **What are the points of finite order?** 3 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [Which numbers are squares?](#reciprocity)
3. **Why do finitely many points generate all?** 5 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [What are the points of finite order?](#elliptic-curves) · [One theorem, two uses: abelian groups and operators](rings.md#pid-modules)
4. **How many points are there modulo a prime?** 2 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [Why is there one field for every prime power?](fields.md#finite-fields) · [What does the content of a polynomial carry?](rings.md#polynomials)

<a id="modular-forms"></a>

### What do the coefficients of a modular form count?

1. **What are all modular forms?** 5 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation) · [How rigid is such a function?](analysis.md#holomorphic)
2. **Which identities follow from a small space?** 4 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation) · [Why has the zeta function a symmetry?](analysis.md#continuation) · [How rigid is such a function?](analysis.md#holomorphic) · [What are all modular forms?](#modular-forms) · [How is a product turned into a sum?](#partitions-q)
3. **What do lattices have to do with it?** 3 atoms.
   - *Needs, traced:* [What does double periodicity force?](analysis.md#elliptic-functions) · [Why do the coefficients determine the function?](analysis.md#fourier-series) · [How rigid is such a function?](analysis.md#holomorphic) · [What are all modular forms?](#modular-forms)
4. **Which forms have multiplicative coefficients?** 3 atoms.
   - *Needs, traced:* [What do angles determine?](geometry.md#hyperbolic) · [What are all modular forms?](#modular-forms) · [Which identities follow from a small space?](#modular-forms) · [What does the zeta function know?](#pnt) · [What do commuting operators share?](linear.md#several)

<a id="partitions-q"></a>

### What does a product over all powers know?

1. **How is a product turned into a sum?** 6 atoms.
2. **How fast do partitions grow and which are divisible?** 3 atoms.
   - *Needs, traced:* [How is a product turned into a sum?](#partitions-q)
