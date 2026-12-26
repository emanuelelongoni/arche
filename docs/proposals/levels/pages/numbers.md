<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Numbers

A delta fed by all the others: congruences, squares, sizes of primes, ideals, and the places where a number can be looked at.

## First words

What the integers owe to division with remainder, which other numbers deserve to be called whole, and how a number is known from its approximations.

<a id="division"></a>

### What does division with remainder decide?

Far more than one expects of it. Repeated division finds the greatest common divisor and writes it as a combination of the two numbers. That equation decides which linear equations have integer solutions, shows that a prime dividing a product divides a factor, and so makes the factorisation into primes unique. If one keeps only the remainders, one can still add and multiply, and one knows exactly when one can divide. Raising to a power then returns to 1 after a number of steps that can be calculated.

*What belongs here.* A reading belongs if its statements are about the integers and its proofs come down to division with remainder, order and induction. The same theorems for other rings stand with the rings, and what remainders say about equations of higher degree has inquiries of its own.

1. **Which numbers can be reached from two?** **Exists:** `dev.nt.division.linear-equation.reached-from-two`. 5 atoms.
   - *Answer:* With steps of $a$ and $b$ in both directions, exactly the multiples of $\gcd(a,b)$. Euclid's algorithm finds this number without factorising anything, and going back through it one finds the steps. All ways to reach a number differ by the ways to return to 0. If one may only step forwards, some small numbers are missing, and for coprime $a$ and $b$ exactly half of those below a bound.
   - *Opening:* You have many coins of value 3 and 5, and nobody gives change. You cannot pay 1, 2, 4 or 7. Which other amounts can you not pay? None. And if the values are 97 and 101? Then 4800 amounts cannot be paid, and the largest is 9599. How can one know this without a list?
   - *Afterwards the reader can* find a greatest common divisor by division, and write it as a combination of the two numbers
   - *Afterwards the reader can* decide whether $ax + by = c$ has integer solutions, and list all of them from one
   - *Afterwards the reader can* explain why one solution can serve as origin and none is preferred
   - *Afterwards the reader can* find the largest amount that two kinds of coins cannot pay
   - *Leads to* [What are the subgroups of the integers?](groups.md#cyclic): The numbers $ax+by$ with integers $x$ and $y$ are the multiples of one number, the greatest common divisor of $a$ and $b$. Division with remainder shows the same for every subgroup of the integers: it consists of the multiples of one number.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): From any integer solution of $ax+by=c$ to any other there is exactly one shift by a solution of $ax+by=0$, as there is one vector between two points of a plane. But the midpoint of two integer solutions need not be an integer solution.
   - *Leads to* [What do the quotients in Euclid's algorithm know?](#approximations): The quotients, which are thrown away here, are the subject there.
   - *For the writer:* The torsor is met here for the first time by a reader who begins with numbers. Do not send the reader to the general definition, which speaks of actions. Say in one paragraph what the group is (the solutions with right side 0), what it does (it shifts solutions) and what "exactly one" means. The picture is the grid of integer points with the parallel lines $3x + 5y = c$: each line meets the grid in equally spaced points, and the coins are the part in the first quadrant. A second picture is the rectangle of 1071 by 462 cut into squares. Problem: x.nt.division.hundred. The proof on coins is the hardest of the page and may stand behind the picture, in which the symmetry is a half turn.
2. **Why can a number not be factored in two ways?** **Exists:** `dev.nt.division.exponents.one-factorisation`. 4 atoms.
   - *Answer:* Because a prime that divides a product divides one of the factors. This is not contained in the definition of a prime, and there are systems of numbers in which it fails. For the integers it follows from the equation $dx + ay = 1$. It can also be avoided: the least number with two factorisations would yield a smaller one by subtraction. Once the primes of a number are fixed, divisibility becomes a comparison of exponents.
   - *Opening:* Suppose that only the numbers 1, 5, 9, 13, 17, ... existed, which leave the remainder 1 on division by 4. You can still multiply. Now 9, 21 and 49 cannot be split any further, and $9 \cdot 49 = 21 \cdot 21$. What protects the ordinary numbers from this?
   - *Afterwards the reader can* prove unique factorisation in two ways, and name the property of the integers that each proof uses
   - *Afterwards the reader can* find the step of a proof that fails in a given system of numbers
   - *Afterwards the reader can* calculate with exponents of primes, for products, sums, greatest common divisors and least common multiples
   - *Afterwards the reader can* decide questions on powers and roots by comparing exponents
   - *Needs* [Which numbers can be reached from two?](#division): The equation $dx + ay = 1$ for coprime numbers, and what follows for a divisor of a product.
   - *Leads to* [Why do they never end, and does one find them all?](#primes-first): Every number has prime factors. How many primes does that require?
   - *Leads to* [What happens if the digits go on to the left?](#approximations): The exponent of one prime becomes a measure of size.
   - *Leads to* [What becomes of a prime number when i is admitted?](#whole-numbers): The primes themselves may split when more numbers are admitted, and unique factorisation must be asked for again.
   - *For the writer:* The comparison mentions a third proof, from the theorem of Jordan and Hölder. One sentence is enough here: a number read as a group of that order has the primes as its pieces. Rings are not needed; say only that the first proof is the one that survives in other systems of numbers. For the proof with the least counterexample write $m$ out once with chosen primes. Show the irrationality of $\sqrt n$ by exponents. The picture: the divisors of $360 = 2^3 \cdot 3^2 \cdot 5$ as the points of a box with $4 \cdot 3 \cdot 2$ points, where dividing means going down along the edges, and gcd and lcm are the opposite corners of the box that two points span. Problem: x.nt.division.square-cube.
3. **What can one still do when only remainders are kept?** **Exists:** `dev.nt.division.linear-congruence.what-remainders-keep`. 4 atoms.
   - *Answer:* Add, subtract and multiply, because the remainder of a result depends only on the remainders of what went in. One can divide by $c$ exactly when $c$ and the modulus are coprime. Otherwise a factor can be cancelled only at the price of a smaller modulus. Two remainders for coprime moduli can be prescribed at will. Exponents follow another rule, which the next page finds.
   - *Opening:* Is $4271 \cdot 386 = 1648660$? You can see that it is not without multiplying: the alternating sums of the digits do not fit. Why does this work, and why does the sum of the digits not find the mistake?
   - *Afterwards the reader can* replace numbers by congruent ones in sums and products
   - *Afterwards the reader can* solve $cx \equiv b$ modulo $m$, and count the classes of solutions before finding them
   - *Afterwards the reader can* put remainders for coprime moduli together
   - *Afterwards the reader can* show that $x^2 = 4y + 3$ and similar equations have no integer solution, by trying the few classes of a modulus that one can read off
   - *Needs* [Which numbers can be reached from two?](#division): Linear equations in integers, and Euclid's lemma.
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): The classes $x$ modulo $m$ with $cx=0$ form a subgroup. The solutions of $cx=b$, if there are any, form a coset of it. All cosets have the same size, so every $b$ that is reached has equally many solutions.
   - *Leads to* [When does a power return to 1?](#division): The right modulus for exponents.
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): Two remainders modulo coprime numbers always belong to a common integer. In any ring, with ideals $I$ and $J$ in place of the moduli, remainders $r$ and $s$ belong to a common element exactly if $r-s$ lies in $I+J$.
   - *Leads to* [When do blocks multiply?](groups.md#quotient-group): The remainder of a sum depends only on the remainders of the terms. If a group is cut into blocks, one can ask the same of products. It holds exactly if the blocks are the cosets of a subgroup whose left and right cosets agree.
   - *Leads to* [For which moduli does the $n$-th power give every number back?](#remainders): Equations of higher degree, looked at modulo $n$.
   - *For the writer:* The quotient is met here for a beginner in numbers: say that a class is a new object, and that a rule given by representatives must be checked once. The picture is the clock with $m$ points and the map $x \mapsto cx$ drawn as arrows: for $m = 15$ and $c = 6$ three arrows end at each point that is reached. The chosen proof of the Chinese remainder theorem calls the case of two moduli Theorem 1 and a fact on coprime numbers (E1): replace them by this: $x = x' + M't$ solves the last congruence exactly if $M't \equiv a_r - x'$ modulo $m_r$, and since $M'$ and $m_r$ are coprime, $t$ exists and is unique modulo $m_r$. Do the opening with numbers at once: the alternating sums give $3 \cdot 1$ on one side and 2 on the other, modulo 11. Problem: x.nt.division.endings, which prepares the ten-adic numbers.
4. **When does a power return to 1?** **Exists:** `dev.grp.cosets.fermat-euler.what-powers-do`. 4 atoms.
   - *Answer:* If the base is coprime to the modulus $m$, at the latest after $\varphi(m)$ steps, where $\varphi(m)$ is the number of classes that have an inverse. For a prime modulus this number is $p - 1$, and the product of all those classes is $-1$. The number $\varphi(m)$ follows from the prime factors of $m$. If the base shares a prime with the modulus, no power with a positive exponent is 1.
   - *Opening:* What are the last two digits of $7^{2027}$? The number has 1714 digits, and two small divisions are enough to find them.
   - *Afterwards the reader can* calculate $\varphi(m)$ and explain why it is multiplicative for coprime factors
   - *Afterwards the reader can* find a large power modulo $m$, also when the base and the modulus share a prime
   - *Afterwards the reader can* prove the theorems of Euler and Wilson by permuting and by pairing classes
   - *Afterwards the reader can* say which exponents may be exchanged for one another, and why the modulus itself is the wrong one
   - *Afterwards the reader can* explain why the converse of Fermat's theorem fails, and why a failed test still proves that a number is composite
   - *Needs* [What can one still do when only remainders are kept?](#division): Which classes have an inverse, and how remainders for coprime moduli are put together.
   - *Needs* [Why can a number not be factored in two ways?](#division): The value of $\varphi$ is calculated from the prime factors.
   - *Leads to* [Why does the order of an element divide the order of a finite group?](groups.md#order-of-element): The least exponent that works divides every other one. In a finite group it also divides the number of elements, and this contains Euler's theorem.
   - *Leads to* [Why are the units modulo a prime cyclic?](groups.md#cyclic): For a prime modulus there is a class that has all classes except 0 as its powers.
   - *Leads to* [Which remainders are squares?](#reciprocity): For an odd prime $p$ the power halfway to $p - 1$ is 1 or $-1$, if $p$ does not divide the base. This tells squares from nonsquares.
   - *For the writer:* The ideas need no groups, but the older atoms are written in that language, so the page tells them again. Products of invertible classes are invertible, with the product of the inverses. If $a^k \equiv 1$ with $k \ge 1$, then $a^{k-1}$ is an inverse of $a$, so $a$ is coprime to the modulus. For Fermat's theorem multiply by $a$ to include the multiples of $p$. For Wilson's theorem every class except 1 and $-1$ differs from its inverse, the pairs multiply to 1, and $1 \cdot (-1)$ remains. The method for a base that shares a prime with the modulus: split the modulus, and note that one part gives 0 for large exponents. The picture is the clock modulo 7 with the arrows $x \mapsto 3x$: one cycle through all six classes, and three cycles of length two for $x \mapsto 6x$.

<a id="whole-numbers"></a>

### Which numbers are whole in a larger field?

Those that satisfy an equation with integer coefficients and leading coefficient 1. They can be added and multiplied, the rational ones among them are the ordinary integers, and one denominator is enough for all their powers. Two ordinary integers, the norm and the trace, answer many questions about them. A third, the discriminant, limits what one may have overlooked. An ordinary prime need not stay prime in such a field. It can split into several factors, or be divisible by a square.

*What belongs here.* A reading belongs if it is about the whole numbers of one field of finite degree over the rational numbers, and if it can be read before the class group. How ideals replace numbers in general, how many units there are, and which primes split in a given field have inquiries of their own.

1. **Which numbers deserve to be called whole?** **Exists:** `dev.nt.whole.powers.which-numbers-are-whole`. 4 atoms.
   - *Answer:* The roots of polynomials with integer coefficients and leading coefficient 1. For a given number a single polynomial decides, the minimal one. The meaning of the condition shows in the powers: for a whole number no power needs a new denominator, and for every other algebraic number the denominators have no common bound. Every algebraic number becomes whole after multiplication by a positive integer.
   - *Opening:* Compare $\frac{1+\sqrt5}2$ and $\frac{1+\sqrt3}2$. Both seem to be halves. Multiply each by itself again and again. The first never produces a new fraction: its powers are $\varphi+1$, $2\varphi+1$, $3\varphi+2$, ... The second needs the denominators 2, 2, 4, 4, 8, ... Which of the two is a whole number?
   - *Afterwards the reader can* decide from the minimal polynomial whether an algebraic number is an algebraic integer
   - *Afterwards the reader can* explain the condition on the leading coefficient by the denominators of the powers
   - *Afterwards the reader can* multiply an algebraic number by a positive integer that makes it whole
   - *Afterwards the reader can* find whole numbers of a field that are not integer polynomials in its generator
   - *Afterwards the reader can* prove that a cosine is not rational, or an angle not a fraction of a full turn
   - *Needs* [Why can a number not be factored in two ways?](#division): A rational root of a polynomial with leading coefficient 1 is an integer, for the reason that makes roots irrational.
   - *Needs* [What can one new element satisfy?](fields.md#seen-from-below): The minimal polynomial of an algebraic number, and the powers that form a basis.
   - *Helped by* [Why does the sum of two roots satisfy an equation too?](fields.md#seen-from-below): The same matrices show that sums of algebraic numbers are algebraic and that sums of whole numbers are whole.
   - *Leads to* [What do ordinary integers know about a larger number?](#whole-numbers): The coefficients of the equation are ordinary integers that know a good deal about the number.
   - *Leads to* [How does one know that no whole number is missing?](#whole-numbers): A generator can miss whole numbers. How many?
   - *Leads to* [What is an integral element?](rings.md#integral): An element $x$ of a commutative ring is integral over a subring $A$ if a polynomial over $A$ with leading coefficient $1$ vanishes at it. The test is again a finite list containing $1$ that $x$ sends into its own combinations over $A$.
   - *Leads to* [Why is a root an integer or irrational?](#irrational): A whole number that is rational is an integer. For the root of an integer this is a proof of irrationality, and there it stands beside others.
   - *For the writer:* The page begins with the powers in nt.whole.eg-halves and gives the definition afterwards; the part of that example that rests on the two theorems comes after them. Whole number, algebraic integer and integral element are one notion, and the page says so once. An eigenvalue is recalled as a root of the characteristic polynomial. What the witness says about the index is a look ahead. The picture has two rows of points: in the plane with coordinates $x,y$ for $x+y\alpha$ the powers of $\varphi$ lie on the grid of integer points, and those of $\frac{1+\sqrt3}2$ leave every refinement of it. The quadratic fields are the first complete list, but the statement nt.ideals.integers names a number $\omega$ with the discriminant in it. On this page give the simple basis: $1,\sqrt d$ or, for $d\equiv1$ modulo 4, $1,\frac{1+\sqrt d}2$. Do not use the letters $N$ and $D$ yet. The proof of the powers uses that a subgroup of a grid $\mathbb Z^n$ has finitely many generators; state this as a fact with its link. That in some fields no generator reaches all whole numbers (nt.frobenius.false-monogenic) is worth a sentence with its link. Problem: x.nt.whole.angles.
2. **What do ordinary integers know about a larger number?** **Exists:** `dev.nt.whole.norm.what-ordinary-integers-know`. 4 atoms.
   - *Answer:* Multiplication by a number is a matrix, and its determinant and its trace do not depend on the basis. They are the product and the sum of all images of the number in $\mathbb C$. For a whole number both are ordinary integers. The norm turns products into products, and every whole number divides its norm. So a whole number has a whole inverse exactly if its norm is 1 or $-1$. But a number can have an integer norm without being whole.
   - *Opening:* Is $\frac1{1+\sqrt[3]2}$ a whole number? And $\frac1{1+\sqrt[3]2+\sqrt[3]4}$? One determinant with three rows gives $a^3+2b^3+4c^3-6abc$. For the first number this is 3, for the second 1. That is the answer: no and yes.
   - *Afterwards the reader can* calculate norm, trace and characteristic polynomial of an element from a matrix
   - *Afterwards the reader can* calculate them again from the images in the complex numbers, and say why both ways agree
   - *Afterwards the reader can* decide whether a whole number is a unit, and find its inverse
   - *Afterwards the reader can* use the norm as a necessary condition when one whole number divides another
   - *Afterwards the reader can* say why the norm alone does not decide whether a number is whole, and what does
   - *Needs* [Which numbers deserve to be called whole?](#whole-numbers): The definition, and that the minimal polynomial of a whole number has integer coefficients.
   - *Needs* [What does a small field see in a larger one?](fields.md#seen-from-below): Multiplication by an element is a linear map, and degrees multiply.
   - *Helped by* [Why are all volumes multiples of one?](linear.md#determinant): The norm is a determinant. There every alternating multilinear function of $n$ columns is shown to be a multiple of the determinant. Applied to $\det(Ma_1,\dots,Ma_n)$ this gives $\det(MA)=\det M\cdot\det A$, and so norms multiply.
   - *Leads to* [How does one know that no whole number is missing?](#whole-numbers): The traces of all products form a matrix, and its determinant measures a basis.
   - *Leads to* [How many units?](#ideals): Which whole numbers have the norm 1 or $-1$? For real quadratic fields this leads to Pell's equation, or to the same equation with 4 in place of 1.
   - *Leads to* [What does an eigenvalue depend on?](linear.md#invariant): Multiplication by $\sqrt2$ on $\mathbb Q(\sqrt2)$ keeps no line over $\mathbb Q$, because the images $\sqrt2$ and $-\sqrt2$ are not rational. Over $\mathbb C$ its matrix has both as eigenvalues. There a quarter turn behaves in this way, over $\mathbb R$ and $\mathbb C$.
   - *Leads to* [Which right triangles have integer sides?](#diophantine): The numbers of norm 1 in the field of $i$ are the points with rational coordinates on the circle.
   - *For the writer:* The picture is the multiplication by $1+\sqrt2$ on the grid of the points $x+y\sqrt2$: the unit square becomes a parallelogram of the same area, turned over. For $2+\sqrt2$ the area is 2. The opening is $\mathbb Q(\sqrt[3]2)$; write the matrix out once. Put the matrix of nt.whole.eg-cubic-norm directly after the definition, the three images of $\sqrt[3]2$ before the theorem on homomorphisms, and the units last. The words determinant and trace are recalled in the margin: the determinant of a product is the product, a change of basis changes neither, and the characteristic polynomial is $\det(X-M)$. The statement on images speaks of homomorphisms of rings from a field to $\mathbb C$. Say that these are the ways to see the field inside the complex numbers, and show the three for $\sqrt[3]2$ first.
3. **How does one know that no whole number is missing?** **Exists:** `dev.nt.whole.discriminant.have-we-found-all`. 4 atoms.
   - *Answer:* By the discriminant, the determinant of the traces of all products of a basis. For a basis of whole numbers it is an ordinary integer and not 0. If the basis misses whole numbers, its discriminant is that of the field times the square of an index. So a discriminant without square factors proves that nothing is missing. The same number shows that a finite basis for all whole numbers exists: take one whose discriminant is as near to 0 as possible.
   - *Opening:* Let $\theta^3=\theta+1$. Clearly $a+b\theta+c\theta^2$ is whole for integers $a,b,c$. Are there others in this field, as there were for $\sqrt5$? There are infinitely many fractions to try. The number $-23$ settles the question, because no square of a prime divides it.
   - *Afterwards the reader can* calculate the discriminant of a basis, from traces and from a polynomial
   - *Afterwards the reader can* explain why it changes by the square of a determinant
   - *Afterwards the reader can* prove that a given list is an integral basis, or list the primes that can stand in a missing denominator
   - *Afterwards the reader can* carry out the search for missing numbers when only a few denominators are possible
   - *Needs* [What do ordinary integers know about a larger number?](#whole-numbers): The trace, the images in the complex numbers, and that the trace and the norm of a whole number are integers.
   - *Helped by* [How far does elimination get if it may not divide?](rings.md#pid-modules): A square integer matrix becomes diagonal if one changes the bases on both sides. If its determinant is not $0$, the columns generate a group of finite index in $\mathbb Z^n$, and this index is the product of the diagonal entries, up to the sign.
   - *Leads to* [What becomes of a prime number when i is admitted?](#whole-numbers): The primes that divide the discriminant are the exceptional ones.
   - *Leads to* [What are the integers of a field?](#ideals): The whole numbers as a lattice in a real space, whose volume is given by the discriminant.
   - *Leads to* [What is the Frobenius element of a prime?](#frobenius): One must know that a prime does not divide the index before one may read its splitting off a polynomial.
   - *Leads to* [How is a form made diagonal?](linear.md#quadratic): The trace of a product is a symmetric bilinear form, and the discriminant is its determinant. There each such form, over a field with $1+1\ne0$, gets a basis with $\operatorname{Tr}(b_ib_j)=0$ for $i\ne j$, as $1,\sqrt5$ is one for $\mathbb Q(\sqrt5)$.
   - *For the writer:* Order: the discriminant with the two bases for $\sqrt5$, parts (a) to (c) of nt.whole.trace-form, the integral basis, the index, and only then the discriminant of a polynomial with part (d). For the formula it is enough to say that $\prod f'(\alpha_i)$ can be calculated from the coefficients, and to do this for $X^3+pX+q$. The picture is the field of $\sqrt5$ drawn in the plane by its two images: the points $a+b\sqrt5$ form a grid, and the points $a+b\frac{1+\sqrt5}2$ a grid with half the area. The discriminants 20 and 5 are the squares of the two areas. For the proof of the basis draw how one coordinate with the fractional part $r$ makes a cell smaller by the factor $r$. Recall in the margin: the determinant of the powers of $n$ numbers (Vandermonde), the quotient of a group by a subgroup, and the theorems of Lagrange and Cauchy for finite abelian groups. Problems: x.nt.whole.cube-root-two, and x.nt.whole.cube-root-ten, which finishes the second example.
4. **What becomes of a prime number when i is admitted?** **Exists:** `dev.nt.whole.gaussian-table.when-i-is-admitted`. 5 atoms.
   - *Answer:* It stays prime, or it splits into two different factors, or it is a unit times a square. The remainder modulo 4 decides, and 2 is the only prime of the third kind. A prime does not stay prime exactly if it is a sum of two squares. The Gaussian integers still factor in one way only, up to units, and so a question on sums of two squares becomes a question of choosing factors.
   - *Opening:* With $i$ one has $5=(2+i)(2-i)$ and $2=-i(1+i)^2$. But 3 cannot be split, and 7 cannot. What about 1105? It is a sum of two squares in exactly four ways, and one can find all of them without trying squares.
   - *Afterwards the reader can* divide one Gaussian integer by another with a remainder, by going to the nearest grid point
   - *Afterwards the reader can* decide which prime numbers stay prime, split, or are divisible by a square
   - *Afterwards the reader can* factor a Gaussian integer by means of its norm
   - *Afterwards the reader can* find all ways to write a number as a sum of two squares from its Gaussian factors
   - *Needs* [What do ordinary integers know about a larger number?](#whole-numbers): The norm, and that the units have the norm 1 or $-1$.
   - *Needs* [Why can a number not be factored in two ways?](#division): Unique factorisation, and why it does not hold in every system of numbers.
   - *Needs* [When does a power return to 1?](#division): Wilson's theorem, which gives a square root of $-1$ modulo $p$.
   - *Leads to* [What does a prime split into if there is no number to divide it?](#whole-numbers): In other fields a prime can split although no number is a factor.
   - *Leads to* [Which primes stay prime?](rings.md#gaussian): There the same primes are found by calculating with $a+bi$ modulo $p$. If $-1$ is not a square modulo $p$, one can divide by everything except $0$, and $p$ stays prime. For $\sqrt{-5}$ in place of $i$ one half of the argument fails.
   - *Leads to* [In how many ways?](#sums-squares): The count that is made here for 1105, for every number.
   - *Leads to* [When is a prime a sum of two squares?](#sums-squares): Six proofs that a prime of the form $4k+1$ is a sum of two squares.
   - *For the writer:* Unique factorisation comes from division with remainder, as for the integers: the nearest Gaussian integer to a quotient is at a distance less than 1. Say this in a paragraph, and draw it. As in the integers, the equation $\alpha x+\pi y=1$ shows that an element which cannot be split divides one factor of a product as soon as it divides the product. So the page uses only the word prime, and says that two numbers are associated if they differ by a factor $1,-1,i,-i$. The definition of Gaussian primes comes directly after the norm. The proof that a prime $4k+1$ is a sum of two squares rests on a small theorem (nt.squares.thue): for every $a$ there are $x,y$, not both 0, with $x\equiv ay$ and $x^2,y^2\le p$. Prove it on the page: there are more than $p$ pairs $(x,y)$ with $0\le x,y\le\sqrt p$, so two of them give the same class $x-ay$, and one subtracts. A square root of $-1$ modulo $p$ for $p=4k+1$ is $\left(\frac{p-1}2\right)!$, by Wilson's theorem. The proof of the table cites small theorems on Gaussian primes. On the page tell their reasons: a number whose norm is a prime number is a prime; a Gaussian prime divides the product of the prime factors of its norm, and so one of them; and $x+yi$ times a unit is $x-yi$ only if $x=0$, $y=0$ or $x=\pm y$, which a norm $p=4k+1$ excludes. The picture is the plane with the Gaussian primes, those over 5, 13 and 17 on circles. Problem: x.nt.whole.two-squares.
5. **What does a prime split into if there is no number to divide it?** **Exists:** `dev.nt.whole.splitting.no-number-to-divide`. 3 atoms.
   - *Answer:* Into ideals. In $\mathbb Z[\sqrt{-5}]$ no number has the norm 3, and still 3 behaves like a product of two factors. In every number field the ideal of a prime number is a product of prime ideals in one way, and if each exponent is multiplied by the degree of its residue field, the products add up to the degree. If a number is known whose powers form an integral basis, its polynomial modulo $p$ shows the factors.
   - *Opening:* Among the numbers $a+b\sqrt{-5}$ one has $21=3\cdot7=(1+2\sqrt{-5})(1-2\sqrt{-5})$, and none of the four factors can be split. So a common factor of 3 and $1+2\sqrt{-5}$ is missing. Its multiples are not missing: they are the numbers $a+b\sqrt{-5}$ for which $a+b$ is divisible by 3.
   - *Afterwards the reader can* describe a prime ideal over $p$ by the numbers it contains
   - *Afterwards the reader can* decide from a polynomial modulo $p$ how $p$ splits in a quadratic field, and in a cubic field with a known integral basis
   - *Afterwards the reader can* use the words inert, split and ramified, and check the numbers $e$ and $f$ by the degree
   - *Afterwards the reader can* give a prime that splits although it is not the norm of a whole number, and say what splits instead
   - *Afterwards the reader can* say why the polynomial $X^2-5$ gives a wrong answer for the prime 2
   - *Needs* [What becomes of a prime number when i is admitted?](#whole-numbers): The three things that can happen, for numbers.
   - *Needs* [How does one know that no whole number is missing?](#whole-numbers): Integral bases, and the primes that can divide the index.
   - *Needs* [How does one adjoin a root?](rings.md#kill): To calculate with the numbers $a+b\sqrt{-5}$ modulo $p$ is to calculate with polynomials over $\mathbb Z/p$ in which $X^2+5$ is put equal to zero. There one learns that this gives a field if the polynomial is irreducible.
   - *Helped by* [Which pairs of remainders occur?](rings.md#split-ring): If $(p)=P\bar P$ with two different prime ideals, a number modulo $p$ is known by its remainders modulo $P$ and modulo $\bar P$, and every pair of remainders occurs. There this is proved for any two ideals whose sums give the whole ring.
   - *Leads to* [What becomes of a prime number?](#ideals): The ideals over a prime for all quadratic fields, and why ideals factor in one way only.
   - *Leads to* [How many classes of ideals are there?](#ideals): How far are the ideals from being generated by one number?
   - *Leads to* [Which remainders are squares?](#reciprocity): For a quadratic field the question is whether a given number is a square modulo $p$. Must one ask for each $p$ again?
   - *Leads to* [How often does each symmetry occur as a Frobenius element?](#frobenius): Three of the four kinds of factorisation in the cubic field occur with fixed positive frequencies. The fourth occurs for the prime 23 only.
   - *For the writer:* Begin with the multiples of a factor that is not there. For the opening check that the set is closed under addition and under multiplication by $\sqrt{-5}$: from $a+b$ divisible by 3 follows that $-5b+a$ is too. Then recall in one paragraph: a prime ideal, the product of two ideals as the sums of products, and that the product of $(3,1+2\sqrt{-5})$ and $(3,1-2\sqrt{-5})$ consists of the multiples of 3. The definition nt.whole.splitting rests on a general theorem. State what it says for number fields as a fact with its link. In nt.ideals.split the field is $\mathbb Q(\sqrt d)$ with the numbers $D$ and $\omega$ of nt.ideals.integers; write the case $d=-5$ out, where $\omega=-10+\sqrt{-5}$ and $D=-20$, before the general statement, and say that $X^2+5$ gives the same answers as $X^2+20X+105$. The theorem nt.ideals.norm is used as a fact; check $P\bar P=(3)$ by hand first. Of nt.ideals.eg-twenty-one leave out the part on ideal classes, and add the third way to join the four ideals: $21=(4+\sqrt{-5})(4-\sqrt{-5})$. The letter $P$ stands for $(3,1+2\sqrt{-5})$ there and for its conjugate $(3,1+\sqrt{-5})$ in the witness; use one of them. Order: the opening, 21, the norm, the definition, the case $d=-5$, the refuted claim, the polynomial modulo $p$, the cubic field. The theorem on reading prime ideals off a polynomial is used without its proof, for which the page links to the statement; the proof for quadratic fields shows the idea. Its condition on the index matters: $X^2-5$ is a square modulo 2, but 2 is inert in $\mathbb Q(\sqrt5)$, because $X^2-X-1$ has no root modulo 2.

<a id="approximations"></a>

### How is a number known from its approximations?

A number can be given by a list of whole numbers that describe it better and better. The quotients in Euclid's algorithm are such a list for a fraction. If the list never ends, it names an irrational number, and each irrational number has exactly one name. The fractions one gets by stopping are the best ones for their size, if the denominator is taken into account. One can also approximate by remainders instead of distances: a number is then known modulo 10, modulo 100, and so on. For a prime base this gives a new system of numbers which can be completed to a field, as the fractions are completed to the real numbers.

*What belongs here.* A reading belongs if it says what a list of digits determines, for one of the two kinds of approximation. How small the error can be made in general, which numbers resist, periods, and equations over the $p$-adic numbers have inquiries of their own.

1. **What do the quotients in Euclid's algorithm know?** **Exists:** `dev.nt.digits.euclid.what-euclid-writes-down`. 2 atoms.
   - *Answer:* Everything about the fraction except a common factor of its two terms. They are the digits of a finite continued fraction. Every fraction has exactly two such expansions, and they differ only at the end. Each digit is a small matrix, and the product of the matrices holds the fraction in lowest terms and, beside it, the solution of a linear equation. If the first digit is positive too, the digits can be read backwards, and this gives a fraction with the same numerator.
   - *Opening:* Cut squares from a rectangle of 1071 by 462, always the largest possible: 2, then 3, then 7. A rectangle of 51 by 22 gives the same three numbers. Do the numbers 2, 3, 7 determine the shape? And what is the shape for 7, 3, 2?
   - *Afterwards the reader can* write a fraction as a continued fraction, and calculate its value from either end
   - *Afterwards the reader can* find a solution of $ax+by=\gcd(a,b)$ from the last fraction but one, and say how the second expansion changes the signs
   - *Afterwards the reader can* say why there are exactly two expansions
   - *Afterwards the reader can* explain by transposed matrices what happens when the digits are read backwards
   - *Needs* [Which numbers can be reached from two?](#division): Euclid's algorithm, and that it finds the greatest common divisor as a combination.
   - *Helped by* [Why are all volumes multiples of one?](linear.md#determinant): The number $p_nq_{n-1}-p_{n-1}q_n$ is a determinant with two columns. Each new digit adds a multiple of one column to the other and exchanges the two. The first changes nothing and the second only the sign, so the value is always $1$ or $-1$.
   - *Leads to* [How can every number be given a name in whole numbers?](#approximations): What if the list of digits does not end?
   - *For the writer:* The picture is the rectangle cut into squares, with the digits written in the squares. For the backwards question draw the rectangle of 51 by 7. A matrix with two rows is used only as a rule to calculate with; recall the product and that the determinant of a product is the product of the determinants. The digits are called $c_1,c_2,\ldots$ in the first theorem, after the divisions, and $a_0,a_1,\ldots$ in the second; say so where one passes from one to the other. The use of the second expansion: $[2;3,7]$ gives $462\cdot7-1071\cdot3=21$, and $[2;3,6,1]$ has the last fraction but one $\frac{44}{19}$ and gives $1071\cdot19-462\cdot44=21$.
2. **How can every number be given a name in whole numbers?** **Exists:** `dev.nt.approx.convergents.name-for-every-number`. 5 atoms.
   - *Answer:* Split off the integer part, turn the rest upside down, and repeat. The process stops exactly for the fractions. For an irrational number it gives an endless list of digits, every list with positive digits after the first occurs, and no two numbers share one. If one stops, one gets a fraction that no fraction with a smaller denominator can beat, if the denominator is taken into account. The names can be compared like words, but at every second place the order is reversed.
   - *Opening:* Why does everybody know $\frac{22}7$ for $\pi$, and why is $\frac{355}{113}$ so good that it is right to six places after the point? The digits of $\pi$ are 3, 7, 15, 1, 292, ... The answer is the number 292.
   - *Afterwards the reader can* calculate the first digits and convergents of an irrational number, and of $\sqrt2$ and similar numbers all of them
   - *Afterwards the reader can* bound the error of a convergent by the next denominator
   - *Afterwards the reader can* reconstruct a number from its digits, and show that different digits give different numbers
   - *Afterwards the reader can* compare two numbers from their digits
   - *Afterwards the reader can* say in which sense a convergent is the best fraction below the next denominator, and why another fraction can be closer
   - *Needs* [What do the quotients in Euclid's algorithm know?](#approximations): Finite continued fractions, and the matrices with determinant 1 or $-1$.
   - *Leads to* [What happens if the digits go on to the left?](#approximations): Another way to come closer and closer, by remainders.
   - *Leads to* [Which numbers resist?](#continued): The digits decide how well a number can be approximated. The golden number, with ones only, is among the worst.
   - *Leads to* [When does it repeat?](#continued): The digits of $\sqrt2$ repeat. Lagrange's theorem says for which numbers this happens.
   - *Leads to* [Do they come near every place?](#spread): The fractions close to $\alpha$ tell when a point that jumps round a circle comes back near its start.
   - *For the writer:* The first picture is the line with the convergents of $\sqrt2$ on both sides, each inside the interval of the two before it. The second is the grid of integer points with the line $y=\alpha x$: the convergents are the points nearest to the line, alternately on its two sides. Limits are used in the theorem on all sequences: nested intervals whose lengths tend to 0 contain exactly one number, a property of the real numbers that the page states, and a limit may be taken in $a_0+\frac1x$. Partial quotients and digits are the same thing, and a complete quotient is the number $\alpha_k$ that remains after $k$ steps; the page chooses the word digits. That $\pi$ is irrational is taken as known. The page needs nothing on periods; the statement on all sequences mentions them only as a look ahead. For the bound on $\pi$ take the value of $\pi$ to some decimal places as known. Of the example on $\pi$ show the digits, the convergents and the large digit; the part on intermediate fractions belongs to nt.continued-fractions.best. Two meanings of best must be kept apart: $\frac{22}7$ has the smallest $|q\pi-p|$ for all $q\le100$, but $\frac{311}{99}$ is closer to $\pi$. Problem: x.nt.digits.calendar, where the closest fraction is not a convergent.
3. **What happens if the digits go on to the left?** **Exists:** `dev.nt.digits.expansion.digits-to-the-left`. 5 atoms.
   - *Answer:* One gets numbers that are known by their remainders modulo $g$, $g^2$, $g^3$ and so on. They can be added and multiplied, and the integers are among them, the negative ones too. For a prime base $p$ one can divide by every number whose last digit is not 0, no product of two numbers other than 0 is 0, and some equations without a rational solution can be solved. For base ten the first two statements are false.
   - *Opening:* Add 1 to $\ldots9999$. Every place becomes 0, and the carry moves on for ever. So $\ldots9999$ behaves like $-1$. Now square 90625: the result is 8212890625 and ends in 90625. Is there a number with infinitely many digits to the left that is equal to its own square? There is, and it is not 0 or 1.
   - *Afterwards the reader can* calculate with numbers whose digits go on to the left, and find the digits of a negative integer and of a fraction
   - *Afterwards the reader can* decide which $p$-adic integers have an inverse, and calculate the last digits of the inverse
   - *Afterwards the reader can* solve an equation like $x^2=2$ digit by digit, and see why the next digit is determined
   - *Afterwards the reader can* say what is lost if the base is not a prime number
   - *Afterwards the reader can* explain in which sense high powers of $p$ are small
   - *Needs* [What can one still do when only remainders are kept?](#division): Remainders can be added and multiplied, an integer coprime to the modulus has an inverse class, and remainders for coprime moduli can be prescribed.
   - *Needs* [Why can a number not be factored in two ways?](#division): The exponent of a prime in an integer or a fraction.
   - *Helped by* [How can every number be given a name in whole numbers?](#approximations): The same question for real numbers, which digits determine a number.
   - *Leads to* [How many ways are there to say how large a fraction is?](#hasse): The field of $p$-adic numbers, and all ways to measure the size of a fraction.
   - *Leads to* [When does an approximate root become a root?](#hasse): The digit by digit solution, as a theorem on every polynomial.
   - *Leads to* [What is a completion?](rings.md#completion): A $p$-adic integer is a sequence of remainders modulo $p, p^2, p^3, \dots$ that fit together. With a commutative ring and the powers of an ideal in their place one gets a completion. For polynomials and the ideal of $x$ these are the power series.
   - *Leads to* [What is left of distance when only the open sets are kept?](topology.md#opens): Two $p$-adic integers are close if many of their last digits agree. A set given by the last $n$ digits is open there, and so is its complement.
   - *Leads to* [What inside a ring shows that it is a product?](rings.md#split-ring): In a commutative ring an element other than $0$ and $1$ that equals its square takes the ring apart into two factors. For digits in base ten $\ldots90625$ is such a number, and the factors are the 2-adic and the 5-adic integers.
   - *For the writer:* Calculate first, in base ten, as in school. The definition by remainders comes after the reader has seen why a rule for the last $n$ digits is enough: the last $n$ digits of a sum and of a product depend only on the last $n$ digits. The picture is the tree with $p$ branches at each point, whose endless paths are the $p$-adic integers; two numbers are close if their paths part late. For $x=p^vu$ with a unit $u$ the size $p^{-v}$ measures this, and it is defined in this way before any field is mentioned. Of the example on one third show the search for the digits, and check it by $3x=1$; the series is a look back once convergence is explained. The square root of 2 is found by hand, and the theorem on simple roots is named at the end, without its proof, as the general rule. The field $\mathbb Q_p$ comes last. Its definition by Cauchy sequences is told as a second way to the same numbers: the reader first sees that the last digits of $3,10,108,\ldots$ settle down, which is what a Cauchy sequence is for this size. The theorem on remainders then shows that the elements of size at most 1 are the systems of this page. Its part on compactness is not needed. The older definition ring.residues.tower gives the same systems for a prime base, with classes in place of remainders. Of nt.padic.ultrametric the page needs parts (a) and (b), for the tree, and of nt.padic.absolute-value only the second paragraph. Problems: x.nt.division.endings, x.nt.digits.left-and-right.

## Remainders

What can be decided by finitely many cases.

<a id="remainders"></a>

### What do remainders know about an equation?

One modulus can prove that an equation has no solution in integers, and the art is to find it. The silence of all moduli proves that there is a solution if the equation is linear, but not in general, for remainders see neither signs nor denominators. Then the question turns round: what holds for the remainders themselves, whatever the equation is? Modulo a prime all nonzero classes are the powers of one of them, and multiplying by one of them only rearranges them all. From these two facts one learns which exponents give every number back, that the sum of the $k$-th powers of all classes is $0$ unless $p-1$ divides $k\ge1$, and that an equation modulo a prime never has just one solution if its degree is smaller than the number of its unknowns.

*What belongs here.* A reading belongs if it asks what remainders can or must do for a whole kind of equations, and if it needs little more than powers and sums of classes. Which numbers are squares, how many points a curve has up to an error, and solutions modulo all powers of a prime have inquiries of their own.

1. **Which modulus shows that an equation has no solution?** 5 atoms.
   - *Answer:* Often one for which the powers in the equation take few values. Modulo a prime $p$ there are $\frac{p-1}{\gcd(n,p-1)}$ nonzero classes that are $n$-th powers. So one tries the primes $p$ for which $p-1$ is a small multiple of $n$, and also powers of the primes that divide $n$, such as $9$ for cubes. A modulus with several prime factors forbids nothing that one of its prime powers does not forbid.
   - *Opening:* Is $33$ a sum of three cubes of integers, if negative ones are allowed? Yes, but the first solution was found in 2019, and its numbers have $16$ digits. Is $32$ one? Never, and two lines are enough to prove it. How does one find such lines?
   - *Afterwards the reader can* count the $n$-th powers modulo a prime, and decide for one class whether it is one
   - *Afterwards the reader can* choose a promising modulus for an equation between powers, and prove with it that there is no solution
   - *Afterwards the reader can* reduce the search for a modulus to prime powers
   - *Afterwards the reader can* use a modulus that forbids nothing to learn something about every solution
   - *Needs* [What can one still do when only remainders are kept?](#division): An equation between integers holds modulo every number, how many solutions a linear congruence has, and that two remainders for coprime moduli can be prescribed.
   - *Needs* [When does a power return to 1?](#division): The theorems of Fermat and Euler, and the number $\varphi(m)$.
   - *Needs* [Why are the units modulo a prime cyclic?](groups.md#cyclic): The nonzero classes modulo a prime are the powers of one of them.
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): On the units $x\mapsto x^n$ is a homomorphism, so every value is taken equally often.
   - *Leads to* [If an equation has a solution modulo every number, has it one in integers?](#remainders): And if no modulus forbids the equation?
   - *Leads to* [Which remainders are squares?](#reciprocity): Here the prime is fixed and the powers are counted. There the number is fixed, and one asks for which primes it is a square.
   - *Leads to* [What if an equation does not factor over the integers?](#diophantine): No modulus excludes $x^3+y^3=z^3$, since $0$ is always a solution. There one factors the equation in a larger ring. What this page says, that $7$ divides one of the numbers, does not decide the equation, and the proof there does not use it.
   - *For the writer:* Begin with $32$ and the modulus $9$. The wrong turn is "try the small moduli, or take a large one, which knows more". For $y^5=x^2+4$ the moduli from $2$ to $10$ say nothing, because $5$ is coprime to $\varphi(m)$ for each of them, so that every unit is a fifth power, and because $x^2+4$ is a unit for some $x$. So the size is not what counts. The first prime with $5\mid p-1$ is $11$, and it forbids the equation. $33$ forbids it too, but only because $11$ does. The proof that teaches most is the last one: a modulus may know something without forbidding anything. Every solution of $x^2+y^2=z^2$ has a multiple of $5$ in it. For the modulus $9$ say why it is good for cubes: $\varphi(9)=6$ is a multiple of $3$, and only $0,1,-1$ are cubes. The picture is two copies of the clock with eleven hours. In one the arrows $y\mapsto y^5$ run into three points only, in the other $x\mapsto x^2$ runs into six. Turn the first copy by $-4$, and the two sets do not meet. That $33$ is a sum of three cubes was found by Booker in 2019. It is quoted, and the page shows the three numbers. The reader checks them modulo $9$ and modulo $7$. Let the reader try $7$ for $32$ first: the cubes are again $0,1,-1$, but there are only seven classes, and three cubes reach all of them. A last remark is on Fermat's equation. For $x^5+y^5=z^5$ the primes $2$, $11$, $41$, $71$ and $101$ are the only ones below $200$ for which every solution modulo $p$ has a multiple of $p$ among the three numbers. By comb.ramsey.fermat there are only finitely many such primes for each exponent, and this is stated only. Problem: x.nt.remainders.fourth-powers.
2. **If an equation has a solution modulo every number, has it one in integers?** 2 atoms.
   - *Answer:* For a linear equation yes, and if not all coefficients are $0$, one modulus is enough to know it. In general no. Remainders do not know which numbers are negative, and they cannot see that a solution is a fraction if its denominator has an inverse.
   - *Opening:* $6x^2+1=5x$. Modulo $4$ the number $3$ is a solution, modulo $5$ it is $3$ again, modulo $6$ it is $5$, modulo $100$ it is $63$. There is a solution modulo every number. Is there an integer behind them?
   - *Afterwards the reader can* decide by one modulus whether a linear equation has a solution in integers
   - *Afterwards the reader can* prove that an equation has a solution modulo every number, by treating the primes of the modulus separately
   - *Afterwards the reader can* name two things that no remainder sees, with an equation for each
   - *Needs* [Which modulus shows that an equation has no solution?](#remainders): The moduli can be treated one prime power at a time.
   - *Needs* [What can one still do when only remainders are kept?](#division): Two remainders for coprime moduli can be prescribed.
   - *Needs* [What are the subgroups of the integers?](groups.md#cyclic): The subgroups of the integers are the multiples of one number.
   - *Leads to* [For which moduli does the $n$-th power give every number back?](#remainders): Moduli are worth studying for themselves. For which of them does a power give every number back?
   - *Leads to* [Is a solution at every place enough for three unknowns?](#hasse): For $z^2=ax^2+by^2$ solutions of the right kind modulo all powers of all primes are enough for a solution other than zero. Neither blind spot of this page does harm there. A common denominator can be multiplied away, and the sign follows from the primes.
   - *Leads to* [Can a number pass for a square with every prime?](#reciprocity): For the equation $x^2=a$ alone the primes do decide. An integer that is a square modulo every prime is a square.
   - *Leads to* [What is the Frobenius element of a prime?](#frobenius): Can a polynomial in one variable have a root modulo every prime and no root among the real numbers? The Galois group says no.
   - *Leads to* [How far does elimination get if it may not divide?](rings.md#pid-modules): Several linear equations at once. There a change of the variables together with a change of the equations makes them independent, and then this page applies to each.
   - *For the writer:* The wrong turn is "for every $m$ there is a solution $x_m$, so all of them come from one $x$". Let the reader look for it. The numbers $3$, $13$ and $63$ are solutions modulo $4$, $25$ and $100$. Modulo $25$ the solution $13$ is one half, because $2\cdot13=26$, and modulo $4$ the solution $3$ is one third, because $3\cdot3=9$. So $63$ is one half in one respect and one third in another. The proof that teaches most is this pasting, five lines long. Ask in a pause what one has used about $2$ and $3$, since the problem is about it. For a linear equation nothing has to be pasted, since the greatest common divisor $g$ of the coefficients is a modulus that sees everything. That the values of the left side are the multiples of $g$ is known from the page on the subgroups of the integers, so recall it in one line. Do $6x+10y=c$ with $g=2$. Then two equations: each can be solvable and both together forbidden modulo $2$. For a system there need not be a single modulus that is good for every right side: $x+y=0$ and $x+y=c$ can be solved only for $c=0$, and the divisors of $c$ do not notice it. So the theorem for systems, mod.pid.solve-integers, asks for all moduli. It is stated and its proof is linked. School algebra finds the roots $\frac12$ and $\frac13$ of the opening in a minute. Let the reader do it at once, for then the real question begins: why is every modulus content? In the example with four squares the theorem of Lagrange is quoted; it is proved in the inquiry on sums of squares. For the lead to the Galois group: if a polynomial with integer coefficients has a root modulo every prime, then every element of its Galois group leaves a root fixed. This follows from Chebotarev's theorem, which is quoted there, and complex conjugation is such an element. The picture is a row of clocks. On the odd ones the hand points to one half, on the clocks with $2$, $4$ and $8$ hours it points to one third, and no integer is behind the hands. Problem: x.nt.remainders.two-fractions.
3. **For which moduli does the $n$-th power give every number back?** 2 atoms.
   - *Answer:* Let $n\ge2$. Modulo $m$ the congruence $a^n\equiv a$ holds for every integer $a$ exactly if $m$ is a product of different primes $p$ for which $p-1$ divides $n-1$. So there is a largest such $m$, and the others are its divisors. Whether $n$ is a prime does not matter.
   - *Opening:* $2^{13}-2=8190$, $3^{13}-3=1594320$ and $10^{13}-10=9999999999990$ are divisible by $2730$, and so is $a^{13}-a$ for every integer $a$. For $a^{14}-a$ the best that one can say is that it is even. Where does $2730$ come from?
   - *Afterwards the reader can* find the greatest number that divides $a^n-a$ for all integers $a$
   - *Afterwards the reader can* explain why the last digit of $a^5$ is the last digit of $a$
   - *Afterwards the reader can* decide from the prime factors of $n$ whether Fermat's congruence modulo $n$ holds for all numbers although $n$ is not a prime
   - *Afterwards the reader can* say why a modulus with a square factor is of no use here
   - *Needs* [When does a power return to 1?](#division): Fermat's theorem and Euler's theorem.
   - *Needs* [Why are the units modulo a prime cyclic?](groups.md#cyclic): Modulo $p$ there is a class of order $p-1$.
   - *Leads to* [Which polynomials cannot shuffle the remainders?](#remainders): The condition that $p-1$ divides a number returns there, as the exception to a rule.
   - *Leads to* [Why does decryption give the message back?](computation.md#share-secret): In the method of Rivest, Shamir and Adleman the modulus is a product of two different primes, and the two exponents are chosen so that their product satisfies the condition for both. It is this theorem that gives the message back.
   - *Leads to* [What do Bernoulli numbers know?](#padic-analysis): The Bernoulli number $B_{12}$ is $-\frac{691}{2730}$. For even $k\ge2$ the denominator of $B_k$ is the greatest number that divides $a^{k+1}-a$ for all $a$. This is a theorem of von Staudt and Clausen.
   - *For the writer:* Begin with one sentence: the last page asked for one equation what all moduli know, and this one takes an equation, $x^n=x$, and asks which moduli are content with every $x$. The wrong turn is Euler's theorem: "the exponent has to be $1$ modulo $\varphi(m)$". But $\varphi(2730)=576$ does not divide $12$. Euler's exponent is one that works for the units, and far from the smallest. It breaks where $\varphi(m)$ is a product: each prime asks only that its own $p-1$ divides $n-1$, and one number can be a multiple of all of them. The proof that teaches most is the one of nt.remainders.power-fixes-all. Two well chosen bases, the prime itself and a primitive root, notice every failure. The picture is the row of the divisors $1,2,3,4,6,12$ of $12$, and above each the number one larger, $2,3,4,5,7,13$. Strike out $4$, which is not a prime, and multiply the others. Then ask for which $n$ the modulus $n$ itself works. The primes do. Is there another? This is Korselt's condition, now a corollary, and the reader looks for a product of three primes: $561$, and $1729$ from the pattern of nt.modular.eg-chernick. That there are infinitely many Carmichael numbers was proved by Alford, Granville and Pomerance in 1994. It is quoted, and it says nothing about the number of their prime factors. Problem: x.nt.modular.three-primes.
4. **Which polynomials cannot shuffle the remainders?** 3 atoms.
   - *Answer:* At least those whose degree $d\ge2$ divides $p-1$. The reason is a sum over all classes. In a field with $q$ elements the sum of all $k$-th powers is $0$, unless $k\ge1$ and $q-1$ divides $k$. Then it is $-1$. So the sum of all values of a polynomial of degree smaller than $q-1$ is $0$, whichever polynomial it is.
   - *Opening:* Write down any polynomial of degree three with integer coefficients whose first coefficient is not divisible by $7$. Put in $0,1,\ldots,6$. Two of the seven values are equal modulo $7$, always. Modulo $5$ this fails, for $x^3$ takes every class once. What has $7$ against polynomials of degree three?
   - *Afterwards the reader can* find the sum of all $k$-th powers modulo a prime
   - *Afterwards the reader can* prove that a sum is $0$ by means of a symmetry that multiplies it by a number other than $1$
   - *Afterwards the reader can* prove that certain polynomials do not take every value
   - *Afterwards the reader can* find the sum of all values of a polynomial from its coefficients
   - *Needs* [Do its values determine a polynomial?](rings.md#polynomial-choices): Over a field a nonzero polynomial has at most as many roots as its degree, and over a finite field every function is given by a polynomial.
   - *Needs* [When does a power return to 1?](#division): Fermat's theorem.
   - *Needs* [Which modulus shows that an equation has no solution?](#remainders): Which classes are squares, and how many roots a square has. The closing problem uses it.
   - *Helped by* [For which moduli does the $n$-th power give every number back?](#remainders): The same condition on $p-1$, seen from the exponents.
   - *Leads to* [How many solutions must an equation have modulo $p$?](#remainders): In several variables the same sum gives the remainder modulo $p$ of the number of solutions of an equation.
   - *Leads to* [What are Gauss and Jacobi sums?](#gauss-sums): A homomorphism from a finite group to the nonzero elements of a field has the sum $0$, unless it is always $1$. The proof is the same line, and $x\mapsto x^k$ on the nonzero classes is one case. The characters there are another.
   - *Leads to* [How many points are there modulo a prime?](#elliptic-curves): The problem of this page finds the number of points of a cubic curve modulo $p$ from one coefficient, but only its remainder modulo $p$. There one learns how large it can be.
   - *For the writer:* The first attempt at the opening is to add the seven values. Their sum is $0$ whether two of them agree or not, so it decides nothing. The sum of their squares does, and the page works towards it. Take $1^k+2^k+\cdots+6^k$ modulo $7$ for $k=1,\ldots,6$ and let the reader see $0,0,0,0,0,6$. The wrong turn is to pair $x$ with $-x$. This explains the odd exponents and says nothing about $1^2+\cdots+6^2=91$, where equal squares are added and nothing cancels. The right symmetry is $x\mapsto cx$ with any $c\ne0$ for which $c^k\ne1$. It fails only if there is no such $c$, and this is the case $q-1\mid k$. This proof, $S=c^kS$, is the one that teaches most. After it the answer to the opening is a surprise in three more lines. The page can do everything modulo a prime $p$ and then say that a field with $q$ elements changes nothing. Part (b) of nt.remainders.value-sum answers a question of the page on values of polynomials: every function on a finite field is a polynomial, and now one sees that some functions need the high degree $q-1$. The picture is the six nonzero classes modulo $7$ on a circle in the order $1,3,2,6,4,5$ of the powers of $3$. Multiplying by $3$ turns the circle by one step, so it cannot change the sum over all points. Problem: x.nt.remainders.curve-points. Its answer for $p=13$ is a number of points that nobody has counted.
5. **Why does $p^2$ divide the numerator of $1+\frac12+\cdots+\frac1{p-1}$ for a prime $p\ge5$?** *(tangent)* 3 atoms.
   - *Answer:* Let $p$ be an odd prime. The first term and the last have the sum $\frac p{p-1}$, and every other pair behaves in the same way. This gives one factor $p$. What remains is, modulo $p$ and up to a factor, the sum of all squares, and for $p\ge5$ that sum is $0$. This gives the second factor. For $p\ge5$ the same reason makes $\binom{2p}p-2$ divisible by $p^3$.
   - *Opening:* For $p=5,7,11$ the sums are $\frac{25}{12}$, $\frac{49}{20}$ and $\frac{7381}{2520}$. The numerators are $5^2$, $7^2$ and $61\cdot11^2$. One factor $p$ is easily explained. Where does the second come from, and why does it fail for $1+\frac12=\frac32$?
   - *Afterwards the reader can* calculate with fractions modulo a power of $p$
   - *Afterwards the reader can* find hidden factors $p$ by pairing terms, and say which factor comes from which reason
   - *Afterwards the reader can* decide for every odd exponent whether the second factor is there
   - *Needs* [Which polynomials cannot shuffle the remainders?](#remainders): The sum of all $k$-th powers modulo $p$, and when it is not $0$.
   - *Needs* [When does a power return to 1?](#division): Every nonzero class modulo $p$ has an inverse.
   - *Helped by* [What do rings of beads know about prime numbers?](groups.md#fixed-points): There $\binom{2p}p\equiv2$ is found modulo $p$. If the two columns of $p$ beads are turned independently, one gets it modulo $p^2$, for every prime $p$.
   - *Leads to* [What do Bernoulli numbers know?](#padic-analysis): The condition that $p-1$ divides an exponent decides there which primes stand in the denominators of the Bernoulli numbers.
   - *Leads to* [What happens if the digits go on to the left?](#approximations): To say that $p$ and then $p^2$ divides a number is to say that it is small and then smaller. There this becomes a distance.
   - *For the writer:* The wrong turn is to pair $\frac1k$ with $\frac1{p-k}$ and to be content. One factor $p$ is explained, and the second looks like luck. For $p=3$ the luck runs out. It fails there because the sum of all squares modulo $3$ is not $0$, since $p-1=2$ divides the exponent $2$. Then the reader can say what happens for cubes: $1+\frac18+\frac1{27}+\frac1{64}=\frac{2035}{1728}$ has one factor $5$ and not two, since $4$ divides $3+1$ and $5$ does not divide $3$. But $1+\frac18=\frac98$ has two factors $3$, because the exponent $3$ brings one itself. First say what a congruence between fractions means, if $p$ does not divide the denominators. The proof that teaches most is the one of Wolstenholme's congruence by one polynomial at two points. The product $(X-1)\cdots(X-(p-1))$ has the same value at $0$ and at $p$, and for $p\ge5$ this equation forces one more factor $p$ into its linear coefficient, because $p$ divides the coefficient of $X^2$ too. The picture is the graph of this polynomial for $p=5$. It is symmetric about $\frac52$, with the height $24$ over $0$ and over $5$. Over $-5$ it is $3024=24+24\cdot125$. The step from the harmonic sum to $\binom{2p}p$ is made in the page with $p=5$: $\binom{10}5-2=250=2\cdot5^3$. That $p^4$ divides $\binom{2p-1}{p-1}-1$ for $p=16843$ and $p=2124679$ is quoted. No other such primes are known. Problem: x.nt.modular.harmonic-numerator, by a way without fractions modulo $p^2$.
6. **How many solutions must an equation have modulo $p$?** 3 atoms.
   - *Answer:* If the degrees of the equations add up to less than the number of unknowns, the number of solutions is a multiple of $p$. It can be $0$. But if one solution is known, for example the origin, then there are at least $p-1$ others. With as many unknowns as the degree this can fail, in every degree.
   - *Opening:* Choose the ten coefficients of a polynomial of degree two in three unknowns as you like, and count its zeros modulo $7$ among the $343$ points. For $x^2+y^2+z^2+xy+3x+5$ there are $42$. You will never get $50$. Does something put the solutions into groups of seven?
   - *Afterwards the reader can* prove that a system of equations modulo $p$ has a solution other than zero, without finding one
   - *Afterwards the reader can* turn "is a solution or is not one" into the values $1$ and $0$ of a polynomial
   - *Afterwards the reader can* give an equation of degree two in two unknowns and one of degree three in three unknowns with no solution but zero, and say where they come from in general
   - *Needs* [Which polynomials cannot shuffle the remainders?](#remainders): The sum of all $k$-th powers modulo $p$ is $0$ for $0\le k<p-1$.
   - *Needs* [When does a power return to 1?](#division): Fermat's theorem.
   - *Needs* [What do ordinary integers know about a larger number?](#whole-numbers): Multiplication by a number is a linear map, and its determinant is the norm. The end of the page takes the same determinant modulo $7$.
   - *Needs* [How does one adjoin a root?](rings.md#kill): Residues modulo a polynomial without factors form a field.
   - *Leads to* [How many integers must there be so that a hundred of them have a whole average?](#remainders): A question about sums of integers becomes two equations in many unknowns.
   - *Leads to* [How many points has a curve modulo $p$?](#gauss-sums): Here one learns that the number of solutions is a multiple of $p$, there how large it is, up to an error.
   - *Leads to* [What does a prime see of a group action?](groups.md#fixed-points): There too $p$ divides a number of points if a certain part of them is empty, because a group of order $p$ moves them. In the proof of this page there is no group. The two are only alike.
   - *Leads to* [Why do four squares suffice?](#sums-squares): The problem of this page, that every class modulo $p$ is a sum of two squares, is the first step there.
   - *For the writer:* Work modulo a prime $p$, and say once that over a field with $q$ elements the exponent is $q-1$ and the number is still a multiple of $p$. Two wrong turns. The first is honest work: for $x^2+y^2+z^2=0$ one can group the solutions other than the origin by multiplying them with a class, but the groups have $p-1$ members, and with a constant term there are none. The theorem gives no groups of $p$, and its proof needs none. Some equations have them: $(x,y,z)\mapsto(x+y,\,y,\,z-2x-y)$ leaves $x^2+yz$ unchanged and moves its zeros with $y\ne0$ in rounds of $p$. The proof holds for every equation of small degree, with a symmetry or without one. Let the page say this at the end. In the opening the counts for $x=0,\ldots,6$ are $8,1,1,8,8,8,8$. None of them is a multiple of $7$, and their sum is. The second is "there are $p^3$ points and only $p$ values, so the value $0$ must occur". It need not: $x^2-3$, read as a polynomial in three unknowns, has no zero modulo $7$. The theorem gives a second solution and not a first one. The proof that teaches most is Warning's. The polynomial $1-f^{p-1}$ is $1$ at the solutions and $0$ elsewhere, so its sum counts them modulo $p$. Do it first for $x^2+yz$ modulo $3$, where $1-f^2=1-x^4+x^2yz-y^2z^2$ has four monomials. That the sum of a monomial over all points is a product of sums over one variable is the only new idea, and it deserves a pause. In each monomial some exponent is smaller than $p-1$, and the page on sums over all classes makes that factor $0$. The proof with reduced polynomials is told in two sentences, from the comparison. The form without a zero comes last and is short: $x^2+y^2$ modulo $3$, then $x^3+2y^3+4z^3-6xyz$ modulo $7$ with its matrix. The statement for every degree is given, and its proof is linked. The picture is the nine points of the plane modulo $3$, with one zero of $x^2+y^2$, beside the $27$ points of space, with the nine zeros of $x^2+y^2+z^2$. How many solutions there are up to an error needs characters or a long construction, and belongs to the inquiry on Gauss sums. Problem: x.nt.modular.two-squares-mod-p, with a hint that uses the count and not only a second zero: for odd $p$ the zeros of $x^2+y^2-cz^2$ with $z=0$ number $1$ or $2p-1$, and neither is a multiple of $p$.
7. **How many integers must there be so that a hundred of them have a whole average?** *(tangent)* 3 atoms.
   - *Answer:* $199$. Among any $2n-1$ integers there are $n$ whose sum is divisible by $n$, and $2n-2$ integers need not be enough. If $n$ is a prime, this is a system of two equations of degree $n-1$ in $2n-1$ unknowns.
   - *Opening:* Take any five integers. Three of them have an average that is an integer. Try to prevent it. With four integers you can: $0,0,1,1$.
   - *Afterwards the reader can* turn a problem about selections into equations modulo $p$
   - *Afterwards the reader can* find the selection by sorting the remainders
   - *Afterwards the reader can* pass from two numbers to their product by grouping
   - *Needs* [How many solutions must an equation have modulo $p$?](#remainders): If several equations modulo $p$ have the solution zero, and their degrees add up to less than the number of unknowns, then they have another common solution.
   - *Needs* [When does a power return to 1?](#division): Fermat's theorem.
   - *Helped by* [What do rings of beads know about prime numbers?](groups.md#fixed-points): The proof behind the fold uses the remainder of a binomial coefficient modulo $p$.
   - *Helped by* [Why must six people contain three?](combinatorics.md#ramsey): Two objects in one drawer. The first attempt of this page uses it.
   - *Leads to* [Which sums are all different?](#additive): The proof by sorting uses that a non-empty set of classes modulo $p$ that is not everything grows if it is united with a copy of itself, shifted by a class other than $0$. The theorem of Cauchy and Davenport says how much a sum of two sets grows.
   - *For the writer:* The wrong turn is the principle of the drawers. Among the $n+1$ partial sums of $n$ integers, the empty one included, two leave the same remainder, so some neighbours have a sum divisible by $n$. But this block can have any length, and "exactly $n$ terms" is a second condition that partial sums cannot hold. Two conditions ask for two equations. The proof that teaches most is nt.modular.egz-prime.proof-two-equations: $x^{p-1}$ is a switch, $1$ if a term is chosen and $0$ if it is not. Then pass to products with $6=2\cdot3$: from eleven integers one takes five pairs with an even sum, and among the five halves three with a sum divisible by $3$. The proof by sorting is shown as a procedure, on five or nine numbers that the reader chooses, for $p=3$ or $p=5$. For $n=4$ it fails: the remainders $0,0,0,2,2,2,3$ give three pairs that differ by $2$, and they reach only two classes. This shows where the prime is used. The third proof, with a sum over all selections, stands behind a fold. It gains that the number of good selections is $1$ modulo $p$. For $0,0,1,1,2$ and $p=3$ there are four. The picture is five beads with two dials, one that counts and one that adds. Both have to point to $0$. Problem: x.nt.remainders.selections. For vectors with two coordinates one asks how long a list must be to contain exactly $p$ of them whose sum has both coordinates divisible by $p$. The answer is $4p-3$. Kemnitz conjectured it, and Reiher proved it in 2003 with the equations of this page and more, as did di Fiore independently. It is quoted.

<a id="reciprocity"></a>

### Why do two primes know about each other?

Whether a positive integer $a$ is a square modulo an odd prime $p$ that does not divide it depends only on the remainder of $p$ modulo $4a$, and opposite remainders count alike. The difference or the sum of two different odd primes is a multiple $4a$ of four. So each prime sees the other one as $4a$ or $-4a$, and both ask about the same number $a$, up to a sign. This is the law of quadratic reciprocity. It allows one to calculate without factoring, to unmask every nonsquare by a prime, and to find primes for which all small numbers are squares. Three other reasons for the law, the points of a sphere, the sign of a shuffle and the square roots that are hidden in regular polygons, lead further than the first.

*What belongs here.* A reading belongs if it asks which numbers are squares modulo a prime or an odd number, why the answers for different primes are connected, or what follows from the connection for integers. Sums of squares, equations of degree two at all places, points of curves and other characters have inquiries of their own.

1. **Which remainders are squares?** 3 atoms.
   - *Answer:* Modulo an odd prime exactly half of the nonzero remainders are squares, and the product of two nonsquares is always a square. So being a square is a sign that respects products, and one power calculates it, $a^{(p-1)/2}$.
   - *Opening:* None of $2$, $3$ and $6$ is a square, so no integer makes $(x^2-2)(x^2-3)(x^2-6)$ zero. Now take any prime number. There is an $x$ for which the product is a multiple of it. For $5$ take $x=1$, for $7$ take $x=3$, for $101$ take $x=39$, because $39^2=15\cdot101+6$. Why can no prime escape? And which remainders are squares at all?
   - *Afterwards the reader can* list the squares modulo a prime from half of the remainders
   - *Afterwards the reader can* decide by one power whether a number is a square modulo a prime
   - *Afterwards the reader can* prove that one of $a$, $b$ and $ab$ is a square modulo a given prime
   - *Needs* [When does a power return to 1?](#division): Fermat's theorem, Wilson's theorem, and the inverse of a nonzero class.
   - *Needs* [What can one still do when only remainders are kept?](#division): A congruence and its solutions.
   - *Helped by* [Which modulus shows that an equation has no solution?](#remainders): How many classes are $n$-th powers modulo a prime.
   - *Helped by* [Which primes stay prime?](rings.md#gaussian): Euler's criterion with another proof.
   - *Leads to* [Why does the last digit of a prime decide whether $5$ is a square?](#reciprocity): Here the prime is fixed and the number varies. What if the number is fixed and the prime varies?
   - *Leads to* [Why is a subgroup of index two normal?](groups.md#index): The nonzero squares form a subgroup of index two. That a nonsquare times a nonsquare is a square is the rule for the other coset of such a subgroup.
   - *Leads to* [When is a prime a sum of two squares?](#sums-squares): For which primes $-1$ is a square decides which primes are sums of two squares.
   - *For the writer:* The wrong turn: the product of two nonsquares may be a nonsquare or a square, as $2\cdot3=6$ and $2\cdot8=16$ show for integers. Let the reader look for two nonsquares modulo $7$ or $11$ whose product is a nonsquare. The search fails, because the nonsquares fill only one half. Modulo $15$ it succeeds: among the eight units only $1$ and $4$ are squares, and $2$, $7$ and $2\cdot7=14$ are not. The step that breaks is "a square has just two roots", since $1$ has the four roots $\pm1,\pm4$. The proof that teaches most is the third step of nt.reciprocity.half.proof: multiplication by a nonsquare exchanges the two halves. For Euler's criterion pair the classes $x$ and $y$ with $xy=a$. The case $a=1$ is Wilson's theorem, and the comparison with it gives the power. The picture is the multiplication table modulo $11$ with the squares $1,3,4,5,9$ first and the nonsquares after them. Its four blocks are coloured like the table of the signs. The opening is the same argument as the witness, with $2,3,6$ in place of $-1,2,-2$. For the primes $2$ and $3$ take $x=0$. Problem: show in the same way that $(x^2+1)(x^2-2)(x^2+2)$ is a multiple of every prime for some $x$. This is the second example of the page, so the reader checks the answer there.
2. **Why does the last digit of a prime decide whether $5$ is a square?** 3 atoms.
   - *Answer:* For a positive integer $a$ and an odd prime $p$ that does not divide it, the answer depends only on the remainder of $p$ modulo $4a$, and opposite remainders count alike. So for each $a$ finitely many primes decide for all of them. This theorem is nearly the whole law of reciprocity.
   - *Opening:* Modulo which primes is $5$ a square? Modulo $11$, $19$, $29$, $31$, $41$ and $59$ it is, for example $4^2=11+5$ and $9^2=4\cdot19+5$. Modulo $3$, $7$, $13$, $17$, $23$, $37$, $43$ and $47$ it is not. Look at the last digits. How can the last digit of a prime with fifty digits decide this? Try the same with $2$ in place of $5$. Is there a rule too?
   - *Afterwards the reader can* find for a given small $a$ all primes modulo which it is a square, with proof
   - *Afterwards the reader can* count multiples in the upper half of a period by counting integers in intervals
   - *Afterwards the reader can* find infinitely many primes with a prescribed last digit $9$
   - *Needs* [Which remainders are squares?](#reciprocity): The symbol, and Euler's criterion.
   - *Leads to* [Why do two primes give each other the same answer, or opposite ones?](#reciprocity): The theorem speaks of one number and two primes. What happens if the number is made from the two primes?
   - *Leads to* [What does a prime split into if there is no number to divide it?](#whole-numbers): There one asks how a prime $p$ factors in a quadratic field, and whether one has to ask for each $p$ again. One has not. For odd $p$ that do not divide $d$ it depends on whether $d$ is a square modulo $p$, and so on a remainder of $p$.
   - *Leads to* [Do the primes that end in 7 ever stop?](#primes-first): There Euclid's idea could not reach the last digit $9$ alone. With $5x^2-1$ it can.
   - *For the writer:* The wrong turn is "so $a$ looks at $p$ modulo $a$". For $a=3$ the primes $7$ and $13$ both leave $1$, but $3\equiv4^2$ modulo $13$, and $3$ is not among the squares $1,2,4$ modulo $7$. The right modulus is $12$. For $a=2$ the remainder modulo $a$ says nothing at all. For $a=5$ it happens to be enough, and the page on Gauss sums explains why. The proof that teaches most is the one of nt.mutual.euler-form. Do Gauss's lemma for $a=3$ and $p=7$ with a hand on each multiple first. Then divide by $a$: one counts integers in intervals whose ends are multiples of $p$ divided by $2a$ or by $a$. The picture is the strip from $0$ to $\frac p2$ with the intervals shaded, for $a=5$ first with $p=7$ and then with $p=47$. If $p$ grows by $4a$, an interval becomes exactly $2$ longer, and its ends move by even integers. So it catches two more integers. For the opposite remainder turn the strip round. The case $a=2$ is then a line, since $7$ and $3$ decide. Say that the comparison shows other ways to it. For $a=5$ four primes decide, one for each pair of opposite classes modulo $20$. Say it when the reader has the theorem. Problem: x.nt.mutual.ending-nine. As drills x.nt.reciprocity.seven-mod-eight, the same idea with $2$, and x.nt.reciprocity.mersenne, where $2$ is a square modulo $23$ and so $23$ divides $2^{11}-1$.
3. **Why do two primes give each other the same answer, or opposite ones?** 1 atoms.
   - *Answer:* Take the difference of the two primes, or their sum, whichever is a multiple of four, and call it $4a$. Then each prime is $\pm4a$ modulo the other. If one of them is $1$ modulo $4$, then each is a square modulo the other, or neither is. If both are $3$ modulo $4$, exactly one is a square modulo the other. The reason is only that $-1$ is not a square there. This is the law of quadratic reciprocity.
   - *Opening:* $103$ and $107$ are primes. Is $107$ a square modulo $103$? One sees it at once, for it leaves $4$. Is $103$ a square modulo $107$? It is $-4$ modulo $107$. So everything hangs on $-1$, and the answer is no. That was easy because the primes are so close. What do $103$ and $1009$ say about each other?
   - *Afterwards the reader can* prove the law from the theorem of the last page without notes
   - *Afterwards the reader can* decide whether one prime is a square modulo another by turning the question over
   - *Afterwards the reader can* find the primes modulo which $-3$ is a square
   - *Needs* [Why does the last digit of a prime decide whether $5$ is a square?](#reciprocity): The symbols of $a$ for two primes are equal if the primes are equal or opposite modulo $4a$. For the second proof also Gauss's lemma.
   - *Needs* [Which remainders are squares?](#reciprocity): For which primes $-1$ is a square, and that squares can be left out.
   - *Leads to* [How many points has a circle modulo an odd prime?](#reciprocity): Counting points on a circle modulo a prime shows for which primes $2$ is a square, and a sphere gives the law.
   - *Leads to* [What does a shuffle of cards know about squares?](#reciprocity): The signs in the law are also signs of shuffles of cards.
   - *Leads to* [How long can the squares go on?](#reciprocity): With the law one can build primes for which many small numbers are squares.
   - *Leads to* [Can one decide it without factoring?](#reciprocity): To turn a question over one needs two primes. What if one of the numbers is not a prime?
   - *Leads to* [Where does the square root of a prime come from?](#reciprocity): The polygon with $p$ corners gives a square root of $p$ or of $-p$, and this sign is the exception for primes that are $3$ modulo $4$.
   - *Leads to* [What are the first cases?](#binary-forms): A prime $p\ne3$ is of the form $x^2+3y^2$ exactly if it is $1$ modulo $3$. The proof uses a square root of $-3$ modulo these primes.
   - *Leads to* [Can such an equation fail at just one place?](#hasse): There the law becomes the statement that an equation $z^2=ax^2+by^2$ fails at an even number of places. The proof there uses the law.
   - *For the writer:* The wrong turn is "the two questions live in different worlds, and the example was luck". The other extreme is "then the answers always agree", and $103,107$ and $3,7$ break it. Let the page find the exact spot. In $\bigl(\frac{4a}q\bigr)$ no trace of the $4$ remains, but in $\bigl(\frac{-4a}p\bigr)$ the $-1$ stays. The proof that teaches most is the proof by the difference, half a page long. Then the second proof with lattice points, folded, because its rectangle shows both primes at once: for $7$ and $11$ it has $3\cdot5$ points, and the diagonal parts them. The picture for the first proof is a ruler with the marks $0$, $q$ and $p$. Seen from $q$ the prime $p$ is a step of $4a$ forwards, seen from $p$ the prime $q$ is the same step backwards. A second ruler with the marks $-q$, $0$ and $p$ shows the sum. For the primes of the opening $1009+103=4\cdot278$, and $278$ is a square modulo both of them. So each of the two primes is a square modulo the other. For the example $-3$ say that the last answer depends on $p$ modulo $3$ alone. The comparison sets five proofs side by side, among them the one with lattice points. Do not tell the other four here. Problem: find all primes modulo which $7$ is a square, by the law and by the theorem of the last page. The answer is $7$, $2$ and the primes that are $\pm1$, $\pm3$ or $\pm9$ modulo $28$.
4. **Can one decide it without factoring?** 1 atoms.
   - *Answer:* Yes. Extend the symbol to odd positive moduli by multiplying. The formula of the law stays true for any two coprime odd positive numbers, so one turns over and divides with remainder as in Euclid's algorithm, and only factors $2$ are taken out. The price is that for a composite modulus the value $1$ no longer means "square".
   - *Opening:* Is $1001$ a square modulo the prime $9907$? With the law one splits $1001=7\cdot11\cdot13$ and asks three times. For a number with four hundred digits nobody may be able to find the factors. Simply pretend that $1001$ is a prime. Exchange the two numbers by the law, divide with remainder, take out the factors $2$, and exchange again. The signs multiply to $-1$, so the answer is no, and it is right. Why may one pretend?
   - *Afterwards the reader can* calculate a symbol with entries of four digits by hand
   - *Afterwards the reader can* say what the value $-1$ proves and what the value $1$ does not
   - *Afterwards the reader can* extend a law from primes to products by checking that both sides multiply
   - *Needs* [Why do two primes give each other the same answer, or opposite ones?](#reciprocity): The law for two primes.
   - *Needs* [Why does the last digit of a prime decide whether $5$ is a square?](#reciprocity): The case of $2$.
   - *Needs* [Which numbers can be reached from two?](#division): Euclid's algorithm.
   - *Needs* [What can one still do when only remainders are kept?](#division): Two remainders for coprime moduli belong to one class modulo the product. The closing problem uses it.
   - *Leads to* [Can a number pass for a square with every prime?](#reciprocity): A symbol that does not recognise squares is still of use. With it one proves that a certain prime exists, without naming it.
   - *Leads to* [Why does dealing cards give the law?](#reciprocity): If the symbol does not mean "square" for a composite modulus, what does it mean?
   - *Leads to* [How can one test with chance?](computation.md#coins-help): If $n$ is a prime, then $a^{(n-1)/2}$ and the symbol agree modulo $n$. For $n=15$ and $a=2$ the power is $2^7\equiv8$, which is neither $1$ nor $-1$. So $15$ is not a prime, and no factor was found. The test described there is built on a related idea.
   - *For the writer:* Meet one objection first. Modulo a prime Euler's criterion decides without any factoring too, by one power. That power needs many multiplications of large numbers, and here one only divides as in Euclid's algorithm, and by hand. The wrong turn is "if the symbol is $1$, then $a$ is a square modulo $n$". For $2$ and $15$ the symbol is $(-1)(-1)=1$, but $2$ is not even a square modulo $3$. A second trap is to turn over with an even number. The factors $2$ have to be taken out before, because the symbol has no meaning for an even modulus. The proof that teaches most is the one of nt.reciprocity.jacobi. The numbers $\frac{n-1}2$ do not add up when one multiplies, but they do modulo $2$, because $(x-1)(y-1)$ is divisible by $4$ for odd $x$ and $y$. The picture is a falling staircase, the calculation for $1001$ and $9907$ beside Euclid's algorithm for the same numbers, with the twos falling out at the side. Problem: x.nt.mutual.half-of-the-ones.
5. **Can a number pass for a square with every prime?** 1 atoms.
   - *Answer:* Only a square can. For any finite set of primes some nonsquare deceives them all, but no nonsquare deceives every prime. Leave out the largest square factor. By the law and its two additions one can prescribe the signs of what is left, of $-1$, of $2$ and of the odd primes, so that their product is $-1$ for some odd modulus. Then one prime factor of the modulus notices.
   - *Opening:* $211$ leaves the remainder $1$ on division by $2$, $3$, $5$ and $7$, so for all four it is a square. (The remainder $0$ counts as a square too.) But $211$ is not a square, for $14^2=196$ and $15^2=225$. The prime $11$ finds it out. With more primes one can build a number that passes for longer. Is there one that is never found out?
   - *Afterwards the reader can* construct for a given nonsquare a modulus with symbol $-1$, and from it a prime that unmasks the number
   - *Afterwards the reader can* build a nonsquare that is a square modulo all primes up to a given bound
   - *Afterwards the reader can* use a composite modulus where one would like to have a prime with given remainders
   - *Needs* [Can one decide it without factoring?](#reciprocity): The law for the symbol with composite moduli.
   - *Needs* [What can one still do when only remainders are kept?](#division): Remainders for coprime moduli can be prescribed.
   - *Leads to* [Is a solution at every place enough for three unknowns?](#hasse): This is the first case of "solvable for every prime, so solvable". There one treats $z^2=ax^2+by^2$, where $(0,0,0)$ does not count. One asks for a solution other than zero in the real numbers and, for each prime, among the $p$-adic numbers, which look at all powers of the prime at once.
   - *Leads to* [Where does the principle fail?](#hasse): The product $(x^2-2)(x^2-3)(x^2-6)$ passes modulo every prime, but not modulo $8$. There are equations that pass modulo every number and in the real numbers and still have no rational solution.
   - *Leads to* [If an equation has a solution modulo every number, has it one in integers?](#remainders): There $6x^2+1=5x$ had a solution modulo every number and none in integers. For $x^2=a$ this cannot happen.
   - *For the writer:* The first page is a warning. Modulo each prime at least one of $2$, $3$ and $6$ is a square, so a product can deceive all primes. For a single number this is excluded, and the reader should feel that it needs a proof. The wrong turn is to prescribe the remainders of a prime $p$ modulo $8$ and modulo the prime factors of $a$, and to take such a prime. That there is one is Dirichlet's theorem, which is not proved here. The way out is to take any number $n$ with these remainders. If its symbol is $-1$, one of its prime factors has the symbol $-1$. The symbol that does not recognise squares does the work. The proof that teaches most is the only one of the page. Do it for $a=6$ first: $n\equiv1$ modulo $8$ and $n\equiv2$ modulo $3$ give $n=17$, which happens to be a prime. The number $65=5\cdot13$ leaves the same remainders. There $6$ is a square modulo $5$ and not modulo $13$. The picture is a table with the rows $-1,2,3,6,7,10$ and the odd primes as columns, with the entries $+$, $-$ and $0$. In the order of the rows the first $-$ stands under $3,3,5,7,5,7$. No row is without a $-$. Problem: x.nt.mutual.deceiver.
6. **How many points has a circle modulo an odd prime?** *(tangent)* 4 atoms.
   - *Answer:* The circle $x^2+y^2=1$ has $p-1$ points if $-1$ is a square modulo $p$, and $p+1$ points if not. The symmetries of the circle sort the points into groups of eight, with a few left over, and the count shows for which primes $2$ is a square. With $q$ coordinates, a second odd prime, one moves every coordinate one place on, and the last one to the first place. Counting the points in rounds of $q$ gives the whole law.
   - *Opening:* Modulo $3$ and $5$ the equation $x^2+y^2=1$ has $4$ solutions, modulo $7$ it has $8$, modulo $11$ and $13$ it has $12$, modulo $17$ it has $16$ and modulo $23$ it has $24$. The number is a multiple of $8$ exactly for $7$, $17$ and $23$. These are the primes in the list for which $2$ is a square. Is this an accident? And can one see from such a count whether one prime is a square modulo another?
   - *Afterwards the reader can* count the solutions of $x^2+y^2=c$ modulo a prime
   - *Afterwards the reader can* use a symmetry of prime order to get a congruence for a number of solutions
   - *Needs* [Which remainders are squares?](#reciprocity): Euler's criterion, and the case of $-1$.
   - *Helped by* [What does a prime see of a group action?](groups.md#fixed-points): A group of prime order leaves as many points fixed, modulo the prime, as there are.
   - *Helped by* [Why do two primes give each other the same answer, or opposite ones?](#reciprocity): The law, which gets another proof here.
   - *Leads to* [How many points has a curve modulo $p$?](#gauss-sums): Here all circles with a value other than $0$ have equally many points, and this makes counting easy. For the curves $x^3+y^3=c$ this can fail if $p\equiv1$ modulo $3$, and sums of roots of unity do the work.
   - *Leads to* [What does a prime see of a group action?](groups.md#fixed-points): The step from a count to a symbol is the theorem on actions of a group of prime order.
   - *For the writer:* The wrong turn is "there are $p^2$ pairs and $p$ values, so $p$ pairs for each value". Modulo $7$ the value $0$ is taken once and every other value eight times. Only $0$ is different. The identity for the product of two sums of two squares shows why the others are alike. The proof that teaches most is the last one. Prove in two lines that a point whose coordinates are not all equal has $q$ different rotations, because $q$ is a prime. For $p=3$ do it with numbers: with $7$ coordinates there are $702=100\cdot7+2$ points. The rotation moves the points in rounds of seven, and two points stay. So $7$ is a square modulo $3$. With $5$ coordinates there are $90$ points, all of them in rounds of five, and $5$ is not a square modulo $3$. The picture is the grid of $7$ by $7$ points with the eight points of the circle, four on the axes and four on the diagonals. The count needs that every class is a sum of two squares. Prove it in two lines. The sets of all $x^2$ and of all $c-y^2$ have $\frac{p+1}2$ elements each, so they have one in common. Problem: x.nt.mutual.four-coordinates.
7. **Where does the square root of a prime come from?** 2 atoms.
   - *Answer:* From the corners of a regular polygon. Let $p$ and $q$ be different odd primes. With the signs of squares and nonsquares in front, the $p$-th roots of unity add up to a square root of $p$, or of $-p$ if $p$ is $3$ modulo $4$. The same sum can be formed in a field of characteristic $q$. There the $q$-th power multiplies it by the sign of $q$ modulo $p$. By Euler's criterion the factor is also the sign of $\pm p$ modulo $q$. So the two signs are equal, and this is the law once more.
   - *Opening:* In the regular pentagon $2\cos72^\circ-2\cos144^\circ=\sqrt5$. Is there such a formula for the regular heptagon and $\sqrt7$? Look for the signs. This question about polygons will end with a new proof of the law, and with the reason for its exception.
   - *Afterwards the reader can* write a square root of $p$ or of $-p$ as a sum over the corners of a polygon
   - *Afterwards the reader can* prove for an odd prime $q\ne5$, by calculating in characteristic $q$, that $5$ is a square modulo $q$ exactly if $q$ is $\pm1$ modulo $5$
   - *Afterwards the reader can* say why the law has an exception and how a sign removes it
   - *Needs* [Which remainders are squares?](#reciprocity): Half of the nonzero classes are squares, Euler's criterion, and for which primes $-1$ is a square.
   - *Needs* [When is the power of a sum the sum of the powers?](rings.md#first-rings): In characteristic $q$ the $q$-th power of a sum is the sum of the $q$-th powers.
   - *Needs* [How does one adjoin a root?](rings.md#kill): A field of characteristic $q$ can be enlarged so that it contains a root of a given polynomial.
   - *Helped by* [What does the $p$-th power do to a Gaussian integer?](rings.md#gaussian): The same idea with $(1+i)^2=2i$, for the number $2$.
   - *Helped by* [Why do two primes give each other the same answer, or opposite ones?](#reciprocity): The law, with a first proof.
   - *Leads to* [What is the Frobenius element of a prime?](#frobenius): Here $\zeta\mapsto\zeta^q$ is a step in a calculation. There it is a symmetry of the field of the $p$-th roots of unity that belongs to the prime $q$, and the same calculation says what it does to a square root.
   - *Leads to* [What are Gauss and Jacobi sums?](#gauss-sums): The signs of squares and nonsquares are one map that respects products. There one takes all such maps.
   - *Leads to* [What are the integers of a cyclotomic field?](#cyclotomic): This page puts a square root of $p$ or of $-p$ into the field of the $p$-th roots of unity. There one learns that every quadratic field lies in a field of roots of unity.
   - *For the writer:* A margin note says that the corners of the polygon are the powers of $\zeta=e^{2\pi i/p}$ and that reflection in the real axis sends $\zeta$ to $\zeta^{-1}$. The wrong turn is to use cosines for $7$ with the signs $+,+,-,+,-,-$ of the classes $1$ to $6$. The sum of the cosines is $0$, because the terms for $t$ and $-t$ cancel. Modulo $7$ the number $-1$ is not a square. So the sum of the roots of unity with these signs is purely imaginary, and its square is $-7$. The sines come as the repair, $2\sin\frac{2\pi}7+2\sin\frac{4\pi}7-2\sin\frac{6\pi}7=\sqrt7$. The proof that teaches most is the one of the law. Do $p=5$ in full first. With $A=\zeta+\zeta^4$ and $B=\zeta^2+\zeta^3$ we have $A+B=AB=-1$, so $g=A-B$ has the square $(A+B)^2-4AB=5$. Then stop and look back. Only $\zeta^5=1$ and $\zeta\ne1$ were used, so $\zeta$ may live elsewhere. This change of worlds is the hardest moment of the page. In the complex numbers $g^3=5g$ says nothing about signs. In characteristic $q$ the power $g^q$ is $g$ or $-g$, according to $q$ modulo $5$. An example is $\zeta=3$ modulo $11$, with $g=4$ and $4^2=16\equiv5$. The Gauss sum in nt.reciprocity.eg-three-and-seven is another, in three lines. This is the last digit of the second page again, and now one sees why $5$ needs no factor $4$. For the field adjoin to $\mathbb Z/q$ a root of $1+X+\cdots+X^{p-1}$. It is not $1$, because the value at $1$ is $p\ne0$. This is shorter than the first step of the proof in the library. Let $p^*$ be $p$ or $-p$, whichever is $1$ modulo $4$. Then $q$ is a square modulo $p$ exactly if $p^*$ is one modulo $q$, for all odd primes $q\ne p$ and without exception. The exception of the law was hidden in the sign. The picture is the pentagon and the heptagon with $+$ and $-$ at the corners. The reflection keeps the signs in the first and exchanges them in the second. That the sum for $\zeta=e^{2\pi i/p}$ is always $\sqrt p$ or $i\sqrt p$ and never the opposite number is a theorem of Gauss. Quote it in one sentence, since the law does not need it. Problem: x.nt.mutual.root-thirteen. A second one is the case of $2$. With $\zeta^4=-1$ in characteristic $q$ the number $y=\zeta+\zeta^{-1}$ has the square $2$, and $y^q$ tells when $2$ is a square.
8. **How long can the squares go on?** *(tangent)* 2 atoms.
   - *Answer:* As long as one likes, for suitable primes. For every $N$ there are infinitely many primes for which $1,\ldots,N$ are all squares. But never far beyond the square root of the prime: for an odd prime $p$ the least nonsquare is smaller than $1+\sqrt p$.
   - *Opening:* Modulo $71$ the numbers $1,2,3,4,5,6$ are all squares. Modulo $311$ the first ten are. A coin that shows heads ten times in a row would be suspicious. Can the first thousand numbers all be squares? And how soon must a nonsquare come?
   - *Afterwards the reader can* prove a bound for the least nonsquare by one multiplication
   - *Afterwards the reader can* construct remainders that force the first numbers to be squares
   - *Afterwards the reader can* count neighbours that are both squares
   - *Needs* [Why do two primes give each other the same answer, or opposite ones?](#reciprocity): The law.
   - *Needs* [Why does the last digit of a prime decide whether $5$ is a square?](#reciprocity): For which primes $2$ is a square.
   - *Needs* [Do the primes that end in 7 ever stop?](#primes-first): For every $m$ infinitely many primes are $1$ modulo $m$. That page states it.
   - *Leads to* [When may a design exist?](combinatorics.md#designs): For a prime $p\equiv3$ modulo $4$ with $p\ge7$ the differences of nonzero squares take every nonzero value equally often. So the set of the nonzero squares and its translates are the blocks of a design. The count is the one of the problem on neighbours.
   - *For the writer:* The wrong turn is "half of the classes are squares, so nothing forbids them to fill the first half". For $p>3$ multiplication forbids it, in one line. Then $2$ would be a square, and so would its inverse $\frac{p+1}2$, which lies outside. The page asks for more than this. Take the least nonsquare $n$ and its first multiple beyond $p$. It exceeds $p$ by less than $n$, so what is left over is a square, and the other factor must then be a nonsquare, so it is at least $n$. The proof that teaches most is this one, eight lines long. The picture is the multiples of $n$ on a line, and the first one beyond $p$ lands below $n$ when $p$ is subtracted. For the long runs compare the coin honestly. Since squares multiply, the first ten numbers are decided by $2,3,5,7$, so there are four throws and not ten. Squares behave like throws of a coin in many counts, such as the number of neighbours, but this is a likeness and not a theorem that carries over. Better bounds for the least nonsquare are known and are named without proof. Problem: x.nt.mutual.neighbours, with $p=71$ and its $17$ pairs.
9. **What does a shuffle of cards know about squares?** *(tangent)* 2 atoms.
   - *Answer:* Its parity. For an odd prime $p$ and a number $a$ that $p$ does not divide, multiplying all remainders by $a$ is a shuffle. It is even exactly if $a$ is a square modulo $p$. The perfect shuffle multiplies by $2$, so counting the pairs that change their order shows when $2$ is a square.
   - *Opening:* Cut $54$ cards into two halves and interleave them perfectly, so that the top card stays on top. Is this an even or an odd permutation? Count the pairs that change their order. There are $1+2+\cdots+26=351$, an odd number. Therefore $2$ is not a square modulo $53$. What do cards know about squares?
   - *Afterwards the reader can* find the sign of the multiplication by $a$ modulo $p$ from its cycles and from its crossings
   - *Afterwards the reader can* decide for which decks the perfect shuffle is even
   - *Needs* [What is the sign of a permutation?](groups.md#cycles): The sign of a permutation from its cycles and from its inversions.
   - *Needs* [Which remainders are squares?](#reciprocity): Euler's criterion.
   - *Needs* [When does a power return to 1?](#division): The order of a class modulo a prime divides $p-1$.
   - *Leads to* [Why does dealing cards give the law?](#reciprocity): One deck gives the case of $2$. Two primes give a deck in rows and columns.
   - *Leads to* [How is a permutation cut into cycles?](groups.md#cycles): There the same decks are shuffled, and one asks for the lengths of the cycles. The parity is easier. It depends only on the remainder of the size of the deck modulo $8$.
   - *For the writer:* The wrong turn is to look for the squares among the cards. There is nothing to find. The $52$ cards that move form one cycle, and only its parity counts. A second trap is the belief that a nonsquare always gives one large cycle. Modulo $7$ the number $6$ gives three exchanges, and three is odd as well. The proof that teaches most is Zolotarev's. All cycles on the nonzero classes have the same length, the order of $a$, and the sign is counted from this. Number the cards from $0$, so that a card $x<53$ goes to the place $2x$ modulo $53$, and the last card stays. The picture is a small deck of eight cards before and after the shuffle with lines between the places, and the crossings $1+2+3=6$ are counted in it. The part (c) of nt.mutual.perfect-shuffle speaks of all odd $n$. Here it is proved for primes, and the next page completes it. Problem: for which decks is it even to reverse the order of all cards, and for which the perfect shuffle? With $k$ cards the reversal has $\frac{k(k-1)}2$ crossings, so it is even for $k\equiv0,1$ modulo $4$. The shuffle of $2m$ cards has $\frac{m(m-1)}2$ crossings, so it is even for $2m\equiv0,2$ modulo $8$.
10. **Why does dealing cards give the law?** *(tangent)* 2 atoms.
   - *Answer:* For odd coprime $m$ and $n$ lay out $mn$ cards by rows, by columns and along the diagonal. From one layout to the next the cards are shuffled, and the signs of the three shuffles multiply to $1$. Two of them are the symbols of $m$ modulo $n$ and of $n$ modulo $m$. The third is found by counting crossings. The numbers $m$ and $n$ need not be primes.
   - *Opening:* Lay fifteen cards on a table with three rows and five columns, once row by row and once column by column. Which pairs of cards change their order? One must choose two rows and two columns, and for each choice there is one pair. So there are $3\cdot10=30$ pairs, an even number. This number contains the exponent in the law for $3$ and $5$. How do the symbols come in?
   - *Afterwards the reader can* explain the parity of the exponent in the law by counting crossings
   - *Afterwards the reader can* find the sign of the multiplication by $a$ modulo a composite odd number
   - *Needs* [What does a shuffle of cards know about squares?](#reciprocity): The sign of the multiplication by $a$ modulo a prime.
   - *Needs* [Can one decide it without factoring?](#reciprocity): The symbol for composite moduli.
   - *Needs* [What can one still do when only remainders are kept?](#division): Two remainders for coprime moduli belong to exactly one class modulo the product. This is the layout along the diagonal.
   - *Leads to* [Why is a subgroup of index two normal?](groups.md#index): The even permutations have index two, and so have the numbers with symbol $1$ among the units, if some unit has the symbol $-1$. That a product of two odd shuffles is even is the same rule.
   - *For the writer:* Do $3$ and $5$ first. For them the sign of a multiplication is known from the page before. The wrong turn is "for composite numbers the symbol does not mean square, so the cards know nothing". The symbol means "even shuffle" for every odd modulus. For $15$ the multiplication by $2$ has four cycles of even length on the nonzero classes. So it is even, although $2$ is not a square modulo $15$. The proof that teaches most is the dealing. The exponent $\frac{m-1}2\cdot\frac{n-1}2$, which was a riddle so far, has the same parity as the number of ways to choose two rows and two columns. The step that no earlier page gives is the first one of nt.mutual.shuffle.proof. Multiplication modulo $pm$ moves blocks of cards, and inside each block it multiplies and then turns the block by some places. Turning an odd number of cards by one place is an even permutation, and so is turning by any number of places. Show it for $15=3\cdot5$. The picture is the fifteen cards laid out three times, with three arrows between the layouts and their signs. Problem: do the three layouts for $m=3$ and $n=7$ by hand and find the three signs. The two symbols are opposite, and the number of crossings is $3\cdot21=63$.

<a id="gauss-sums"></a>

### What do sums of roots of unity count?

1. **What are Gauss and Jacobi sums?** 4 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [Which contains which?](fields.md#finite-fields) · [How often can a root of an irreducible polynomial be repeated?](fields.md#separable)
2. **How many points has a curve modulo $p$?** 5 atoms.
   - *Needs, traced:* [What are Gauss and Jacobi sums?](#gauss-sums)

## Sums and shapes

Equations of degree two and what follows.

<a id="diophantine"></a>

### What can be done with an equation in integers?

There is no method for all of them, and this is a theorem. But a few ideas settle many equations completely. One draws lines through a known solution. One shows that the value lies between two neighbouring squares. One makes from every solution a smaller one, until nothing or a single one is left. Or one admits more numbers, such as $a+b\sqrt{-2}$, until the equation is a product. Each idea has a place where it breaks. Three times in this inquiry a careless proof loses true solutions there.

*What belongs here.* A reading belongs if it asks for all integer or rational solutions of one equation, or of a family that a single idea settles. Sums of squares, Pell's equation, equations without solutions at some place, cubic curves as groups and approximation of algebraic numbers have inquiries of their own.

1. **Which right triangles have integer sides?** 3 atoms.
   - *Answer:* Draw the lines with rational slope through the point $(-1,0)$ of the circle $x^2+y^2=1$. Each meets the circle in one more point, which is rational, and every other rational point is met in this way. A slope $\frac nm$ between $0$ and $1$ gives the triangle with the sides $m^2-n^2$, $2mn$, $m^2+n^2$. Up to a common factor these are all.
   - *Opening:* A clay tablet, nearly four thousand years old, has the numbers $12709$ and $18541$ in one row. They are a side and the longest side of a right triangle, since $18541^2-12709^2=13500^2$. How did anyone find them? How can one make as many such triangles as one likes, and be sure that none is missing?
   - *Afterwards the reader can* find all points with rational coordinates of a circle, an ellipse, a parabola or a hyperbola whose equation has rational coefficients, if one of them is known
   - *Afterwards the reader can* find the pair $(m,n)$ that belongs to a given triangle whose sides have no common factor
   - *Needs* [Why can a number not be factored in two ways?](#division): Exponents of primes in a product and in a greatest common divisor. From them this page proves that coprime numbers whose product is a square are squares.
   - *Needs* [Which numbers can be reached from two?](#division): Greatest common divisors.
   - *Leads to* [Why is a sum of two positive fourth powers never a square?](#diophantine): What if the two short sides have to be squares themselves?
   - *Leads to* [If one turns again and again by the angle of $a+bi$, does one ever look in the first direction again?](rings.md#gaussian): The rational points of the circle can also be multiplied. There one sees which angles they have.
   - *Leads to* [What is the group of a cubic?](#elliptic-curves): On a curve $y^2=x^3+ax+b$ without a multiple root a line through two known points gives a third one, if a point of contact counts twice and one point at infinity is added. This is how one calculates with such points.
   - *Leads to* [When does $z^2=ax^2+by^2$ have only the solution zero?](#hasse): The lines need a first point. The circle $x^2+y^2=3$ has no rational point at all. How does one find out?
   - *For the writer:* The wrong turn is "the slope is in lowest terms, so the triangle is too". The slope $\frac13$ gives $8,6,10$. A factor $2$ appears exactly if $m$ and $n$ are both odd. The cure is to exchange the two short sides. The slope $\frac nm$ becomes $\frac{m-n}{m+n}$, here $\frac12$, and the triangle $3,4,5$ appears. The proof that teaches most is the one with lines. A quadratic equation with rational coefficients and one rational root has a second rational root. In degree three the two other roots need not be rational, and the argument stops. Give the second proof too, but shorter. The page on descent uses its lemma on coprime factors. The numbers of the opening show it well, since $\frac{18541-12709}2=54^2$ and $\frac{18541+12709}2=125^2$. For the tablet, Plimpton 322, the line through the point of the row has the slope $\frac{54}{125}$. The number $13500$ is not on what is left of the tablet, and how its writer found the rows is disputed. Say so. The picture is the circle with the point $(-1,0)$, the slopes $\frac12$, $\frac13$, $\frac23$, $\frac14$, and the points where the lines arrive. Problem: x.nt.equations.three-squares. As a drill find the rational points of $x^2+y^2=2$ from $(1,1)$. The tangent and the vertical line need a word there.
2. **Why is a sum of two positive fourth powers never a square?** 1 atoms.
   - *Answer:* From positive integers with $x^4+y^4=z^2$ one can construct others with a smaller $z$. Positive integers cannot become smaller for ever, so there are none. In particular $x^4+y^4=z^4$ has no solution in positive integers. Remainders cannot show this, for modulo every number there are solutions.
   - *Opening:* $7^4+5^4=55^2+1$, $17^4+8^4=296^2+1$ and $239^4+104^4=58136^2+1$. The sum of two positive fourth powers misses a square by one, at least three times. How can one know that it never hits one, although nobody can try all numbers?
   - *Afterwards the reader can* carry out a descent and say which positive integer becomes smaller
   - *Afterwards the reader can* recognise a descent that fails because the new equation is another one
   - *Needs* [Which right triangles have integer sides?](#diophantine): All primitive Pythagorean triples, and that coprime factors of a square are squares.
   - *Needs* [What can one still do when only remainders are kept?](#division): An equation between integers holds modulo every number.
   - *Needs* [Which numbers can be reached from two?](#division): Going down in positive integers ends, as in Euclid's algorithm.
   - *Helped by* [If an equation has a solution modulo every number, has it one in integers?](#remainders): Other equations that have solutions modulo every number and none in integers.
   - *Leads to* [Can one solution give all the others?](#diophantine): Here the way down ends at nothing. What if it ends at one solution?
   - *Leads to* [Why is a sum of two positive cubes never a cube?](#diophantine): The exponent three needs the same idea and more numbers, those with a cube root of $1$.
   - *Leads to* [Why do finitely many points generate all?](#elliptic-curves): The same idea for the rational points of a cubic curve. There the way down ends at finitely many points, from which all others come.
   - *For the writer:* Two wrong turns, both honest. The first is to look for a modulus. Modulo $5$ one learns that $5$ divides $x$ or $y$. But $(1,m,1)$ is a solution modulo $m$, for every $m$. The second is to do the descent for $x^4+y^4=z^4$ alone. One uses the formula for triples twice and arrives at $X^4+Y^4=Z^2$. There is no reason why $Z$ should be a square again, so the step cannot be repeated. The cure is to prove more. With a square on the right side, what comes out has the form of what went in. The proof that teaches most is this descent. Put one sentence before each step that says what one hopes to find. The picture is a staircase of triangles, each one made from the numbers of the one before, with the longest sides $z$ and $Z$ marked. The caption says that it shows what would follow from a solution, for there are no such triangles. The word for this idea is descent, and the page introduces it. Problem: x.nt.equations.difference-of-fourth-powers. It uses Fermat's theorem on the area of a right triangle, which is proved by the same method. The page states it and links it.
3. **Can one solution give all the others?** 3 atoms.
   - *Answer:* In $x^2+y^2+z^2=3xyz$ one keeps two numbers and exchanges the third for the other root of a quadratic equation, for example $z$ for $3xy-z$. From every solution in positive integers except $(1,1,1)$ exactly one exchange goes down, and going down always ends at $(1,1,1)$. So all solutions form one tree, and each one has exactly one address, a word in three letters without equal neighbours.
   - *Opening:* Begin with $1,1,1$. Keep two of the numbers and replace the third by another one so that $x^2+y^2+z^2=3xyz$ stays true. There is always just one other number. One gets $1,1,2$, then $1,2,5$, and from there $1,5,13$ or $2,5,29$. If one keeps a $1$ and goes on, one meets $1,2,5,13,34,89$, every second Fibonacci number. A search among all positive numbers up to $199$ finds nine solutions, up to order, and all are reached in this way. Is there an island farther out?
   - *Afterwards the reader can* find the way from a given solution down to the first one
   - *Afterwards the reader can* build such a step for another equation that has degree two in a letter, whose square has the coefficient $1$, and check that the other root is positive
   - *Afterwards the reader can* decide by going down whether all solutions come from one
   - *Needs* [Which numbers can be reached from two?](#division): Going down in positive integers ends.
   - *Needs* [Why is a sum of two positive fourth powers never a square?](#diophantine): The idea of a descent, and squares modulo a small number.
   - *Helped by* [Does it matter in which order one cancels?](groups.md#free): Words in which nothing can be cancelled. Here each letter is its own inverse, so exactly the words without equal neighbours cannot be shortened. This is only for a remark in the margin.
   - *Leads to* [Which numbers resist?](#continued): Markov met these numbers in a question about quadratic forms. By another theorem of his, quoted there, they tell which irrational numbers are hardest to approximate by fractions.
   - *Leads to* [Can size alone decide an equation?](#diophantine): Stepping needs a second root. Is there an equation that size alone decides?
   - *Leads to* [What if an equation does not factor over the integers?](#diophantine): In $y^2+2=x^3$ the exchange gives only $-y$ for $y$. What else can one do?
   - *For the writer:* The wrong turn is "one climbs without end, so all solutions are found". Climbing shows that there are infinitely many, and nothing more. The equation $x^2-2y^2=7$ shows it. Its step comes from Pell's equation and is no exchange of roots, so give it and let the reader multiply out. One climbs from $(3,1)$ to $(13,9)$ and $(75,53)$ and never meets $(5,3)$. So one must go down. From $(2,5,29)$ the exchange of $2$ gives $433$, that of $5$ gives $169$, and that of $29$ gives $1$. Only one way is down. The proof that teaches most is the second step of the proof of Markov's theorem. The middle number lies between the two roots, by one sign, and this excludes the island. Then the words. One reads the address of a solution backwards, by going down. The group in part (c) of nt.equations.markov-words belongs in a margin note for readers who know free products. The proof why only the factors $1$ and $3$ occur is short and uses the same exchange on a least solution. Put it last. The picture is the tree with the triples up to $(1,13,34)$, $(5,13,194)$, $(2,29,169)$ and $(5,29,433)$, with the exchanged number on each edge. It shows the triples up to order. The addresses belong to ordered triples, so say how the two fit together, with one ordered branch. It is an open question of Frobenius whether the largest number determines the triple up to order. Say so, after checking its state on the day of writing. Problem: x.nt.diophantine.jumping. Go down directly. The chain $30,8,2,0$ keeps the greatest common divisor $2$, and the quotient is $2^2$. Drill: go down from $(75,53)$ and from $(27,19)$ in $x^2-2y^2=7$.
4. **Can size alone decide an equation?** *(tangent)* 1 atoms.
   - *Answer:* Sometimes. If $f(x)=x^4+ax^3+bx^2+cx+d$ has integer coefficients, then the root of $f(x)$ is close to a polynomial of degree two. If $f$ is not itself the square of a polynomial, then for large $|x|$ the value lies strictly between two neighbouring squares. So $y^2=f(x)$ has only finitely many integer solutions, and one can list them.
   - *Opening:* $1+3+9+27+81=121=11^2$. For which other integers $x$ is $1+x+x^2+x^3+x^4$ a square? Compare it with the square of a polynomial of degree two.
   - *Afterwards the reader can* find all integer solutions of $y^2=f(x)$ for a given integer polynomial $f$ of degree four with leading coefficient $1$ that is not a square
   - *Afterwards the reader can* say why the argument needs an even degree
   - *Needs* [Which numbers can be reached from two?](#division): Only integers, their order and their squares are used.
   - *Leads to* [What if an equation does not factor over the integers?](#diophantine): Size says nothing about $y^2+2=x^3$. What else can one do with a cube?
   - *Leads to* [Why are there finitely many solutions?](#thue): For an equation such as $x^3-2y^3=6$ no neighbouring cubes help. There finiteness comes from a theorem of Thue. Fractions cannot be too close to an irrational root of a polynomial with integer coefficients.
   - *For the writer:* Begin with x.nt.diophantine.squeeze as the main text, by comparing $4f(x)$ with $(2x^2+x)^2$ and $(2x^2+x+1)^2$. Then prove the theorem by the same comparison. The wrong turn is to try the same on $1+x+x^2+x^3$, where $1+7+49+343=20^2$. It breaks at the first step. The root grows like $x^{3/2}$, and no polynomial stays near it. So there are no two neighbouring squares, given by polynomials, to put it between. The page does not solve this equation. It has the factors $1+x$ and $1+x^2$, and that is another idea. The proof that teaches most is the second step of the theorem. Two different integers $u,v\ge0$ have squares that differ by at least $2v-1$, so a gap between neighbours is a theorem about all large $x$. Integers have gaps and fractions have none. So the argument says nothing about rational solutions. The picture is the number line at $x=5$ with $55^2=3025$, $4\cdot781=3124$ and $56^2=3136$. Problem: x.nt.equations.seven-places.
5. **What if an equation does not factor over the integers?** 3 atoms.
   - *Answer:* Then one admits more numbers until it has some. Among the numbers $a+b\sqrt{-2}$ the equation $y^2+2=x^3$ says that two factors without a common divisor have a cube as product. So each is a cube, and comparing coefficients leaves only $x=3$. That each factor is a cube is safe if the numbers have unique factorisation and every unit is a cube. The first ring that contains the root need not have it.
   - *Opening:* $26$ stands between a square and a cube, $25$ and $27$. Fermat claimed that $25$ is the only square to which one adds $2$ and gets a cube. How could one prove this for all squares? With integer coefficients the polynomial $y^2+2$ is no product of two factors of degree one. Admit $\sqrt{-2}$ as a number and try again.
   - *Afterwards the reader can* find all integers with $y^2+d=x^3$ for $d=1$, $2$ and $11$
   - *Afterwards the reader can* name the three places where such a proof can break, which are common divisors, units and unique factorisation
   - *Needs* [Which rings with a square root of a negative number allow division?](rings.md#gaussian): The five rings with division, among them those of $\sqrt{-2}$ and of $\sqrt{-11}$ with halves.
   - *Needs* [Why does one generator for every ideal make factorisation unique?](rings.md#unique-factorisation): Division gives unique factorisation.
   - *Needs* [Which right triangles have integer sides?](#diophantine): Coprime factors of a square of an integer are squares. The page extends this to cubes and to other numbers.
   - *Needs* [Which primes stay prime?](rings.md#gaussian): The number $-1$ is not a square modulo a prime that is $3$ modulo $4$. The closing problem uses it.
   - *Helped by* [Which numbers deserve to be called whole?](#whole-numbers): Why $\frac{1+\sqrt{-11}}2$ counts as an integer of its field.
   - *Leads to* [Why is a sum of two positive cubes never a cube?](#diophantine): Sums of two cubes have factors with the cube roots of $1$.
   - *Leads to* [Which solutions does factoring overlook?](#diophantine): What if no ring with unique factorisation is at hand?
   - *For the writer:* Until here the inquiry needed only integers. So begin by calculating with $a+b\sqrt{-2}$ by hand, and say what a unit is before units matter. The wrong turn is to do the same with $11$ among the numbers $a+b\sqrt{-11}$. It works smoothly and finds $58^2+11=15^3$. But $4^2+11=3^3$ is missing. The proof breaks at "coprime factors of a cube are cubes", because this ring has no unique factorisation. The number $4+\sqrt{-11}$ is the cube of $\frac{-1-\sqrt{-11}}2$, which was not admitted. The proof that teaches most is part (b) of nt.diophantine.square-plus, four lines from the factors to $1=b(3a^2-2b^2)$. Do not say that $26$ is the only number between a square and a cube, since $0$ stands between $1$ and $-1$, and the equation $y^2=x^3+2$ would have to be solved too. For squares the method gives the triangles of the first page again, as the third proof in nt.squares.pythagorean shows, which deserves a paragraph. The picture is the grid of the numbers $a+b\sqrt{-11}$ in black with the added middles in red. The cube of a red point is the black point $4+\sqrt{-11}$. The solution is black and its reason is red. Problem: x.nt.diophantine.lebesgue, where factors decide without a larger ring.
6. **Why is a sum of two positive cubes never a cube?** 4 atoms.
   - *Answer:* A solution without common factors has one even number. Move it to the right side, with a sign if necessary. With half the sum $p$ and half the difference $q$ of the two others the left side is the product of $2p$ and $p^2+3q^2$. If $3$ does not divide $p$, both are cubes. Then $p+q\sqrt{-3}$ is the cube of a number $a+b\sqrt{-3}$, and $2p$ splits into three cubes that form a smaller solution. If $3$ divides $p$, one moves a factor $9$, and $p$ and $q$ change their parts. The proof that $a$ and $b$ exist uses the cube roots of $1$.
   - *Opening:* $6^3+8^3=9^3-1$, $9^3+10^3=12^3+1$ and $135^3+138^3=172^3-1$. The sum of two positive cubes misses a cube by one, and a formula gives infinitely many such misses. A miss by zero never comes. Which step of a proof uses the zero?
   - *Afterwards the reader can* find $a$ and $b$ for a given cube $p^2+3q^2$ with coprime $p$ and $q$, for example $343=10^2+3\cdot9^2$
   - *Afterwards the reader can* carry out a descent in which three coprime factors are cubes
   - *Needs* [What if an equation does not factor over the integers?](#diophantine): Factors of a cube in a ring with division, with its units.
   - *Needs* [Why is a sum of two positive fourth powers never a square?](#diophantine): Descent.
   - *Leads to* [Why is Fermat's equation easy for polynomials?](rings.md#real-roots): For polynomials with complex coefficients, of which no two have a common root, the same equation has only constant solutions, and a derivative shows it in a few lines. Integers have no derivative.
   - *Leads to* [How did Kummer attack Fermat?](#cyclotomic): For larger exponents one takes the roots of $1$ of a higher order. The plan is the same, but unique factorisation can fail.
   - *For the writer:* The zero is used in the first step. Without it the product is $z^3+1$ or $z^3-1$, which need not be a cube, and common factors cannot be divided out. The identity of nt.equations.eg-near-cubes stands in a margin note at the opening. The wrong turn is "$p+q\sqrt{-3}$ and $p-q\sqrt{-3}$ are coprime, so each is a cube of some $a+b\sqrt{-3}$". The conclusion is true, but the reason is not, for the same sentence about squares fails, as $2\cdot2=(1+\sqrt{-3})(1-\sqrt{-3})$ shows. Among the numbers $a+b\omega$ with $\omega=\frac{-1+\sqrt{-3}}2$ factorisation is unique, and each factor is a unit times a cube. Two things remain. The unit could be $\omega$ or $\omega^2$, which are not cubes, and the root may have halves. The number $10+9\sqrt{-3}$ has the cube roots $-2+\sqrt{-3}$, $\frac{-1-3\sqrt{-3}}2$ and $\frac{5+\sqrt{-3}}2$, and exactly one has no halves. Counting modulo $2$ settles both. This is the second step of nt.diophantine.cube-form, and it teaches most. There are only the classes $0,1,\omega,\omega^2$, and multiplying by $\omega$ moves every number of odd norm to the class of $1$ after at most two turns. Show the four classes in three lines. The page gaussian/which-quadratic-rings-allow-division writes $\frac{1+\sqrt{-3}}2$, which is $1+\omega$. The hypothesis "coprime" is needed. We have $14^2+3\cdot7^2=343$ too, but $14+7\sqrt{-3}$ is no such cube. Let the reader find what fails. The page says why negative integers are allowed here, although the page on fourth powers used positive ones. The printed proof of Euler from 1770 is said not to justify the step to $a+b\sqrt{-3}$. Check this in a source before writing it. The picture is the hexagonal grid in four colours, with the three cube roots of $10+9\sqrt{-3}$ on three colours, a third of a turn apart. Problem: (a) prove the theorem on $x^3+y^3=2z^3$ with the same steps. It has the true solutions $x=y$ and $x=-y$, so watch that the descent does not end at one of them. (b) Deduce that $8$ and $9$ are the only positive cube and square with $y^2=x^3+1$. For odd $y$ the hint is $k(k+1)=2m^3$. The solutions are the proofs of nt.diophantine.double-cube and nt.diophantine.eight-nine.
7. **Which solutions does factoring overlook?** *(tangent)* 2 atoms.
   - *Answer:* If numbers do not factor uniquely, ideals still do, in the ring of all integers of the field. A solution is overlooked if it comes from an ideal that has no generator, although its cube has one. Let $d$ be squarefree and $1$ or $2$ modulo $4$. If there is no such ideal, comparing coefficients finds everything, and the equation $y^2+d=x^3$ is solvable only if $d$ is one more or one less than three times a square.
   - *Opening:* $70^2+13=17^3$ and $985^2+74=99^3$. Who would try these? A formula gives them, because $13=3\cdot2^2+1$ and $74=3\cdot5^2-1$. For $26=3\cdot3^2-1$ it gives $207^2+26=35^3$. But everybody sees that $1^2+26=3^3$, and this it does not give. Why not?
   - *Afterwards the reader can* recognise from the ideal classes a case in which the formula certainly gives all solutions, and calculate them
   - *Afterwards the reader can* find the ideal behind a solution that the formula overlooks
   - *Needs* [What if an equation does not factor over the integers?](#diophantine): The proof with factors, for rings with unique factorisation.
   - *Needs* [What does a prime split into if there is no number to divide it?](#whole-numbers): Ideals factor uniquely in the integers of a quadratic field.
   - *Needs* [How many classes of ideals are there?](#ideals): The group of ideal classes, and that the ring of $\sqrt{-5}$ has two.
   - *Leads to* [How did Kummer attack Fermat?](#cyclotomic): Kummer's word "regular" is the same condition with a prime $p$ in place of $3$, for the ring of the $p$-th roots of $1$.
   - *For the writer:* Two wrong turns. The first is "factorisation is not unique, so the method is worthless". For $d=5$ it is not unique, and the method proves that there is no solution. The second is "the method found a solution, so it has found all". For $26$ it finds one and overlooks a smaller one. The proof that teaches most is the third step of nt.equations.mordell-family. The sentence "the cube of $I$ has a generator, so $I$ has one" is the only place where the classes enter. The conditions on $d$ make $\mathbb Z[\sqrt{-d}]$ the ring of all integers of its field. For $d=11$ it is not, as the page before the last showed. The condition on classes is enough. Nothing here says that it is necessary. The theorem for $5$ is the case with no $a$. For $5$ the condition holds because there are two classes. An ideal whose cube has a generator has a class of order $1$ or $3$, and $3$ does not divide $2$. The picture is a table with the rows $d=1,2,5,13,26,74$, the formula's $a$ and the solutions. For $26$ the page shows the ideal $(3,1+\sqrt{-26})$ whose cube is $(1+\sqrt{-26})$. It must not claim that the two solutions for $26$ are all, since this is not proved here. Problem: solve $y^2+d=x^3$ for $d=6$ and $d=10$, if one may use that in both rings the square of every ideal has a generator.
8. **When is a power of two a square plus seven?** *(tangent)* 2 atoms.
   - *Answer:* Five times, for the squares of $1$, $3$, $5$, $11$ and $181$. Behind this stands the sequence $1,1,-1,-3,-1,5,7,\dots$ with $u_{m+1}=u_m-2u_{m-1}$, which has the values $1$ and $-1$ only at the places $1,2,3,5,13$. A modulus sorts the places into classes, and higher and higher powers of $7$ allow only one in each class.
   - *Opening:* $1+7=2^3$, $9+7=2^4$, $25+7=2^5$, $121+7=2^7$. Then for a long time nothing, and then $181^2+7=2^{15}$. After that nothing for ever. What sort of proof lets $181$ through and stops everything after it?
   - *Afterwards the reader can* turn an equation between a power and a square into a question about a sequence
   - *Afterwards the reader can* show that two solutions in one class of places are equal, by comparing powers of a prime
   - *Needs* [What if an equation does not factor over the integers?](#diophantine): Unique factorisation in the ring of $\frac{1+\sqrt{-7}}2$.
   - *Needs* [When does a power return to 1?](#division): Powers modulo $7$ and modulo powers of $7$.
   - *Leads to* [What does it take for a series of $p$-adic numbers to converge?](#padic-analysis): The zeros of every sequence with such a rule are, up to finitely many, whole progressions of places. The proof does with power series what is done here by hand.
   - *Leads to* [Which sets of numbers can one equation describe?](logic.md#undecidable-math): Each idea of this inquiry settled some equations and failed at others. There one sees that no single method decides all equations.
   - *For the writer:* The wrong turn is "find a modulus that excludes the rest". First one shows that for odd $m>1$ the value $1$ does not occur. The odd places with the value $-1$ then lie in the classes of $3$, $5$ and $13$ modulo $42$. For an odd modulus the sequence is periodic from the start. So beside the true solutions $3,5,13$ infinitely many other places have the value $-1$, and no odd modulus excludes them. Do not claim this for even moduli. A search by computer found an even number of $15$ digits that does exclude the rest. The step that helps compares two solutions in one class. If their places differ by $d\ne0$, then a higher power of $7$ divides $d$ than divides $d$. This is the fifth step of the proof of Nagell's theorem, and it teaches most. Begin with nt.equations.seven-sequence, because then the reader can calculate places and guess. The picture is the strip of $u_1,\dots,u_{14}$ with the five places marked, over a wheel of $42$ places with the three classes. Problem: for which $m$ from $1$ to $14$ is $u_m$ divisible by $7$, and why is $2^{m+2}$ then a square modulo $343$? The answer is $m=7$ and $m=14$, with $13^2=2^9-343$ in the first case.

<a id="hasse"></a>

### When does an equation of degree two have a rational solution?

Exactly if it has one over the real numbers and over the $p$-adic numbers for every prime $p$. For homogeneous equations solutions other than zero are meant. This is the theorem of Hasse and Minkowski, for one homogeneous equation of degree two. A solution at a single place can be found by a finite calculation, and at almost all primes there is nothing to do for three or more unknowns. For three unknowns the places where an equation fails are even in number, which is quadratic reciprocity in another form. Two equations of degree two, or one of degree three or four, can have solutions at every place and none in the rational numbers.

*What belongs here.* A reading belongs if it compares rational solutions of an equation with solutions at the single places. Digits that go on to the left, and the $p$-adic integers, come before, in *Approximations*. Which numbers are sums of squares has its own inquiry. The classification of forms belongs with quadratic forms.

1. **How many ways are there to say how large a fraction is?** **Exists:** `dev.nt.places.approximation.who-pays`. 4 atoms.
   - *Answer:* One for each prime and the usual one, up to powers and apart from the size that is $1$ for every fraction except $0$. Each has its own completion: the real numbers, and the $p$-adic numbers for each prime $p$. At finitely many of these places a fraction can be prescribed freely, up to any error. At all places together it cannot, since the product of all sizes of a fraction other than $0$ is $1$. These ways are called places.
   - *Opening:* Look for a fraction that is close to $1$ and at the same time, in the sense of the prime $2$, close to $0$. The fraction $\frac{1024}{1025}$ is closer to $1$ than one thousandth, and it is divisible by $2$ ten times. Is there one that is also close to $1$ in the sense of $5$? Such wishes seem to cost nothing. Who pays?
   - *Afterwards the reader can* compute the size of a fraction at every place, and find the last one from the others
   - *Afterwards the reader can* find a fraction that is close to given numbers at finitely many places
   - *Afterwards the reader can* say why there are no other sizes
   - *Needs* [What happens if the digits go on to the left?](#approximations): The size at a prime, digits to the left and the $p$-adic integers.
   - *Needs* [What is missing between the fractions?](analysis.md#line-gaps): The real numbers fill the gaps between the fractions.
   - *Leads to* [What can one still do when only remainders are kept?](#division): To prescribe a fraction at finitely many primes is, after multiplication by a common denominator, to prescribe remainders. The Chinese remainder theorem is this statement for integers, with the size at infinity left free.
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): The logarithms of all sizes of a fraction other than $0$ add up to $0$, as the differences on a round trip do. This is only a likeness. No graph stands behind it.
   - *For the writer:* The wrong turn: finitely many wishes can be fulfilled, so all can. Wish for a fraction other than $0$ of size less than $1$ at every place. It breaks at the product: the size of $\frac{1024}{1025}$ is $\frac1{1024}$ at $2$, $25$ at $5$ and $41$ at $41$. The numbers $\frac{2^{10n}}{1+2^{10n}}$ never fulfil the second wish of the opening, since at $5$ their distance from $1$ is at least $1$. Use powers of $\frac{16}5$, which is large at infinity and at $5$ and small at $2$: the number $\frac{16^n}{16^n+5^n}$ for $n=6$ differs from $1$ by less than $\frac1{1000}$, by $5^{-6}$ at $5$, and has the size $2^{-24}$ at $2$. A small answer is $\frac{32768}{32793}$. Fold the third step of Ostrowski's proof. Of the theorem on digits show that fractions are the numbers whose digits repeat from some place on, because it answers a question left open on the page about digits.
2. **When does an approximate root become a root?** **Exists:** `dev.nt.padic.hensel.what-will-last`. 6 atoms.
   - *Answer:* When the value is much smaller than the slope: $|f(a)|<|f'(a)|^2$. Then the method of Newton leads to exactly one root nearby. So one looks modulo a small power of $p$, and the answer holds for ever. A unit is a square for an odd prime $p$ if it is one modulo $p$, and for $p=2$ if it is $1$ modulo $8$.
   - *Opening:* The number $17$ has four square roots modulo $16$, namely $1$, $7$, $9$ and $15$. Modulo $32$ it again has four, $7$, $9$, $23$ and $25$. The numbers $1$ and $15$ are no longer among them, not even with $16$ added. Modulo $64$ two of the four new ones are lost again. How can one know, at an early step, what will last?
   - *Afterwards the reader can* decide whether an approximate root is close to a root
   - *Afterwards the reader can* decide whether a fraction is a square in the $p$-adic numbers
   - *Afterwards the reader can* test a homogeneous equation for a nonzero $p$-adic solution
   - *Needs* [What happens if the digits go on to the left?](#approximations): Roots found digit by digit.
   - *Needs* [How does Newton's method find a root?](analysis.md#contraction): The step from an approximation to the zero of the tangent.
   - *Helped by* [How many ways are there to say how large a fraction is?](#hasse): The field of $p$-adic numbers among all completions.
   - *Leads to* [How does Newton's method find a root?](analysis.md#contraction): Over the real numbers Newton's method can run away. Here small errors never add up to a large one, and one inequality at the start is enough.
   - *Leads to* [Why are the units modulo a prime cyclic?](groups.md#cyclic): For an odd prime half of the units are squares, because the remainders that are not $0$ form a cyclic group of even order.
   - *For the writer:* The wrong turn: a root modulo $2^n$ is the beginning of a root. It breaks because the slope $2x$ is even: if one changes $x$ by $2^{n-1}$, the square does not change modulo $2^n$. So from $n=3$ on there are always four roots modulo $2^n$ but only two roots in $\mathbb Z_2$. For $a=7$ the value is $49-17=32$ and the slope is $14$, and $\frac1{32}<\frac14$. For $a=1$ the value is $-16$ and the slope $2$, and $\frac1{16}<\frac14$ too! So $1$ is near a root too, but this root is $9$ modulo $16$. The theorem says how near: the distance is $|f(a)/f'(a)|$, here $\frac18$. So what dies is not the root but the last digit of its name, and the wrong turn ends better than it began. Problem: x.nt.padic.minus-one. Compactness (every sequence of $p$-adic integers has a convergent subsequence) is used for homogeneous equations. Prove it with the digits.
3. **When does $z^2=ax^2+by^2$ have only the solution zero?** **Exists:** `dev.nt.quadratic.formulas.every-second-number`. 1 atoms.
   - *Answer:* At a prime this can be read from $a$ and $b$. If $a$ is not a square, the numbers $z^2-ay^2$ other than $0$ form a group of index two, and there is a solution other than zero exactly if $b$ lies in it. For an odd prime at which $a$ and $b$ are units there always is one. In all other cases remainders modulo $p$, or modulo $8$ for $p=2$, decide.
   - *Opening:* For $z^2=2x^2+3y^2$ look at remainders modulo $5$, $7$ and $11$. There is always a solution other than zero. Try more primes. Then try $3$. What is special about it?
   - *Afterwards the reader can* decide at a given prime whether such an equation has a solution other than zero
   - *Afterwards the reader can* compute the symbol of two numbers from symbols of simpler ones
   - *Needs* [When does an approximate root become a root?](#hasse): Which $p$-adic numbers are squares.
   - *Needs* [Why is a subgroup of index two normal?](groups.md#index): A subgroup of index two and its two cosets.
   - *Leads to* [Which groups have a given cyclic quotient and a given abelian kernel?](groups.md#cocycle): The numbers $z^2-ay^2$ are the norms from $\mathbb Q_p(\sqrt a)$. That $b$ is a norm means that a certain extension of the group with two elements splits. This is a theorem.
   - *Leads to* [What are the forms over a finite field?](linear.md#quadratic): Modulo an odd prime every form with two nonzero terms has every nonzero value. The same count of squares proves it.
   - *For the writer:* The wrong turn: a solution modulo $p$ is enough. For $z^2=2x^2+3y^2$ modulo $3$ there is the solution $x=z=0$, $y=1$. It breaks because $y$ is multiplied by $3$: modulo $9$ it is gone, and every solution modulo $9$ has all three numbers divisible by $3$. The equation fails at $2$ and $3$ and nowhere else. That units give a solution at an odd prime is shown by counting: $\frac{p+1}2$ values and $\frac{p+1}2$ values among $p$ remainders. Prove the odd primes in full. For $p=2$ show one column of the table and fold the rest.
4. **Can such an equation fail at just one place?** **Exists:** `dev.nt.quadratic.product.never-alone`. 2 atoms.
   - *Answer:* Not if it is $z^2=ax^2+by^2$ with rational $a,b\ne0$. The places at which such an equation has only the solution zero are finite and even in number. So whoever knows the answer at all places except one knows it there. This law is quadratic reciprocity, with its two additions, in one line. It is the only law: each finite even set of places occurs.
   - *Opening:* Say that an equation fails at a place if it has only the solution zero there. The equation $z^2=-x^2-y^2$ fails in the real numbers and at the prime $2$, and nowhere else. The equation $z^2=-x^2+3y^2$ fails at $2$ and $3$, and $z^2=3x^2+5y^2$ at $3$ and $5$. Choose two whole numbers $a$ and $b$ so that $z^2=ax^2+by^2$ fails at $3$ only.
   - *Afterwards the reader can* find all places at which such an equation fails, and get the last one for nothing
   - *Afterwards the reader can* derive the law of quadratic reciprocity from the law on places, and the other way round
   - *Afterwards the reader can* build an equation that fails at two given places
   - *Needs* [When does $z^2=ax^2+by^2$ have only the solution zero?](#hasse): The symbol, its formulas, and that it is multiplicative.
   - *Leads to* [Why do two primes give each other the same answer, or opposite ones?](#reciprocity): For two different odd primes $p$ and $q$ only the places $2$, $p$ and $q$ can fail for $z^2=px^2+qy^2$. That their number is even is the law of reciprocity for $p$ and $q$.
   - *Leads to* [Which groups have a given cyclic quotient and a given abelian kernel?](groups.md#cocycle): Whether $z^2=ax^2+by^2$ has a solution other than zero is the question whether an extension of the group with two elements splits. The square of a lift is $b$ times a norm. This is a theorem.
   - *For the writer:* The wrong turn: build one that fails only at $3$, by changing the coefficients one after the other. The table to be filled: $(-1,-1)$ fails at $\infty,2$; $(-1,3)$ at $2,3$; $(-1,21)$ at $3,7$; $(3,5)$ at $3,5$; $(3,7)$ at $2,7$; $(-3,-5)$ at $\infty,5$. It breaks only after many tries, so the page must let the reader guess the law from the table before it is proved. Reciprocity is used, not proved. The page states the three laws as facts and links their proofs, so its readings are not needed before it. The theorem on even sets needs primes in progressions; quote it at the end.
5. **Is a solution at every place enough for three unknowns?** **Exists:** `dev.nt.quadratic.ternary.down-and-up`. 1 atoms.
   - *Answer:* Yes. Let $a$ and $b$ be integers without square factors, as one may assume. If $z^2=ax^2+by^2$ has a nonzero solution at every place, then $a$ is a square modulo $b$. This replaces the larger coefficient by a much smaller one, and the new equation is again solvable at every place. After finitely many steps a solution can be seen, and it can be carried back.
   - *Opening:* Compare $z^2=46x^2+59y^2$ and $z^2=46x^2+61y^2$. With $x$ and $y$ at most $4$ neither has a solution other than zero. The first has one, $39^2=46+59\cdot25$, and the second has none at all. How could one have known, without searching?
   - *Afterwards the reader can* decide for given $a$, $b$ whether $z^2=ax^2+by^2$ has a rational solution
   - *Afterwards the reader can* find a solution by going down to small coefficients and up again
   - *Needs* [When does $z^2=ax^2+by^2$ have only the solution zero?](#hasse): The symbol, and that the numbers $z^2-ay^2$ form a group.
   - *Needs* [Can such an equation fail at just one place?](#hasse): It is enough to know all places except one.
   - *Needs* [What can one still do when only remainders are kept?](#division): A square root modulo each prime factor gives one modulo the product.
   - *Leads to* [Which groups have a given cyclic quotient and a given abelian kernel?](groups.md#cocycle): For $k=\mathbb Q$ one gets a theorem on groups. Let $a$ not be a square. An extension of the group with two elements by the group of the nonzero elements of $\mathbb Q(\sqrt a)$, on which the first group acts by $\sqrt a\mapsto-\sqrt a$, splits exactly if it splits at every place. At a place $v$ one takes the units of $\mathbb Q_v[X]/(X^2-a)$ in place of that group, and the same square of a lift.
   - *Leads to* [How many points fix a conic?](geometry.md#conics): The equation is a conic with rational coefficients. If it has one rational point and is not degenerate, the lines through this point give all others.
   - *For the writer:* The wrong turn: take a solution modulo many prime powers and glue them with the Chinese remainder theorem. This gives integers for which $z^2-ax^2-by^2$ is divisible by a large number. A larger number gives other integers, and nothing makes them settle. It breaks at the word *approximate*: one needs a value $0$ and has a small value at finitely many places. At the primes the descent uses the local solutions only to know that a square root exists. At the end, when both coefficients are $\pm1$, it uses the real solution to exclude $z^2=-x^2-y^2$. The whole descent of the opening: $20^2-46=59\cdot6$, $12^2-6=46\cdot3$, $3^2-6=3\cdot1$. Going up gives $163^2=46\cdot17^2+59\cdot15^2$. The neighbour fails at $2$ and $23$. The reader should compute one step up by themselves. The coefficients are integers without square factors. Say why this may be assumed. Problem: x.nt.places.climb.
6. **What changes with four unknowns?** **Exists:** `dev.nt.quadratic.hasse-minkowski.one-new-prime`. 3 atoms.
   - *Answer:* An equation can fail at a single place, so the law of even numbers no longer holds for the equation itself. But solutions at every place are still enough. One cuts the form into two pieces with two unknowns each and looks for a number that both represent. The places give conditions on this number, one more prime is needed to fulfil them, and the law for three unknowns says that this prime does no harm. For five or more unknowns one adds one unknown after the other.
   - *Opening:* Three unknowns cannot fail at one place only. Look at $x^2+y^2+z^2=7w^2$. At $2$ it fails, since modulo $8$ the squares are $0$, $1$ and $4$. At which other places does it fail?
   - *Afterwards the reader can* decide whether a diagonal equation of degree two in four unknowns has a rational solution
   - *Afterwards the reader can* find a common value of two forms in two unknowns
   - *Afterwards the reader can* say where the proof uses a prime in a progression, and where reciprocity
   - *Needs* [Is a solution at every place enough for three unknowns?](#hasse): The theorem for three unknowns.
   - *Needs* [How many ways are there to say how large a fraction is?](#hasse): Fractions close to given numbers at finitely many places.
   - *Leads to* [What about three?](#sums-squares): A positive integer that is not of the form $4^k(8m+7)$ has a sum of three rational squares by this theorem. That one can take integers is a further step.
   - *Leads to* [When may a part be cancelled?](linear.md#witt): The same theorem decides whether two forms over the rational numbers are the same. For this one needs to cancel equal parts.
   - *For the writer:* The question of the opening has the answer *none*. The wrong turn: choose a number that suits at the places $2$, $3$, $7$ and use only these primes. For $x^2+y^2=t=3z^2+7w^2$, up to squares, the first form allows from these primes and their products only $t=1,2$, and the second only $t=3,7$. The places ask, up to squares, for $t>0$, for $t\sim1$ at $3$, for $t\sim3$ at $7$ and for $t\sim2$ or $10$ at $2$. Put $t=2\ell$ with a prime $\ell$. Then $\ell\equiv2$ modulo $3$, $\ell\equiv5$ modulo $7$, and $\ell\equiv1$ or $5$ modulo $8$. The second choice gives $\ell=5$ and $t=10=1+9=3+7$, the first gives $\ell=89$ and $t=178=13^2+3^2=3+7\cdot5^2$. Only the place $\ell$ was not checked, and the law of even numbers settles it. It breaks at the wish to use no new prime. The solution of the whole equation is $x=3$, $y=z=w=1$. Problem: x.nt.places.one-place. Dirichlet's theorem is quoted. Diagonal forms are the starting point; that each form can be made diagonal is said in the margin. Show the case of four unknowns in full and the step to five as an idea.
7. **Where does the principle fail?** **Exists:** `dev.nt.places.quartic.one-sign-too-many`. 4 atoms.
   - *Answer:* It can fail as soon as one asks for two equations of degree two, or for one of higher degree. The equation $2y^2=x^4-17z^4$ has a solution other than zero at every place and none in the rational numbers, and it is the same as two equations of degree two. The reason can be read from one sign: whatever solutions with $y\ne0$ one takes at the single places, the signs $(y,17)_v$ have the product $-1$, and for a rational number $y\ne0$ it is $1$. For degree three Selmer found $3x^3+4y^3+5z^3=0$.
   - *Opening:* Each of the equations $2y^2=u^2-17w^2$ and $uw=x^2$ has rational solutions. Together they have a common solution other than zero in the real numbers and at every prime. Look for a rational one other than zero.
   - *Afterwards the reader can* prove that an equation has a solution at every place by going through finitely many kinds of primes
   - *Afterwards the reader can* prove that an equation has no rational solution although no place forbids it
   - *Afterwards the reader can* say what the theorem of Hasse and Minkowski claims, and for which equations
   - *Needs* [Is a solution at every place enough for three unknowns?](#hasse): The theorem for one equation of degree two in three unknowns.
   - *Needs* [Can such an equation fail at just one place?](#hasse): The product of all signs is one.
   - *Leads to* [Where is surjectivity lost?](topology.md#sheaves): Solutions near by that do not come from a solution on the whole. There one theorem says by which class this is decided. This is a likeness. For equations with rational coefficients the page has one sign that explains one example, and no such general theorem.
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): A sum that must be zero for something that exists as a whole, and is not zero. The argument has the same form. No theorem connects the two.
   - *For the writer:* The wrong turn: each of the two equations satisfies the principle, so the pair does. It breaks because the rational solutions of the first need not be those of the second. A simpler warning is $(x^2-2)(x^2-17)(x^2-34)=0$: a root at every place, but not always the same factor. Prove the argument with signs in full and fold the elementary proof. That $17$ is not a fourth power gives $y\ne0$. For Selmer's equation show the primes that are $1$ modulo $3$ and fold the rest. That it has no rational solution is quoted from Selmer, Acta Mathematica 85 (1951), 203–362, and the page must say that the proof is not given. The proof known to us computes in the field $\mathbb Q(\sqrt[3]6)$ and needs its units and that its integers have unique factorisation. The equation of degree four is due to Lind (1940) and Reichardt (1942).

<a id="sums-squares"></a>

### Which numbers are sums of squares?

1. **When is a prime a sum of two squares?** 6 atoms.
2. **Why do four squares suffice?** 4 atoms.
   - *Needs, traced:* [What does a determinant say where one cannot divide?](linear.md#determinant) · [Why does a rotation of space have two quaternions?](groups.md#rotations)
3. **What about three?** 3 atoms.
   - *Needs, traced:* [What changes with four unknowns?](#hasse) · [When does an approximate root become a root?](#hasse) · [When does $z^2=ax^2+by^2$ have only the solution zero?](#hasse)
4. **In how many ways?** *(tangent)* 2 atoms.
   - *Needs, traced:* [Why has the zeta function a symmetry?](analysis.md#continuation) · [Where can such a function be largest?](analysis.md#holomorphic) · [Which identities follow from a small space?](#modular-forms) · [How is a product turned into a sum?](#partitions-q)

<a id="binary-forms"></a>

### Which numbers does a binary quadratic form represent?

1. **What are the first cases?** 3 atoms.
   - *Needs, traced:* [What does the $p$-th power do to a Gaussian integer?](rings.md#gaussian) · [Which primes stay prime?](rings.md#gaussian) · [Which remainders are squares?](#reciprocity) · [When is a prime a sum of two squares?](#sums-squares)
2. **How do forms and ideals correspond?** 5 atoms.
   - *Needs, traced:* [How do primes split in a larger ring?](rings.md#dedekind) · [What does a prime split into if there is no number to divide it?](#whole-numbers)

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
   - *Needs, traced:* [Do the subgroups find every field in between?](fields.md#galois) · [What is an integral element?](rings.md#integral)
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
   - *Needs, traced:* [What does a closed interval give?](analysis.md#continuity) · [Can a function hide from all waves?](analysis.md#fourier-series) · [Do they come near every place?](#spread)
3. **How even can points be?** *(tangent)* 3 atoms.

## The primes

How many, how far apart, and in which classes.

<a id="primes-first"></a>

### How are the primes spread among the numbers?

Every number is built from primes, and one knows how many numbers there are. This limits the primes from below and from above, without looking for a single one. They never end, and their reciprocals pass every bound, but their share of the numbers goes to $0$. Up to $x$ there are about as many as $\frac x{\ln x}$ says, up to a constant factor. Between a number and its double there is always one, and still there are gaps as long as one likes. In which classes they lie, Euclid's idea decides only in part.

*What belongs here.* A reading belongs if it says how many primes there are, where they lie or which remainders they leave, and if its proofs are finite counts and simple estimates. The zeta function and the prime number theorem, characters, averages of arithmetic functions and sieves have inquiries of their own.

1. **Why do they never end, and does one find them all?** 4 atoms.
   - *Answer:* A number and the next one have no common divisor except $1$. So the number after a product of primes has a prime divisor that is new. This never stops, but it need not find all primes. If one begins with $2$ and always takes the largest new prime, $5$ never comes. A second way looks for no prime at all: with $k$ primes one can build at most $2^k\sqrt N$ of the numbers up to $N$.
   - *Opening:* Begin with $2$. Multiply all primes that you have, add $1$, and put the largest prime divisor of the result on the list. This gives $2, 3, 7, 43, 139, 50207, \ldots$, and it goes on forever. When does $5$ come?
   - *Afterwards the reader can* make a new prime from any finite list of primes, and say how large it is at most
   - *Afterwards the reader can* prove that there are infinitely many primes from any infinite sequence of numbers greater than $1$ of which no two have a common factor
   - *Afterwards the reader can* explain why a recipe that gives infinitely many primes can leave some out
   - *Afterwards the reader can* bound the number of primes from below by counting numbers
   - *Needs* [Why can a number not be factored in two ways?](#division): Every number from two on is a product of primes, in one way only.
   - *Leads to* [Are the primes many or few?](#primes-first): Infinitely many can still be few. How does one compare?
   - *Leads to* [Do the primes that end in 7 ever stop?](#primes-first): Does the number after a product also find a prime with a given last digit?
   - *Leads to* [Which primes touch a given set of primes?](rings.md#spectrum): Fürstenberg's proof gives the integers a topology in which the progressions are open. There a set of prime ideals is described by divisibility, in the integers the primes that divide a given number. The two topologies are only alike.
   - *For the writer:* The wrong turn is "the product of the first primes plus one is prime". It is right five times, and $30031=59\cdot509$. The proof needs only a prime divisor. Then ask the question of the opening, and let the reader try to reach $5$. In the proof say why the largest prime divisor matters: if $5$ is the largest, and $2$ and $3$ are excluded, the number is a power of $5$. If one keeps the smallest divisor instead, the sequence is $2,3,7,43,13,53,5$. Whether that one contains every prime is an open question (Mullin asked it in 1963; open when this was written in December 2026). The proof with $n(n+1)$ is a margin note, the order of $2$ returns on the page about classes, and Fürstenberg's proof is a link for readers who know open sets. At $1806\cdot139+1=251035=5\cdot50207$ the prime $5$ appears and is passed over, because $50207$ is larger. With another beginning it can come: $19+1=2^2\cdot5$. The picture belongs to the count: a table of the numbers up to $36$, with the squares $1,4,9,\ldots$ as columns and the products of different primes as rows. With $k$ primes there are at most $2^k$ rows. Problem: x.nt.spread.split.
2. **Do the primes that end in 7 ever stop?** 5 atoms.
   - *Answer:* They do not, and neither does any other class that is coprime to its modulus. This is Dirichlet's theorem, and the page quotes it. Euclid's idea proves less. The page shows that it finds infinitely many primes outside each proper subgroup of the units, and with a polynomial also in the class of $1$. The method with subgroups cannot separate the last digits $3$ and $7$, because each of them generates the whole group.
   - *Opening:* Below a million $19617$, $19665$, $19621$ and $19593$ primes end in $1$, $3$, $7$ and $9$. Try to prove with Euclid that those with a $3$ never stop. Take $13$ and form $10\cdot13+3=133$. It ends in $3$. But $133=7\cdot19$, and no prime divisor ends in $3$. What can one save?
   - *Afterwards the reader can* prove that infinitely many primes are $3$ modulo $4$ or $5$ modulo $6$, and say why this does not work for $3$ modulo $10$
   - *Afterwards the reader can* find out for a given modulus what Euclid's idea gives
   - *Afterwards the reader can* find infinitely many primes that are $1$ modulo a prime $q$, as divisors of values of a polynomial
   - *Needs* [What can one still do when only remainders are kept?](#division): Two remainders for coprime moduli can be prescribed.
   - *Needs* [When does a power return to 1?](#division): The classes that have an inverse, and when a power returns to $1$.
   - *Needs* [How does one recognise a subgroup?](groups.md#subgroups): A subgroup of the group of units is closed under multiplication.
   - *Needs* [Why do they never end, and does one find them all?](#primes-first): There are infinitely many primes, and no two Fermat numbers have a common factor.
   - *Needs* [Do its values determine a polynomial?](rings.md#polynomial-choices): A polynomial that is not constant takes each value only finitely often.
   - *Needs* [Why does the order of an element divide the order of a finite group?](groups.md#order-of-element): The order of $2$ modulo $p$ divides every exponent $k$ with $2^k\equiv1$, and so it divides $p-1$. Only the second closing problem uses it.
   - *Helped by* [Why are the units modulo a prime cyclic?](groups.md#cyclic): There the units modulo a prime are the powers of one class. Modulo $10$ this is true too, with $3$, and the page writes it out.
   - *Leads to* [Why do two primes give each other the same answer, or opposite ones?](#reciprocity): The prime divisors of $5x^2-1$, except $2$, end in $1$ or $9$. The reason is a law on squares, and it gives infinitely many primes that end in $9$.
   - *Leads to* [What is a character for?](#progressions): A map from the units to the complex numbers different from $0$ that turns products into products and is not always $1$ sees one proper subgroup, its kernel. Dirichlet's theorem uses all of these maps together and separates $3$ from $7$.
   - *Leads to* [What is the Frobenius element of a prime?](#frobenius): If a root of unity of order $m$ generates the field and $p$ does not divide $m$, then the class of $p$ modulo $m$ is a symmetry of the field. Dirichlet's theorem is a case of the theorem of Chebotarev, which is quoted there.
   - *For the writer:* The opening is the wrong turn. Begin with one sentence: back to Euclid's proof, with one condition more. Do modulo $4$ first, where the copy works, then let it break for $3$ modulo $10$ and ask what had helped. It was not the number $3$ but a set that is closed under multiplication, $\{1\}$ modulo $4$ and $\{1,9\}$ modulo $10$. The proof that teaches most is the one of nt.spread.outside, five lines long. Part (b) of the statement is its best form: the classes with infinitely many primes generate the group. The word group is only used for the units modulo $m$, and a subgroup is a set of units that contains $1$ and is closed under multiplication. In a finite group this is enough. The picture is the circle $1,3,9,7$ with $1$ and $9$ shaded. Then the values of $1+x+x^2+x^3+x^4$ for $x=2,\ldots,6$, as a surprise. Dirichlet's theorem is quoted. That a proof in the manner of Euclid, in a sense that Murty made precise, exists only for the classes with $a^2\equiv1$ is quoted too, without the definition (M. R. Murty, Primes in certain arithmetic progressions). Problems: x.nt.spread.eight, and x.nt.primes.fermat-divisors for primes that are $1$ modulo a power of $2$.
3. **Are the primes many or few?** 4 atoms.
   - *Answer:* Both, and one number shows it. The share of the numbers that avoid a set of primes is the product of the factors $1-\frac1p$, and it is $0$ exactly if the reciprocals of these primes pass every bound. Only the number $1$ avoids all primes, so the share for all primes is $0$. Hence their reciprocals pass every bound. And since a prime avoids all smaller primes, the primes themselves have share $0$.
   - *Opening:* Add $\frac12+\frac13+\frac15+\frac17+\frac1{11}+\cdots$. The sum passes $1$ at the prime $5$, it passes $2$ at $277$ and $3$ at $5195977$. It passes $4$ at a prime with $19$ digits. Does it ever pass $5$? One is inclined to say no.
   - *Afterwards the reader can* calculate the share of the numbers that avoid finitely many primes, and explain why each prime takes its share of what is left
   - *Afterwards the reader can* decide from the reciprocals whether a set of primes leaves a positive share
   - *Afterwards the reader can* compare two infinite sets of numbers by the sums of their reciprocals
   - *Afterwards the reader can* explain why share $0$ does not make the sum of the reciprocals finite, while a finite sum does give share $0$
   - *Needs* [When does a power return to 1?](#division): Euler's function counts the numbers up to $D$ that are coprime to $D$, and there is a formula for it.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): The harmonic series has no finite sum, and the reciprocals of the squares have one.
   - *Needs* [What is $e$?](analysis.md#series): The inequality $1+x\le e^x$.
   - *Needs* [Why do they never end, and does one find them all?](#primes-first): Every number is a square times a product of different primes. The closing problem needs it.
   - *Leads to* [How many primes are there up to $x$?](#primes-first): The share goes to $0$, but how fast?
   - *Leads to* [What does a variance promise?](probability.md#averages-settle): The same alternative for independent events, where the sum of the chances decides whether infinitely many of them happen. The two are only alike, because shares of infinitely many sets may not be added as chances may.
   - *Leads to* [What does the simplest sieve give?](#sieves): Brun proved that the reciprocals of the primes $p$ for which $p+2$ is a prime have a finite sum. By the theorem of this page a positive share of the numbers therefore has no such prime divisor.
   - *For the writer:* Two wrong turns, one after the other. "There are infinitely many, so the sum is infinite": the squares refute it. "The primes become rarer, so the sum is finite": they are not rare enough. Up to a million there are $1000$ squares and $78498$ primes. The way from the opening to the picture: $\frac1p$ is the share of the multiples of $p$. At $5$ these shares add up to $\frac{31}{30}$, more than everything, and still $\frac4{15}$ of the numbers are left, because the multiples overlap. So one has to multiply and not to add. The function $e^x$ for real $x$, the rule $e^{a+b}=e^ae^b$ and the logarithm are taken from school, here and on the later pages, and the page says so. Define share as the limit of the count up to $x$ divided by $x$. That this limit exists for an infinite set of primes is part of the theorem. The picture is a bar of length $1$: one half goes, then a third of what is left, then a fifth of what is left. After $13$ there remains $0.19$, and after all primes up to $1000$ there remains $0.08$. For the period write out $30$ and $\varphi(30)=30\cdot\frac12\cdot\frac23\cdot\frac45$, and say that among $D$ neighbours each remainder occurs once. On the page take the primes of $S$ in their order, so that the products fall and $\delta_S$ is their limit. The step from sum to product uses that a convex curve lies below its chord, here $4^{-t}$ between $0$ and $\frac12$. Draw it. The proof that teaches most is the one of nt.spread.avoiding, and then the divergence is two lines, nt.primes.reciprocals.proof-by-shares. Euler's own way stands behind a fold, and it answers the opening with a place: $5$ is passed before $2^{44052}$. Turn nt.primes.euler-product over for it, $\prod_{p\le N}(1-\frac1p)\le1/(1+\frac12+\cdots+\frac1N)$. The converse, that a bounded sum of reciprocals gives share $0$ for any set of numbers, is for the reader; it is in the witness of nt.spread.false-positive-share. The prime at which $4$ is passed is $1801241230056600523$, found by calculation (Bach, Klyve and Sorenson, 2009). It is quoted. The problem x.nt.spread.thin closes the page. Its part (b) quotes Brun's theorem, and part (c) is Erdős's proof that the sum diverges, found by the reader.
4. **What does a binomial coefficient know about primes?** 4 atoms.
   - *Answer:* Write $m$ and $n$ in base $p$ and add them. The number of carries is the exponent of $p$ in $\binom{m+n}m$. So no prime power in $\binom{2n}n$ is larger than $2n$, and a prime above $\sqrt{2n}$ divides it exactly if $\frac{2n}p$, rounded down, is odd.
   - *Opening:* There is a number whose size one knows and whose prime factors one can read off. $\binom{20}{10}=184756=2^2\cdot11\cdot13\cdot17\cdot19$. All primes between $10$ and $20$ are there. But where are $3$, $5$ and $7$? This is rare. The next numbers $n$ for which all three are missing in $\binom{2n}n$ are $756$, $757$ and $3160$.
   - *Afterwards the reader can* find the exponent of a prime in $n!$ and in a binomial coefficient from digits
   - *Afterwards the reader can* factor a large binomial coefficient without calculating it
   - *Afterwards the reader can* find the rows of Pascal's triangle in which $p$ divides no entry, and those in which it divides all but the first and the last
   - *Afterwards the reader can* bound every prime power that divides $\binom{2n}n$
   - *Needs* [Why can a number not be factored in two ways?](#division): The exponent of a prime, and how exponents add when one multiplies.
   - *Helped by* [What does it cost to count?](computation.md#little-machine): The odometer adds $1$ again and again, and its carries give Legendre's formula.
   - *Leads to* [How many primes are there up to $x$?](#primes-first): The number $\binom{2n}n$ is large, and all prime powers in it are small. So there must be many primes.
   - *Leads to* [Why is there a subgroup of the full power of $p$?](groups.md#sylow): A group with $p^am$ elements, $p\nmid m$, has $\binom{p^am}{p^a}$ subsets with $p^a$ elements. By Kummer's theorem $p$ does not divide this number, and a proof of Sylow's theorem begins there.
   - *Leads to* [Why does $p^2$ divide the numerator of $1+\frac12+\cdots+\frac1{p-1}$ for a prime $p\ge5$?](#remainders): Here one learns whether $p$ divides a binomial coefficient, there which remainder it leaves.
   - *For the writer:* The wrong turn is "$10!$ stands twice below the line, so the small primes cancel". Then $2$ would be missing too, and in $\binom{100}{50}$ the exponent of $3$ is $4$. Digits decide and not size: $10$ is $101$ in base $3$, $20$ in base $5$ and $13$ in base $7$, and doubling carries nowhere. In base $2$ it is $1010$, with two carries. The picture is a barcode, the primes from $11$ to $97$ with $\binom{100}{50}$: in from $51$, out from $34$ to $50$, in from $26$ to $33$, out for $23$, in again for $19,17,13,11$. Of nt.primes.central-binomial the page shows (b), (c) and (d), and (a) comes on the next page. For Sylow say why there is no carry: one adds $p^a$ and $p^a(m-1)$, and the last digit of $m-1$ is not $p-1$. Whether infinitely many $n$ have none of $3,5,7$ in $\binom{2n}n$ is a question of Graham, and no proof was known to the author of this design in December 2026. Problem: x.nt.spread.row.
5. **How many primes are there up to $x$?** 4 atoms.
   - *Answer:* For $x\ge2$ their number $\pi(x)$ lies between two constant multiples of $\frac x{\ln x}$. There must be many, because the least common multiple of $1,\ldots,n$ is at least $2^{n-2}$ and is built from prime powers that are at most $n$, one for each prime. There cannot be too many, because the product of all primes up to $n$ is at most $4^n$.
   - *Opening:* Which is the least number that all of $1,2,3,\ldots,100$ divide? Without knowing a single prime one can prove that it is at least $2^{98}$. Every prime contributes a power that is at most $100$. So there are at least $15$ primes up to $100$, and nobody has looked for one.
   - *Afterwards the reader can* prove a lower bound for the number of primes from the size of one number
   - *Afterwards the reader can* turn a bound for a product of primes into a bound for their number
   - *Afterwards the reader can* explain why a small positive fraction must have a large denominator, and use it
   - *Afterwards the reader can* say what the prime number theorem adds to the result of this page
   - *Needs* [What does a binomial coefficient know about primes?](#primes-first): The prime powers in $\binom{2n}n$ are at most $2n$.
   - *Needs* [Why are area and slope inverse to each other?](analysis.md#riemann-integral): The integral of a polynomial from $0$ to $1$. That a smaller function has no larger integral is used too.
   - *Needs* [What is $e$?](analysis.md#series): The inequality $1+x\le e^x$.
   - *Helped by* [Are the primes many or few?](#primes-first): That the share of the primes goes to $0$. Here one learns how fast.
   - *Leads to* [How far is it to the next prime?](#primes-first): How far is it to the next prime?
   - *Leads to* [If the count of the primes follows a rule, which one can it be?](#primes-first): Does the quotient of $\pi(x)$ and $\frac x{\ln x}$ settle down, and where?
   - *Leads to* [Why is $\zeta(3)$ irrational?](#irrational): There too a positive integral is very small, and the least common multiple of $1,\ldots,n$ clears its denominators. Here this shows that the multiple is large. There one needs that it is not too large, and concludes that a number is irrational.
   - *For the writer:* Two wrong turns are honest attempts from earlier pages. The count of the first page promises at least $10$ primes up to a million, and there are $78498$. And "take away the multiples of all primes up to $\sqrt x$, then the share is $\prod(1-\frac1p)$": the guess is good, but the proof breaks. The only bound for the error that the last page gives is the product of these primes, which is much larger than $x$. Up to a million the guess is $80965$, and $78331$ numbers avoid the primes up to $1000$. In the long run it is too large by a fixed factor, which is quoted. The integral is the proof that teaches most. For $k=3$ it is $\frac1{140}$, and $420\cdot\frac1{140}=3$. Write the upper bound with $\binom{2m+1}m$ in full, with $m=5$ first: $\binom{11}5=462$ is divisible by $7$ and $11$. The function $\psi$ is not needed, and part (a) of nt.elementary-primes.chebyshev is only the word for $\ln L_n$. The integral is the binomial coefficient in another dress: it is equal to $1/\bigl((2k+1)\binom{2k}k\bigr)$, so the bound says $(2k+1)\binom{2k}k\ge4^k$. Say this in one line in place of a second way, and fold the constants of nt.functions.chebyshev-order. The constants are poor: for $x=100$ the bounds are $3.6$ and $108.6$, and the truth is $25$. Say that the order is the point. The picture is a staircase, $\ln\operatorname{lcm}(1,\ldots,n)$, that rises by $\ln p$ at each power of $p$ and seems to follow the line of slope $1$. That it does is the prime number theorem, which is not proved here. A drill: for which $n\ge2$ does the staircase not rise? Problem: x.nt.spread.blocks, which joins this page to the one on reciprocals.
6. **How far is it to the next prime?** 4 atoms.
   - *Answer:* Never farther than the number itself, since between $n$ and $2n$ there is a prime. But no fixed distance is enough. After the product of the primes up to $k$ there are $k-1$ numbers in a row that are not prime, beginning with the second number after the product, for every $k\ge2$.
   - *Opening:* Write the numbers from $1$ to $10$ in five pairs such that both numbers of each pair add up to a prime. All sums can be $11$. For the numbers from $1$ to $8$ one sum is not enough, because $9$ is not a prime. For $1$ to $1000$ it is possible too, and in every such case. What does one have to know about primes to be sure?
   - *Afterwards the reader can* write down as many consecutive composite numbers as wanted
   - *Afterwards the reader can* prove that there is a prime between $n$ and $2n$, and say what each of the two bounds is used for
   - *Afterwards the reader can* use one prime in an interval to prove that $n!$ is no square and $1+\frac12+\cdots+\frac1n$ no integer, for $n\ge2$
   - *Needs* [What does a binomial coefficient know about primes?](#primes-first): Which primes divide $\binom{2n}n$, and that for $n\ge3$ none with $\frac23n<p\le n$ does.
   - *Needs* [How many primes are there up to $x$?](#primes-first): The product of the primes up to $n$ is at most $4^n$, and $\binom{2n}n$ is at least $\frac{4^n}{2n}$.
   - *Leads to* [What prevents a matching?](combinatorics.md#matching-c): Join two numbers if their sum is a prime. Then odd numbers are joined only to even ones, except that $1$ can stand beside $1$, and the pairs are a matching that uses every number. Here it is built by hand, and there one asks in general when it exists.
   - *Leads to* [Can one walk to infinity on the Gaussian primes with steps of bounded length?](rings.md#gaussian): On the line a walker with steps of bounded length does not get far, because of the gaps. In the plane one can walk around a gap.
   - *Leads to* [Do the primes that end in 7 ever stop?](#primes-first): How the primes are shared among the last digits.
   - *For the writer:* The wrong turn: "near $x$ about one number in $\ln x$ is a prime, so the next one is about $\ln x$ away". A mean gives no bound for the largest value. After $1327$, where $\ln x$ is about $7$, the next prime is $1361$. And the bounds of the last page, with the constants $\frac16$ and $5$, do not even exclude that $n$ and $2n$ have the same number of primes. So one goes back to the number $\binom{2n}n$. The proof that teaches most is Bertrand's: take away the first stripe of the barcode, the second is empty anyway, and what is left cannot build so large a number. Fold the estimate of $\log_2y$, the fourth step. The gaps come first, with $30030$: from $30032$ to $30043$ none is prime. The picture is ten numbers as five arcs over the point $5\frac12$. The first prime is used for the large numbers, and what remains is the same problem for fewer numbers: $1009$ pairs $9,\ldots,1000$, then $11$ pairs $3,\ldots,8$, then $3$ pairs $1,2$. For the harmonic sum multiply by $\frac{n!}p$, where $p$ is a prime with $p\le n<2p$; the atom says the same with the absolute value of $p$. In the statement on matchings leave out the pair $1+1$, since the numbers are different. That infinitely many gaps are below one fixed bound was proved by Zhang in 2013, and whether a prime lies between any two neighbouring squares is not known. Both are quoted in one line. Problems: x.nt.primes.factorial-square and x.nt.spread.distinct.
7. **If the count of the primes follows a rule, which one can it be?** *(tangent)* 2 atoms.
   - *Answer:* If the quotient of $\pi(x)$ and $\frac x{\ln x}$ has a limit, then the limit is $1$. One can calculate $\ln n!$ in two ways, from the numbers and from the primes. This fixes a sum over the primes up to a bounded error, and every other factor would make this sum grow at a different rate.
   - *Opening:* The quotient of $\pi(x)$ and $\frac x{\ln x}$ is $1.161$ for a thousand, $1.084$ for a million, $1.054$ for $10^9$ and $1.039$ for $10^{12}$. Does it go to $1$, or does it stop at $1.03$? No table can tell. A calculation with factorials excludes $1.03$ and every other value except $1$, long before anyone could prove that there is a limit.
   - *Afterwards the reader can* derive Mertens' first theorem from a factorial
   - *Afterwards the reader can* exclude a limit by means of a sum with weights
   - *Afterwards the reader can* say precisely what is still missing for the prime number theorem
   - *Needs* [What does a binomial coefficient know about primes?](#primes-first): The exponent of a prime in a factorial.
   - *Needs* [How many primes are there up to $x$?](#primes-first): The product of the primes up to $n$ is at most $4^n$.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): The reciprocals of the squares have a finite sum.
   - *Needs* [Which areas can be calculated?](analysis.md#riemann-integral): The harmonic sum lies between $\ln n$ and $1+\ln n$.
   - *Needs* [What is $e$?](analysis.md#series): The inequality $1+x\le e^x$.
   - *Leads to* [How does analysis return to counting?](#pnt): What is missing is a step from an average back to the thing itself. There it is taken with complex numbers.
   - *Leads to* [How far can a divergent series be summed?](analysis.md#series): A sequence can have a mean without having a limit, and conditions are known under which it has both. The prime number theorem needs such a condition too, but another one.
   - *For the writer:* The wrong turn is "so the prime number theorem is proved". The quotient could go up and down forever, and the sum with weights does not notice it. The function $x(1+\frac1{10}\sin\ln x)$ does this, and the problem x.nt.spread.waves, which closes the page, is about it. The proof that teaches most is Mertens': about $\frac np$ of the numbers up to $n$ are multiples of $p$, and this gives $\frac np\ln p$ in $\ln n!$. The higher powers of $p$ add more, for $p=2$ as much again, but for all primes together at most $2n$. After division by $n$ this is a bounded error. The page works with $\vartheta(x)$, the sum of $\ln p$, and defines it. The other functions of the definition nt.elementary-primes.mangoldt are not needed. The picture is the barcode measured: the stripes have together the length $2n(1-\frac12+\frac13-\cdots)=2n\ln2$, and $\ln\binom{2n}n$ is about $2n\ln2$. So near $t$ one number in $\ln t$ should be prime. This is an omen and not a proof, and the page says so.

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
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation) · [What are the three theorems?](analysis.md#limit-integral) · [What does the zeta function know?](#pnt) · [How many primes are there up to $x$?](#primes-first)
3. **Can it be done without complex numbers?** *(tangent)* 3 atoms.
   - *Needs, traced:* [How large is a typical value?](#arithmetic-functions) · [What does Möbius undo?](#arithmetic-functions) · [How many primes are there up to $x$?](#primes-first)
4. **What does the best known remainder say?** *(tangent)* 4 atoms.
   - *Needs, traced:* [How large is a typical value?](#arithmetic-functions) · [How much of such a function decides all of it?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [When does a round trip cost nothing?](analysis.md#holomorphic) · [Where can such a function be largest?](analysis.md#holomorphic) · [Can it be done without complex numbers?](#pnt) · [What does the zeta function know?](#pnt) · [What happens near a hole?](analysis.md#residues) · [How many zeros can a bounded function have?](analysis.md#zeros)

<a id="progressions"></a>

### How are the primes shared among the classes?

1. **What is a character for?** 3 atoms.
   - *Needs, traced:* [How many characters has a finite abelian group?](groups.md#duality-ab) · [How much of such a function decides all of it?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What does the zeta function know?](#pnt)
2. **Why is there no zero at one?** 3 atoms.
   - *Needs, traced:* [How does one measure the angle along a path?](topology.md#loops-first) · [If the count of the primes follows a rule, which one can it be?](#primes-first) · [What is a character for?](#progressions)

<a id="sieves"></a>

### How much can one count by striking out?

1. **What does the simplest sieve give?** 4 atoms.
   - *Needs, traced:* [What does Möbius undo?](#arithmetic-functions) · [How many primes are there up to $x$?](#primes-first) · [Why is there no zero at one?](#progressions)
2. **How is a better sieve chosen?** 3 atoms.
   - *Needs, traced:* [How is a product of sums bounded?](analysis.md#inequalities-ana) · [What do many moduli say at once?](#sieves)
3. **What do many moduli say at once?** 4 atoms.
   - *Needs, traced:* [Can a function hide from all waves?](analysis.md#fourier-series) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [Why is there no zero at one?](#progressions)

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
   - *Needs, traced:* [Which properties of a ring let ideals factor where numbers do not?](#ideals) · [What is an integral element?](rings.md#integral) · [What does volume force?](geometry.md#lattice-points)
2. **What becomes of a prime number?** 4 atoms.
   - *Needs, traced:* [What are the integers of a field?](#ideals)
3. **How many classes of ideals are there?** 5 atoms.
   - *Needs, traced:* [What becomes of a prime number?](#ideals) · [What are the integers of a field?](#ideals) · [What does volume force?](geometry.md#lattice-points)
4. **How many units?** 3 atoms.
   - *Needs, traced:* [How can every number be given a name in whole numbers?](#approximations) · [When does it repeat?](#continued) · [What are the integers of a field?](#ideals) · [What does volume force?](geometry.md#lattice-points)
5. **Which properties of a ring let ideals factor where numbers do not?** *(bridge)* 5 atoms.
   - *Needs, traced:* [Which rings have this property?](rings.md#dedekind)
   - Joins: [When is there only one way to factor, and what is missing when there are several?](rings.md#unique-factorisation) · [When is every ideal a product of primes?](rings.md#dedekind) · [Which numbers are whole in a larger field?](#whole-numbers)
   - *For the writer:* The same theorem twice: for quadratic fields by the norm of an ideal, and for every Dedekind domain. The page asks which of the three conditions the norm hides. The class group is what is lost on the way back to numbers.

<a id="cyclotomic"></a>

### What do the roots of unity teach?

1. **What are the integers of a cyclotomic field?** 5 atoms.
   - *Needs, traced:* [Which fields are made of roots of unity?](fields.md#kummer) · [How does one know that no whole number is missing?](#whole-numbers)
2. **How did Kummer attack Fermat?** 2 atoms.
   - *Needs, traced:* [What are the integers of a cyclotomic field?](#cyclotomic) · [Which rings have this property?](rings.md#dedekind) · [Why is a sum of two positive cubes never a cube?](#diophantine)

<a id="frobenius"></a>

### How often does a prime split completely?

1. **What is the Frobenius element of a prime?** 4 atoms.
   - *Needs, traced:* [What does the group of an equation know about its factors modulo a prime?](#frobenius) · [Which primes stay prime?](rings.md#gaussian) · [Which fields are made of roots of unity?](fields.md#kummer) · [Why is there no zero at one?](#progressions)
2. **How is a field known from its primes?** 3 atoms.
   - *Needs, traced:* [What does the group of an equation know about its factors modulo a prime?](#frobenius) · [How many classes of ideals are there?](#ideals) · [Which primes lie over a given one?](rings.md#integral) · [What does volume force?](geometry.md#lattice-points) · [How does one know that no whole number is missing?](#whole-numbers) · [What does a prime split into if there is no number to divide it?](#whole-numbers) · [How many ideals have a given norm?](#zeta-fields)
3. **How often does each symmetry occur as a Frobenius element?** 0 atoms.
   - *Missing, proof:* Chebotarev's density theorem for every Galois extension, by reduction to cyclic and cyclotomic ones. nt.frobenius.density states it without proof; the cyclotomic case is proved.
4. **What does the group of an equation know about its factors modulo a prime?** *(bridge)* 5 atoms.
   - *Needs, traced:* [Which primes stay prime?](rings.md#gaussian)
   - Joins: [What does the group of an equation do to its roots?](fields.md#group-of-equation) · [How do the fields in between match the subgroups?](fields.md#galois) · [Which numbers are whole in a larger field?](#whole-numbers)
   - *For the writer:* A bridge between fields and numbers. Begin with the cubic polynomial whose four kinds of factorisation close the inquiry on whole numbers: three of them are the three cycle types of the symmetric group on three roots, and the fourth occurs for the one ramified prime.

<a id="zeta-fields"></a>

### What does the zeta function of a field count?

1. **How many ideals have a given norm?** 4 atoms.
   - *Needs, traced:* [Which rings have this property?](rings.md#dedekind) · [What does a circle know about its inside?](analysis.md#holomorphic) · [How many units?](#ideals) · [Which primes lie over a given one?](rings.md#integral) · [What are the three theorems?](analysis.md#limit-integral) · [What does a determinant do to volume?](analysis.md#measure) · [How does one know that no whole number is missing?](#whole-numbers)
2. **What does it give for quadratic and cyclotomic fields?** 6 atoms.
   - *Needs, traced:* [What are the integers of a cyclotomic field?](#cyclotomic) · [How do primes split in a larger ring?](rings.md#dedekind) · [What is a character for?](#progressions) · [How many ideals have a given norm?](#zeta-fields)

<a id="adeles"></a>

### What is gained by looking at all places at once?

1. **What is an adele?** 5 atoms.
   - *Needs, traced:* [Which rings have this property?](rings.md#dedekind) · [How does one know that no whole number is missing?](#whole-numbers)
2. **Why do finiteness theorems become compactness?** 3 atoms.
   - *Needs, traced:* [What is an adele?](#adeles) · [What does it cost that every product of compact spaces is compact?](topology.md#compact) · [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What does volume force?](geometry.md#lattice-points) · [What do many coprime ideals give?](rings.md#split-ring) · [How does one know that no whole number is missing?](#whole-numbers)
3. **What are the characters of the adeles?** *(tangent)* 5 atoms.

<a id="padic-analysis"></a>

### What is analysis when large powers of $p$ are small?

1. **What does it take for a series of $p$-adic numbers to converge?** 5 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations)
2. **Where are the zeros?** 3 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations) · [Can countably many thin sets fill the plane?](topology.md#baire) · [Which primes lie over a given one?](rings.md#integral) · [What are the modules over a principal ideal domain?](rings.md#pid-modules) · [What do many coprime ideals give?](rings.md#split-ring)
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations) · [What exists because most things are like it?](topology.md#baire) · [Which primes lie over a given one?](rings.md#integral) · [Does a subspace still have a basis?](rings.md#pid-modules) · [What do many coprime ideals give?](rings.md#split-ring)
3. **What do Bernoulli numbers know?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations) · [Why are the units modulo a prime cyclic?](groups.md#cyclic)

<a id="local-global"></a>

### Can the abelian extensions of a local field be listed from within?

1. **What are all local fields?** 7 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [When is the power of a sum the sum of the powers?](rings.md#first-rings)
2. **Which extensions are tame?** 8 atoms.
   - *Needs, traced:* [What are all local fields?](#local-global) · [How often can a root of an irreducible polynomial be repeated?](fields.md#separable) · [When are there as many symmetries as the degree?](fields.md#symmetric-extension)
3. **What does a formal group generate?** 6 atoms.
   - *Needs, traced:* [What are all local fields?](#local-global) · [Which extensions are tame?](#local-global)

## Curves and forms

Cubic curves and functions with many symmetries.

<a id="elliptic-curves"></a>

### How many rational points does a curve have?

1. **What is the group of a cubic?** 4 atoms.
   - *Needs, traced:* [Which right triangles have integer sides?](#diophantine)
2. **What are the points of finite order?** 3 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [Which primes stay prime?](rings.md#gaussian)
3. **Why do finitely many points generate all?** 5 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [What are the points of finite order?](#elliptic-curves) · [How does a matrix describe an abelian group?](groups.md#fg-abelian)
4. **How many points are there modulo a prime?** 2 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [Why is there one field for every prime power?](fields.md#finite-fields) · [Can fractions help to factor an integer polynomial?](rings.md#polynomials)

<a id="modular-forms"></a>

### What do the coefficients of a modular form count?

1. **What are all modular forms?** 5 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation)
2. **Which identities follow from a small space?** 4 atoms.
   - *Needs, traced:* [What do functions with given zeros and poles look like?](analysis.md#continuation) · [Why has the zeta function a symmetry?](analysis.md#continuation) · [Where can such a function be largest?](analysis.md#holomorphic) · [What are all modular forms?](#modular-forms) · [How is a product turned into a sum?](#partitions-q)
3. **What do lattices have to do with it?** 3 atoms.
   - *Needs, traced:* [What does double periodicity force?](analysis.md#elliptic-functions) · [Can a function hide from all waves?](analysis.md#fourier-series) · [How much of such a function decides all of it?](analysis.md#holomorphic) · [What are all modular forms?](#modular-forms)
4. **Which forms have multiplicative coefficients?** 3 atoms.
   - *Needs, traced:* [What do angles determine?](geometry.md#hyperbolic) · [What are all modular forms?](#modular-forms) · [Which identities follow from a small space?](#modular-forms) · [What does the zeta function know?](#pnt) · [What do commuting operators share?](linear.md#several)

<a id="partitions-q"></a>

### What does a product over all powers know?

1. **How is a product turned into a sum?** 6 atoms.
2. **How fast do partitions grow and which are divisible?** 3 atoms.
   - *Needs, traced:* [How is a product turned into a sum?](#partitions-q)
