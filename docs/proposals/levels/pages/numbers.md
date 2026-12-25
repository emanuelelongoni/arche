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
   - *Leads to* [What are the subgroups of the integers?](groups.md#cyclic): The numbers reached form a subgroup, and the same division shows that there are no other subgroups of the integers.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): Solutions form a torsor there too. In both places a group of shifts carries any solution to any other, and the same theorem on torsors applies.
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
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): Multiplication by $c$ sends equally many classes to every class that it reaches. That is the reason for the number of solutions.
   - *Leads to* [When does a power return to 1?](#division): The right modulus for exponents.
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): The same theorem for ideals of any ring, which contains this one.
   - *Leads to* [When do blocks multiply?](groups.md#quotient-group): Classes can be multiplied here because of one line of algebra. For groups one asks which classes allow it.
   - *Leads to* [What do powers do modulo $n$?](#remainders): Equations of higher degree, looked at modulo $n$.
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
   - *Leads to* [Which numbers are squares?](#reciprocity): For an odd prime $p$ the power halfway to $p - 1$ is 1 or $-1$, if $p$ does not divide the base. This tells squares from nonsquares.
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
   - *Leads to* [What is an integral element?](rings.md#integral): The same condition for any commutative ring in place of the integers. Finitely generated modules replace the common denominator.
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
   - *Helped by* [Why are all volumes multiples of one?](linear.md#determinant): The determinant and why it turns products into products.
   - *Leads to* [How does one know that no whole number is missing?](#whole-numbers): The traces of all products form a matrix, and its determinant measures a basis.
   - *Leads to* [How many units?](#ideals): Which whole numbers have the norm 1 or $-1$? For real quadratic fields this leads to Pell's equation, or to the same equation with 4 in place of 1.
   - *Leads to* [What does an eigenvalue depend on?](linear.md#invariant): The images of a number are the eigenvalues of its matrix. There trace and determinant are read from eigenvalues for any operator.
   - *Leads to* [Which triples are Pythagorean?](#diophantine): The numbers of norm 1 in the field of $i$ are the points with rational coordinates on the circle.
   - *For the writer:* The picture is the multiplication by $1+\sqrt2$ on the grid of the points $x+y\sqrt2$: the unit square becomes a parallelogram of the same area, turned over. For $2+\sqrt2$ the area is 2. The opening is $\mathbb Q(\sqrt[3]2)$; write the matrix out once. Put the matrix of nt.whole.eg-cubic-norm directly after the definition, the three images of $\sqrt[3]2$ before the theorem on homomorphisms, and the units last. The words determinant and trace are recalled in the margin: the determinant of a product is the product, a change of basis changes neither, and the characteristic polynomial is $\det(X-M)$. The statement on images speaks of homomorphisms of rings from a field to $\mathbb C$. Say that these are the ways to see the field inside the complex numbers, and show the three for $\sqrt[3]2$ first.
3. **How does one know that no whole number is missing?** **Exists:** `dev.nt.whole.discriminant.have-we-found-all`. 4 atoms.
   - *Answer:* By the discriminant, the determinant of the traces of all products of a basis. For a basis of whole numbers it is an ordinary integer and not 0. If the basis misses whole numbers, its discriminant is that of the field times the square of an index. So a discriminant without square factors proves that nothing is missing. The same number shows that a finite basis for all whole numbers exists: take one whose discriminant is as near to 0 as possible.
   - *Opening:* Let $\theta^3=\theta+1$. Clearly $a+b\theta+c\theta^2$ is whole for integers $a,b,c$. Are there others in this field, as there were for $\sqrt5$? There are infinitely many fractions to try. The number $-23$ settles the question, because no square of a prime divides it.
   - *Afterwards the reader can* calculate the discriminant of a basis, from traces and from a polynomial
   - *Afterwards the reader can* explain why it changes by the square of a determinant
   - *Afterwards the reader can* prove that a given list is an integral basis, or list the primes that can stand in a missing denominator
   - *Afterwards the reader can* carry out the search for missing numbers when only a few denominators are possible
   - *Needs* [What do ordinary integers know about a larger number?](#whole-numbers): The trace, the images in the complex numbers, and that the trace and the norm of a whole number are integers.
   - *Helped by* [Which matrices are equivalent over the integers?](rings.md#pid-modules): The index of a subgroup of a grid is the absolute value of a determinant.
   - *Leads to* [What becomes of a prime number when i is admitted?](#whole-numbers): The primes that divide the discriminant are the exceptional ones.
   - *Leads to* [What are the integers of a field?](#ideals): The whole numbers as a lattice in a real space, whose volume is given by the discriminant.
   - *Leads to* [What is the Frobenius element of a prime?](#frobenius): One must know that a prime does not divide the index before one may read its splitting off a polynomial.
   - *Leads to* [How is a form made diagonal?](linear.md#quadratic): The trace of a product is a symmetric bilinear form, and the discriminant is its determinant. There such forms are studied over a field, where only its class modulo squares matters.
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
   - *Leads to* [Which primes stay prime?](rings.md#gaussian): The proof with residue rings, and the other quadratic rings that allow division.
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
   - *Needs* [How does one adjoin a root?](rings.md#kill): The residue ring of the whole numbers modulo $p$ is a quotient of a ring of polynomials.
   - *Helped by* [Which pairs of remainders occur?](rings.md#split-ring): Different factors modulo $p$ give a product of rings.
   - *Leads to* [What becomes of a prime number?](#ideals): The ideals over a prime for all quadratic fields, and why ideals factor in one way only.
   - *Leads to* [How many classes of ideals are there?](#ideals): How far are the ideals from being generated by one number?
   - *Leads to* [Which numbers are squares?](#reciprocity): For a quadratic field the question is whether a given number is a square modulo $p$. Must one ask for each $p$ again?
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
   - *Helped by* [Why are all volumes multiples of one?](linear.md#determinant): The determinant of a product of matrices, for matrices with two rows.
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
   - *Leads to* [What is a $p$-adic number?](#hasse): The field of $p$-adic numbers, and all ways to measure the size of a fraction.
   - *Leads to* [When does an approximate root become a root?](#hasse): The digit by digit solution, as a theorem on every polynomial.
   - *Leads to* [What is a completion?](rings.md#completion): The same construction for a ring and an ideal in place of the integers and $p$. Power series are the case of a variable.
   - *Leads to* [What is left of distance when only the open sets are kept?](topology.md#opens): Two $p$-adic integers are close if many of their last digits agree. A set given by the last $n$ digits is open there, and so is its complement.
   - *Leads to* [What inside a ring shows that it is a product?](rings.md#split-ring): A number equal to its square takes a ring apart into two factors. In base ten the factors are the 2-adic and the 5-adic integers.
   - *For the writer:* Calculate first, in base ten, as in school. The definition by remainders comes after the reader has seen why a rule for the last $n$ digits is enough: the last $n$ digits of a sum and of a product depend only on the last $n$ digits. The picture is the tree with $p$ branches at each point, whose endless paths are the $p$-adic integers; two numbers are close if their paths part late. For $x=p^vu$ with a unit $u$ the size $p^{-v}$ measures this, and it is defined in this way before any field is mentioned. Of the example on one third show the search for the digits, and check it by $3x=1$; the series is a look back once convergence is explained. The square root of 2 is found by hand, and the theorem on simple roots is named at the end, without its proof, as the general rule. The field $\mathbb Q_p$ comes last. Its definition by Cauchy sequences is told as a second way to the same numbers: the reader first sees that the last digits of $3,10,108,\ldots$ settle down, which is what a Cauchy sequence is for this size. The theorem on remainders then shows that the elements of size at most 1 are the systems of this page. Its part on compactness is not needed. The older definition ring.residues.tower gives the same systems for a prime base, with classes in place of remainders. Of nt.padic.ultrametric the page needs parts (a) and (b), for the tree, and of nt.padic.absolute-value only the second paragraph. Problems: x.nt.division.endings, x.nt.digits.left-and-right.

## Remainders

What can be decided by finitely many cases.

<a id="remainders"></a>

### What do remainders know about an equation?

1. **What do powers do modulo $n$?** 5 atoms.
   - *Needs, traced:* [How does one check a factorisation in many variables without multiplying out?](rings.md#polynomials)
2. **How many solutions must there be?** 4 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What does equal dimension buy?](linear.md#dimension) · [Why is there one field for every prime power?](fields.md#finite-fields) · [What are Gauss and Jacobi sums?](#gauss-sums) · [Which primes stay prime?](rings.md#gaussian) · [What do powers do modulo $n$?](#remainders)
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
   - *Needs, traced:* [What does the $p$-th power do to a Gaussian integer?](rings.md#gaussian) · [Which primes stay prime?](rings.md#gaussian) · [When does an approximate root become a root?](#hasse) · [How does one see the law of quadratic reciprocity?](#reciprocity)
5. **Where does the principle fail?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What can one still do when only remainders are kept?](#division) · [What is a $p$-adic number?](#hasse) · [When does an approximate root become a root?](#hasse) · [Which numbers are squares?](#reciprocity) · [What does an extension look like from inside itself?](fields.md#symmetric-extension)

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
   - *Needs, traced:* [What does the $p$-th power do to a Gaussian integer?](rings.md#gaussian) · [Which primes stay prime?](rings.md#gaussian) · [Which numbers are squares?](#reciprocity) · [When is a prime a sum of two squares?](#sums-squares)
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

Every number is built from primes, and one knows how many numbers there are. This limits the primes from below and from above, without looking for a single one. They never end, and their reciprocals pass every bound, but their share of the numbers goes to $0$. Up to $x$ there are about as many as $\frac x{\ln x}$ says, up to a constant factor. Between a number and its double there is always one, and still there are gaps of every length. In which classes they lie, Euclid's idea decides only in part.

*What belongs here.* A reading belongs if it says how many primes there are, where they lie or which remainders they leave, and if its proofs are finite counts and simple estimates. The zeta function and the prime number theorem, characters, averages of arithmetic functions and sieves have inquiries of their own.

1. **Why do they never end, and does one find them all?** 4 atoms.
   - *Answer:* A number and the next one have no common divisor except $1$. So the number after a product of primes has a prime divisor that is new. This never stops, but it need not find all primes. If one always takes the largest new prime, $5$ never comes. A second way looks for no prime at all: with $k$ primes one can build at most $2^k\sqrt N$ of the numbers up to $N$.
   - *Opening:* Begin with $2$. Multiply all primes that you have, add $1$, and keep the largest prime divisor. This gives $2, 3, 7, 43, 139, 50207, \ldots$, and it goes on forever. When does $5$ come?
   - *Afterwards the reader can* make a new prime from any finite list of primes, and say how large it is at most
   - *Afterwards the reader can* prove that there are infinitely many primes from any infinite sequence of numbers greater than $1$ without common factors
   - *Afterwards the reader can* explain why a recipe that gives infinitely many primes can leave some out
   - *Afterwards the reader can* bound the number of primes from below by counting numbers
   - *Needs* [Why can a number not be factored in two ways?](#division): Every number from two on is a product of primes, in one way only.
   - *Leads to* [Are the primes many or few?](#primes-first): Infinitely many can still be few. How does one compare?
   - *Leads to* [Do the primes that end in 7 ever stop?](#primes-first): Does the number after a product also find a prime with a given last digit?
   - *Leads to* [Which primes touch a given set of primes?](rings.md#spectrum): Fürstenberg's proof gives the integers a topology in which the progressions are open. There too a set of numbers is described by divisibility. The two topologies are only alike, since the one there lives on prime ideals.
   - *For the writer:* The wrong turn is "the product of the first primes plus one is prime". It is right five times, and $30031=59\cdot509$. The proof needs only a prime divisor. Then ask the question of the opening, and let the reader try to reach $5$. In the proof say why the largest prime divisor matters: if $5$ is the largest, and $2$ and $3$ are excluded, the number is a power of $5$. If one keeps the smallest divisor instead, the sequence is $2,3,7,43,13,53,5$. Whether that one contains every prime is an open question (Mullin asked it in 1963; open when this was written in December 2026). The proof with $n(n+1)$ is a margin note, the order of $2$ returns on the page about classes, and Fürstenberg's proof is a link for readers who know open sets. The picture belongs to the count: a table of the numbers up to $36$, with the squares $1,4,9,\ldots$ as columns and the products of different primes as rows. With $k$ primes there are at most $2^k$ rows. Problem: x.nt.primes.fermat-divisors.
2. **Are the primes many or few?** 4 atoms.
   - *Answer:* Both, and one product shows it. The share of the numbers that avoid the primes $2,3,\ldots,p$ is $(1-\frac12)(1-\frac13)\cdots(1-\frac1p)$, and it goes to $0$. So the primes, which avoid all smaller primes, have share $0$. And such a product goes to $0$ exactly if the reciprocals of the primes in it pass every bound. The reciprocals of the squares do not.
   - *Opening:* Add $\frac12+\frac13+\frac15+\frac17+\frac1{11}+\cdots$. The sum passes $1$ at the prime $5$, it passes $2$ at $277$ and $3$ at $5195977$. It passes $4$ at a prime with $19$ digits. Does it ever pass $5$?
   - *Afterwards the reader can* calculate the share of the numbers that avoid finitely many primes, and explain why each prime takes its share of what is left
   - *Afterwards the reader can* decide from the reciprocals whether a set of primes leaves a positive share
   - *Afterwards the reader can* compare two infinite sets of numbers by the sums of their reciprocals
   - *Afterwards the reader can* explain why share $0$ does not make the sum of the reciprocals finite, while a finite sum does give share $0$
   - *Needs* [When does a power return to 1?](#division): Euler's function counts the numbers up to $D$ that are coprime to $D$, and there is a formula for it.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): The harmonic series has no finite sum, and the reciprocals of the squares have one.
   - *Needs* [What is $e$?](analysis.md#series): The inequality $1+x\le e^x$, the only fact about $e$ that is needed.
   - *Helped by* [Why do they never end, and does one find them all?](#primes-first): The squares and the products of different primes return in Erdős's proof.
   - *Leads to* [How many primes are there up to $x$?](#primes-first): The share goes to $0$, but how fast?
   - *Leads to* [Which events of the far future are certain?](probability.md#averages-settle): The same alternative for independent events, where the sum of the chances decides whether infinitely many of them happen. The two are only alike, because shares of infinitely many sets may not be added as chances may.
   - *Leads to* [What do many moduli say at once?](#sieves): Brun proved that the reciprocals of the primes $p$ for which $p+2$ is a prime have a finite sum. By the theorem of this page a positive share of the numbers therefore has no such prime divisor.
   - *For the writer:* Two wrong turns, one after the other. "There are infinitely many, so the sum is infinite": the squares refute it. "The primes become rarer, so the sum is finite": they are not rare enough. Up to a million there are $1000$ squares and $78498$ primes. The prime at which $4$ is passed is $1801241230056600523$, found by calculation (Bach, Klyve and Sorenson, 2009). It is quoted. The proof that teaches most is the one of nt.spread.avoiding. Erdős's proof that the sum diverges stands behind a fold, with the comparison of the two. Do $S$ finite first, with the period $30$ for $2,3,5$, and only then cut an infinite set. The picture is a bar of length $1$: one half goes, then a third of what is left, then a fifth of what is left. After $13$ there remains $0.19$, and after all primes up to $1000$ there remains $0.08$. For primes one uses the finite sets and not the set of all primes, since only the number $1$ avoids all primes. The word density is not needed, say share. Problem: x.nt.spread.thin, whose part (b) quotes Brun's theorem.
3. **What does a binomial coefficient know about primes?** 4 atoms.
   - *Answer:* Write $m$ and $n$ in base $p$ and add them. The number of carries is the exponent of $p$ in $\binom{m+n}m$. So no prime power in $\binom{2n}n$ is larger than $2n$, and a prime above $\sqrt{2n}$ divides it exactly if $\frac{2n}p$, rounded down, is odd.
   - *Opening:* $\binom{20}{10}=184756=2^2\cdot11\cdot13\cdot17\cdot19$. All primes between $10$ and $20$ are there. But where are $3$, $5$ and $7$? This is rare. The next numbers $n$ for which all three are missing in $\binom{2n}n$ are $756$, $757$ and $3160$.
   - *Afterwards the reader can* find the exponent of a prime in $n!$ and in a binomial coefficient from digits
   - *Afterwards the reader can* factor a large binomial coefficient without calculating it
   - *Afterwards the reader can* find the rows of Pascal's triangle in which $p$ divides no entry, and those in which it divides all but the first and the last
   - *Afterwards the reader can* bound every prime power that divides $\binom{2n}n$
   - *Needs* [Why can a number not be factored in two ways?](#division): The exponent of a prime, and how exponents add when one multiplies.
   - *Helped by* [What does it cost to count?](computation.md#little-machine): The odometer adds $1$ again and again, and its carries give Legendre's formula.
   - *Leads to* [How many primes are there up to $x$?](#primes-first): The number $\binom{2n}n$ is large, and all prime powers in it are small. So there must be many primes.
   - *Leads to* [Why is there a subgroup of the full power of $p$?](groups.md#sylow): A group with $p^am$ elements, $p\nmid m$, has $\binom{p^am}{p^a}$ subsets with $p^a$ elements. By Kummer's theorem $p$ does not divide this number, and a proof of Sylow's theorem begins there.
   - *Leads to* [Which congruences hold better than they should?](#remainders): Here one learns whether $p$ divides a binomial coefficient, there which remainder it leaves.
   - *For the writer:* The wrong turn is "$10!$ stands twice below the line, so the small primes cancel". Then $2$ would be missing too, and in $\binom{100}{50}$ the exponent of $3$ is $4$. Digits decide and not size: $10$ is $101$ in base $3$, $20$ in base $5$ and $13$ in base $7$, and doubling carries nowhere. In base $2$ it is $1010$, with two carries. The picture is a barcode, the primes from $11$ to $97$ with $\binom{100}{50}$: in from $51$, out from $34$ to $50$, in from $26$ to $33$, out for $23$, in again for $19,17,13,11$. Of nt.primes.central-binomial the page shows (b), (c) and (d), and (a) comes on the next page. For Sylow say why there is no carry: one adds $p^a$ and $p^a(m-1)$, and the last digit of $m-1$ is not $p-1$. Whether infinitely many $n$ have none of $3,5,7$ in $\binom{2n}n$ is a question of Graham, and no proof was known to the author of this design in December 2026. Problem: x.nt.spread.row.
4. **How many primes are there up to $x$?** 4 atoms.
   - *Answer:* Between two constant multiples of $\frac x{\ln x}$. There must be many, because the least common multiple of $1,\ldots,n$ is at least $2^{n-2}$ and is built from prime powers that are at most $n$, one for each prime. There cannot be too many, because the product of all primes up to $n$ is at most $4^n$.
   - *Opening:* Which is the least number that all of $1,2,3,\ldots,100$ divide? Without knowing a single prime one can prove that it is at least $2^{98}$. Every prime contributes a power that is at most $100$. So there are at least $15$ primes up to $100$, and nobody has looked for one.
   - *Afterwards the reader can* prove a lower bound for the number of primes from the size of one number
   - *Afterwards the reader can* turn a bound for a product of primes into a bound for their number
   - *Afterwards the reader can* explain why a small positive fraction must have a large denominator, and use it
   - *Afterwards the reader can* say what the prime number theorem adds to the result of this page
   - *Needs* [What does a binomial coefficient know about primes?](#primes-first): The prime powers in $\binom{2n}n$ are at most $2n$.
   - *Needs* [Which areas can be calculated?](analysis.md#riemann-integral): The integral of a polynomial from $0$ to $1$, and that a smaller function has a smaller integral.
   - *Helped by* [Are the primes many or few?](#primes-first): That the share of the primes goes to $0$. Here one learns how fast.
   - *Leads to* [How far is it to the next prime?](#primes-first): How far is it to the next prime?
   - *Leads to* [If the count of the primes settles down, where?](#primes-first): Does the quotient of $\pi(x)$ and $\frac x{\ln x}$ settle down, and where?
   - *Leads to* [Why is $\zeta(3)$ irrational?](#irrational): Integrals of polynomials with integer coefficients and the same common denominator prove there that a number is irrational. There one needs that the denominator is not too large, and here that it is not small.
   - *For the writer:* Two wrong turns are honest attempts from earlier pages. The count of the first page promises at least $10$ primes up to a million, and there are $78498$. And "take away the multiples of all primes up to $\sqrt x$, then the share is $\prod(1-\frac1p)$": the error can be as large as the product of these primes, which is much larger than $x$. The integral is the proof that teaches most. For $k=3$ it is $\frac1{140}$, and $420\cdot\frac1{140}=3$. Write the upper bound with $\binom{2m+1}m$ in full, with $m=5$ first: $\binom{11}5=462$ is divisible by $7$ and $11$. The function $\psi$ is not needed, and part (a) of nt.elementary-primes.chebyshev is only the word for $\ln L_n$. In nt.functions.chebyshev-order show the lower bound for $\binom{2n}n$ as the second way and fold the constants. For $x=100$ the bounds are $3.6$ and $108.6$, and the truth is $25$. Say that the order is the point. The picture is a staircase, $\ln\operatorname{lcm}(1,\ldots,n)$, that rises by $\ln p$ at each power of $p$ and stays near the line of slope $1$. Problem: for which $n$ is $\operatorname{lcm}(1,\ldots,n)=\operatorname{lcm}(1,\ldots,n-1)$? Exactly if $n\ge2$ is not a power of a prime.
5. **How far is it to the next prime?** 4 atoms.
   - *Answer:* Never farther than the number itself, since between $n$ and $2n$ there is a prime. But no fixed distance is enough. After the product of the primes up to $k$ there are $k-1$ numbers in a row that are not prime.
   - *Opening:* Write the numbers from $1$ to $10$ in five pairs such that both numbers of each pair add up to a prime. Now do it for the numbers from $1$ to $1000$. It is always possible, and the reason is one prime between $1000$ and $2000$.
   - *Afterwards the reader can* write down as many consecutive composite numbers as wanted
   - *Afterwards the reader can* prove that there is a prime between $n$ and $2n$, and say what each of the two bounds is used for
   - *Afterwards the reader can* use one prime in an interval to prove that $n!$ is no square, or that a harmonic sum is no integer
   - *Needs* [What does a binomial coefficient know about primes?](#primes-first): Which primes divide $\binom{2n}n$, and that none lies between $\frac23n$ and $n$.
   - *Needs* [How many primes are there up to $x$?](#primes-first): The product of the primes up to $n$ is at most $4^n$, and $\binom{2n}n$ is at least $\frac{4^n}{2n}$.
   - *Leads to* [What prevents a matching?](combinatorics.md#matching-c): Join two numbers if their sum is a prime. Then odd numbers are joined only to even ones, except that $1$ can stand beside $1$, and the pairs are a matching that uses every number. Here it is built by hand, and there one asks in general when it exists.
   - *Leads to* [Can one walk to infinity on the Gaussian primes with steps of bounded length?](rings.md#gaussian): On the line a walker with steps of bounded length does not get far, because of the gaps. In the plane one can walk around a gap.
   - *Leads to* [Do the primes that end in 7 ever stop?](#primes-first): How the primes are shared among the last digits.
   - *For the writer:* The wrong turn: "near $x$ about one number in $\ln x$ is a prime, so the next one is about $\ln x$ away". A mean gives no bound for the largest value. After $1327$, where $\ln x$ is about $7$, the next prime is $1361$. And the bounds of the last page, with the constants $\frac16$ and $5$, do not even exclude that $n$ and $2n$ have the same number of primes. So one goes back to the number $\binom{2n}n$. The proof that teaches most is Bertrand's: take away the first stripe of the barcode, the second is empty anyway, and what is left cannot build so large a number. Fold the estimate of $\log_2y$, the fourth step. The gaps come first, with $30030$: from $30032$ to $30043$ none is prime. The picture is ten numbers as five arcs over the point $5\frac12$. In the statement on matchings leave out the pair $1+1$, since the numbers are different. That infinitely many gaps are below one fixed bound was proved by Zhang in 2013, and whether a prime lies between any two neighbouring squares is not known. Both are quoted in one line. Problems: x.nt.primes.factorial-square and x.nt.spread.distinct.
6. **Do the primes that end in 7 ever stop?** 5 atoms.
   - *Answer:* They do not, and neither does any other class that is coprime to its modulus. But Euclid's idea proves less. It finds infinitely many primes outside each proper subgroup of the units, and with a polynomial also in the class of $1$. It cannot separate the last digits $3$ and $7$, because each of them generates the same group.
   - *Opening:* Below a million $19617$, $19665$, $19621$ and $19593$ primes end in $1$, $3$, $7$ and $9$. Prove that those with a $3$ never stop! Take $13$ and form $10\cdot13+3=133$. It ends in $3$. But $133=7\cdot19$, and no prime divisor ends in $3$.
   - *Afterwards the reader can* prove that infinitely many primes are $3$ modulo $4$ or $5$ modulo $6$, and say why this does not work for $3$ modulo $10$
   - *Afterwards the reader can* find out for a given modulus what Euclid's idea gives
   - *Afterwards the reader can* find infinitely many primes that are $1$ modulo a prime $q$, as divisors of values of a polynomial
   - *Needs* [What can one still do when only remainders are kept?](#division): Two remainders for coprime moduli can be prescribed.
   - *Needs* [When does a power return to 1?](#division): The classes that have an inverse, and when a power returns to $1$.
   - *Needs* [How does one recognise a subgroup?](groups.md#subgroups): A subgroup of the group of units is closed under multiplication.
   - *Helped by* [Why do they never end, and does one find them all?](#primes-first): Euclid's proof, which is repeated here with one condition more.
   - *Helped by* [Why are the units modulo a prime cyclic?](groups.md#cyclic): The last digits $1,3,9,7$ are the powers of $3$. The page writes them out.
   - *Helped by* [Do its values determine a polynomial?](rings.md#polynomial-choices): A polynomial that is not constant takes each value only finitely often.
   - *Leads to* [Which numbers are squares?](#reciprocity): The prime divisors of $5x^2-1$, except $2$, end in $1$ or $9$. The reason is a law on squares, and it gives infinitely many primes that end in $9$.
   - *Leads to* [What is a character for?](#progressions): A map from the units to the complex numbers that turns products into products and is not always $1$ sees one proper subgroup, its kernel. Dirichlet's theorem uses all of these maps together and separates $3$ from $7$.
   - *Leads to* [How often does each symmetry occur as a Frobenius element?](#frobenius): For the field that a root of unity generates, the class of $p$ is a symmetry of the field. Dirichlet's theorem is a case of the theorem of Chebotarev.
   - *For the writer:* The opening is the wrong turn. Do modulo $4$ first, where the copy works, then let it break for $3$ modulo $10$ and ask what had helped. It was not the number $3$ but a set that is closed under multiplication, $\{1\}$ modulo $4$ and $\{1,9\}$ modulo $10$. The proof that teaches most is the one of nt.spread.outside, five lines long. Part (b) of the statement is its best form: the classes with infinitely many primes generate the group. The word group is only used for the units modulo $m$, and a subgroup is a set of units that contains $1$ and is closed under multiplication. In a finite group this is enough. The picture is the circle $1,3,9,7$ with $1$ and $9$ shaded. Then the values of $1+x+x^2+x^3+x^4$ for $x=2,\ldots,6$, as a surprise. Dirichlet's theorem is quoted. That a proof in the manner of Euclid, in a sense that Murty made precise, exists only for the classes with $a^2\equiv1$ is quoted too, without the definition (M. R. Murty, Primes in certain arithmetic progressions). The page does not use the pages in between and can be read after the first. Problem: x.nt.spread.eight.
7. **If the count of the primes settles down, where?** *(tangent)* 2 atoms.
   - *Answer:* At $\frac x{\ln x}$ with the factor $1$, or not at all. One can calculate $\ln n!$ in two ways, from the numbers and from the primes. This fixes a sum over the primes up to a bounded error, and every other factor would make this sum grow at a different rate.
   - *Opening:* The quotient of $\pi(x)$ and $\frac x{\ln x}$ is $1.161$ for a thousand, $1.084$ for a million, $1.054$ for $10^9$ and $1.039$ for $10^{12}$. Does it go to $1$, or does it stop at $1.03$? No table can tell. A calculation with factorials can, long before anyone could prove that there is a limit.
   - *Afterwards the reader can* derive Mertens' first theorem from a factorial
   - *Afterwards the reader can* exclude a limit by means of a sum with weights
   - *Afterwards the reader can* say precisely what is still missing for the prime number theorem
   - *Needs* [What does a binomial coefficient know about primes?](#primes-first): The exponent of a prime in a factorial.
   - *Needs* [How many primes are there up to $x$?](#primes-first): The product of the primes up to $n$ is at most $4^n$.
   - *Needs* [How can one see whether an infinite sum has a value?](analysis.md#series): The harmonic sum, which lies between $\ln n$ and $1+\ln n$.
   - *Leads to* [How does analysis return to counting?](#pnt): What is missing is a step from an average back to the thing itself. There it is taken with complex numbers.
   - *Leads to* [How far can a divergent series be summed?](analysis.md#series): A sequence can have a mean without having a limit, and conditions are known under which it has both. The prime number theorem needs such a condition too, but another one.
   - *For the writer:* The wrong turn is "so the prime number theorem is proved". The quotient could go up and down forever, and the sum with weights does not notice it. The function $x(1+\frac1{10}\sin\ln x)$ does this, and the problem x.nt.spread.waves, which closes the page, is about it. The proof that teaches most is Mertens': each prime $p$ occurs about $\frac np$ times in $n!$. The page works with $\vartheta(x)$, the sum of $\ln p$, and defines it. The other functions of the definition nt.elementary-primes.mangoldt are not needed. The picture is the barcode measured: the stripes have together the length $2n(1-\frac12+\frac13-\cdots)=2n\ln2$, and $\ln\binom{2n}n$ is about $2n\ln2$. So near $t$ one number in $\ln t$ should be prime. This is an omen and not a proof, and the page says so.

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
   - *Needs, traced:* [How large is a typical value?](#arithmetic-functions) · [How rigid is such a function?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What does complex differentiability say about directions?](analysis.md#holomorphic) · [Can it be done without complex numbers?](#pnt) · [What does the zeta function know?](#pnt) · [What happens near a hole?](analysis.md#residues) · [How many zeros can a bounded function have?](analysis.md#zeros)

<a id="progressions"></a>

### How are the primes shared among the classes?

1. **What is a character for?** 3 atoms.
   - *Needs, traced:* [How many characters has a finite abelian group?](groups.md#duality-ab) · [How rigid is such a function?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What does the zeta function know?](#pnt)
2. **Why is there no zero at one?** 3 atoms.
   - *Needs, traced:* [How does one measure the angle along a path?](topology.md#loops-first) · [If the count of the primes settles down, where?](#primes-first) · [What is a character for?](#progressions)

<a id="sieves"></a>

### How much can one count by striking out?

1. **What does the simplest sieve give?** 4 atoms.
   - *Needs, traced:* [What does Möbius undo?](#arithmetic-functions) · [How many primes are there up to $x$?](#primes-first) · [Why is there no zero at one?](#progressions)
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
   - *Needs, traced:* [What are the integers of a cyclotomic field?](#cyclotomic) · [Which rings have this property?](rings.md#dedekind) · [How do factors decide an equation?](#diophantine)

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
   - *Needs, traced:* [What is an adele?](#adeles) · [Why are products of compact spaces compact?](topology.md#compact) · [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [What does volume force?](geometry.md#lattice-points) · [What do many coprime ideals give?](rings.md#split-ring) · [How does one know that no whole number is missing?](#whole-numbers)
3. **What are the characters of the adeles?** *(tangent)* 5 atoms.

<a id="padic-analysis"></a>

### What is analysis when large powers of $p$ are small?

1. **What does it take for a series of $p$-adic numbers to converge?** 5 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations)
2. **Where are the zeros?** 3 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations) · [What exists because most things are like it?](topology.md#baire) · [Which primes lie over a given one?](rings.md#integral) · [What are the modules over a principal ideal domain?](rings.md#pid-modules) · [What do many coprime ideals give?](rings.md#split-ring)
3. **What do Bernoulli numbers know?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What happens if the digits go on to the left?](#approximations) · [Why are the units modulo a prime cyclic?](groups.md#cyclic)

<a id="local-global"></a>

### Can the abelian extensions of a local field be listed from within?

1. **What are all local fields?** 7 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [When is the power of a sum the sum of the powers?](rings.md#first-rings)
2. **Which extensions are tame?** 8 atoms.
   - *Needs, traced:* [What are all local fields?](#local-global) · [What does the derivative detect?](fields.md#separable) · [When are there as many symmetries as the degree?](fields.md#symmetric-extension)
3. **What does a formal group generate?** 6 atoms.
   - *Needs, traced:* [What are all local fields?](#local-global) · [Which extensions are tame?](#local-global)

## Curves and forms

Cubic curves and functions with many symmetries.

<a id="elliptic-curves"></a>

### How many rational points does a curve have?

1. **What is the group of a cubic?** 4 atoms.
   - *Needs, traced:* [Which triples are Pythagorean?](#diophantine)
2. **What are the points of finite order?** 3 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [Which primes stay prime?](rings.md#gaussian)
3. **Why do finitely many points generate all?** 5 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [What are the points of finite order?](#elliptic-curves) · [One theorem, two uses: abelian groups and operators](rings.md#pid-modules)
4. **How many points are there modulo a prime?** 2 atoms.
   - *Needs, traced:* [What is the group of a cubic?](#elliptic-curves) · [Why is there one field for every prime power?](fields.md#finite-fields) · [Can fractions help to factor an integer polynomial?](rings.md#polynomials)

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
