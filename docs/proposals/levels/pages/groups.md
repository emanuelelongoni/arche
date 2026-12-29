<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Groups

A tree whose root is the action. Everything above the root is an answer to one of two questions: what does a group look like through what it acts on, and how is it put together from smaller ones.

## First words

From a multiplication table to every cyclic group. The only prerequisites are integers and proof.

<a id="group-laws"></a>

### What do the laws of a group already force?

A group is what one gets by collecting steps that can be undone. Three laws describe it: brackets may be moved, one element changes nothing, and every element has an inverse. They force more than they say. Every equation $ax = b$ has exactly one solution, so each row of the table contains each element once. The identity and the inverses are unique. And $a^n$ makes sense for every integer $n$.

*What belongs here.* A reading belongs if it works with the operation alone: with elements, equations and the table. As soon as it looks at the powers of one element, at a subset or at a map between groups, it belongs to one of the next inquiries.

1. **What do adding, shuffling and turning have in common?** **Exists:** `dev.grp.foundations.units-of-a-monoid.undo`. 5 atoms.
   - *Answer:* Two steps make a third, it does not matter how three steps are bracketed, one step changes nothing, and every step can be undone. A set with such an operation is a group. Groups are found by looking for what can be undone: in any monoid the invertible elements form a group.
   - *Opening:* Add five hours to the time on a clock. Turn a square by a quarter turn. Shuffle a deck of cards by a fixed rule. Each can be followed by another step of its kind, and each can be undone. If two steps are done one after the other, how is the pair undone?
   - *Afterwards the reader can* decide whether a set with an operation is a group, and name a law that fails if it is not
   - *Afterwards the reader can* find the invertible elements among residues, maps or matrices, and say why they form a group
   - *Afterwards the reader can* undo a product in the right order
   - *Leads to* [What does an isomorphism keep?](#homs): Three groups with different elements can be the same group under other names.
   - *For the writer:* Begin with a page on maps: what $f \circ g$ means and in which order it acts, which maps can be undone, and that renaming the elements of a set renames its maps. Show that a product of residues does not depend on the numbers chosen, and prove that $ax + ny = 1$ can be solved when $a$ and $n$ have no common factor, before the units modulo $n$ are used. The proof that invertible elements are closed cites the law for many factors. Three are enough here: $(ab)(b'a') = a(b(b'a')) = a((bb')a') = aa'$. Of the example on matrices use only that a product of invertible matrices is invertible. How an inverse is computed comes later.
2. **Why does each element stand once in every row of a group table?** **Exists:** `dev.grp.foundations.cayley-table-latin.each-once`. 7 atoms.
   - *Answer:* Because $ax = b$ has exactly one solution, $x = a^{-1}b$. So multiplying by $a$ from the left moves the elements about without losing or doubling any, and the row of $a$ is the list of where they go. The table shows whether the group is abelian, and two groups are the same up to names exactly when they can be written with one table. But a square in which each symbol stands once in every row and column need not be the table of a group.
   - *Opening:* Four symbols $e, a, b, c$ are the elements of a group, and $e$ is the identity. Can the same symbol stand twice in one row of the table? Settle this first. Then complete the table in every possible way. Do all your tables belong to groups? And if there are five symbols?
   - *Afterwards the reader can* solve $ax = b$ and $ya = b$ in a group, and keep the two sides apart
   - *Afterwards the reader can* complete small tables, and read from a table whether the group is abelian
   - *Afterwards the reader can* show by one failing triple that a square with an identity is not a group table
   - *Needs* [What do adding, shuffling and turning have in common?](#group-laws): What a group is.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](#fibres): The same translations carry a subgroup onto each of its cosets.
   - *Leads to* [What does an isomorphism keep?](#homs): Which facts can be read from the table whatever the names are?
   - *Leads to* [What are orthogonal squares?](combinatorics.md#designs): Squares in which each symbol stands once in every row and column are studied for themselves. When can two of them be laid on each other so that every pair of symbols occurs once?
   - *Leads to* [Can a part of a ring have a one of its own?](rings.md#first-rings): In a group $xx = x$ forces $x = e$, because $x$ can be cancelled. Among last digits $6 \cdot 6 = 36$ ends in $6$ again, but $6$ is not $1$. The cancelling fails, and $6$ is the one of the even digits.
   - *For the writer:* The table with five symbols comes from the refutation, with the three elements for which the brackets matter.
3. **Why may brackets be forgotten?** **Exists:** `dev.grp.foundations.generalised-associativity.any-bracketing`. 3 atoms.
   - *Answer:* Because the law for three factors, used again and again, turns every bracketing of a product into any other. So $a_1 a_2 \cdots a_n$ has a meaning for every $n \ge 1$, and so has $a^n$. With the identity there is $a^0$, and with inverses there are negative powers. The laws $a^m a^n = a^{m+n}$ and $(a^m)^n = a^{mn}$ hold for all integers. The order of the factors is another matter: $(ab)^n = a^n b^n$ holds for every $n$ only if $a$ and $b$ commute, and $n = 2$ already decides it.
   - *Opening:* A product of five factors can be bracketed in fourteen ways. The law of a group speaks of three factors only. Why should all fourteen give the same element?
   - *Afterwards the reader can* prove a statement about products of any length by induction on the number of factors
   - *Afterwards the reader can* compute with integer powers, negative ones included
   - *Afterwards the reader can* give two permutations with $(ab)^2 \ne a^2b^2$
   - *Needs* [What do adding, shuffling and turning have in common?](#group-laws): The law for three factors, and inverses for negative powers.
   - *Leads to* [When do the powers of an element come back?](#order-of-element): All powers of one element are now defined. When do two of them agree?
   - *Leads to* [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory): All ways to set brackets give the same product. How many ways are there?
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): In a group two bracketings give the same element. For pairs, $((x, y), z)$ and $(x, (y, z))$ are different things. But exactly one translation between them keeps all three entries, and this is the right to leave the brackets out.
   - *For the writer:* For the failure of $(ab)^2 = a^2b^2$ two exchanges of neighbours among three things are enough. A single exponent can satisfy the law without commuting, as $6$ does in $S_3$. That example uses orders of elements and stands in the reading on small exponents.
4. **How little must one assume to have a group?** *(tangent)* **Exists:** `dev.grp.foundations.one-sided-axioms.how-little`. 4 atoms.
   - *Answer:* Of the identity and the inverses one side is enough, if it is the same side for both: an associative operation with a left identity and left inverses is a group. For an associative operation on a set that is not empty one can instead ask that all equations $ax = b$ and $ya = b$ have solutions. If the set is also finite, cancellation on both sides suffices, and the identity need not be mentioned.
   - *Opening:* On a set with two elements let $xy = y$ for all $x$ and $y$. The operation is associative, and every element is a left identity. With respect to any of them every element has a right inverse. Why is this not a group, when it seems to satisfy half of every law?
   - *Afterwards the reader can* derive the right inverse from the left one
   - *Afterwards the reader can* decide which short lists of axioms give groups, and give an example against the others
   - *Afterwards the reader can* explain what finiteness replaces
   - *Needs* [Why does each element stand once in every row of a group table?](#group-laws): Cancellation, and translations that lose nothing.
   - *Leads to* [How does one recognise a subgroup?](#subgroups): For the same reason a finite subset that is not empty and is closed under products is already a subgroup.
   - *For the writer:* Subtraction of integers shows that solvable equations do not replace the law of brackets.
5. **Can every set be made into a group?** *(tangent)* **Exists:** `dev.grp.order.every-set-a-group.some-operation`. 3 atoms.
   - *Answer:* Every set that is not empty can be made into a monoid, by a simple rule. With the axiom of choice it can also be made into a group. Conversely, if without this axiom one assumes that every set that is not empty carries some group operation, the axiom follows. This concerns all sets at once. A single infinite set, like the integers, may be a group without any choice.
   - *Opening:* A set with $n > 0$ elements becomes a group if one numbers its elements and adds modulo $n$. What can one do with a set whose elements nobody can put in a list?
   - *Afterwards the reader can* write down an operation that makes a given set a monoid
   - *Afterwards the reader can* carry a group structure over to a set along a bijection
   - *Afterwards the reader can* explain how a group operation on a larger set lets one choose
   - *Needs* [What do adding, shuffling and turning have in common?](#group-laws): What a monoid and a group are.
   - *Needs* [In how many forms does choice appear?](logic.md#choice): The axiom of choice, and that it lets every set be well ordered.
   - *Needs* [How are two injections turned into a bijection?](logic.md#sizes): Two injections, one each way, give a bijection.
   - *Needs* [Are two copies of an infinite set more than one?](logic.md#sizes): With the axiom of choice an infinite set has as many finite subsets as elements.
   - *Needs* [Is there a line that is too long for every list, or for any given set?](logic.md#ordinals): For every set there is a well-ordered one that does not fit into it.
   - *For the writer:* Both proofs of the theorem call themselves outlines, because the library had no sizes of sets when they were written. It has them now: `set.size.square`, part (c), and `set.size.schroeder-bernstein` complete the first proof, `set.size.hartogs`, part (a), the second. The second may not use choice. It needs only part (a) of that theorem. Part (b) has the assumption that any two sets can be compared in size, which would already give choice.

<a id="order-of-element"></a>

### What does the order of one element know?

Which powers of the element agree. If all are different, the order is infinite. If the order is $n$, then $g^i = g^j$ exactly when $n$ divides $i - j$, so all questions about powers of $g$ are questions about integers modulo $n$. In a finite group the order divides the number of elements. For two elements of finite orders that commute, the orders nearly decide the order of the product. Without commuting these bounds are lost: two reflections of a line have order two, and their product can be a translation, of infinite order.

*What belongs here.* A reading belongs if it starts from the orders of elements, and uses no more than powers, products and counting. What all powers of one element together look like as a group belongs to the inquiry on one generator.

1. **When do the powers of an element come back?** **Exists:** `dev.grp.foundations.order-of-power.come-back`. 7 atoms.
   - *Answer:* Either never, and then all powers are different and the order is infinite, or for the first time after $n$ steps. Then $n$ is the order, $g^i = g^j$ exactly when $n$ divides $i - j$, and the order of $g^k$ is $n/\gcd(n,k)$. In a finite group every element comes back.
   - *Opening:* Walk round the face of a clock in steps of five hours, and then in steps of eight. How many hours do you visit before you are back at the start? Can you tell for steps of any whole number of hours, without walking?
   - *Afterwards the reader can* find the order of an element from one positive power that is $e$, by testing the divisors of the exponent
   - *Afterwards the reader can* compute the order of $g^k$ when $g$ has finite order, and decide whether $g^j$ and $g^k$ have the same powers
   - *Afterwards the reader can* count the solutions of $x^m = e$ among the powers of $g$
   - *Needs* [Why may brackets be forgotten?](#group-laws): Powers and the laws of exponents.
   - *Leads to* [What are the subgroups of the integers?](#cyclic): The integers $k$ with $g^k = e$ are the multiples of one number. That is a fact about the integers.
   - *Leads to* [When does a power return to 1?](numbers.md#division): Now multiply remainders instead of adding them. Some have no inverse, and no power of such a remainder with a positive exponent is $1$. For the others one can name an exponent at which they return.
2. **Why does the order of an element divide the order of a finite group?** **Exists:** `dev.grp.foundations.order-divides-group-order.circles`. 1 atoms.
   - *Answer:* Multiplying by $g$ moves the elements of a finite group round in circles. Every circle has $|g|$ elements, because $g^k x = x$ happens only when $g^k = e$, wherever one starts. So the circles cut the group into parts of equal size.
   - *Opening:* Take the eight residues $1, 2, 4, 7, 8, 11, 13, 14$ modulo fifteen. Draw an arrow from each to its double, and follow the arrows. Start again, and multiply by $14$ instead. What do the circles of one picture have in common?
   - *Afterwards the reader can* draw the circles of multiplication by an element, and read its order from them
   - *Afterwards the reader can* use $g^{|G|} = e$ in a finite group to compute a large power
   - *Afterwards the reader can* show that a group whose order is prime consists of the powers of any element other than $e$
   - *Needs* [When do the powers of an element come back?](#order-of-element): The powers of $g$ and when they agree.
   - *Needs* [Why does each element stand once in every row of a group table?](#group-laws): Multiplying by $g$ is a bijection, and one may cancel.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](#fibres): The circles are the cosets of the powers of $g$. Any subgroup cuts the group in this way.
   - *Leads to* [For which moduli does the $n$-th power give every number back?](numbers.md#remainders): For the units modulo $n$ this is the theorem of Fermat and Euler.
3. **What is the order of a product of commuting elements?** **Exists:** `dev.grp.foundations.order-of-commuting-product.two-orders`. 7 atoms.
   - *Answer:* If the orders are finite, $m$ and $n$, it divides $\operatorname{lcm}(m,n)$ and is a multiple of $\operatorname{lcm}(m,n)/\gcd(m,n)$. If $m$ and $n$ have no common factor, it is $mn$. In general it can be smaller than the least common multiple, but some product of a power of one and a power of the other has exactly that order.
   - *Opening:* Among the residues modulo twelve under addition, $4$ has order three and $6$ has order two. What order has their sum? Now take $3$ and $9$, both of order four.
   - *Afterwards the reader can* bound the order of a product of commuting elements, and compute it when the orders are coprime
   - *Afterwards the reader can* construct an element whose order is the least common multiple
   - *Afterwards the reader can* show with two transpositions that the upper bound fails when the elements do not commute, and with a transposition and a three-cycle that the lower bound fails
   - *Needs* [When do the powers of an element come back?](#order-of-element): Orders are compared by divisibility.
   - *Leads to* [When is a product of cyclic groups cyclic?](#direct): Two commuting elements of coprime orders give one element that generates both.
   - *Leads to* [Why can a number not be factored in two ways?](numbers.md#division): Once the primes are fixed, the least common multiple takes the larger of two exponents and the greatest common divisor the smaller. This shows where an element of the full order is to be found.
4. **How is an element made from pieces of prime power order?** **Exists:** `dev.grp.foundations.primary-factorisation-of-element.one-prime-each`. 2 atoms.
   - *Answer:* In one way only. If the order of $g$ is a product of factors that are coprime in pairs, then $g$ is a product of commuting elements with these orders, and there is no second choice. The pieces are powers of $g$. So most questions about one element can be asked for one prime at a time.
   - *Opening:* Let $g$ be a sixth of a turn. Find two powers of $g$, one of order two and one of order three, whose product is $g$. Now suppose that $g$ lies in some large group. Could there be another such pair, not made of powers of $g$, if the two must commute?
   - *Afterwards the reader can* find the pieces of an element as powers of it
   - *Afterwards the reader can* prove that they are the only ones that commute
   - *Afterwards the reader can* give an example with two splittings when the pieces need not commute
   - *Needs* [What is the order of a product of commuting elements?](#order-of-element): The order of a product of commuting elements.
   - *Leads to* [Which group is the direct product of its Sylow subgroups?](#sylow): When can a whole finite group be split like this, one prime at a time?
   - *Leads to* [What inside a ring shows that it is a product?](rings.md#split-ring): Let $g$ have order $mn$, with $m, n > 1$ coprime. One piece is $g^k$ with $k$ equal to $1$ modulo $m$ and to $0$ modulo $n$. In the ring of remainders modulo $mn$ this $k$ is its own square, and such an element cuts the whole ring in two.
5. **Why do elements of order two decide a parity?** **Exists:** `dev.grp.foundations.even-order-has-involution.left-alone`. 6 atoms.
   - *Answer:* In a finite group put every element together with its inverse. Only the elements with $x^2 = e$ stay alone. So their number is even or odd as $|G|$ is, and since $e$ is one of them, a group of even order has an element of order two. In a finite abelian group the same pairs give the product of all elements. If there is exactly one element of order two, the product is that element, and otherwise it is $e$. Modulo a prime this is Wilson's theorem.
   - *Opening:* Compute $1 \cdot 2 \cdot 3 \cdot 4 \cdot 5 \cdot 6$ modulo seven, but first look for factors that undo each other. Which factors are left over?
   - *Afterwards the reader can* prove that a finite group of even order has an odd number of elements of order two
   - *Afterwards the reader can* find the product of all elements of a finite abelian group
   - *Afterwards the reader can* prove for $n \ge 2$ that $(n-1)! \equiv -1$ modulo $n$ exactly when $n$ is prime
   - *Needs* [How does one recognise a subgroup?](#subgroups): Orders are known there. In an abelian group the elements with $x^2 = e$ form a subgroup, and one pairs its elements in a second way.
   - *Helped by* [Why does the order of an element divide the order of a finite group?](#order-of-element): The converse: an element of order two makes the order of the group even.
   - *Leads to* [How does turning a word round prove Cauchy's theorem?](#fixed-points): For a prime $p$ in place of two, pairs become rings of $p$ elements that are turned.
   - *Leads to* [When does a power return to 1?](numbers.md#division): Here the invertible remainders modulo a prime were multiplied together. There each of them is first multiplied by one fixed invertible remainder. The product runs over the same elements, and this gives an exponent at which every power returns to $1$.
   - *Leads to* [How many numbers have the square one?](rings.md#first-rings): Modulo $8$ also $3$ and $5$ are their own inverses, and $1 \cdot 3 \cdot 5 \cdot 7$ leaves $1$ and not $-1$. There you find the word in the proof that breaks, and what the extra solutions tell about the modulus.
6. **Which rules for powers make a group abelian?** *(tangent)* **Exists:** `dev.grp.foundations.exponent-two-abelian.which-rules`. 6 atoms.
   - *Answer:* If every element is its own inverse, or if $(ab)^2 = a^2b^2$ always holds, the group is abelian. The third power is weaker: there are groups in which $x^3 = e$ for all $x$ and which are not abelian. If $(ab)^n = a^nb^n$ holds for all $a$ and $b$ and three consecutive exponents, it is enough. Two consecutive exponents are in general not enough, $3$ and $4$ for example, though a pair that contains $2$ is. A finite group in which every element is its own inverse has $2^k$ elements.
   - *Opening:* Suppose every element of a group is its own inverse. Must $ab$ be equal to $ba$? And if instead $xxx = e$ for every $x$?
   - *Afterwards the reader can* turn a rule for powers into a rule for products by cancelling
   - *Afterwards the reader can* show that a finite group with $x^2 = e$ for all $x$ has $2^k$ elements
   - *Afterwards the reader can* name the example that stops the pattern at the third power
   - *Needs* [How does one recognise a subgroup?](#subgroups): The group of exponent two is built up from smaller subgroups. The laws of exponents and the orders of elements are known there.
   - *Helped by* [What do centralisers and normalisers hold?](#quotient-group): If $(ab)^3 = a^3b^3$ for all $a$ and $b$, every cube lies in the centre.
   - *Leads to* [How does one recognise a direct product from inside?](#direct): A finite group of exponent two is a product of groups of order two.
   - *Leads to* [What do columns, functions and sequences have in common?](linear.md#adding-scaling): A group in which every element is its own inverse can be scaled by $0$ and $1$. So it is a vector space over the field with two elements, and a finite one has $2^k$ elements because it has a basis.
   - *Leads to* [When is the power of a sum the sum of the powers?](rings.md#first-rings): In $S_3$ the rule $(ab)^6 = a^6b^6$ holds only because every sixth power is $e$. The formula $(a + b)^n = a^n + b^n$ for numbers on a clock has such accidents too. There one learns to separate them from laws.
   - *For the writer:* Give the group with $27$ elements as triples modulo three, with $(x,y,z)(x',y',z') = (x+x',\, y+y',\, z+z'+xy')$. No matrices are needed.

<a id="cyclic"></a>

### What are the subgroups of a group with one generator?

They have one generator too. In the integers they are the multiples of a fixed number, and one contains another when the numbers divide the other way. In a cyclic group of order $n$ there is one subgroup for each divisor of $n$, and no other. This can be turned round: a finite group is cyclic if for every $d \ge 1$ the equation $x^d = e$ has at most $d$ solutions. That is why the units modulo a prime are cyclic.

*What belongs here.* A reading belongs if one element generates the group it speaks about, or if it proves that one does. Homomorphisms out of cyclic groups belong with homomorphisms, products of cyclic groups with direct products.

1. **What are the subgroups of the integers?** **Exists:** `dev.grp.foundations.subgroups-of-z.least-element`. 4 atoms.
   - *Answer:* The multiples of one number, $n\mathbb{Z}$ with $n \ge 0$. If a subgroup is not zero, its smallest positive element generates it, by division with remainder. Containing means dividing: $m\mathbb{Z} \supseteq n\mathbb{Z}$ exactly when $m$ divides $n$. So $m\mathbb{Z} + n\mathbb{Z}$ belongs to the greatest common divisor, and $m\mathbb{Z} \cap n\mathbb{Z}$ to the least common multiple.
   - *Opening:* With coins of six and of ten units, which amounts can be paid if change may be given? And if there is also a coin of fifteen?
   - *Afterwards the reader can* find the generator of a subgroup of the integers given by several numbers
   - *Afterwards the reader can* translate statements on divisors into statements on subgroups, and back
   - *Afterwards the reader can* prove that a group with only finitely many subgroups is finite
   - *Needs* [What does a set of elements generate?](#subgroups): What several elements generate. If all powers of $g$ are different, the subgroups of $\langle g \rangle$ look like those of the integers.
   - *Leads to* [Why has a cyclic group one subgroup for each divisor?](#cyclic): Wrap the integers round a clock, and the subgroups that contain $n\mathbb{Z}$ remain.
   - *For the writer:* Say what happens at zero: $\gcd(m,0) = |m|$ and $\operatorname{lcm}(m,0) = 0$, as the subgroups demand.
2. **Why has a cyclic group one subgroup for each divisor?** **Exists:** `dev.grp.foundations.subgroups-of-cyclic.every-divisor`. 5 atoms.
   - *Answer:* Let $g$ have finite order $n$. The subgroups of $\langle g \rangle$ are those of the integers that contain $n\mathbb{Z}$, seen through $k \mapsto g^k$, and these belong to the positive divisors of $n$. The subgroup of order $d$ is generated by $g^{n/d}$. It consists of all solutions of $x^d = e$, so there is no room for a second one.
   - *Opening:* Among the residues modulo twelve under addition, find a subgroup with four elements. Now look for another one.
   - *Afterwards the reader can* list the subgroups of a cyclic group and draw their inclusions
   - *Afterwards the reader can* find the subgroup generated by several powers of $g$
   - *Afterwards the reader can* prove that two cyclic groups of the same order are isomorphic
   - *Needs* [What are the subgroups of the integers?](#cyclic): The subgroups of the integers.
   - *Leads to* [What are all the homomorphisms out of a cyclic group?](#homs): A homomorphism out of a cyclic group is one choice, and here one sees which choices are allowed.
   - *Leads to* [Which finite field lies in which?](fields.md#finite-fields): A cyclic group with $n$ elements has exactly one subgroup with $d$ elements for each divisor $d$ of $n$, and no others. For a prime $p$, a field with $p^n$ elements has exactly one subfield with $p^d$ elements for each divisor $d$ of $n$, and no others.
   - *For the writer:* First pull back to the integers, which shows that every subgroup is cyclic. The proof by solutions uses this and shows only that there is no second one.
3. **Which counts betray a cyclic group?** **Exists:** `dev.grp.foundations.cyclic-by-counting.counts`. 9 atoms.
   - *Answer:* The numbers of solutions of $x^d = e$. A finite group is cyclic exactly when for each $d \ge 1$ there are at most $d$ solutions. Elements of order $d$ come in blocks of $\varphi(d)$, one block for each cyclic subgroup of order $d$. If there are at most $d$ solutions and there is such a subgroup, its $d$ elements are all of them, so there is at most one block. But the numbers $\varphi(d)$ for the divisors of $n$ add up to $n$, so no block may be missing, not even the one for $n$.
   - *Opening:* Write down the twelve fractions $\frac{1}{12}, \frac{2}{12}, \dots, \frac{12}{12}$ in lowest terms and sort them by their denominators. What has this to do with the orders of the residues modulo twelve?
   - *Afterwards the reader can* count the elements of each order in a cyclic group, and its generators
   - *Afterwards the reader can* prove that a finite group with at most one subgroup of each order is cyclic
   - *Afterwards the reader can* test whether an element generates a group by a few powers only
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](#cyclic): One subgroup for each divisor.
   - *Needs* [Why does the order of an element divide the order of a finite group?](#order-of-element): In a group of order $n$ only divisors of $n$ occur as orders.
   - *Leads to* [Do its values determine a polynomial?](rings.md#polynomial-choices): A finite group is cyclic if $x^d=1$ has at most $d$ solutions in it for every $d\ge1$. In a field $X^d-1$ has at most $d$ roots. So every finite group of nonzero elements of a field, under multiplication, is cyclic.
   - *Leads to* [When does one vector carry the whole operator?](linear.md#annihilate): A finite group is cyclic exactly when for every $d \ge 1$ the equation $x^d = e$ has at most $d$ solutions. Linear maps $T$ of a space of finite dimension over a field to itself have a twin. Some $v, Tv, T^2v, \dots$ span the space exactly when no kernel of $f(T)$, $f \neq 0$, has a dimension above the degree of $f$.
4. **Why are the units modulo a prime cyclic?** **Exists:** `dev.grp.foundations.primitive-root-mod-p.units-of-a-prime`. 3 atoms.
   - *Answer:* Because modulo a prime a polynomial of degree $d$ whose leading coefficient is not zero has at most $d$ roots. So for every $d \ge 1$ the equation $x^d = 1$ has at most $d$ solutions, and the count does the rest. The same holds for every finite group of nonzero elements of a field. The proof does not say which unit generates, but a given one is quickly tested.
   - *Opening:* Modulo seven the powers of $3$ are $3, 2, 6, 4, 5, 1$, and every unit occurs. Modulo eight no number does this. What is so good about seven?
   - *Afterwards the reader can* prove that the units modulo a prime form a cyclic group
   - *Afterwards the reader can* test whether a given number is a primitive root
   - *Afterwards the reader can* say where the proof breaks for a modulus that is not prime
   - *Needs* [Which counts betray a cyclic group?](#cyclic): The criterion by numbers of solutions.
   - *Leads to* [How hard is it to undo a power?](computation.md#share-secret): Powers of a primitive root are easy to compute. Is it as easy to go back?
   - *For the writer:* Take the degree after reducing the coefficients: $pX$ vanishes everywhere modulo $p$. Derive that the units are cyclic from the bound on roots before the proof on primitive roots, which uses it. Say what a field is and why the bound on roots holds there word for word, or leave the finite groups in other fields to a remark.
5. **For which $n$ are the units modulo $n$ cyclic?** *(bridge)* **Exists:** `dev.grp.homs.cyclic-unit-groups.which-moduli`. 7 atoms.
   - *Answer:* For $1$, $2$, $4$, and for $p^e$ and $2p^e$ with an odd prime $p$ and $e \ge 1$. The units modulo $n$ split into those modulo the prime powers in $n$, and two factors of even order spoil it. For odd $p$ take a primitive root modulo $p$ and raise it to the power $p^{e-1}$. Modulo $p^e$ the result has order $p - 1$, and $1 + p$ has order $p^{e-1}$, so their product is a primitive root. From $8$ on, powers of two need two generators, $-1$ and $5$.
   - *Opening:* Modulo nine the powers of $2$ run through all six units. Modulo eight every unit is its own inverse. Modulo fifteen there are eight units, and none has an order above four. What decides?
   - *Afterwards the reader can* split the units modulo $n$ into factors, and find the largest order
   - *Afterwards the reader can* find a primitive root modulo $p^e$ from one modulo $p$
   - *Afterwards the reader can* compute $\varphi(n)$ from the prime factors of $n$
   - *Needs* [Why are the units modulo a prime cyclic?](#cyclic): The case of a prime.
   - *Needs* [When is a product of cyclic groups cyclic?](#direct): When a product of cyclic groups is cyclic, and that two commuting elements of coprime orders generate together a group with one generator.
   - *Needs* [What do many coprime ideals give?](rings.md#split-ring): The residues modulo $n$ split into residues modulo prime powers, and so do the units.
   - *Leads to* [How many numbers have the square one?](rings.md#first-rings): The units modulo $n$ are cyclic exactly when $x^2 = 1$ has no solutions modulo $n$ except $1$ and $-1$. The other page starts from this equation, asks where the school proof breaks, and shows that every extra solution splits $n$ into two factors.
   - Joins: [When is a group a product of two of its subgroups?](#direct) · [When does a ring come apart as a product, and how can one tell from inside?](rings.md#split-ring)
   - *For the writer:* A primitive root modulo $p$ need not be one modulo $p^2$: modulo nine $8$ has order two.

<a id="subgroups"></a>

### How do subgroups sit together?

They are ordered by inclusion. Any two have a largest subgroup inside both, their intersection, and a smallest one that contains both, which is usually much larger than their union. So every set of elements generates a subgroup: all products of its elements and their inverses. In a finite group every proper subgroup lies in a maximal one. In the rationals there are no maximal ones.

*What belongs here.* A reading belongs if it asks which subsets are subgroups, what a set generates, or what the inclusions between subgroups say. Counting cosets belongs to uniform fibres, and conjugating subgroups to quotients.

1. **How does one recognise a subgroup?** **Exists:** `dev.grp.foundations.subgroup-tests.what-to-check`. 6 atoms.
   - *Answer:* It is not empty, and with $a$ and $b$ it contains $ab^{-1}$. Then it contains the identity, all inverses and all products, and is a group with the same operation. If the subset is finite and not empty, being closed under products is enough, because the inverse of an element is one of its powers. Intersections of subgroups are subgroups. A union of two is one only if one contains the other.
   - *Opening:* The positive integers are closed under addition. With zero they even contain the identity. Neither set is a subgroup of the integers. Can the same accident happen in a finite group?
   - *Afterwards the reader can* test a subset, and give the law that fails
   - *Afterwards the reader can* list all subgroups of a small group
   - *Afterwards the reader can* prove that no group is the union of two proper subgroups
   - *Needs* [Why does each element stand once in every row of a group table?](#group-laws): The identity is the only element with $x^2 = x$, so a subgroup has the same one.
   - *Needs* [When do the powers of an element come back?](#order-of-element): In a finite set closed under products the inverse is a power.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](#fibres): A subgroup and its translates cut the group into equal parts.
   - *For the writer:* From the examples leave out roots of unity and determinants. Residues, permutations and rational numbers are enough at this point.
2. **What does a set of elements generate?** **Exists:** `dev.grp.foundations.generated-subgroup.what-you-can-reach`. 8 atoms.
   - *Answer:* All finite products of its elements and their inverses, in any order, the empty product included. This is also the smallest subgroup that contains the set. To show that a subgroup contains everything generated it is enough to look at the generators. A property passes from the generators to the whole for certain if the elements that have it form a subgroup. Those that commute with a given element do. Those with $x^2 = e$ in general do not.
   - *Opening:* Three books stand on a shelf. You may exchange the first two, or the last two, as often as you like. Which arrangements can you reach? And with ten books, when only neighbours may be exchanged?
   - *Afterwards the reader can* find the subgroup generated by a few elements when it is finite, by writing products until nothing new appears
   - *Afterwards the reader can* prove a statement for a whole group by checking generators, and say when this is not allowed
   - *Afterwards the reader can* show that a group generated by commuting elements is abelian
   - *Needs* [How does one recognise a subgroup?](#subgroups): Intersections of subgroups are subgroups, and products of any length have a meaning.
   - *Leads to* [How large is a product of two subgroups?](#fibres): When are the products $hk$ of two subgroups already a subgroup, and how many are there?
   - *Leads to* [What may one choose freely?](#free): What if the generators obey no relation at all?
   - *For the writer:* Of the generators of $S_n$ only the exchanges of neighbours are needed, for the ten books. Mention that $1$ generates the integers, where writing products never ends, and that a property can pass on by luck: the group generated by one transposition has $x^2 = e$ throughout.
3. **What makes sure that a proper subgroup lies in a maximal one?** **Exists:** `dev.grp.foundations.finitely-generated-has-maximal.just-before-everything`. 7 atoms.
   - *Answer:* It is enough that finitely many further elements suffice to generate the whole group. This covers all finite groups and all finitely generated ones. It is not necessary. The rationals under addition have no maximal subgroup at all. A finite group with just one maximal subgroup is cyclic, and a group with exactly two subgroups has prime order.
   - *Opening:* Take a subgroup that is not the whole group and make it larger, one element at a time. Can one always stop just before it becomes everything? Try it with the rational numbers under addition, starting from the integers.
   - *Afterwards the reader can* prove that a proper subgroup of a finitely generated group lies in a maximal one
   - *Afterwards the reader can* prove that the rationals have no maximal subgroup and are not finitely generated
   - *Afterwards the reader can* find the maximal subgroups of a small group
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](#cyclic): A nontrivial cyclic group has a proper nontrivial subgroup unless its order is prime.
   - *Needs* [In how many forms does choice appear?](logic.md#choice): Let a proper subgroup $H$ and finitely many further elements generate $G$. Then $H$ lies in a maximal subgroup. If the elements of $G$ cannot be written into a list, the proof uses Zorn's lemma, one of the forms of choice.
   - *Leads to* [When do two subgroups permute?](#fibres): A maximal subgroup and an element outside it generate everything.
   - *Leads to* [What may be left out of every generating set?](#nilpotent): What do all maximal subgroups have in common?
   - *For the writer:* Show the proof by listing the elements first. It covers finitely generated groups and uses no choice. It does not cover a large group in which finitely many elements are added to a large subgroup. For that the proof with chains is needed. That the condition is not necessary is seen in an infinite-dimensional space over $\mathbb{F}_2$, where $0$ lies in a hyperplane.
4. **What does the pattern of subgroups remember of the group?** *(tangent)* **Exists:** `dev.grp.order.subgroup-lattice.hidden-names`. 6 atoms.
   - *Answer:* Much, but not everything. A finite group is trivial or cyclic of prime power order exactly when its subgroups form a chain, and cyclic of an order without square factors exactly when they are arranged like the subsets of a set. But $S_3$ and $C_3 \times C_3$ have the same pattern, and there are even two groups of order sixteen with the same pattern, one abelian and one not.
   - *Opening:* Draw the subgroups of $S_3$, with a line wherever one is maximal in another. Do the same for $C_3 \times C_3$. Then hide the names. What can you still say about the groups?
   - *Afterwards the reader can* draw the subgroups of a small group with their inclusions
   - *Afterwards the reader can* recognise cyclic groups of prime power order from the picture
   - *Afterwards the reader can* give two groups that the picture does not tell apart
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](#cyclic): The subgroups of a cyclic group are arranged like divisors.
   - *Needs* [What is the order of a product of commuting elements?](#order-of-element): Commuting elements of coprime orders generate a cyclic group.
   - *Leads to* [When do intersection and join of subgroups distribute over each other?](#subgroups): A law for intersections and joins that decides whether a finite group is cyclic.
   - *Leads to* [How much must two subspaces share?](linear.md#dimension): The pattern of the subspaces of a space of finite dimension remembers the dimension. It is the number of steps in a longest chain.
   - *For the writer:* The pair of order sixteen consists of $C_8 \times C_2$ and the group with $a^8 = b^2 = e$ and $bab^{-1} = a^5$. Write the elements of both as $a^ib^j$. Then the same eleven sets of pairs $(i,j)$ are the subgroups. Show this list. For the groups whose subgroups are arranged like subsets keep the proof with two smallest subgroups, since Ore's theorem comes later. Leave out what the tables say about normal subgroups.
5. **When do intersection and join of subgroups distribute over each other?** *(tangent)* **Exists:** `dev.grp.order.ore-locally-cyclic.two-sides`. 2 atoms.
   - *Answer:* Exactly when any finitely many elements lie in one cyclic subgroup. For a finite group this says that it is cyclic. One inequality holds in every group. The other fails as soon as the group has a section that is a product of two groups of the same prime order.
   - *Opening:* For sets, $A \cap (B \cup C)$ is always $(A \cap B) \cup (A \cap C)$. Replace the sets by the three subgroups of order two in $C_2 \times C_2$, and the union by the subgroup generated. What becomes of the two sides?
   - *Afterwards the reader can* test the distributive law on three subgroups
   - *Afterwards the reader can* prove that the subgroups of a cyclic group obey it
   - *Afterwards the reader can* follow Ore's proof that the law makes a group abelian
   - *Needs* [What does the pattern of subgroups remember of the group?](#subgroups): Subgroups as a lattice.
   - *Needs* [Which subgroups does a quotient have?](#homs): The law passes to quotients.
   - *Needs* [What does dividing out the kernel leave?](#homs): The last step takes a homomorphism onto $C_p \times C_p$, and the subgroups that contain its kernel.
   - *Needs* [How large is a product of two subgroups?](#fibres): The size of a product of two subgroups.
   - *Needs* [How does a matrix describe an abelian group?](#fg-abelian): A finitely generated abelian group that is not cyclic has a quotient $C_p \times C_p$.
   - *Needs* [What does a set of elements generate?](#subgroups): What commutes with the generators commutes with everything they generate.
   - *Leads to* [Which pictures are forbidden?](algebra.md#lattices): Whether a lattice obeys this law can be read from two small pictures that must not occur in it.
   - *For the writer:* The proof first puts two intersections into the centraliser of $a$. Say there that the elements which commute with $a$ form a subgroup.
6. **Which families of subgroups are closed under intersection and join?** *(tangent)* **Exists:** `dev.grp.order.normal-subgroup-lattice.which-survive`. 4 atoms.
   - *Answer:* The normal subgroups are, for any number of them, and so are the subgroups that a given set of automorphisms carries onto themselves. The subgroups of finite index are for finitely many at a time, at least one. The intersection of one or more finite subgroups is finite, and that of one or more abelian subgroups is abelian. The join is different: two finite subgroups can generate an infinite group, and two abelian ones a group that is not abelian.
   - *Opening:* Two subgroups have a certain property. Has it also the subgroup that they generate? Ask this for being normal, being of finite index, being finite and being abelian.
   - *Afterwards the reader can* prove that a family of subgroups is closed under joins, or give two members whose join falls out
   - *Afterwards the reader can* bound the index of an intersection
   - *Afterwards the reader can* carry subgroups along a homomorphism, and say what happens to intersections and joins
   - *Needs* [What does the pattern of subgroups remember of the group?](#subgroups): Meets and joins of subgroups.
   - *Needs* [How is normality tested without testing everything?](#quotient-group): Products and intersections of normal subgroups.
   - *Needs* [Which subgroups does a quotient have?](#homs): Images and preimages of subgroups.
   - *Needs* [When does a subgroup of small index force a nontrivial normal one?](#index): A subgroup of finite index contains a normal one of finite index.
   - *Needs* [How do indices multiply and intersect?](#index): The index of an intersection is at most the product of the indices.
   - *Leads to* [How few open sets does one have to name?](topology.md#without-distance): The intersection of finitely many open sets is open, and that of infinitely many need not be. In the same way infinitely many subgroups of finite index can have an intersection of infinite index. The cosets of the subgroups of finite index are a base of a topology on the group.
   - *Leads to* [When can a map be undone as well as possible?](algebra.md#two-orders): The sentence $f(A) \subseteq B$ if and only if $A \subseteq f^{-1}(B)$ was enough to show that images respect joins. There the same argument covers rounding down and "if, then", and one learns when a map that respects joins must have such a partner.
   - *For the writer:* The selected proof on finite index settles the normal subgroup inside. For the intersection send $g(H \cap K)$ to the pair $(gH, gK)$, which loses nothing.

## The same number over every point

Cosets, orbits and fixed points: one map with equal fibres, met again and again. The first inquiry of the library lives here.

<a id="fibres"></a>

### Why is something counted the same number of times over every point?

Because one subgroup moves each fibre about, freely and leaving nothing out. This is shown here for three maps, and only for the points that are reached. For the map from $G$ to the cosets of $H$ the subgroup is $H$, for the map to an orbit it is the stabiliser $G_x$, and for multiplying two subgroups it is $H \cap K$. A fibre is therefore a copy of a subgroup that has lost its identity, and in the finite case its size is the number one divides by. A quotient in a formula suggests such a map, but does not yet give one.

*What belongs here.* A reading belongs if its subject is a fibre of a map made from a group: why the fibres are alike, what a fibre is, or what remains when they cannot be counted. Sums over unequal fibres belong to orbit counting and to double cosets under the index. Multiplying the fibres themselves belongs to quotient groups.

1. **Why do all the cosets of a subgroup have the same size?** **Exists:** `dev.grp.cosets.lagrange.equal-cosets`. 7 atoms.
   - *Answer:* Multiplication by $g$ carries $H$ onto $gH$ and can be undone, so every coset is a copy of $H$. This half is true for any subset. That two copies are equal or do not meet is the other half, and there one uses that $H$ is a subgroup.
   - *Opening:* The multiples of three slide along the number line and only three sets ever appear. In $S_3$, a far less orderly group, the same happens with $\lbrace e, (1\,2) \rbrace$.
   - *Afterwards the reader can* prove Lagrange's theorem, and say what becomes of each half of the proof for a subset that is not a subgroup. The shifts of $\{0,1\}$ in $\mathbb Z$ by $0$ and by $1$ meet without being equal, while any two shifts of the set of odd integers are equal or do not meet
   - *Afterwards the reader can* decide from $a^{-1}b$ alone whether $aH$ and $bH$ are the same coset
   - *Afterwards the reader can* explain why a divisor of $|G|$ need not be the order of a subgroup
   - *Needs* [How does one recognise a subgroup?](#subgroups): What a subgroup is, and how one is recognised.
   - *Helped by* [Why does the order of an element divide the order of a finite group?](#order-of-element): The case of the powers of one element, drawn as circles.
   - *Leads to* [How do you count orbits when the stabilisers differ?](#orbit-counting): There the pieces are orbits, which can differ in size, and the count becomes an average.
   - *For the writer:* Prove on the page that a subgroup $H$ of index two contains every square: if $g$ is not in $H$, multiplying by $g$ exchanges the two cosets. All eight three-cycles of $A_4$ are squares.
2. **Why are the fibres of an orbit map cosets?** **Exists:** `dev.grp.actions.orbit-map.fibres-are-cosets`. 4 atoms.
   - *Answer:* If $g$ and $h$ both carry $x$ to $y$, then $h^{-1}g$ leaves $x$ alone. So one solution $h$ gives them all as the coset $hG_x$, and every point that is reached at all is reached equally often.
   - *Opening:* Ask each of the six permutations of $1, 2, 3$ only where it sends $1$. The answers form three piles of two, and only one of the piles is a subgroup.
   - *Afterwards the reader can* find every element that carries $x$ to $y$ from a single one
   - *Afterwards the reader can* for a finite group of known order compute the size of an orbit from a stabiliser and the other way round, and for any group match the orbit with the cosets of the stabiliser
   - *Afterwards the reader can* recognise the fibres of a homomorphism and the conjugators of two elements as the same theorem
   - *Afterwards the reader can* explain why the count can break if moves cannot be undone
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The answer is stated with cosets, and the count uses that they have one size.
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): Let the space of a covering be path connected. The loops at a point below permute the sheets above it, and those that leave one sheet in place form a subgroup of the fundamental group. The sheets correspond to its cosets.
3. **How large is a product of two subgroups?** **Exists:** `dev.grp.cosets.product-formula.size`. 3 atoms.
   - *Answer:* $HK$ is a union of cosets of $K$, one for each coset of $H \cap K$ in $H$, so $|HK|\,|H \cap K| = |H|\,|K|$. The formula holds whether or not $HK$ is a subgroup, and sometimes a count decides it: if $|HK|$ does not divide the order of the group, $HK$ is no subgroup.
   - *Opening:* In $S_3$ two different subgroups of order two give four products, and no subgroup of $S_3$ has four elements.
   - *Afterwards the reader can* prove the formula by cutting $HK$ into cosets of $K$
   - *Afterwards the reader can* show by a count that two large subgroups must meet, or that they fill the group
   - *Afterwards the reader can* decide whether $HK$ is a subgroup by comparing it with $KH$
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The proof counts equal cosets of $K$ inside $HK$.
4. **How many ways can an element of $HK$ be written?** **Exists:** `dev.grp.cosets.product-formula.ambiguity`. 3 atoms.
   - *Answer:* Exactly $|H \cap K|$ ways, whichever element it is: from $hk$ one passes to $(hx)(x^{-1}k)$ with $x$ in both subgroups, and there is no other way. This is what the division in the product formula counts.
   - *Opening:* Multiply $A_3$ by itself. Nine products give three elements, and each comes up exactly three times.
   - *Afterwards the reader can* find all the ways of writing an element of $HK$ from one of them
   - *Afterwards the reader can* say where each hypothesis of the product formula is spent, and show the count going wrong for a subset
   - *Afterwards the reader can* see the product as an orbit of $H \times K$, and so recognise the formula as orbit and stabiliser again
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): The last section reads the count as an orbit with its stabiliser.
   - *Needs* [How large is a product of two subgroups?](#fibres): The formula is taken as known, and the question is what its denominator means.
   - *Leads to* [In how many ways can an element of a double coset be written?](#index): Put a fixed $g$ between $h$ and $k$. The fibres over the products $hgk$ still have one size, that of $H\cap gKg^{-1}$. With another $g$ it may be another one.
   - *Leads to* [How many solutions does a system of linear equations have?](linear.md#elimination): One solution of a linear system gives all the others by adding the kernel, for the same reason.
   - *Leads to* [What changes over a ring?](linear.md#tensors): In $hk = (hx)(x^{-1}k)$ a common element crosses the gap. Over a ring that need not be commutative this becomes a rule, $mr \otimes n = m \otimes rn$. So the scalar acts on the right of one and on the left of the other.
5. **What survives of the product formula without finiteness?** **Exists:** `dev.grp.cosets.product-formula.without-finiteness`. 3 atoms.
   - *Answer:* The matching of cosets survives: $h(H \cap K) \mapsto hK$ is one to one in every group. The fibres of the multiplication are still copies of $H \cap K$. What fails is dividing by an infinite number. Read with indices, the matching gives $[H : H \cap K] \le [G : K]$. It reaches every coset of $K$ exactly when $HK=G$. So if $[G:K]$ is finite, equality means $HK = G$. If it is infinite, the two sizes can agree without that.
   - *Opening:* Put $6\mathbb{Z}$ and $10\mathbb{Z}$ into the product formula. Every number on the page becomes infinite, and yet something true about $2\mathbb{Z}$ and $30\mathbb{Z}$ is still in sight.
   - *Afterwards the reader can* separate the part of a proof that matches from the part that counts
   - *Afterwards the reader can* bound the index of an intersection, and say when the bound is reached
   - *Afterwards the reader can* produce an infinite group in which equal indices do not force $HK = G$
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): Indices multiply along a chain of subgroups.
   - *Needs* [How large is a product of two subgroups?](#fibres): The matching is the first half of the proof given there.
   - *Helped by* [How many ways can an element of $HK$ be written?](#fibres): The fibres are matched there, and that proof never counts.
   - *Leads to* [How do indices multiply and intersect?](#index): The bound is applied again and again, to several subgroups at once.
   - *Leads to* [How much must two subspaces share?](linear.md#dimension): For subspaces the matching also respects sums and multiples, so $U/(U \cap W)$ and $(U+W)/W$ are isomorphic. In finite dimension one compares their dimensions and has a formula that adds where the product formula multiplies.
   - *Leads to* [When do two flat pieces of a space meet?](geometry.md#affine): The cosets $aH$ and $bK$ meet exactly when $a^{-1}b$ lies in $HK$, and then in one coset of $H \cap K$. For lines and planes this is the test whether they meet: the shift between them must lie in the sum of their directions.
6. **What is left of a group if we keep only how it moves itself?** *(bridge)* **Exists:** `dev.grp.actions.torsors.fibre-of-multiplication`. 6 atoms.
   - *Answer:* Forget the multiplication and keep only how the group moves its own elements. What is left is a set that is not empty, on which the group acts so that exactly one element carries any point to any other. Such a set is called a torsor. Choose any point as origin and it becomes the group. Two choices differ by one element. Differences make sense before any choice, positions do not.
   - *Opening:* Fix an element $g$ of $HK$. The ways of writing it as $hk$ are as many as the elements of $H \cap K$, and look alike from each of themselves. Is this set a coset of some subgroup of $H \times K$?
   - *Afterwards the reader can* recognise a torsor among cosets, transporters, solutions of a linear equation and ordered bases
   - *Afterwards the reader can* turn a torsor into a group by choosing an origin, and say what changes with the choice
   - *Afterwards the reader can* explain why a section of a family of torsors is a choice of origin in every fibre at once
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): Transporters are the first examples.
   - *Needs* [How many ways can an element of $HK$ be written?](#fibres): The motivating fibre is the set of ways to write one element of $HK$.
   - *Leads to* [When does a family give every vector exactly one name?](linear.md#basis): The ordered bases of $F^n$ are a torsor for the invertible matrices, so any one of them can serve as the origin. There one sees what is gained by choosing one: every vector gets exactly one list of coordinates.
   - *Leads to* [What makes a section a homomorphism?](#complements): A section is a choice of origin in each coset, and one asks whether the choices can be made to multiply.
   - Joins: [What does a choice of basis let one say, and what does it hide?](linear.md#basis)
7. **When do two subgroups permute?** *(tangent)* **Exists:** `dev.grp.cosets.product-formula.permute`. 6 atoms.
   - *Answer:* Exactly when $HK$ is a subgroup, and normality of either is enough but not necessary. When they do permute, products behave as joins, and an intermediate subgroup splits along the same two factors.
   - *Opening:* In $D_4$ the subgroup generated by one reflection permutes with some subgroups and not with others. What does $HK = KH$ promise, if elements of $H$ and $K$ need not commute?
   - *Afterwards the reader can* use Dedekind's law to split a subgroup that lies between $H$ and $HK$
   - *Afterwards the reader can* show in $D_4$ that the law for joins, $(H\vee K)\cap L=H\vee(K\cap L)$, can fail even with $H\le L$ when $H$ and $K$ do not permute
   - *Afterwards the reader can* prove that a maximal subgroup which permutes with its conjugates is normal
   - *Needs* [How large is a product of two subgroups?](#fibres): It asks when $HK$ is a subgroup, and answers with $HK = KH$.
   - *Needs* [When do blocks multiply?](#quotient-group): What it means that a subgroup is normal.
   - *Leads to* [What can be reached from a few vectors?](linear.md#adding-scaling): Two subspaces always permute, because addition does not ask for an order. So everything that they reach together is one sum $u + w$.
   - *Leads to* [When do two quotients of a thing make up the whole?](algebra.md#structures): Go from $x$ to $xh$ and then to $xhk$. The two orders of steps always reach the same places exactly when $HK = KH$. The other page asks this for two ways of sorting into classes, and finds the reason for normal subgroups.
8. **What does one gain by choosing a point in every coset?** *(tangent)* **Exists:** `dev.grp.cosets.transversals.coordinates`. 4 atoms.
   - *Answer:* Coordinates. Every element of $G$ is $th$ in one way only, and choices for a chain of subgroups multiply to a choice for the whole chain. The price is that the chosen points need not form a subgroup, and that the coordinates of a product need not be the products of the coordinates.
   - *Opening:* An hour and a number of minutes from $0$ to $59$ name each minute of the day once. The whole hours are a subgroup, the sixty numbers are chosen points in its cosets, and adding two times makes the minutes carry.
   - *Afterwards the reader can* choose a transversal, and write any element in the coordinates it gives
   - *Afterwards the reader can* build a transversal of $K$ in $G$ from one of $H$ in $G$ and one of $K$ in $H$
   - *Afterwards the reader can* say what a transversal must satisfy to be a subgroup, and show one that cannot be
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): One point is chosen in each coset.
   - *Helped by* [How many ways can an element of $HK$ be written?](#fibres): The factorisation of $HK$ through a transversal is a fourth proof of the count.
   - *Leads to* [What is a complement?](#complements): If the subgroup divided out is normal, a transversal that is a subgroup is a complement, and that is a rare gift.
   - *Leads to* [What does a section fail by?](#cocycle): The carry is what the choice leaves behind.
   - *Leads to* [What happens if the digits go on to the left?](numbers.md#approximations): You have used such a choice since you learned to write numbers. The digits $0$ to $9$ are chosen points in the cosets of $10\mathbb{Z}$, the chain goes on with $100\mathbb{Z}$, and carrying is the price.

<a id="coset-actions"></a>

### What does a group look like through its action on the cosets of a subgroup?

Through $G/H$ one sees $G$ modulo the core of $H$, and nothing else is transitive: every transitive action is the action on the cosets of a point stabiliser. Two subgroups give the same action exactly when they are conjugate. So to know the ways in which $G$ can act is to know its subgroups up to conjugacy.

*What belongs here.* A reading belongs if its subject is the action of $G$ on $G/H$ itself: which actions arise so, when two are the same, what the action hides, and what maps lead out of it. What follows from the size of $G/H$ belongs to the index. Other actions, such as conjugation, are used here only as examples.

1. **Is every transitive action an action on cosets?** **Exists:** `dev.grp.actions.coset-action.every-transitive-action`. 4 atoms.
   - *Answer:* Yes. The bijection $gG_x \mapsto g \cdot x$ respects the action, so a transitive action is known completely as soon as one stabiliser is known.
   - *Opening:* The rotations of a cube move its faces, its corners and its four long diagonals. From which subgroup can each of the three pictures be recovered?
   - *Afterwards the reader can* check that left multiplication on left cosets is well defined, and show where it breaks on right cosets
   - *Afterwards the reader can* find the stabiliser of the coset $aH$
   - *Afterwards the reader can* describe a given transitive action by a subgroup, starting from any point
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): The bijection between cosets and points of an orbit is proved there. Here it is shown to respect the action.
   - *Leads to* [What does the action on cosets forget?](#coset-actions): Each coset has its stabiliser. Which elements leave all cosets where they are?
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): Let $X$ be path connected and $p\colon E\to X$ a covering with non-empty path connected $E$. The loops at a point $x$ move the points of $E$ over $x$. There is at least one, and the action is transitive. So after the choice of one of these points they match the cosets of a subgroup of $\pi_1(X,x)$.
   - *For the writer:* Show the first proof only up to the stabilisers, and of the examples only the stabilisers and the maps from cosets to points. Kernels belong to the next reading, automorphisms to the one on maps.
2. **What does the action on cosets forget?** **Exists:** `dev.grp.actions.coset-spaces.kernel-is-the-core`. 6 atoms.
   - *Answer:* The elements that lie in every conjugate of $H$. They form the core, the largest normal subgroup of $G$ inside $H$. When $H$ is trivial nothing is forgotten, which is Cayley's theorem. When $H$ is normal, all of $H$ is.
   - *Opening:* $S_4$ acts on the three ways of splitting four things into two pairs. Four of its elements move nothing. Which four, and how could one have known from the stabiliser of a single splitting?
   - *Afterwards the reader can* compute the kernel of a transitive action from one stabiliser
   - *Afterwards the reader can* prove Cayley's theorem, and place it between the two extreme cases
   - *Afterwards the reader can* turn a faithful transitive action on $n$ points into a subgroup of index $n$ with trivial core, and back
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): The stabiliser of $aH$ is $aHa^{-1}$.
   - *Needs* [How do the cosets form a group?](#quotient-group): The group modulo the kernel acts, and nothing in it but the identity acts trivially.
   - *Helped by* [What does dividing out the kernel leave?](#homs): It says what $G$ modulo the core is.
   - *Leads to* [When does a subgroup of small index force a nontrivial normal one?](#index): The image lies in a group of order $n!$, and arithmetic begins.
   - *Leads to* [When does a field have only one place in every larger one?](fields.md#places-for-a-field): In a finite Galois extension of $K$ let $M$ be the field of the elements that a subgroup $H$ fixes. The smallest normal extension of $K$ that contains $M$ is fixed by the core of $H$, the largest normal subgroup inside $H$.
3. **When do two subgroups give the same action?** **Exists:** `dev.grp.actions.coset-spaces.conjugate-subgroups`. 5 atoms.
   - *Answer:* Exactly when they are conjugate. Moving to another point of an orbit conjugates the stabiliser, and that is the only freedom there is.
   - *Opening:* $S_3$ has three subgroups of order two. Let it act on the cosets of each. Are these three actions or one?
   - *Afterwards the reader can* list the transitive actions of a small group from its subgroups
   - *Afterwards the reader can* decide whether two transitive actions are the same after renaming the points
   - *Afterwards the reader can* explain why isomorphic subgroups can give different actions
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): Each action is replaced by the cosets of a stabiliser.
   - *Leads to* [Why is there no preferred square root of minus one?](fields.md#places-for-a-field): The automorphisms over $K$ of the field generated by all roots of an irreducible polynomial can carry each root $a$ to each root $b$. So the stabilisers of $a$ and $b$ are conjugate, and $K(a)$ is carried onto $K(b)$.
4. **Which maps respect the action?** **Exists:** `dev.grp.actions.maps-between-coset-spaces.which-maps`. 4 atoms.
   - *Answer:* A map out of $G/H$ that respects the action is decided by the image of the coset $H$, and that image may be any point which $H$ leaves alone. So maps out of $G/H$ are fixed points of $H$. The symmetries of $G/H$ are the maps $gH \mapsto gn^{-1}H$ with $n$ in the normaliser of $H$, and they form the group $N_G(H)/H$.
   - *Opening:* The group of the square acts on the four corners. Which ways of exchanging corners commute with every symmetry of the square?
   - *Afterwards the reader can* find every equivariant map between two coset spaces by looking for fixed cosets, also when one starts from another coset $aH$, which is fixed by $aHa^{-1}$
   - *Afterwards the reader can* compute the automorphisms of a transitive action
   - *Afterwards the reader can* recognise the normality of $H$ in the action on $G/H$
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): The target may be replaced by cosets, orbit by orbit.
   - *Needs* [When do two subgroups give the same action?](#coset-actions): Stabilisers can only grow along such a map.
   - *Needs* [How do the cosets form a group?](#quotient-group): The normaliser modulo $H$ is a group.
   - *Leads to* [What does a prime see of a group action?](#fixed-points): Fixed points are now worth counting, for each of them is a map.
   - *Leads to* [What are presheaves for?](categories.md#yoneda-density): Let $G$ act on itself by left multiplication, and on $Y$. For each $y$ in $Y$ exactly one equivariant map $G\to Y$ sends $e$ to $y$. This is Yoneda's lemma for the category with one object whose arrows are the elements of $G$.
5. **What does Cayley's embedding look like among all permutations?** *(tangent)* **Exists:** `dev.grp.actions.regular.two-translations`. 3 atoms.
   - *Answer:* The left translations are a copy of $G$ in $\mathrm{Sym}(G)$ that moves every point freely and reaches every other. The right translations are a second copy, and each of the two is everything that commutes with the other.
   - *Opening:* Write the multiplication table of $S_3$. Its rows are permutations and so are its columns. Every row permutation commutes with every column permutation, although the elements of $S_3$ do not all commute.
   - *Afterwards the reader can* recognise a regular action, and carry it to left multiplication by choosing a point
   - *Afterwards the reader can* prove that a permutation commuting with all left translations is a right translation
   - *Needs* [What does the action on cosets forget?](#coset-actions): Cayley's theorem is proved there.
   - *Helped by* [Which maps respect the action?](#coset-actions): The right translations are the automorphisms of the action, computed there in general.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](#fibres): A regular action is a torsor, looked at from inside the permutations.
   - *Leads to* [When does one vector carry the whole operator?](linear.md#annihilate): A map that commutes with all left translations is known from its value at $e$. An operator that commutes with $T$ is known from its value at $v$, if $v, Tv, T^2v, \dots$ span the space. Then it is a polynomial in $T$.
6. **What is an arbitrary action made of?** *(tangent)* **Exists:** `dev.grp.actions.decomposition-into-orbits.pieces`. 2 atoms.
   - *Answer:* Of coset spaces side by side, one for each orbit. Two actions are the same exactly when each class of conjugate subgroups occurs equally often among the stabilisers, one orbit counted once.
   - *Opening:* In how many ways can $S_3$ act on four points, if one does not care how the points are named? There are only four transitive actions to build with, of sizes $1$, $2$, $3$ and $6$.
   - *Afterwards the reader can* split an action into orbits, and name each by a subgroup
   - *Afterwards the reader can* count the actions of a small group on a given number of points, up to renaming the points
   - *Afterwards the reader can* explain why equal numbers of fixed points for every element are not enough to make two actions the same
   - *Needs* [When do two subgroups give the same action?](#coset-actions): It classifies the pieces.
   - *Leads to* [Can what a group keeps always be split off?](#complete-reducibility): Actions of a finite group on complex vector spaces of finite dimension by linear maps also fall into simplest pieces, but there the reason is an average.
   - *Leads to* [When have two collections the same number of elements?](combinatorics.md#counting-means): A finite set is known, up to a matching, by one number. A finite set on which a finite group acts is known by several numbers, one for each class of conjugate subgroups.

<a id="orbit-counting"></a>

### How does one count things that a group confuses?

By an average. Let a finite group $G$ act on a finite set $X$. Then $|X|/|G|$ is the number of orbits only if every orbit is as large as the group. In general one counts the pairs of an element and a point it fixes, once by elements and once by points, and finds that the number of orbits is the mean number of fixed points.

*What belongs here.* A reading belongs if it counts orbits, or reads something from the number of them. Sizes of single orbits belong to the fibres. What the sizes say modulo a prime belongs to fixed points.

1. **How do you count orbits when the stabilisers differ?** **Exists:** `dev.grp.actions.burnside.counting-orbits`. 4 atoms.
   - *Answer:* Let a finite group act on a finite set. Give each point the weight $1/|\text{its orbit}|$, which is $|G_x|/|G|$, and add. The sum of the stabilisers counts the pairs $(g, x)$ with $g \cdot x = x$, and counted the other way it is the sum of the fixed points.
   - *Opening:* Colour the corners of a square in two colours. There are sixteen colourings and four rotations, and yet there are more than four kinds. Which colourings spoil the division?
   - *Afterwards the reader can* prove the formula by counting pairs in two ways
   - *Afterwards the reader can* count orbits in a small case, with a check by listing
   - *Afterwards the reader can* say why $|X|/|G|$ is never too large, and when it is exact
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): The size of an orbit is the index of a stabiliser.
   - *Leads to* [Can what a group keeps always be split off?](#complete-reducibility): On the real functions on $X$ the average of the operators of all group elements is a projection onto the functions that are constant on orbits. Its trace is the number of orbits, and also the mean number of fixed points.
2. **How many necklaces, bracelets and coloured cubes are there?** **Exists:** `dev.grp.actions.orbit-counting.colourings`. 6 atoms.
   - *Answer:* A symmetry fixes a colouring exactly when each of its cycles has one colour, so it fixes $k$ to the number of its cycles. The count is a polynomial in the number of colours, and it is found by sorting the symmetries by cycles.
   - *Opening:* In how many ways can one write the numbers one to six on the faces of a cube, each once and in any arrangement, if turned cubes count as the same? In how many ways can one paint each face black or white? A rotation other than the identity never leaves a numbered cube as it was, but it may leave a painted cube unchanged. So only the first count is a plain division.
   - *Afterwards the reader can* find the cycles of each symmetry of a figure, and from them the number of colourings
   - *Afterwards the reader can* count necklaces of any length with Euler's function
   - *Afterwards the reader can* count bracelets, and say where the parity of the length enters
   - *Needs* [How do you count orbits when the stabilisers differ?](#orbit-counting): The formula is applied, not proved.
   - *Needs* [When do the powers of an element come back?](#order-of-element): The rotation by $j$ beads out of $n$ has order $n/\gcd(n, j)$, and this is the length of its cycles.
   - *Needs* [Which counts betray a cyclic group?](#cyclic): For each divisor $d$ of $n$ exactly $\varphi(d)$ rotations have order $d$.
   - *Leads to* [How many shapes are left when the names are taken away?](combinatorics.md#generating): On ten named points there are $100\,000\,000$ trees, and without names only $106$ shapes are left. Dividing by $10!$ does not give this number. What does it count, and how does one find the shapes?
3. **How many conjugates has a subgroup or an element?** **Exists:** `dev.grp.actions.orbit-counting.conjugates`. 5 atoms.
   - *Answer:* As many as the cosets of what leaves it alone: the centraliser for an element, the normaliser for a subgroup. Hence the conjugates of a proper subgroup are too few to fill a finite group.
   - *Opening:* A subgroup $H$ and its conjugates all contain the identity. Could they still cover the whole group between them? In the group of the rotations of space that fix a given point, the rotations about one axis through this point and their conjugates do.
   - *Afterwards the reader can* compute the size of a conjugacy class from a centraliser
   - *Afterwards the reader can* prove that the conjugates of a proper subgroup do not cover a finite group, and name the infinite group that breaks this
   - *Afterwards the reader can* find, in any transitive action of a finite group on two points or more, an element that moves every point
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): Conjugation is an action, and the stabiliser gets a name.
   - *Needs* [How do you count orbits when the stabilisers differ?](#orbit-counting): The mean number of fixed points is one, and the identity fixes more. So some element fixes none.
   - *Leads to* [What does the group of an equation know about its factors modulo a prime?](numbers.md#frobenius): Let an irreducible polynomial with integer coefficients have degree at least $2$. Some element of its Galois group moves every root. By a theorem of Chebotarev it belongs, up to conjugation, to infinitely many primes. Apart from finitely many primes, a root modulo $p$ would be a root that this element leaves in place. So there are infinitely many primes modulo which the polynomial has no root.
   - *Leads to* [What does an orthogonal map look like?](linear.md#spectral): That every rotation of a ball has an axis was only quoted here, and it is why the conjugates of one subgroup fill the whole group. There it is proved in a few lines, with a sign that depends on the dimension three being odd.
4. **How likely is it that two elements commute?** *(tangent)* **Exists:** `dev.grp.actions.orbit-counting.commuting`. 5 atoms.
   - *Answer:* Draw two elements of a finite group independently, each with the same chance. They commute with a probability that is the number of classes divided by the order of the group. If the group is not abelian it is at most five eighths. Up to isomorphism only finitely many finite groups have a given number of classes.
   - *Opening:* Pick two symmetries of a square at random, independently and each with the same chance. They commute with probability exactly $5/8$. No finite group comes closer to being abelian without being so.
   - *Afterwards the reader can* count commuting pairs through conjugacy classes
   - *Afterwards the reader can* prove the bound of five eighths, and say when it is reached
   - *Afterwards the reader can* find, up to isomorphism, all finite groups with at most three classes
   - *Needs* [How do you count orbits when the stabilisers differ?](#orbit-counting): It is the count of orbits for conjugation.
   - *Needs* [How many conjugates has a subgroup or an element?](#orbit-counting): Class sizes are indices of centralisers.
   - *Needs* [When may an argument pass from the quotient to the group?](#quotient-group): The centre of a non-abelian group has index at least four.
   - *Leads to* [What does one learn by counting the same thing twice?](combinatorics.md#counting-means): The table of commuting pairs is the same by rows and by columns. In other tables the rows and the columns may be filled differently, but the total is the same, and one learns from both. If a table has $m$ rows with at least $a$ marks each and $n$ columns with at most $b$ each, then $am \le bn$.
   - *Leads to* [What does a form say without lengths?](linear.md#nearest): If the centre has index $4$, two elements commute exactly when $x_1y_2 - x_2y_1 = 0$ in the field with two elements. Here $(x_1, x_2)$ and $(y_1, y_2)$ are their classes modulo the centre, under an isomorphism of the quotient with the pairs of zeros and ones. For this form every vector is perpendicular to itself, as every element commutes with itself.
5. **What becomes of a conjugacy class that lies in a normal subgroup?** *(tangent)* **Exists:** `dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup`. 5 atoms.
   - *Answer:* Let $x$ lie in $N \trianglelefteq G$. Its class in $G$ lies in $N$ and falls into classes of $N$, all of one size, which $G$ permutes transitively. Their number is $[G : N\,C_G(x)]$. If $N$ has prime index $p$, there are only two cases: the class stays whole, or it falls into $p$ pieces.
   - *Opening:* The eight three-cycles of $S_4$ are one class. In $A_4$ they are two classes of four, and a three-cycle is no longer conjugate to its inverse.
   - *Afterwards the reader can* decide from a centraliser whether a class splits
   - *Afterwards the reader can* find the classes of $A_n$ for small $n$ from those of $S_n$
   - *Afterwards the reader can* show that a normal subgroup of a finite group $G$ is central if its order is the smallest prime that divides $|G|$
   - *Needs* [How many conjugates has a subgroup or an element?](#orbit-counting): The size of a class is an index.
   - *Needs* [What do centralisers and normalisers hold?](#quotient-group): The product of a subgroup and a normal one is a subgroup.
   - *Needs* [What does the diamond of subgroups say?](#homs): The index of $N$ in $N\,C_G(x)$, seen inside the centraliser.
   - *Helped by* [When do blocks multiply?](#quotient-group): A normal subgroup is a union of classes.
   - *Leads to* [What remains of the symmetry when the base grows?](fields.md#symmetric-extension): An irreducible polynomial with different roots may fall apart over a larger normal extension. All its irreducible factors there have the same degree, because the roots are an orbit of a group and the roots of one irreducible factor are an orbit of a normal subgroup.

<a id="index"></a>

### What does the index of a subgroup control?

How far $H$ can be from normal, and how far apart two subgroups can lie. The index is the number of points on which $G$ acts, so a small index leaves the group little room: at index two there is no room at all, at the smallest prime that divides a finite $|G|$ still none, and at finite index $n$ the subgroup $H$ contains a subgroup that is normal in $G$ and whose index in $G$ divides $n!$.

*What belongs here.* A reading belongs if it draws a conclusion from the number $[G:H]$ alone, or from two such numbers. Why the cosets are equal belongs to the fibres, and what the action on them is belongs to coset actions.

1. **How do indices multiply and intersect?** **Exists:** `dev.grp.cosets.index.multiply-and-meet`. 4 atoms.
   - *Answer:* Along a chain they multiply. Across two subgroups the index of the intersection is at most the product, because a coset of $H \cap K$ is known from the coset of $H$ and the coset of $K$ in which it lies. Coprime indices reach the bound.
   - *Opening:* A number is known modulo $4$ and modulo $6$. How much is known about it? Modulo $12$, not modulo $24$. With $3$ and $4$ nothing is lost.
   - *Afterwards the reader can* bound the index of an intersection, and decide when the bound is reached
   - *Afterwards the reader can* conclude $G = HK$ from two coprime indices
   - *Afterwards the reader can* show that finitely many subgroups of finite index still meet in one, and that infinitely many need not
   - *Needs* [What survives of the product formula without finiteness?](#fibres): One index bounds another through a matching of cosets, and indices multiply along a chain.
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): Modulo $4$ and $6$ only $12$ of the $24$ pairs of remainders occur. There one finds which ones, also for two ideals $I$ and $J$ of a ring. The remainders $r$ and $s$ occur together exactly when $r - s$ lies in $I + J$.
2. **Why is a subgroup of index two normal?** **Exists:** `dev.grp.cosets.index-two.one-other-coset`. 5 atoms.
   - *Answer:* Because there is nothing to choose. One coset is $H$, so the other is everything else, on the left as on the right. An element is then even or odd, products obey the rule of signs, and every square lies in $H$.
   - *Opening:* Half of the symmetries of a square keep its face up, half of the permutations of four letters are even. Why does a half always behave like the even numbers?
   - *Afterwards the reader can* prove normality at index two in one line, and show that the line fails at index three
   - *Afterwards the reader can* use squares to show that a group has no subgroup of index two
   - *Afterwards the reader can* show that a subgroup of index two cuts every other subgroup in half or not at all
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): Two cosets, left and right.
   - *Helped by* [When do blocks multiply?](#quotient-group): It says what normality is good for.
   - *Leads to* [What does a linear map do to every volume?](linear.md#determinant): The invertible real matrices of one size, at least $1$, with positive determinant form a subgroup of index two. The matrices in the other coset change the sign of every signed volume that is not zero.
   - *Leads to* [What does a subspace become among the measurements?](linear.md#dual): Every subgroup of index two contains all squares. Divide by the subgroup that they generate. This leaves a vector space over the field with two elements, and the subgroups become its hyperplanes. In dimension $d$ there are $2^d - 1$.
3. **When does a subgroup of small index force a nontrivial normal one?** **Exists:** `dev.grp.actions.n-factorial.small-index`. 4 atoms.
   - *Answer:* Let $H$ have the finite index $n > 1$ in $G$. If $G$ does not embed in $S_n$, for instance if $|G|$ is finite and does not divide $n!$, then $H$ contains a nontrivial normal subgroup of $G$. The action on $n$ cosets is a homomorphism into a group of order $n!$, so the core of $H$ has an index that is a multiple of $n$ and divides $n!$.
   - *Opening:* Suppose a group of order $36$ has a subgroup of order $9$. The group moves its four cosets, and four things can be moved in only $24$ ways. What does that force?
   - *Afterwards the reader can* bound the index of the core from above and below
   - *Afterwards the reader can* show that a group of given order is not simple by finding a subgroup of small index
   - *Afterwards the reader can* explain what the theorem leaves open at a given index
   - *Needs* [What does the action on cosets forget?](#coset-actions): The kernel of the action is the core of $H$.
   - *Leads to* [What does a number forbid?](#no-simple-order): With Sylow's theorem supplying the subgroups, whole lists of orders fall.
   - *Leads to* [Which permutations of the roots are symmetries?](fields.md#symmetric-extension): Let an irreducible polynomial have $n$ different roots. Choose one of them. In the group of the symmetries of all roots the elements that fix the chosen root form a subgroup of index $n$, and only the identity fixes all roots. So the group lies in $S_n$.
4. **Why is a subgroup of smallest prime index normal?** **Exists:** `dev.grp.actions.smallest-prime-index.image-or-orbits`. 4 atoms.
   - *Answer:* Let $p$ be the smallest prime that divides the order of a finite group $G$, and let $H$ have index $p$. Let $H$ act on its $p$ cosets. It fixes one and has $p - 1$ left, and no orbit can have a size between $1$ and $p$, because every orbit size divides $|H|$. So $H$ fixes them all, and that is normality.
   - *Opening:* Index two forces normality, index three does not: look at $S_3$. Yet in a group of order $15$ or $45$ index three does force it. What has changed?
   - *Afterwards the reader can* prove the theorem by the size of an image and again by the sizes of orbits, and say why the smallest prime means the smallest that divides the order of the group
   - *Afterwards the reader can* find the exact step at which each proof fails when a smaller prime divides $|G|$
   - *Afterwards the reader can* use the first proof at an index that is not prime
   - *Needs* [When does a subgroup of small index force a nontrivial normal one?](#index): The first proof is that bound with $p$ in place of $n$.
   - *Needs* [Which maps respect the action?](#coset-actions): The second reads normality from fixed cosets.
   - *Helped by* [Why is a subgroup of index two normal?](#index): The case $p = 2$, seen without any theory.
   - *Leads to* [When does a field have only one place in every larger one?](fields.md#places-for-a-field): An extension of degree two contains, with one root of an irreducible quadratic polynomial, the other root too. This is the case of index two for fields, and with $\sqrt[3]{2}$ one sees that degree three does not suffice.
5. **In how many ways can an element of a double coset be written?** **Exists:** `dev.grp.cosets.double-cosets.count`. 5 atoms.
   - *Answer:* An element of $HgK$ is $hgk$, with $g$ fixed, in $|H \cap gKg^{-1}|$ ways. This number can change with $g$. So the double cosets cut $G$ into pieces that may differ in size, $|G|$ is a sum over them, and the size of a piece need not divide $|G|$. If $H$ or $K$ is normal, all pieces have the same size.
   - *Opening:* Take $H = K = \lbrace e, (1\,2) \rbrace$ in $S_3$. The sets $HgK$ cut the six elements into a piece of two and a piece of four. Four does not divide six. What decides how large a piece is?
   - *Afterwards the reader can* compute the size of a double coset from an overlap with a conjugate
   - *Afterwards the reader can* write $|G|$ or $[G:K]$ as a sum over double cosets
   - *Afterwards the reader can* see $HgK$ as an orbit of $H\times K$ in $G$, and as the union of the cosets of $K$ in one orbit of $H$ on $G/K$
   - *Needs* [How many ways can an element of $HK$ be written?](#fibres): The same argument with $g = e$.
   - *Needs* [When do two subgroups give the same action?](#coset-actions): The subgroup that does the counting is an intersection with a conjugate.
   - *Leads to* [How do you count orbits when the stabilisers differ?](#orbit-counting): How many double cosets are there? Dividing no longer answers, and an average is one way that does.
   - *Leads to* [How many double cosets do the triangular matrices have?](#flags): For the invertible matrices and the triangular ones, the double cosets are numbered by permutations.
   - *Leads to* [When is elimination a factorisation?](linear.md#elimination): For the invertible upper triangular matrices over a field, each double coset contains exactly one permutation matrix. Elimination with exchanges of rows also writes a matrix with a permutation and two triangular factors. But one factor is lower triangular, and several permutations may serve.
   - *Leads to* [What is left when both bases are free?](linear.md#rank): Pairs $(P, Q)$ of invertible matrices move matrices by $A \mapsto PAQ^{-1}$, as $(h, k)$ carries $x$ to $hxk^{-1}$. The matrices of each rank form one orbit, and the sizes of the orbits can differ. Modulo $2$, for two rows and columns, $16 = 1 + 9 + 6$.

<a id="fixed-points"></a>

### When, and why, does a number prove that a thing is there?

When a remainder separates none from some. A finite set on which a group acts is a sum of orbits. If the group has prime power order, every orbit but a fixed point is a multiple of $p$, so the fixed points alone survive modulo $p$. To prove that a thing exists one chooses a group and a set in which a fixed point is that thing.

*What belongs here.* A reading belongs if a sum of orbit sizes is read modulo a prime and the remainder says that something exists or how many there are. Counting orbits is another question. The subgroups that the count produces have their own inquiry, on what is seen at one prime.

1. **What does a prime see of a group action?** **Exists:** `dev.grp.actions.fixed-point-congruence.modulo-p`. 6 atoms.
   - *Answer:* Only the fixed points. Let a group $G$ of order $p^n$ act on a finite set $X$. The orbits have sizes $1, p, p^2, \dots$, so $|X^G| \equiv |X| \pmod p$. Whichever side is known, the other follows modulo $p$. When both remainders are $0$ this alone does not show a fixed point, but if one is known, there are at least $p$.
   - *Opening:* A group of order $9$ acts on a set of $20$ points. Nothing more is said, and yet at least two of the points do not move.
   - *Afterwards the reader can* write the size of a set as a sum of orbit sizes, and strike out what a prime does not see
   - *Afterwards the reader can* use the congruence in each of its three directions, and say which one a problem calls for
   - *Afterwards the reader can* for any finite group acting on a finite set whose size is prime to $p$, find an orbit of size prime to $p$, and conclude that the order of its stabilisers is divisible by the full power of $p$ in the order of the group
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): The size of an orbit divides the order of the group.
   - *Leads to* [Why is there a subgroup of the full power of $p$?](#sylow): The orbit of size prime to $p$ is the key step in a proof that Sylow subgroups exist.
2. **How does turning a word round prove Cauchy's theorem?** **Exists:** `dev.grp.actions.cauchy.rotating-tuples`. 4 atoms.
   - *Answer:* Let $G$ be finite and let the prime $p$ divide $|G|$. Write $p$ elements in a ring with numbered places so that their product is $e$. Rings that differ by a turn count as different. There are $|G|^{p-1}$ of them, since the last element is forced by the others. If the first element is moved to the end, the product is conjugated, so it stays $e$. The fixed rings are the constant ones, which are the solutions of $x^p = e$. Their number is a multiple of $p$. One of them is $e$ itself, so there are others.
   - *Opening:* In a group of even order pair each element with its inverse. The identity is its own partner, so some other element is too, and it has order two. What replaces the pairing for the prime three?
   - *Afterwards the reader can* build the set and the group for which the fixed points are the elements sought
   - *Afterwards the reader can* prove Cauchy's theorem, and count the elements of order $p$ modulo $p$
   - *Afterwards the reader can* say what a ring of composite length still shows, and why it does not give an element of exactly that order, as four does not in $V_4$
   - *Needs* [What does a prime see of a group action?](#fixed-points): The count of fixed rings.
   - *Leads to* [In how many ways can one choose?](combinatorics.md#counting-means): How many rings with numbered places are there? The first $p - 1$ elements are free, and the last one is forced. There one learns to count words by asking which letters are free.
3. **What does a group learn by conjugating itself?** **Exists:** `dev.grp.actions.class-equation.conjugating-itself`. 7 atoms.
   - *Answer:* Its order is the size of its centre plus a sum of indices. The sizes alone can rule out normal subgroups, but a divisor of the order that is such a sum, with the identity counted in, need not be the order of a normal subgroup. In $S_3\times C_2$ the classes have the sizes $1,1,2,2,3,3$, and $4=1+3$ divides $12$, but there is no normal subgroup of order $4$. Its image in $S_3$ would be normal of order $2$ or $4$. In a nontrivial group of prime power order they force a centre with at least $p$ elements.
   - *Opening:* The class equation of $A_4$ is $12 = 1 + 3 + 4 + 4$. Could $A_4$ have a subgroup of order six? It would have index two, so it would be normal, so it would be a union of classes.
   - *Afterwards the reader can* write the class equation of a small group
   - *Afterwards the reader can* use class sizes to list the orders that remain possible for normal subgroups
   - *Afterwards the reader can* prove that a nontrivial finite $p$-group has a nontrivial centre, and that every nontrivial normal subgroup meets it in more than the identity
   - *Needs* [What does a prime see of a group action?](#fixed-points): The class equation is the orbit equation, and the centre is the set of fixed points.
   - *Needs* [Why is a subgroup of index two normal?](#index): A subgroup of index two is normal.
   - *Needs* [How do the cosets form a group?](#quotient-group): The chain of central steps is built by dividing by the centre.
   - *Needs* [When may an argument pass from the quotient to the group?](#quotient-group): A group that is cyclic modulo a central subgroup is abelian. This settles order $p^2$.
   - *Leads to* [How many commutators can one nest before nothing is left?](#nilpotent): Divide a finite $p$-group by its centre and begin again with the quotient, until the quotient is trivial. So the group is climbed in central steps. If each time one divides only by a central subgroup of order $p$, every step has order $p$.
   - *Leads to* [Can there be finite quaternions?](fields.md#finite-fields): In a finite ring with $1 \neq 0$ in which every element but $0$ has an inverse, the nonzero elements form a group. Its class equation, with an argument about divisors, proves that the multiplication is commutative.
4. **What do rings of beads know about prime numbers?** *(tangent)* **Exists:** `dev.grp.actions.lucas-congruence.rings-of-beads`. 4 atoms.
   - *Answer:* Fermat's congruence, Lucas's congruence and more. Number the places of a ring of $p$ beads and count the words before turned ones are put together. Turn such a ring, or the columns of an array with $p$ rows, and the arrangements that do not change are few and easily counted. For Lucas's congruence in full take $pa+r$ places with $0\le r<p$ and leave $r$ of them unturned. A choice of $pb+s$ places with $0\le s<p$ that does not change consists of $b$ whole columns and $s$ of the $r$ places. So modulo $p$ the number is $\binom ab\binom rs$, and one goes on with $a$ and $b$.
   - *Opening:* Put beads of three colours on five numbered places of a ring, in every way. Of the $243$ words, three have one colour only. The other $240$ fall into groups of five.
   - *Afterwards the reader can* prove $a^p \equiv a$ by turning words
   - *Afterwards the reader can* reduce a binomial coefficient modulo a prime, one digit at a time
   - *Afterwards the reader can* recognise a congruence modulo $p$ as a count of what does not move
   - *Needs* [What does a prime see of a group action?](#fixed-points): Each congruence is this one, with a set chosen.
   - *Helped by* [How does turning a word round prove Cauchy's theorem?](#fixed-points): Rings are turned there for the first time.
   - *Leads to* [Why does $p^2$ divide the numerator of $1+\frac12+\cdots+\frac1{p-1}$ for a prime $p\ge5$?](numbers.md#remainders): By turning columns one finds $\binom{2p}{p} \equiv 2$ modulo $p$. For primes $p \ge 5$ this holds even modulo $p^3$. And modulo $p$ every binomial coefficient can be computed from the digits of its two numbers in base $p$.
   - *Leads to* [When is the power of a sum the sum of the powers?](rings.md#first-rings): The congruence $\binom{pa}{pb} \equiv \binom ab$ has a second proof. Modulo $p$ one has $(1 + X)^{pa} = (1 + X^p)^a$. Compare the coefficients of $X^{pb}$. The factors $1 + X^p$ play the part of the columns.

## What may be set equal to one

Homomorphisms, normal subgroups and the maps that a quotient forces.

<a id="quotient-group"></a>

### When can the fibres themselves be multiplied, so that they form a group?

Exactly when they are the cosets of a normal subgroup. If a partition of a group lets blocks be multiplied, the block of $e$ is a normal subgroup $N$ and the others are its cosets. The blocks then form a group $G/N$, which is $G$ with $N$ set equal to one.

*What belongs here.* A reading belongs if it makes a group out of cosets, tests whether that can be done, or carries a statement between $G$ and $G/N$ or between $G$ and $N$. What a homomorphism does to a group is the next inquiry.

1. **When do blocks multiply?** **Exists:** `dev.grp.cosets.normal-subgroups.blocks-that-multiply`. 3 atoms.
   - *Answer:* When they are the cosets of a subgroup $N$ whose left cosets are also its right cosets, and in no other case. Then the product of the blocks of $a$ and $b$ is the block of $ab$, whatever members one picks.
   - *Opening:* Odd plus odd is even: blocks of integers can be added. Cut $S_3$ into the cosets of a subgroup of order two and try to multiply two blocks. Can you pick members in two ways and end in different blocks?
   - *Afterwards the reader can* test whether a partition is compatible with the multiplication
   - *Afterwards the reader can* find two representatives that spoil the product of cosets when $H$ is not normal
   - *Afterwards the reader can* use whichever form of normality a problem offers
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The partition into cosets.
   - *Helped by* [Why is a subgroup of index two normal?](#index): The first examples of normal subgroups.
2. **How do the cosets form a group?** **Exists:** `dev.grp.cosets.quotient-group.cosets-form-a-group`. 4 atoms.
   - *Answer:* The rule $(aN)(bN) = abN$ inherits every law of $G$. The order of $gN$ is the least positive exponent $k$ with $g^k$ in $N$, and it is infinite if there is none. Properties written as equations pass down. The way back up is not free.
   - *Opening:* Forget everything about a permutation of four letters but what it does to the three splittings into pairs. The twenty-four elements become six, and the six multiply like $S_3$.
   - *Afterwards the reader can* compute in a quotient, and find the order of an element there
   - *Afterwards the reader can* say which properties pass from $G$ to $G/N$
   - *Afterwards the reader can* show by examples that $N$ and $G/N$ do not determine $G$
   - *Needs* [When do blocks multiply?](#quotient-group): It says when the rule makes sense.
   - *Leads to* [What else becomes zero?](rings.md#kill): The quotient $G/N$ is $G$ with every element of $N$ set equal to $e$. In a ring one sets elements equal to zero. Then their products with all elements of the ring become zero too, so what becomes zero is always an ideal.
   - *Leads to* [What topology does a construction deserve?](topology.md#gluing-spaces): The elements of a quotient group must be the cosets of a normal subgroup. In a space one may glue points in any way. A set of classes is then open if the points in them form an open set.
3. **How is normality tested without testing everything?** **Exists:** `dev.grp.cosets.normality-on-generators.few-checks`. 6 atoms.
   - *Answer:* On generators, with their inverses. Or by recognising the subgroup: it is normal if it is a union of classes, or the only subgroup of its order, or an intersection or product of normal ones. Normality is always relative to the group around it.
   - *Opening:* The identity and the three double transpositions form a subgroup $V_4$ of $S_4$. To show from the definition that it is normal takes $96$ checks. Two generators of each group are enough. In an infinite group, forgetting the inverses can give a wrong answer.
   - *Afterwards the reader can* prove normality from a handful of conjugates
   - *Afterwards the reader can* find the normal closure of a set, and tell it from the subgroup the set generates
   - *Afterwards the reader can* list the normal subgroups of a small group from its classes, checking which unions are subgroups
   - *Afterwards the reader can* show with a chain of three groups that a normal subgroup of a normal subgroup need not be normal
   - *Needs* [When do blocks multiply?](#quotient-group): The definition and its equivalent forms.
   - *Needs* [How do the cosets form a group?](#quotient-group): Orders are computed in the quotient to show that in a finite group a normal subgroup whose order and index are coprime is the only one of its order.
   - *Needs* [What does a set of elements generate?](#subgroups): What holds for generators holds for all, if the elements for which it holds form a subgroup.
   - *Helped by* [How many conjugates has a subgroup or an element?](#orbit-counting): Classes are computed there.
   - *Leads to* [What else becomes zero?](rings.md#kill): An additive subgroup of a ring is an ideal as soon as multiplication by generators of the ring, from both sides, does not lead out of it. There no inverses have to be tested.
4. **Can a subgroup be conjugated into itself without filling itself?** *(tangent)* **Exists:** `dev.grp.cosets.one-way-monoid.into-itself`. 6 atoms.
   - *Answer:* Only if $H$ is infinite and has infinite index, and the element has infinite order. The elements $x$ with $xHx^{-1} \subseteq H$ are closed under products and contain $e$, but not always inverses. If $x$ and $x^{-1}$ both pass, then $xHx^{-1} = H$. So the test on generators is safe as soon as the set of generators contains the inverses.
   - *Opening:* The maps $t \mapsto 2^k t + b$ of the line, with $k$ an integer and $b$ a fraction whose denominator is a power of two, form a group. Let $H$ be the translations by integers. What becomes of $H$ if one conjugates it by doubling? And what becomes of it if one conjugates it by halving instead?
   - *Afterwards the reader can* give a subgroup that is conjugated properly into itself
   - *Afterwards the reader can* decide which inclusion of cosets says that an element passes
   - *Afterwards the reader can* repair a normality test that looks at generators only
   - *Needs* [How is normality tested without testing everything?](#quotient-group): The test on generators.
   - *Leads to* [What does equal dimension buy?](linear.md#dimension): A linear map from a space of finite dimension to itself fills the space as soon as it is one to one. In the same way a finite subgroup cannot be conjugated properly into itself. Without finiteness both statements can fail.
   - *For the writer:* Define $N_G(H)$ here as the set of $x$ with $xHx^{-1} = H$. In the example conjugation multiplies the length of a translation by $2^k$. So an element passes when $k \ge 0$, which is the same as $xH \subseteq Hx$, and the elements that pass together with their inverses are those with $k = 0$.
5. **When may an argument pass from the quotient to the group?** **Exists:** `dev.grp.cosets.lifting-from-quotient.way-back`. 4 atoms.
   - *Answer:* When one keeps track of $N$. Finiteness, order and generation pass up from $N$ and $G/N$ together, and so does being a $p$-group. Commutativity does not pass up in general, not even if both $N$ and $G/N$ are abelian. It does if $N$ is central and $G/N$ is cyclic.
   - *Opening:* The centre of the group of the square has index $4$. Could the centre of some group have index $7$?
   - *Afterwards the reader can* lift generators, orders and finiteness from $G/N$ to $G$
   - *Afterwards the reader can* prove that $G/Z(G)$ is never cyclic unless it is trivial, and use it to bound the centre
   - *Afterwards the reader can* find an element of order $k$ in a coset of order $k$, when $N$ is finite and $k$ is prime to $|N|$
   - *Needs* [How do the cosets form a group?](#quotient-group): The order of a coset is used throughout.
   - *Leads to* [What does a section fail by?](#cocycle): $N$ and $G/N$ do not determine $G$. It also matters how $G$ acts on $N$ by conjugation. If $N$ is abelian and this action is given, one can measure how far a choice of representatives is from respecting products.
   - *Leads to* [How much must two subspaces share?](linear.md#dimension): A subspace and its quotient determine the space up to isomorphism, since only the dimensions count. Here two groups of order $2$ and $4$ do not even tell whether the whole is abelian.
   - *Leads to* [When does the middle fall apart into the two ends?](algebra.md#sequences): Modulo $12$ the coset $\lbrace 1, 5, 9 \rbrace$ contains $9$, which has order $4$. Its multiples $0, 9, 6, 3$ are one member of each coset, chosen so that sums go to sums. There such a choice takes the whole group apart.
6. **What do centralisers and normalisers hold?** **Exists:** `dev.grp.cosets.normaliser-universal-property.best-answer`. 7 atoms.
   - *Answer:* The centraliser of $H$ is what $H$ does not notice, the normaliser is the largest subgroup in which $H$ is normal. The first is normal in the second, and the quotient acts on $H$ faithfully.
   - *Opening:* A subgroup $H$ is not normal in $G$. How much of $G$ must be given up before it is? There is one best answer, and it contains every other.
   - *Afterwards the reader can* compute centralisers and normalisers in small groups from generators
   - *Afterwards the reader can* prove that two normal subgroups which meet trivially commute
   - *Afterwards the reader can* show that $HK$ is a subgroup when $K$ normalises $H$
   - *Needs* [When do blocks multiply?](#quotient-group): Normality.
   - *Needs* [How do the cosets form a group?](#quotient-group): The normaliser modulo the centraliser.
   - *Needs* [Which subgroups are kernels?](#homs): The centraliser is the kernel of the action of the normaliser by conjugation.
   - *Helped by* [How is normality tested without testing everything?](#quotient-group): Tests on generators.
   - *Leads to* [How does one recognise a direct product from inside?](#direct): Two normal subgroups that meet trivially and fill the group make it a product.
   - *Leads to* [Do the subgroups find every field in between?](fields.md#galois): In a finite Galois extension the subgroup $H$ belongs to a field. The symmetries of this field over the base are the normaliser of $H$ divided by $H$.
   - *Leads to* [What happens if one asks for everything that fits, and then asks back?](algebra.md#two-orders): Take the centraliser of $H$, then the centraliser of that, and then once more. The third subgroup is the first one again. This needs nothing about groups. Take any table that says which rows fit which columns. Go from some rows to all columns that fit them, back to all rows that fit these, and once more to the columns. The third answer is the first. That two elements commute is symmetric, so here both directions are the same.

<a id="homs"></a>

### What does a homomorphism forget, and what does it keep?

It forgets its kernel and keeps the rest. Every homomorphism is a quotient followed by an inclusion, so its image is $G$ modulo its kernel. The subgroups of the image are the subgroups of $G$ that contain the kernel, in the same arrangement.

*What belongs here.* A reading belongs if it compares a group with its image under a homomorphism, or finds all homomorphisms of a kind. The making of quotients is the inquiry before. Homomorphisms from a group to itself have their own.

1. **What does an isomorphism keep?** **Exists:** `dev.grp.homs.isomorphism.what-is-kept`. 5 atoms.
   - *Answer:* Everything that can be said in terms of the multiplication: orders, commuting, the centre, the number of elements of each kind. So one difference is enough to tell two groups apart. To show that they are the same one needs a map.
   - *Opening:* Six symmetries of a triangle, six permutations of three letters, six invertible matrices over the field of two elements. Three groups or one?
   - *Afterwards the reader can* tell two groups of the same order apart by an invariant
   - *Afterwards the reader can* build an isomorphism from an action, and check it by counting
   - *Afterwards the reader can* carry the multiplication of a group along a bijection
   - *Helped by* [Why does each element stand once in every row of a group table?](#group-laws): Two groups with one table, up to names, are isomorphic.
2. **Which subgroups are kernels?** **Exists:** `dev.grp.homs.kernel.which-subgroups`. 5 atoms.
   - *Answer:* The normal ones, and only they. The fibres of a homomorphism are the cosets of its kernel on either side, so a kernel is normal. Conversely a normal $N$ is the kernel of $a \mapsto aN$.
   - *Opening:* The sign of a permutation of three letters sends three elements to $1$. Is there a homomorphism that sends just $e$ and $(1\,2)$ to the identity?
   - *Afterwards the reader can* find the kernel of a homomorphism, and all its fibres from one point
   - *Afterwards the reader can* show that a given subgroup is not a kernel
   - *Afterwards the reader can* decide whether a homomorphism is injective by looking over $e$ only
   - *Needs* [How do the cosets form a group?](#quotient-group): It supplies the homomorphism with a given kernel.
   - *Helped by* [Why are the fibres of an orbit map cosets?](#fibres): The fibres of a homomorphism are those of an orbit map.
3. **What does dividing out the kernel leave?** **Exists:** `dev.grp.homs.first-isomorphism.dividing-out-the-kernel`. 3 atoms.
   - *Answer:* The image, and nothing else. A homomorphism that kills $N$ passes through $G/N$ in one way only, and with $N$ the whole kernel what remains is injective. So a quotient is often recognised, not computed.
   - *Opening:* Wind the real line round a circle. The integers go to one point, and $\mathbb{R}$ modulo $\mathbb{Z}$ is the circle, although no one ever multiplied two cosets.
   - *Afterwards the reader can* identify a quotient by finding a homomorphism with the right kernel
   - *Afterwards the reader can* decide whether a rule on cosets is well defined, and say why testing it on $N$ is enough for a homomorphism but not for an arbitrary function, which must be constant on every coset
   - *Afterwards the reader can* relate the orders of a group, a kernel and an image
   - *Needs* [Which subgroups are kernels?](#homs): Kernels are normal, and fibres are their cosets.
   - *Leads to* [Which maps leave a quotient, and which ideals does it have?](rings.md#kill): The same theorem for rings, with an ideal in place of $N$.
   - *Leads to* [Is an image a part of the target or a quotient of the source?](categories.md#factorise): Every homomorphism first maps onto its image, and then the image is included in the target. In a category one asks for such a factorisation with arrows alone. An image, if there is one, is then determined up to exactly one isomorphism.
4. **Which subgroups does a quotient have?** **Exists:** `dev.grp.homs.correspondence.subgroups-of-a-quotient`. 4 atoms.
   - *Answer:* Those of $G$ that contain $N$, each divided by $N$. Inclusions, indices and normality are the same above and below. A subgroup that does not contain $N$ is seen in the quotient only as the larger one $HN$.
   - *Opening:* Draw the subgroups of $\mathbb{Z}/12$. The drawing is already there among the subgroups of $\mathbb{Z}$, above $12\mathbb{Z}$.
   - *Afterwards the reader can* read the subgroups of $G/N$ off those of $G$, and find preimages
   - *Afterwards the reader can* move a question about maximal or normal subgroups to a smaller group
   - *Afterwards the reader can* say what becomes of a subgroup that does not contain $N$
   - *Needs* [Which subgroups are kernels?](#homs): Subgroups that contain a kernel are unions of its cosets.
   - *Leads to* [What does the diamond of subgroups say?](#homs): A quotient of the quotient by one of these subgroups is a quotient of $G$.
   - *Leads to* [Do the subgroups find every field in between?](fields.md#galois): In a finite Galois extension the subgroups of its group correspond to the fields in between, again with nothing lost in either direction. But this time the order is turned round. The larger the subgroup, the smaller the field that it fixes.
5. **What does the diamond of subgroups say?** **Exists:** `dev.grp.homs.isomorphism-theorems.second-and-third`. 4 atoms.
   - *Answer:* Opposite sides are equal: $HN/N \cong H/(H \cap N)$ for a normal subgroup $N$. It is the first isomorphism theorem for the projection restricted to $H$. For two arbitrary subgroups the cosets of $H \cap K$ in $H$ still match the cosets of $K$ that meet $H$, and if $HK$ is a subgroup, this says $[HK:K] = [H : H \cap K]$. Dividing twice is dividing once.
   - *Opening:* In $\mathbb{Z}$ take $4\mathbb{Z}$ and $6\mathbb{Z}$. From $2\mathbb{Z}$ down to $6\mathbb{Z}$ is a step of three, and so is the step from $4\mathbb{Z}$ down to $12\mathbb{Z}$.
   - *Afterwards the reader can* identify $HN/N$ without listing cosets
   - *Afterwards the reader can* say which part of the theorem survives when neither subgroup is normal
   - *Afterwards the reader can* cancel in a quotient of quotients, and show where cancelling is wrong
   - *Needs* [What does dividing out the kernel leave?](#homs): Both theorems are that one, for a well-chosen map.
   - *Needs* [Which subgroups does a quotient have?](#homs): It names the subgroups of $G/N$ that occur.
   - *Needs* [What survives of the product formula without finiteness?](#fibres): The matching of cosets without normality.
   - *Leads to* [What is a complement?](#complements): When $H$ meets $N$ trivially and $HN = G$, the subgroup $H$ is a copy of the quotient inside the group.
   - *Leads to* [Do two complete dismantlings give the same pieces?](#jordan-holder): The diamond, used on two chains at once, shows that the pieces of a group do not depend on the chain.
6. **What are all the homomorphisms out of a cyclic group?** **Exists:** `dev.grp.homs.maps-from-cyclic.one-choice`. 5 atoms.
   - *Answer:* One for each element that satisfies the relation of the generator. A homomorphism out of $\mathbb{Z}$ is a free choice of an element of $H$, and out of $C_n$ it is a choice of an element with $h^n = e$.
   - *Opening:* How many homomorphisms are there from $C_{12}$ to $C_{18}$, and how many the other way? And how many from $C_4$ to $Q_8$?
   - *Afterwards the reader can* count homomorphisms between cyclic groups
   - *Afterwards the reader can* decide whether a choice for the generator of a cyclic group extends to a homomorphism, and show with two commuting generators that more relations bring more conditions
   - *Afterwards the reader can* use orders to prove that only the trivial homomorphism exists
   - *Afterwards the reader can* use that a homomorphism is determined by its values on generators, without concluding that every choice of values extends
   - *Needs* [What does dividing out the kernel leave?](#homs): $C_n$ is $\mathbb{Z}$ modulo $n\mathbb{Z}$, and a map must kill $n\mathbb{Z}$.
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](#cyclic): Cyclic groups, and one subgroup for each divisor.
   - *Leads to* [What is the largest group that obeys given relations?](#presentations): For any generators and relations, a homomorphism is a choice of elements that obey the relations.
   - *Leads to* [What is a polynomial ring for?](rings.md#kill): A homomorphism out of $\mathbb{Z}$ is the free choice of one element. For commutative rings the polynomials in one variable have this role. Once the coefficients have their images, $X$ may go anywhere.

<a id="aut"></a>

### What are the symmetries of a group itself?

They are the ways of renaming its elements that respect all products. A group makes some of them by itself, by conjugation, and these are a copy of the group divided by its centre. All others are conjugations too, but by something outside the group. What can be described without pointing at an element is kept by every symmetry, and subgroups that every symmetry keeps carry normality down two steps. A finite group whose elements cannot be told apart, except the identity, is $C_p^n$. And for a group like $A_5$ the symmetries of the symmetries are nothing new.

*What belongs here.* A reading belongs if it asks which renamings of the elements respect the products of one group, where they come from, or what they leave in place. The symmetries of a product of two groups, those of the symmetric groups with the exception for six points, those of the groups of prime power order, and the largest group in which a given group is normal have readings of their own.

1. **Which symmetries does a group make by itself?** 5 atoms.
   - *Answer:* Each element $g$ gives the renaming $x\mapsto gxg^{-1}$, and two elements give the same one exactly if they differ by an element of the centre. So the conjugations are a copy of $G/Z(G)$, and they never form a cyclic group except the trivial one. So a group with exactly three symmetries would be commutative. But then inversion is a symmetry of order two, or, if it does nothing, a shear is one, and three is not possible.
   - *Opening:* Count in how many ways the elements of a group can be renamed so that the table of products stays correct. Such a renaming is called a symmetry of the group, and the one that changes nothing counts. The group with two elements has one, $C_3$ has two, $C_5$ has four, and $S_3$ has six. Now look for a group with exactly three. You will not find one among the small groups. Is there one among the large ones, or among the infinite ones? To find out, ask first which symmetries a group brings with it, whatever group it is.
   - *Afterwards the reader can* calculate the group of conjugations from the centre, and say which elements give the same conjugation
   - *Afterwards the reader can* decide for a given commutative group whether it has a symmetry other than the identity, which then is no conjugation
   - *Afterwards the reader can* prove that certain groups are not the group of symmetries of any group
   - *Needs* [What does dividing out the kernel leave?](#homs): A homomorphism makes a copy of the group divided by its kernel.
   - *Needs* [What do centralisers and normalisers hold?](#quotient-group): The centre of a group.
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](#cyclic): Subgroups of a cyclic group are cyclic.
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The order of an element divides the number of elements of a finite group.
   - *Needs* [Why is there always a basis?](linear.md#basis): Every vector space has a basis, also an infinite one. Used for groups in which every element is its own inverse.
   - *Leads to* [How does one find all symmetries of a group?](#aut): One knows now that the number is never an odd prime. The next question is how to find all symmetries of a given group.
   - *Leads to* [Where do the other symmetries come from?](#aut): In $V_4$ no symmetry except the identity is a conjugation. Where do the others come from?
   - *Leads to* [Which permutations of the roots are symmetries?](fields.md#symmetric-extension): There one asks which permutations of the roots of a polynomial respect all relations between them. The question is alike, and no theorem of this page is used.
   - *For the writer:* The page has one question and looks three times for a symmetry that the group gives for nothing. The first is conjugation. If the symmetries form a cyclic group, then so do the conjugations, and the group is commutative. The second is inversion, which has order two unless it is the identity. The third, if $x+x=0$ for all $x$, is the shear $x\mapsto x+\varphi(x)u$ with $\varphi(u)=0$. Let the reader try the group with four elements first. The wrong turn is that conjugations are all there is. Then a commutative group would have only the identity as a symmetry. But in $V_4$ every permutation of the three elements $a,b,c$ is a symmetry. The comparison of $S_3$ and $V_4$, six symmetries each and for opposite reasons, answers this. The six renamings of $V_4$ open a finished page on symmetries of products, dev.grp.products.aut-of-product-factorwise.more-than-pairs, so here they are recalled in a line. The picture shows the table of $S_3$ before and after a conjugation is applied to all names in it, also to the entries. After the rows and columns are put back in order it is the same table. Beside it stands the table of $V_4$, where conjugation does nothing. For infinite groups a margin note says that the basis needs the axiom of choice. Two problems of the library, x.grp.homs.automorphisms.08 and x.grp.homs.automorphisms.09, contain parts of the proof and come as drills before it.
2. **How does one find all symmetries of a group?** 5 atoms.
   - *Answer:* First bound the number, by asking where the generators may go. Then find out which of the choices that are left occur, best with an object on which one can see it. For the quaternion group the bound is $24$, and the rotations of a cube reach it.
   - *Opening:* There are five groups with eight elements. The cyclic one has $4$ symmetries, $C_4\times C_2$ and the group of the square have $8$ each, and $C_2^3$ has $168$, since one may choose there any three elements of which none is in the group generated by the others. The fifth is the quaternion group, with its six elements $\pm i,\pm j,\pm k$ and the rules $ij=k$, $jk=i$, $ki=j$. It has $24$. It takes many products to check that a renaming of these six is a symmetry. Do you know an object with six places that are all alike, on which one can see all $24$?
   - *Afterwards the reader can* bound the number of symmetries by the possible images of generators
   - *Afterwards the reader can* prove with one product that a proposed renaming is no symmetry
   - *Afterwards the reader can* find all symmetries of a cyclic group, of $S_3$, of $V_4$ and of the quaternion group
   - *Needs* [Which symmetries does a group make by itself?](#aut): What a symmetry of a group is, and the conjugations.
   - *Needs* [What are all the homomorphisms out of a cyclic group?](#homs): A homomorphism out of a cyclic group is known from the image of a generator.
   - *Needs* [Why is a subgroup of index two normal?](#index): A subgroup of index two is normal.
   - *Needs* [Which few permutations give all of them?](#cycles): The cycles of length three generate the alternating group. Used for the wrong turn.
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): The cube and its $24$ rotations.
   - *Helped by* [For which $n$ are the units modulo $n$ cyclic?](#cyclic): The symmetries of $C_n$ are the units modulo $n$, and that page says when they form a cyclic group.
   - *Helped by* [When are two permutations conjugate?](#cycles): A conjugate of a permutation is the same permutation with renamed points.
   - *Leads to* [Where do the other symmetries come from?](#aut): Only four of the $24$ symmetries are conjugations by elements of the quaternion group. The others need an explanation.
   - *Leads to* [What do quaternions know about rotation?](physics.md#spin): The rotations of space are the conjugations by quaternions of length one. On this page only the identity and the three half turns about the axes through the faces are of this kind, because only eight quaternions are at hand.
   - *Leads to* [What are the symmetries of a product?](#direct): The group $C_4\times C_2$ has eight symmetries, and only two of them keep both factors.
   - *For the writer:* The cube is the main thing. Put $i,j,k$ and their negatives on its faces, opposite signs on opposite faces, and let the reader read $ij=k$ as a rule about three faces that meet in a corner. The product of two elements at perpendicular places is the cross product. A rotation respects it, since it keeps lengths, angles and the right hand, so no single product has to be checked. Then count. For $i$ there are six places and then for $j$ four, so there are no more than $24$ symmetries. The conjugations by $i,j,k$ are the half turns about the three axes through the faces, and what remains are the permutations of the three axes. The cube and its rotations are known from earlier pages and are not introduced again. The wrong turn is that images of the right orders that generate the group will do. In $S_4$ a cycle of length three and one of length four always generate, and there are $8\cdot6=48$ such pairs, but $S_4$ has only $24$ elements and, as a later page on the symmetries of symmetric groups shows, only $24$ symmetries. The product decides. In one case it has order four and in the other two. The four other groups with eight elements come as a drill, with $8$ symmetries for the square ready for the next page. Pictures are the cube with its six names and an arrow around a corner for $i\to j\to k$.
3. **Where do the other symmetries come from?** 4 atoms.
   - *Answer:* From outside. If a group is normal in a larger group, then the elements of the larger group act on it by conjugation, and every symmetry arises in this way in a suitable larger group. If one counts two symmetries as one when they differ by a conjugation from inside, one gets the group $\operatorname{Out}(G)$.
   - *Opening:* A square and one of its diagonals are drawn on paper, and a square of glass lies on the drawing. Turn the glass by $45$ degrees to the right. It no longer covers the drawing, so this turn is none of the eight symmetries of the square. Now reflect the glass in the line on the paper, and then turn it by $45$ degrees to the left. The glass covers the drawing again. So the three moves together are a symmetry of the square, although two of them are not. Which one is it? And what do you get if you put any other of the eight symmetries in the place of the reflection?
   - *Afterwards the reader can* prove with a class that is moved that a symmetry is no conjugation
   - *Afterwards the reader can* write a given symmetry of a group as conjugation by something outside it
   - *Afterwards the reader can* find the symmetries of the group of a regular polygon with permutations of its corners
   - *Needs* [Which symmetries does a group make by itself?](#aut): The conjugations from inside form a normal subgroup.
   - *Needs* [How does one find all symmetries of a group?](#aut): A bound on the number of symmetries from the images of two generators.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): The conjugacy classes of a group, with the two kinds of reflections of the square.
   - *Needs* [How do the cosets form a group?](#quotient-group): The group of cosets of a normal subgroup.
   - *Needs* [What do centralisers and normalisers hold?](#quotient-group): The elements that conjugate a subgroup into itself, and those that commute with all of it.
   - *Needs* [What does the action on cosets forget?](#coset-actions): The elements of a group as permutations of the group itself, by multiplication from the left.
   - *Helped by* [When are two permutations conjugate?](#cycles): Two permutations of finitely many points with cycles of the same lengths are conjugate.
   - *Leads to* [Which subgroups can one name without pointing at them?](#aut): The turn by $45$ degrees exchanges two subgroups of the square's group. Which subgroups are safe from every such move?
   - *Leads to* [What if the normal subgroup is not abelian?](#cocycle): If one only knows an element of a larger group up to elements of $N$, one knows its action on $N$ up to conjugation from inside. This is an element of $\operatorname{Out}(N)$.
   - *Leads to* [What is the largest group in which a group is normal and regular?](#wreath): Inside the permutations of the set $G$ all symmetries of $G$ stand together with the multiplications. How large is this group?
   - *Leads to* [When is an automorphism conjugation by a permutation?](#outer-six): For permutations of six points there is a symmetry of the group that is no conjugation. No renaming of the points explains it.
   - *For the writer:* The square lies in a regular octagon, with the axes through its corners in one colour and those through its sides in the other. No symmetry of the square carries a diagonal to an axis through the sides, so the four reflections are not all conjugate inside its group. But the turn by $45$ degrees exchanges the two colours, so no property of the products tells the two kinds apart. All eight symmetries of the group come from the octagon, and four of them from inside. Take $s$ in a diagonal, as the earlier pages do, call the turn by $45$ degrees $t$, and leave out the part of grp.zoo.d4-automorphisms which says that the symmetries form the same group again. Show the effect with arrows between the four axes. The next guess is that a larger figure always explains the rest. The pentagon refutes it. Its group has $20$ symmetries, and the regular decagon gives only the $10$ from inside. No motion sends the turn $r$ to $r^2$. But the permutation $x\mapsto2x$ of the five corners does, and it turns the pentagon into its star. So the outside thing need not be a motion, and one may take permutations of any set. For a general group the set is the group itself. If $\lambda_g$ is the permutation $x\mapsto gx$ and $f$ is a symmetry, then $f\lambda_gf^{-1}=\lambda_{f(g)}$, which the reader finds by applying both sides to $x$. So the outside element is the symmetry itself, seen as a permutation. The larger group consists of all permutations that carry the $\lambda_g$ to one another. The wrong turn comes last. One recognises a symmetry from outside by a class that it moves, so one that moves no class should come from inside. The witness exchanges $1$ with $2$, $3$ with $4$ and so on without end, and acts on permutations that move only finitely many numbers. For each single permutation a finite part of the exchange is enough, and no element of the group is enough for all. For $\operatorname{Out}(G)$ two lines suffice, with $\operatorname{Out}(V_4)$ equal to all symmetries, two elements for the square and six for the quaternion group. The closing problem x.grp.self.pentagon works out the pentagon, so the text shows only the figure of the star.
4. **Which subgroups can one name without pointing at them?** 5 atoms.
   - *Answer:* Whatever is described by the products alone is kept by every symmetry, like the centre, or the only subgroup of its order. Such a subgroup is called characteristic. It is normal, and if it lies in a normal subgroup $K$ of $G$ and is characteristic in $K$, it is normal in $G$. For normal in place of characteristic this is false.
   - *Opening:* Somebody gives you the table of a group with eight elements, with the letters $a$ to $h$ in place of the names, and tells you only that it is the group of the square. Which letter is the identity you see at once. Can you find the half turn? The two quarter turns, at least together? Can you find out which letters are the reflections in the two diagonals?
   - *Afterwards the reader can* prove that a subgroup is characteristic, by a description of it that names no element
   - *Afterwards the reader can* prove that it is not, by a symmetry that moves it
   - *Afterwards the reader can* carry normality down from a group to a subgroup of a subgroup, and say when this is not allowed
   - *Needs* [Where do the other symmetries come from?](#aut): The turn by $45$ degrees carries the reflections in the diagonals to the other two.
   - *Needs* [Which symmetries does a group make by itself?](#aut): A conjugation from inside is one of the symmetries.
   - *Needs* [How is normality tested without testing everything?](#quotient-group): What it means that a subgroup is normal, and that a normal subgroup of a normal subgroup need not be normal.
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](#cyclic): A finite cyclic group has one subgroup for each divisor of its order.
   - *Leads to* [Do the symmetries of the symmetries go on for ever?](#aut): The conjugations are a normal subgroup of the group of all symmetries. Are they characteristic in it? On this a tower of groups depends.
   - *Leads to* [What if no two elements can be told apart?](#aut): The other extreme. What if a symmetry can carry every element except the identity to every other, so that nothing else can be named?
   - *Leads to* [What can a language say about the elements of a structure?](logic.md#sentences): In any structure, what a formula defines without naming an element is kept by all symmetries. The centre is an example, and the theorem there contains the first direction of this page for such subgroups.
   - *Leads to* [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal): A normal subgroup that is not trivial and contains no smaller one of this kind has no characteristic subgroups besides the two obvious ones. For finite groups this already says almost what it looks like.
   - *For the writer:* The half turn is the only element besides the identity that commutes with all, and the quarter turns are the only two elements of order four. For the reflections in the diagonals no description can work, because the turn by $45$ degrees carries them to the other two and leaves the table correct. The page on what a language can say, dev.logic.sentences.symmetry.which-hand, has the general idea and a telephone. The writer links it and does not repeat it. Then go through the ten subgroups. Four can be described, and for all six others there is a symmetry that moves them. The picture shows the ten subgroups folded along the middle by a symmetry of the octagon that exchanges the diagonals with the other two axes, the reflection in the line halfway between two neighbouring axes, and exactly four subgroups lie on the fold. A description may use orders and numbers of elements and words like the only one, but no name. The wrong turn is known from the page on testing normality, that normal in normal is normal, with $\{e,(1\,2)(3\,4)\}$ in $A_4$. So the page begins its second half with the question what one must ask in addition. Conjugation by $(1\,2\,3)$, restricted to the middle group, is a symmetry that comes from outside, as on the page before. So one asks of the inner step that every symmetry keeps the small subgroup. This is the whole proof. The three refuted claims are neighbours of the theorem, and the reader decides them with the group of the square and with $A_4$. The page does not claim that every characteristic subgroup of an infinite group can be described by a formula. There are groups with more characteristic subgroups than descriptions.
5. **Do the symmetries of the symmetries go on for ever?** 2 atoms.
   - *Answer:* They may stop. A group is called complete if its centre is trivial and all its symmetries are conjugations, and there the process ends. If the centre of $G$ is trivial, then the group of symmetries of $G$ is complete exactly if each of its own symmetries keeps the conjugations by elements of $G$. For a simple group that is not commutative this is always so.
   - *Opening:* Count the symmetries of a group, then the symmetries of the group of these symmetries, and so on. From $C_7$ one gets $7,6,2,1$. It ends with the trivial group. From the group of the regular pentagon one gets $10,20,20,20$, and from $A_5$ one gets $60,120,120,120$. But from the group of the regular octagon one gets $16,32,64,2048$. What makes the second and the third row stand still, and why does the same reason say nothing about the last one?
   - *Afterwards the reader can* decide for a small group whether it is complete
   - *Afterwards the reader can* prove that the group of symmetries of $A_5$ is complete without knowing which group it is
   - *Afterwards the reader can* correct a symmetry of the symmetries by a conjugation until it fixes every conjugation
   - *Needs* [Which symmetries does a group make by itself?](#aut): A group with trivial centre is isomorphic to the group of its conjugations, and a symmetry conjugates the conjugation by $g$ into the conjugation by the image of $g$.
   - *Needs* [Which subgroups can one name without pointing at them?](#aut): What it means that every symmetry keeps a subgroup.
   - *Needs* [Where do the other symmetries come from?](#aut): The pentagon with its $20$ symmetries, as permutations of the corners.
   - *Needs* [What do centralisers and normalisers hold?](#quotient-group): Two normal subgroups that have only the identity in common commute with each other.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): The group $A_5$ has only the two obvious normal subgroups.
   - *Needs* [When does a subgroup of small index force a nontrivial normal one?](#index): What a simple group is.
   - *Helped by* [What can be made of a single permutation if one may rename the points?](#alternating): All alternating groups from five points on are simple, so the last theorem applies to each of them.
   - *Leads to* [What if no two elements can be told apart?](#aut): In these groups conjugation is almost everything. In the next ones it is nothing, and all elements except the identity are alike.
   - *Leads to* [How do six points give six other points?](#outer-six): The group of symmetries of $A_6$ is complete, by the theorem of this page. The group $S_6$ is not, so there must be more symmetries of $A_6$ than permutations of six points.
   - *Leads to* [When does a normal subgroup split off by itself?](#indecomposables): A complete group that is normal in a larger group is a direct factor of it. Which other normal subgroups have this property?
   - *For the writer:* The numbers of the opening come from grp.self.eg-towers and were calculated with a program. Draw a tower of boxes for the pentagon and for $A_5$, each box in the next until the last arrow is an equality. Beside it stands the square, where the numbers are $8,8,8,8$. The wrong turn is that the sequence has stopped if the number no longer changes. For the square each group is isomorphic to the next, by the second part of grp.zoo.d4-automorphisms, which is quoted here, but the map that sends an element to its conjugation sends the half turn to the identity. To stop must mean that this map is an isomorphism, and this is the definition of complete. The rule $fc_gf^{-1}=c_{f(g)}$ from the first page returns and does all the work. The proof to teach is part (b). A symmetry of the symmetries is corrected by a conjugation until it does nothing on the conjugations, and then it does nothing at all. In part (c) two normal subgroups with only the identity in common commute, and nothing commutes with the conjugations. The theorem on direct factors has the same first step, and the reader finds it as an exercise. About the octagon the page says honestly that the calculation was carried no further and that the theorem gives nothing, since the centre is not trivial. That for every finite group with trivial centre a complete group is reached after finitely many steps was proved by Wielandt in 1939, and the page only says so. Finite is needed. The closing problem x.grp.self.dihedral-tower has a sequence that no finite number of steps completes, with steps $1,\frac12,\frac14$ on a line. Why the $20$ of the pentagon repeats is x.grp.products.holomorph.13, once one knows from an earlier page that the $20$ symmetries form the group of the maps $x\mapsto ax+b$ modulo five. Its solution uses the subgroup generated by the commutators, so the page gives it as an outlook.
6. **What if no two elements can be told apart?** 2 atoms.
   - *Answer:* The identity can always be told apart. If a finite group has symmetries that carry any other element to any other, then it is $C_p^n$ for a prime number $p$, or trivial. All these groups have the property. So the number of elements is a power of a prime, and this also holds for every finite field.
   - *Opening:* Call two elements of a group alike if some symmetry of the group carries the one to the other. In $V_4$ the three elements $a$, $b$, $c$ are alike. In $C_5$ the elements $1,2,3,4$ are alike as well, because $x\mapsto2x$ is a symmetry and leads from $1$ through all of them. Among the groups with eight elements there is one in which all elements except the identity are alike, and among those with nine as well. Try to find such a group with six elements, or ten, or twelve. Which numbers are possible?
   - *Afterwards the reader can* divide the elements of a small group into sets of elements that are alike
   - *Afterwards the reader can* use in a proof that elements are alike, by choosing a convenient one
   - *Afterwards the reader can* prove that a finite field has $p^n$ elements by looking only at its addition
   - *Needs* [Which subgroups can one name without pointing at them?](#aut): No symmetry leads out of the centre.
   - *Needs* [How does turning a word round prove Cauchy's theorem?](#fixed-points): For each prime that divides the order there is an element of this order.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): The centre of a group with $p^n$ elements is not trivial, for $n\ge1$.
   - *Needs* [Why is there always a basis?](linear.md#basis): A vector other than zero is part of a basis.
   - *Needs* [What does equal dimension buy?](linear.md#dimension): Two bases have the same number of elements, and a map from one to the other gives an isomorphism.
   - *Leads to* [When does a symmetry turn every element into its inverse?](#aut): The groups found here are commutative, so inversion is one of their symmetries. How much does this single symmetry say about a group?
   - *Leads to* [Is there a field with $8$ elements, and is there only one?](fields.md#finite-fields): The number of elements of a finite field is a power of a prime. For each such number there is exactly one field, up to isomorphism.
   - *Leads to* [Can there be finite quaternions?](fields.md#finite-fields): The proof here never used that the multiplication is commutative. It must be, but this is a harder theorem.
   - *Leads to* [Which primitive groups are affine?](#primitive): In a finite group of permutations a smallest normal subgroup that is commutative is of the form found here.
   - *For the writer:* Begin with beads. For each small group draw one bead for each set of elements that are alike, with its size, so $1+3$ for $V_4$, $1+4$ for $C_5$, $1+7$ for $C_2^3$, $1+1+6$ for the quaternion group and $1+15+20+24$ for $A_5$. For six, ten and twelve elements Cauchy's theorem gives two elements of different orders at once. The question is when there are two beads. The wrong turn is that equal orders suffice. All elements except $e$ have the same order, this order is a prime $p$, and so the group should be $C_p^n$. The matrices with three rows over the field with three elements, with ones on the diagonal and zeros below, are $27$ elements, all except $e$ have order three, and they do not commute. An earlier page, dev.grp.foundations.exponent-two-abelian.which-rules, has them as triples, so they are only quoted. What tells them apart is the centre, which has three elements, and the page on characteristic subgroups has said that no symmetry leaves it. This turns the wrong turn into the proof. That a commutative group with $px=0$ is a vector space over the field with $p$ elements is said in two lines, as for $p=2$ on the first page. The result on finite rings comes last. For $a,b\ne0$ the map $x\mapsto ba^{-1}x$ respects sums and carries $a$ to $b$. The usual proof, that a finite field is a vector space over its smallest subfield, is told in two lines and compared. Finite is needed in the main theorem, since in the additive group of the rational numbers all elements except $0$ are alike. The closing problem is x.grp.self.pairs.
7. **When does a symmetry turn every element into its inverse?** *(tangent)* 2 atoms.
   - *Answer:* Only if the group is commutative. In a finite group one need not look at all elements. It suffices that more than three quarters are inverted, or that the symmetry undoes itself and fixes nothing except the identity.
   - *Opening:* Somebody tells you about a group with $80$ elements and a symmetry of it that turns $61$ of them into their inverses. About the other $19$ you hear nothing. What does the symmetry do with them? And would $60$ have been enough?
   - *Afterwards the reader can* use that a subgroup with more than half of the elements is the whole group
   - *Afterwards the reader can* write an element as $a^{-1}f(a)$, and use this to calculate $f$
   - *Afterwards the reader can* say where these arguments fail for infinite groups
   - *Needs* [Which symmetries does a group make by itself?](#aut): Inversion is a symmetry exactly for commutative groups.
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): A proper subgroup has at most half of the elements.
   - *Leads to* [How likely is it that two elements commute?](#orbit-counting): There two elements are drawn at random, and a similar argument with halves shows that they commute with probability at most $\frac58$ if the group is not commutative.
   - *Leads to* [What can be said about an element of norm one?](fields.md#kummer): For a field and a symmetry $\sigma$ the quotients $\sigma(a)/a$ are the elements of norm one, if the symmetry generates a finite group. The easy half is the same cancelling product, and the other half has another reason.
   - *Leads to* [What do the orders of elements say about a finite group?](#nilpotent): A symmetry of prime order without fixed points forces a finite group to be nilpotent, a theorem of Thompson that is not proved here.
   - *For the writer:* The wrong turn is that the inverted elements form a subgroup, so that more than half would suffice. In $S_3$ the identity inverts $4$ of $6$ elements. The claim breaks at the product, since for inverted $x$ and $y$ the product $xy$ is inverted exactly if $x$ and $y$ commute. This failure is the proof. Draw two bars of more than three quarters, the set $S$ and the set $x^{-1}S$, and the common part is longer than one half. So $x$ commutes with more than half of the group and therefore with all of it. In the group of the square the identity inverts exactly three quarters, so the number is the best possible. With eighty elements take the product of this group with $C_{10}$, the identity on the first factor and inversion on the second, and $6\cdot10=60$ elements are inverted. The second proof has the element $a^{-1}f(a)$, and applying $f$ turns it over. In the integers this map misses the odd numbers, which shows where finite is used. The closing problem is x.grp.self.order-three, where the same product is read once with $f$ and once with $f^2$.

## Putting together

Products, complements, extensions and the class that measures a bad choice.

<a id="direct"></a>

### When is a group a product of two of its subgroups?

When both subgroups are normal, meet only in the identity and together fill the group. Then their elements commute and every element is a pair. The product keeps no trace of any relation between the two, and yet it has subgroups, symmetries and even second factorisations that neither factor shows.

*What belongs here.* A reading belongs if two groups stand side by side without acting on one another. If one of them acts on the other, the question is one of complements. Products of many modules, or of rings, have their own inquiries.

1. **How does one recognise a direct product from inside?** **Exists:** `dev.grp.products.direct.normal-complement`. 6 atoms.
   - *Answer:* Look for two normal subgroups with trivial intersection that fill the group. A commutator of an element of one with an element of the other lies in both. So trivial intersection makes the factors commute, and it also makes the expression $hk$ unique. Nothing more is needed.
   - *Opening:* Six of the twelve symmetries of a hexagon keep an inscribed triangle in place. The half-turn does not, and it commutes with everything. Each symmetry is one of the six, followed or not by the half-turn.
   - *Afterwards the reader can* recognise a direct product from conditions on two subgroups
   - *Afterwards the reader can* prove that normal subgroups with trivial intersection commute
   - *Afterwards the reader can* turn a retraction onto a normal subgroup into a second factor
   - *Afterwards the reader can* show that a given group is not the product of two nontrivial direct factors
   - *Needs* [When do blocks multiply?](#quotient-group): Both subgroups must be normal.
   - *Needs* [How large is a product of two subgroups?](#fibres): Uniqueness of $hk$ is the case of trivial intersection.
   - *Needs* [Which subgroups are kernels?](#homs): A retraction is a homomorphism, and its kernel is the second factor.
   - *Helped by* [What do centralisers and normalisers hold?](#quotient-group): Normal subgroups that meet trivially commute.
2. **What does a product receive, and what does it send?** **Exists:** `dev.grp.products.product-universal-property.in-and-out`. 3 atoms.
   - *Answer:* It receives pairs: a homomorphism into $G \times H$ is one into $G$ and one into $H$, chosen freely. It sends pairs with a condition: a homomorphism out of $G \times H$ is one from each factor, and their images must commute.
   - *Opening:* From two copies of the identity map of $S_3$ one makes at once a homomorphism from $S_3$ to $S_3 \times S_3$. Try to make one from $S_3 \times S_3$ to $S_3$ that is the identity on each factor.
   - *Afterwards the reader can* build and count homomorphisms into and out of a product
   - *Afterwards the reader can* explain where the condition that images commute comes from, and why it disappears for abelian targets
   - *Afterwards the reader can* characterise the product by its projections alone
   - *Needs* [How does one recognise a direct product from inside?](#direct): The two factors commute inside the product.
   - *Helped by* [What are all the homomorphisms out of a cyclic group?](#homs): Its counts are combined here.
   - *Leads to* [What changes when there are infinitely many factors?](#direct): With infinitely many factors, receiving and sending part ways.
   - *Leads to* [What may one choose freely?](#free): Some groups send maps with no condition at all.
3. **What changes when there are infinitely many factors?** *(tangent)* **Exists:** `dev.grp.products.homs-from-sum-commuting-images.switches`. 2 atoms.
   - *Answer:* The product still receives families of maps, but if infinitely many of them are nontrivial, what a homomorphism does on the single factors no longer determines it on the whole product. For that one takes the sum, the elements with only finitely many coordinates different from the identity. Every family of homomorphisms from the factors whose images commute in pairs extends to the sum, in exactly one way.
   - *Opening:* Take infinitely many switches in a row, all of them off. You may flip as many as you like, one after the other, but you must stop at some time. Which states of the row can you reach?
   - *Afterwards the reader can* tell the sum from the product, and say which families of homomorphisms into the factors or out of them each of the two turns into one homomorphism
   - *Afterwards the reader can* find a homomorphism out of a product of infinitely many nontrivial groups that is trivial on every factor but not on the product
   - *Needs* [What does a product receive, and what does it send?](#direct): The case of two factors.
   - *Leads to* [What may a linear map do on a basis?](linear.md#basis): A space with an infinite basis is a sum in this sense, and a linear map may be prescribed on the basis. All infinite sequences together form a product, and the unit vectors are not a basis of it.
   - *Leads to* [How many coordinates may an open set restrict?](topology.md#gluing-spaces): A homomorphism out of the infinite product may be trivial on every factor and still not be trivial. If it is continuous, and limits are unique in its target, this cannot happen. In the topology of the product every sequence is the limit of its beginnings, continued with the identity, and these lie in the direct sum. If the factors cannot be listed in a sequence, one takes finite sets of places instead of beginnings.
   - *For the writer:* The two refutations say different things. One has images that do not commute. The other divides the product of infinitely many $C_2$ by the sum: every factor dies, and the state with all switches on does not.
4. **When is a product of cyclic groups cyclic?** **Exists:** `dev.grp.products.crt.two-wheels`. 5 atoms.
   - *Answer:* For finitely many finite cyclic groups, when no two of the orders have a common factor. In $C_m \times C_n$ the element $(1,1)$ has order $\operatorname{lcm}(m,n)$, which is $mn$ just when $m$ and $n$ are coprime. So a finite cyclic group is the product of its parts at each prime, and these parts cannot be split further.
   - *Opening:* Two wheels with three and four teeth turn together, and one tooth of each is marked. The marks meet again after twelve steps. With four and six teeth they also meet after twelve, not twenty-four.
   - *Afterwards the reader can* decide whether a product of cyclic groups is cyclic, also for three orders like $6$, $10$ and $15$ that have no factor common to all, and compute the largest order of an element
   - *Afterwards the reader can* split an element of finite order into commuting powers of coprime orders
   - *Afterwards the reader can* solve two congruences, also when the moduli are not coprime
   - *Needs* [How does one recognise a direct product from inside?](#direct): A cyclic group is recognised as a product of two of its subgroups.
   - *Needs* [What is the order of a product of commuting elements?](#order-of-element): The order of a product of commuting elements.
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): The map $x \mapsto (x \bmod m, x \bmod n)$ respects products as well as sums. In a ring $R$ two ideals $I$ and $J$ can replace the moduli. Then $I + J = R$ replaces the condition of having no common divisor.
5. **Which subgroups does a product have besides the obvious ones?** **Exists:** `dev.grp.products.goursat.matching-quotients`. 5 atoms.
   - *Answer:* Those that match a quotient of a subgroup of one factor with a quotient of a subgroup of the other. A subgroup of $G \times H$ is given by $A_0 \trianglelefteq A \le G$, by $B_0 \trianglelefteq B \le H$ and by an isomorphism from $A/A_0$ to $B/B_0$. It consists of the pairs in $A \times B$ whose cosets correspond. If $G$ and $H$ have no isomorphic sections except trivial ones, every subgroup is a product $A \times B$.
   - *Opening:* The group $C_2 \times C_2$ has five subgroups. Four are products of subgroups of the factors. The fifth is $\{(0,0),(1,1)\}$, the graph of an isomorphism.
   - *Afterwards the reader can* list and count the subgroups of a small product
   - *Afterwards the reader can* find the two sections and the isomorphism that belong to a given subgroup
   - *Afterwards the reader can* build groups by gluing along a common quotient
   - *Needs* [What does dividing out the kernel leave?](#homs): The projection of the subgroup $L$ onto its first coordinates, $A$, has the kernel $1\times B_0$, and the one onto its second coordinates, $B$, has the kernel $A_0\times1$. The quotients that match are $A/A_0$ and $B/B_0$.
   - *Needs* [How does one recognise a direct product from inside?](#direct): The factors as normal subgroups.
   - *Leads to* [What remains of the symmetry when the base grows?](fields.md#symmetric-extension): Two Galois extensions with a common part give an example. The symmetries of both together are the pairs that agree on the common part.
6. **What are the symmetries of a product?** **Exists:** `dev.grp.products.aut-of-product-factorwise.more-than-pairs`. 5 atoms.
   - *Answer:* At least the pairs of symmetries of the factors. More appear when one factor has a nontrivial homomorphism into the centre of the other, or when the factors are nontrivial and isomorphic, so that they can be exchanged. There are no more exactly when every automorphism keeps both factors, for instance when they are finite of coprime orders. For abelian factors the symmetries are the invertible matrices of homomorphisms, and they multiply as matrices do.
   - *Opening:* A group with two elements has no symmetry but the identity. The product of two such groups has six.
   - *Afterwards the reader can* decide when the automorphism group of a product is the product of automorphism groups
   - *Afterwards the reader can* write an automorphism of a product of abelian groups as a matrix, and count them in small cases
   - *Afterwards the reader can* find a shear, and say which homomorphism into a centre it comes from
   - *Needs* [What does a product receive, and what does it send?](#direct): An endomorphism of a product is a matrix of maps in and out.
   - *Leads to* [What does a matrix know about a map?](linear.md#basis): If the factors are copies of one field and only linear maps are admitted, the entries are numbers, and the matrices of linear algebra appear.
7. **May a common factor be cancelled?** *(tangent)* **Exists:** `dev.grp.products.cancellation.count-the-maps`. 2 atoms.
   - *Answer:* Yes for finite groups: if $A \times G \cong B \times G$ then $A \cong B$. A finite group is determined by the number of homomorphisms into it from every finite group, and these numbers multiply. For infinite groups it is false, even when $G$ is infinite cyclic.
   - *Opening:* Suppose $A \times G$ and $B \times G$ are isomorphic. The isomorphism may mix the coordinates, and it need not carry $A$ to $B$ or $G$ to $G$. How can $A$ be recovered from the product?
   - *Afterwards the reader can* deduce an isomorphism of finite groups from equal counts of homomorphisms
   - *Afterwards the reader can* explain why the proof stops at infinite groups
   - *Needs* [What does a product receive, and what does it send?](#direct): Maps into a product are pairs, so their numbers multiply.
   - *Needs* [What does dividing out the kernel leave?](#homs): Homomorphisms are sorted by their kernels, and each is an injective map of a quotient.
   - *Leads to* [What does equal dimension buy?](linear.md#dimension): Spaces of finite dimension over one field may be cancelled too, for a simpler reason. One number, the dimension, says which space it is. For finite groups this page used a whole table of numbers.
8. **What is a central product?** *(tangent)* **Exists:** `dev.grp.products.d4-c4-is-q8-c4.a-shared-centre`. 5 atoms.
   - *Answer:* Two groups that commute, generate the whole and share a central subgroup. It is $G \times H$ divided by the pairs $(a, \theta(a)^{-1})$, where the isomorphism $\theta$ matches a piece of one centre with a piece of the other. The factors are no longer determined: $D_4$ and $D_4$ give the same group as $Q_8$ and $Q_8$.
   - *Opening:* Adjoin to $Q_8$ a new element $c$ that commutes with everything and has $c^2 = -1$. The eight old elements and their eight products with $c$ make sixteen. Do the same to $D_4$, with $c^2$ equal to the half-turn. Are the two groups of order sixteen the same?
   - *Afterwards the reader can* build a central product, find its order and its centre in small cases
   - *Afterwards the reader can* tell the mixed product of $D_4$ and $Q_8$ from the two unmixed ones by counting involutions
   - *Afterwards the reader can* prove that the two unmixed ones are isomorphic, by choosing new generators
   - *Needs* [Which subgroups does a product have besides the obvious ones?](#direct): What is divided out is the graph of an isomorphism, followed by inversion.
   - *Leads to* [What does a tensor product do to maps?](linear.md#tensors): Two groups of matrices act side by side on a tensor product. A scalar can be moved from one factor to the other without changing the result, so scalars that the groups share are identified, as in a central product.

<a id="complements"></a>

### When does a subgroup map isomorphically onto the quotient?

When it takes exactly one element from each coset of the normal subgroup $N$. Then the projection carries it isomorphically onto $G/N$, and $G$ is known from $N$, the complement $H$ and the way $H$ conjugates $N$. A subgroup that is only isomorphic to $G/N$ is not enough, for it may lie inside $N$. Some normal subgroups have no complement, some have several, and the difference between two complements can be measured.

*What belongs here.* A reading belongs if it looks for a complement of a normal subgroup $N$ of $G$, or uses one. If there is no complement and the question is how far one is from having one, it belongs with cocycles. If the complement is normal too, the group is a direct product.

1. **What is a complement?** **Exists:** `dev.grp.products.complement.transversal-subgroup`. 4 atoms.
   - *Answer:* A subgroup that takes exactly one element from each coset of $N$. It is isomorphic to $G/N$, and every element of $G$ is $nh$ in one way. In a finite group two of the three conditions, trivial intersection, product $G$ and right order, imply the third.
   - *Opening:* Both $C_4$ and $S_3$ have a quotient of order two. In $S_3$ three subgroups of order two represent it. In $C_4$ the only subgroup of order two lies inside $N$.
   - *Afterwards the reader can* find the complements of a normal subgroup in a small group, or show that there is none
   - *Afterwards the reader can* use the orders to check one condition fewer
   - *Afterwards the reader can* compute with elements written as $nh$
   - *Needs* [What does the diamond of subgroups say?](#homs): It identifies $H/(H \cap N)$ with $HN/N$, and so $H$ itself with $HN/N$ if $H \cap N$ has only the identity.
   - *Helped by* [What does one gain by choosing a point in every coset?](#fibres): A set of representatives of the cosets need not be a subgroup. A complement is one that is.
2. **What makes a section a homomorphism?** **Exists:** `dev.grp.products.complement.homomorphic-section`. 2 atoms.
   - *Answer:* Its image must be a subgroup. Complements of $N$ are the same as homomorphisms $s \colon G/N \to G$ that choose an element in each coset. If there is one, every element of the quotient has a representative of the same order.
   - *Opening:* The sign sends odd permutations to $-1$. Choose the identity for $1$ and a transposition for $-1$, and multiplication is respected. Now send the integers to their remainders modulo two, and try to choose an odd number that added to itself gives $0$.
   - *Afterwards the reader can* pass between complements and homomorphic sections
   - *Afterwards the reader can* rule out a complement by comparing orders of elements
   - *Needs* [What is a complement?](#complements): The image of a section that is a homomorphism is a complement. Is it enough that the image is a subgroup?
   - *Leads to* [What does a section fail by?](#cocycle): A section that is not a homomorphism fails by something definite.
   - *Leads to* [When can one map be computed from another?](linear.md#rank): For a surjective linear map $T$ there is a linear $R$ with $T\circ R=\mathrm{id}$, for one can choose, for each vector $b$ of a basis of the target, a vector $R(b)$ with $T(R(b)) = b$, and extend linearly. For groups this can fail: the homomorphism from $\mathbb{Z}$ onto $\mathbb{Z}/2$ has no such $R$.
3. **What does the twist of a semidirect product do?** **Exists:** `dev.grp.products.semidirect.conjugation-twist`. 7 atoms.
   - *Answer:* It records how $H$ conjugates $N$: $(n,h)(n',h') = (n\,\varphi_h(n'),\,hh')$. Any homomorphism $\varphi \colon H \to \operatorname{Aut}(N)$ will do, and gives a group in which $N$ is normal and $H$ is a complement. The product is direct as a decomposition exactly when $\varphi$ is trivial.
   - *Opening:* Turn a pentagon and then reflect it, or reflect first and turn the other way. The reflection has reached past the rotation and inverted it.
   - *Afterwards the reader can* multiply in a semidirect product, and find the action inside a given group
   - *Afterwards the reader can* build non-abelian groups of a wanted order
   - *Afterwards the reader can* recognise a disguised direct product, when the action is by inner automorphisms that lift
   - *Afterwards the reader can* say when a complement is itself normal, by three equivalent tests
   - *Needs* [What is a complement?](#complements): The unique form $nh$ gives the pairs.
   - *Helped by* [How does one recognise a direct product from inside?](#direct): The case without a twist.
   - *Leads to* [What are the symmetries of a set in blocks?](#wreath): Let $H$ act by permuting copies of a group.
4. **How many complements are there?** **Exists:** `dev.grp.products.complements.count-and-conjugacy`. 4 atoms.
   - *Answer:* None, or as many as there are functions $d \colon H \to N$ with $d(hh') = d(h)\,\varphi_h(d(h'))$, where $H$ is one complement, fixed once for all. Each $d$ measures how far another complement lies from $H$. Complements of $N$ are always isomorphic, and need not be conjugate.
   - *Opening:* The rotations of a square have four complements among its symmetries, one for each reflection. Which of the four can be carried into one another by a symmetry of the square?
   - *Afterwards the reader can* count complements by solving the equation for $d$
   - *Afterwards the reader can* sort complements into conjugacy classes, and count those in each class
   - *Afterwards the reader can* cut a complement of $N$ down to a subgroup $K$ that contains $N$, and carry it to the quotient by a normal subgroup of $G$ inside $N$
   - *Needs* [What does the twist of a semidirect product do?](#complements): The equation contains the action.
   - *Needs* [What makes a section a homomorphism?](#complements): Each $d$ corrects one section into another.
   - *Helped by* [How many conjugates has a subgroup or an element?](#orbit-counting): The number of conjugates is an index.
   - *Leads to* [When can the error be chosen away?](#cocycle): The same measure, taken of sections that are not homomorphisms.
   - *Leads to* [What can one do with points when none of them is zero?](geometry.md#affine): Let $N$ be an abelian normal subgroup. Two complements of $N$, subgroups with exactly one element in each coset, differ by a function with values in $N$. Such differences can be added. If there is a complement, one can choose one and give it the difference zero, just as one chooses an origin in a plane. No complement is zero before the choice.
   - *Leads to* [When does the middle fall apart into the two ends?](algebra.md#sequences): If the elements of $H$ and $N$ commute, a crossed homomorphism is just a homomorphism $H \to N$. For abelian groups this is the theorem on ways back from a quotient: any two differ by a homomorphism into the subgroup, and every such homomorphism occurs.
5. **How does one show that a normal subgroup has no complement?** **Exists:** `dev.grp.products.complements.no-copy-inside`. 2 atoms.
   - *Answer:* By a subgroup that cannot be avoided, for instance. In $Q_8$ every nontrivial subgroup contains $-1$, so only the trivial subgroup and the whole group have complements. The cause can also be subtler, and then the order of an element or a count reveals it. A subgroup isomorphic to $G/N$ proves nothing by itself.
   - *Opening:* The group $Q_8$ has a quotient of order two and also a subgroup of order two. But that subgroup is $\{1,-1\}$, and it lies inside every subgroup that it would have to avoid.
   - *Afterwards the reader can* show that a group does not split over a given normal subgroup
   - *Afterwards the reader can* tell a complement from a subgroup that is only isomorphic to the quotient
   - *Needs* [What is a complement?](#complements): What is shown not to exist.
   - *Helped by* [What makes a section a homomorphism?](#complements): An order that cannot be lifted is the quickest reason.
   - *Leads to* [Why do coprime orders always split?](#cocycle): If $|N|$ and $|G/N|$ are coprime, there is always a copy.
   - *Leads to* [Why is there always a basis?](linear.md#basis): A subspace of a vector space always has a complement, because a basis of the subspace can be completed. A normal subgroup need not have one. In the quaternion group all subgroups except $\{1\}$ contain $-1$, so no two of them are complements.
6. **When do two twists give the same group?** **Exists:** `dev.grp.products.semidirect.same-twist`. 8 atoms.
   - *Answer:* Whenever one becomes the other by renaming $N$ and $H$. For finite cyclic $H$ it is enough that the two images in $\operatorname{Aut}(N)$ are conjugate. Conversely, suppose an isomorphism keeps $N$ and carries $H$ to a conjugate of $H$. Follow it by the conjugation that brings $H$ back, and the result is such a pair of renamings. This always applies if the orders of $N$ and $H$ are coprime and $|H|$ is a power of a prime. In general quite different actions, even a trivial and a nontrivial one, may give isomorphic groups.
   - *Opening:* Let $C_3$ act on $C_7$ by doubling, or by multiplying by four. Let $C_2$ act on $C_8$ by multiplying by $3$, by $5$ or by $7$. How many different groups are these five?
   - *Afterwards the reader can* prove two semidirect products isomorphic by an explicit map
   - *Afterwards the reader can* tell semidirect products apart by orders of elements and centres
   - *Afterwards the reader can* say when a non-abelian product $C_q \rtimes C_p$ exists for primes $p$ and $q$, and prove that any two of them are isomorphic
   - *Needs* [How many complements are there?](#complements): The products that are compared are known there. For the converse one complement must be conjugate to another.
   - *Needs* [Why are they all conjugate?](#sylow): In the coprime case with $|H|$ a prime power, complements are Sylow subgroups and so conjugate.
   - *Helped by* [What are all the homomorphisms out of a cyclic group?](#homs): An action of a cyclic group is one automorphism.
   - *Leads to* [How many groups have order $pq$?](#small-groups): There it is shown, for different primes $p$ and $q$, that every group of order $pq$ is a semidirect product of two cyclic groups.
   - *Leads to* [What does a matrix know about a map?](linear.md#basis): Let a generator of a finite cyclic group $H$ act on a vector space $N$ over the field with $p$ elements by a matrix. A conjugate matrix describes the same action in another basis, so the two semidirect products of $N$ and $H$ are isomorphic.
   - *For the writer:* The isomorphism itself need not be a pair of renamings. Conjugation by a three-cycle in $S_3$ keeps $C_3$ and moves the complement.
7. **What are the centre and the classes of a semidirect product?** **Exists:** `dev.grp.products.semidirect-centre.centre-and-classes`. 5 atoms.
   - *Answer:* Both are read from the action. An element $(n,h)$ is central when $h$ is central in $H$, $n$ is fixed by $H$, and $h$ acts on $N$ as conjugation by $n^{-1}$. Take the maps $x \mapsto cx + k$ modulo a prime $q$, with $c$ in a group of $d$ multipliers. The translations other than the identity fall into $(q-1)/d$ classes of $d$ elements, and each multiplier other than $1$ gives one class of $q$ elements.
   - *Opening:* Let $C_4$ act on $C_5$ by inversion, or by doubling. Both groups have order $20$ and the same factors. In which of them does something besides the identity commute with everything?
   - *Afterwards the reader can* find the centre of a semidirect product, and compute powers in it
   - *Afterwards the reader can* write the class equation of an affine group and of a non-abelian group of order $pq$
   - *Afterwards the reader can* describe the subgroups that contain $N$
   - *Needs* [What does the twist of a semidirect product do?](#complements): The rule of multiplication.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Classes and their sizes.
   - *Needs* [How many groups have order $pq$?](#small-groups): Every non-abelian group of order $pq$ is a group of affine maps, so its class equation is known.
   - *Leads to* [What can be measured without a ruler?](geometry.md#affine): With every multiplier except $0$ allowed, the maps $x \mapsto cx + k$ are the symmetries of a line without origin. There one asks what they leave alone, and finds the ratio of two shifts.
   - *Leads to* [Which groups can a figure in the plane have?](geometry.md#plane-motions): Read $x \mapsto cx + k$ with complex numbers and $|c| = 1$. If $c \neq 1$, one point stays, the map is a turn about it, and shifts carry this centre anywhere. If $c = 1$, it is a shift. Same proof.
8. **For which $n$ does the stabiliser of a point in $S_n$ have a normal complement?** *(tangent)* **Exists:** `dev.grp.products.point-stabiliser-normal-complement.which-n`. 2 atoms.
   - *Answer:* For $n \le 4$ only. A normal complement would have $n$ elements, one for each place to which the point can go. For $n = 4$ the Klein group does this. From $n = 5$ on, the stabiliser would act on the complement by automorphisms and still permute its elements other than the identity as it likes. But an automorphism that fixes $a$ and $b$ must fix $ab$.
   - *Opening:* In $S_4$ exactly one of the identity and the three double transpositions takes $4$ to each chosen place. Four elements replace the twenty-four as far as one point is concerned.
   - *Afterwards the reader can* split $S_n$ over $A_n$, and $S_4$ over the Klein group
   - *Afterwards the reader can* use the automorphisms of a subgroup to prove that it does not exist
   - *Needs* [What does the twist of a semidirect product do?](#complements): $S_4$ is the Klein group with $S_3$ acting on it.
   - *Helped by* [What can one note about a permutation if the notes are to be multiplied?](#alternating): A second proof reads the answer from the list of normal subgroups.
   - *Leads to* [How much of a map must one know to know all of it?](geometry.md#affine): Four points form a plane over the field with two elements. No three of them lie on one line, so every permutation is an affine map, and the Klein group consists of the shifts.

<a id="wreath"></a>

### What does a group acting on copies of another group look like?

1. **What are the symmetries of a set in blocks?** 4 atoms.
   - *Needs, traced:* [How does one find all symmetries of a group?](#aut) · [What does the twist of a semidirect product do?](#complements) · [When do two subgroups give the same action?](#coset-actions) · [How is a permutation cut into cycles?](#cycles) · [When are two permutations conjugate?](#cycles) · [What does equal dimension buy?](linear.md#dimension) · [How does one recognise a direct product from inside?](#direct) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [How many double cosets do the triangular matrices have?](#flags) · [What does dividing out the kernel leave?](#homs) · [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs) · [When can a map be undone?](logic.md#maps) · [Which symmetry does the group of the square have that the square lacks?](#small-specimens) · [Why are they all conjugate?](#sylow) · [Why is there a subgroup of the full power of $p$?](#sylow) · [What do the Sylow subgroups of matrices and of permutations belong to?](#sylow)
2. **What is the largest group in which a group is normal and regular?** *(tangent)* 8 atoms.
   - *Needs, traced:* [Which symmetries does a group make by itself?](#aut) · [When do two subgroups give the same action?](#coset-actions) · [What does the action on cosets forget?](#coset-actions) · [What does Cayley's embedding look like among all permutations?](#coset-actions) · [What does an isomorphism keep?](#homs)
3. **Which group holds every extension of one group by another?** 0 atoms.
   - *Missing, statement:* The universal embedding theorem of Krasner and Kaloujnine: every extension of $N$ by $Q$ embeds in the wreath product of $N$ by $Q$. It is what makes the wreath product the home of all extensions; nothing in the library states it.
   - *Missing, statement:* A wreath product $A \wr Q$ with $A \ne 1$ is finitely presented only if $A$ is finitely presented and $Q$ is finite (Baumslag), with the lamplighter group as the first case. The centre is held as a witness; the lamplighter group, which two readings on groups from afar need, is not.

<a id="cocycle"></a>

### What does a choice of representatives leave behind when it is not a homomorphism?

An element of the normal subgroup for each pair of cosets. This table of errors is not arbitrary, because multiplication in the group is associative. If the normal subgroup is abelian and the action of the quotient on it is fixed, every table that passes this one test comes from a group, another choice changes the table in a known way, and what no choice can remove is a class. The classes for one fixed action can be added. The choice can be repaired exactly if the class is zero, and this is always so if the orders of the normal subgroup and the quotient are finite and coprime.

*What belongs here.* A reading belongs if it chooses representatives of a quotient group and studies by how much they fail to multiply correctly. If there is a complement and the question is how many there are, it belongs with complements. Cohomology in all degrees, with its long sequence, is an inquiry of its own.

1. **What does a section fail by?** **Exists:** `dev.grp.sections.cocycle.square-roots`. 3 atoms.
   - *Answer:* By $f(x,y)=s(x)\,s(y)\,s(xy)^{-1}$, an element of the normal subgroup $A$ for each pair. If $A$ is abelian, the two ways to bracket three factors force $x\cdot f(y,z)+f(x,yz)=f(x,y)+f(xy,z)$, and another choice of representatives adds $c(x)+x\cdot c(y)-c(xy)$ to $f$.
   - *Opening:* The square root of $-1$ times itself is $-1$. But $(-1)(-1)=1$, and the square root of $1$ is $1$. On the unit circle halve the angle, taken greater than $-180$ and at most $180$ degrees. For two points in the right half, within less than $90$ degrees of $1$, the root of the product is the product of the roots. Where does it go wrong, and can one put it right?
   - *Afterwards the reader can* write down the table of errors of a section, and check the equation that it satisfies
   - *Afterwards the reader can* compute how the table changes with the choice
   - *Afterwards the reader can* show that no choice of square roots on the unit circle respects all products
   - *Afterwards the reader can* tell a table that is not zero from an extension that does not split
   - *Needs* [What makes a section a homomorphism?](#complements): Sections, and that a homomorphic one is a complement.
   - *Needs* [What does the twist of a semidirect product do?](#complements): How a representative conjugates the normal subgroup.
   - *Helped by* [When do differences come from heights?](combinatorics.md#graph-means): There too every part is right and the whole need not be, and a value on pairs may come from a function of single places.
   - *Leads to* [Which tables of errors come from a group?](#cocycle): The equation was forced on the table. Is it also enough?
   - *Leads to* [What can be lifted?](topology.md#coverings): The squaring map of the circle is a covering with two sheets. There is no continuous choice of square roots on it, because such a choice with the value $1$ at $1$ would have to respect the product $(-1)(-1)$.
   - *For the writer:* The wrong turn: blame the jump at $-1$ and move it to another place. The errors move too. The page must reach the point $(-1,-1)$ by itself: both roots of $-1$ have the square $-1$, so no choice helps there. Second trap: one wrong product does not show that there is no homomorphic section. On the dial with ten positions the choice $3$ is wrong and the choice $5$ is right. A finite version for the drills: the fourth roots of unity with the eighth roots over them; with half angles in $(-90,90]$ degrees four of the nine products of elements other than $1$ are wrong, $(i,-1)$, $(-1,i)$, $(-1,-1)$, $(-i,-i)$. The atoms write the kernel map as $i$; choose another letter on this page, where $i$ is a number. Do not open with the carry, since the reading on sequences of modules does. The last part of the witness needs the intermediate value theorem; it can stand as a tangent, and the claim itself can be told with angles alone. That conjugation by a lift does not depend on the lift has to be proved here, because the earlier page conjugated by a complement. Both examples so far have the trivial action. For another one take the maps $x\mapsto ax+b$ modulo $7$ with $a=1,2,4$ and the representatives $x$, $2x+1$, $4x$: the errors are $f(2,2)=3$, $f(2,4)=1$, $f(4,2)=4$, $f(4,4)=6$. On the dial the error of the choice $3$ is the position $6$; the atom writes it as $3$ in the group with five elements. Notation for all pages of this inquiry: the identity is $e$, and $0$ in additive examples; $A$ is a subgroup of $G$ without a name for the inclusion; one writes $+$ in tables and a product in $G$; $s$ is a section, $m$ a reflection, $t$ a generator of the quotient; another section is always $c(x)\,s(x)$.
2. **Which tables of errors come from a group?** **Exists:** `dev.grp.extensions.group-from-cocycle.one-equation-is-enough`. 3 atoms.
   - *Answer:* Let $Q$ act on an abelian group $A$. A table $f$ with $f(1,y)=f(x,1)=0$ comes from a group exactly if it satisfies the equation of the last reading. The group consists of the pairs $(a,x)$ with the product $(a+x\cdot b+f(x,y),\,xy)$. Extensions with this action are the same, up to equivalence, exactly if their tables differ by a change of representatives.
   - *Opening:* Take pairs of a remainder modulo $3$ and a bit. Multiply $(a,x)(b,y)=(a\pm b,\,x+y)$, with the minus sign if $x=1$, and add $1$ to the first entry if $x=y=1$. There is an identity, and in the table of products each element occurs once in each row and each column. But for $u=(0,1)$ the products $(uu)u$ and $u(uu)$ are different.
   - *Afterwards the reader can* build a group from an action and a table, and find its inverses
   - *Afterwards the reader can* reject a table with one triple
   - *Afterwards the reader can* say when two extensions are equivalent, and why isomorphic groups can be inequivalent extensions
   - *Needs* [What does a section fail by?](#cocycle): The equation, and the change by another choice.
   - *Leads to* [When can the error be chosen away?](#cocycle): Among all tables, which are the changes of the zero table?
   - *Leads to* [What happens if the digits go on to the left?](numbers.md#approximations): The remainders modulo $100$ are built from two copies of the remainders modulo $10$ with the carry as the table. This is a case of the theorem, and going on without end gives the numbers with infinitely many digits.
   - *For the writer:* The wrong turn: count classes and believe that one has counted groups. For $C_3$ by $C_3$ with the trivial action there are three classes and two groups. Here show only that there are at least three: the cube of a lift does not depend on the lift. That there are no more comes with the reading on cyclic quotients. It breaks at the word "same": an equivalence is the identity on both ends, and on $\mathbb Z/9$ no multiplication $x\mapsto ux$ can be $1$ on the subgroup and $-1$ on the quotient. In the opening without the extra $1$ the group is $S_3$; without the sign it is cyclic of order $6$. The first has the action and the second the table; the opening has both, and they do not fit. In the opening write $1,t$ or $e,t$ for the bit, since $f(1,y)=0$ speaks of the identity. Modulo $4$ the extra entry $2$ does fit the sign, and gives the quaternion group. Say "class", and give the usual name of the group of classes in the margin.
3. **When can the error be chosen away?** 2 atoms.
   - *Answer:* Exactly if the class of the table is zero. In practice one lifts generators and tests relations. Representatives with the values $u_j$ at generators can be completed to a homomorphism exactly if each relation that holds between the generators holds for the $u_j$ too.
   - *Opening:* In the symmetries of a square put each one together with its half turn. There is no complement, as we have seen. How nearly can one succeed? The quotient has four elements, and three of them are not the identity. Choose a representative for each of the three, and look at their nine products. There are eight ways to choose, and in each of them exactly four products are wrong.
   - *Afterwards the reader can* decide by relations whether lifts of generators extend to a homomorphism
   - *Afterwards the reader can* find a relation that no choice of lifts satisfies
   - *Afterwards the reader can* tell an error that a better choice removes from one that stays
   - *Needs* [Which tables of errors come from a group?](#cocycle): Classes of tables, and the zero class.
   - *Needs* [What makes a section a homomorphism?](#complements): For a cyclic quotient one equation decided there.
   - *Helped by* [When do differences come from heights?](combinatorics.md#graph-means): The test on closed walks is the one used here.
   - *Leads to* [Which groups have a given cyclic quotient and a given abelian kernel?](#cocycle): With one generator there is one relation. How much can its failure be changed?
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): This is a theorem and not only a likeness. Let the normal subgroup be abelian, and let no generator be the identity, its own inverse, another generator or the inverse of another generator. Then the errors along the generators are differences on a graph whose vertices are the elements of the quotient. They come from heights exactly if the choice can be repaired without changing the lifts of the generators.
   - *Leads to* [How many solutions does a system of linear equations have?](linear.md#elimination): For an abelian normal subgroup the equation for the correction $c$ is additive. So its solutions are none, or one solution plus all solutions of the equation with zero on the right, as for linear equations.
   - *For the writer:* The wrong turn: repair one product after the other. Each product except one can be made right by itself, and yet they are never all right. Problem: x.grp.repairs.nine-products. The page shows only the table of the eight choices and the number four, and must leave the reason, and which product it is, to the problem. In the opening every generator has order two, so the graph of part (e) does not exist there: a step and the step back add up to the half turn. Draw arrows instead of edges, and say so. The likeness to heights is shown on $\mathbb Z/12$ over $\{0,4,8\}$: with the representatives $0,1,2,3$ and the lift $1$ the four steps are $0,0,0,4$, and the lifts $1,5,9$ have the totals $4,8,0$. For the failure one needs only that homomorphisms keep relations. For a finite cyclic quotient prove on the page that $u^n=e$ is enough: the exponents in a closed word add up to a multiple of $n$. The general test on relators uses the theorem of von Dyck, which no finished page has; put it in the margin. In (b) of the theorem the lifts $u_j$ stay fixed. This is why the correction appears without the action.
4. **Which groups have a given cyclic quotient and a given abelian kernel?** 2 atoms.
   - *Answer:* Let $A$ be abelian, and let the quotient have finite order $n$ and the generator $t$. If $u$ lies over $t$, then $u^n$ is an element of $A$ that $t$ fixes. Changing $u$ by $b$ changes $u^n$ by $b+t\cdot b+\cdots+t^{n-1}\cdot b$. What remains of $u^n$ after all these changes decides the extension, and every fixed element occurs.
   - *Opening:* The dihedral and the quaternion group of order $8$ both have a cyclic subgroup of order $4$, and in both every other element inverts it. Square one of the other elements. In one group the result is always $e$, in the other it is always $-1$. No choice changes that.
   - *Afterwards the reader can* list the extensions of an abelian group by a finite cyclic group with a given action
   - *Afterwards the reader can* find all groups with a cyclic subgroup of index two and small order
   - *Afterwards the reader can* say how the answer depends on the action
   - *Needs* [When can the error be chosen away?](#cocycle): One relation decides whether there is a homomorphic section.
   - *Leads to* [How does one add two extensions?](#cocycle): What remains of $u^n$ can be added. What does this do to the groups?
   - *Leads to* [What can be said about an element of norm one?](fields.md#kummer): For a field extension with a cyclic group the sum becomes a product, the norm, and the elements that are fixed form the smaller field.
   - *For the writer:* The wrong turn: believe that the two groups $A$ and $Q$ decide the number of classes. For $C_8$ with a quotient of order two there are $2,1,1,2$ classes if $t$ acts as multiplication by $1,3,5,7$. For the four-group there are four if the action is trivial and one if two elements are exchanged. Write $N$ for the sum $b+t\cdot b+\cdots$ only here. Problem: x.grp.extensions.factor-sets.14, all groups of order $16$ with a cyclic subgroup of order $8$.
5. **Why do coprime orders always split?** 4 atoms.
   - *Answer:* Let $A$ be a finite abelian normal subgroup and let the quotient have finite order $n$. Add the equation for the table over its last variable: $n$ times the table is always a change of representatives. If $n$ is coprime to $|A|$, one can divide by $n$ in $A$, and the table itself can be chosen away. The same sum with one variable less shows that all complements are conjugate.
   - *Opening:* From the remainders modulo $15$ choose $0,1,2,3,4$ as representatives modulo $5$. They are no subgroup, since $3+4=7$. Add up the errors in each row, find the multiple of $5$ that taken five times gives this sum, and subtract it. The new representatives are $0,6,12,3,9$.
   - *Afterwards the reader can* repair a section by averaging, in a given example
   - *Afterwards the reader can* prove that a finite group splits over an abelian normal subgroup of order coprime to its index
   - *Afterwards the reader can* say where the proof uses finite, abelian and coprime
   - *Needs* [When can the error be chosen away?](#cocycle): A class is zero exactly if there is a homomorphic section.
   - *Needs* [What is a complement?](#complements): Two of three conditions make a complement.
   - *Needs* [How many complements are there?](#complements): Complements differ by functions $d$, and conjugate ones by special functions.
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The order of a subgroup divides the order of the group.
   - *Leads to* [What if the normal subgroup is not abelian?](#cocycle): Which of the steps needed an abelian subgroup?
   - *Leads to* [Can what a group keeps always be split off?](#complete-reducibility): The same computation. A projection onto an invariant subspace fails to commute with a finite group by a function that satisfies the equation for $d$. If the order of the group is not zero in the field, one can divide, and an invariant complement appears.
   - *For the writer:* The wrong turn: "$n$ times the table can be chosen away, so the table can". It breaks at the division: for $\{0,2\}$ in $\mathbb Z/4$ twice the table is zero, and nothing follows. Problem: x.grp.repairs.projection. In the opening the sums of the rows are $0,5,10,0,5$, and the corrections to subtract are $0,10,5,0,10$. An earlier page finds the representative $6$ at once, because the quotient is cyclic; so say that the sum works for every quotient, and show the maps $x\mapsto ax+b$ modulo $7$ too, where the corrected maps are $2x+2$ and $4x+6$, which both fix $5$. For the orders use "two of three conditions" from the reading on complements. The example in the alternating group depends on the order of composition; it fits a drill better.
6. **How does one add two extensions?** 2 atoms.
   - *Answer:* Take the pairs of elements that lie over the same element of $Q$, and identify $(a,0)$ with $(0,a)$ for $a\in A$. Both extensions must have the same action. The table of the result is the sum of the tables, so the classes of extensions with a given action form an abelian group. Its zero is the class of the split extension. The opposite of an extension has the same group and the same projection, but $a$ is sent to where $-a$ went before.
   - *Opening:* The dihedral group and the quaternion group of order $8$ both contain a cyclic subgroup of order $4$ that every other element inverts. Add them as extensions, and the sum is the quaternion group. Add the quaternion group to itself, and the dihedral group comes out.
   - *Afterwards the reader can* add two extensions by hand and recognise the sum
   - *Afterwards the reader can* find the zero and the opposite of an extension
   - *Afterwards the reader can* say why the two actions must agree
   - *Needs* [Which groups have a given cyclic quotient and a given abelian kernel?](#cocycle): The classes for a cyclic quotient, by which one recognises the sum.
   - *Needs* [What does a product receive, and what does it send?](#direct): Pairs of elements, and maps into a product.
   - *Helped by* [Why do coprime orders always split?](#cocycle): The order of the quotient, if finite, times any class is zero.
   - *Leads to* [What does a short sequence of modules give?](#higher-cohomology): The elements that the action fixes, the homomorphic sections of a split extension up to conjugation by $A$, and the classes of extensions are the first three of an endless list.
   - *Leads to* [Can one add two ways of sticking modules together?](algebra.md#extensions-modules): For modules there is a sum of extensions with the same recipe. For abelian groups with the trivial action the two sums agree, and this is proved on the bridge between them.
   - *For the writer:* The wrong turn: add the dihedral group and the cyclic group of order $8$ over their cyclic subgroups of order $4$. It breaks where one divides: the actions differ, and the subgroup of the $(a,-a)$ is not normal in the pairs.
7. **Which groups cover a given group centrally?** 5 atoms.
   - *Answer:* If $A$ is central, squares and commutators of lifts do not depend on much. For an abelian quotient the commutator of two lifts depends only on the elements below, and this gives a bilinear map. For $A$ of order $2$ and the four-group as quotient, the squares of the lifts give a quadratic form, and the form is the class. There are eight classes and four groups.
   - *Opening:* Two matrices, $X$ which exchanges the coordinates and $Z$ which changes the sign of the second one. $XZ=-ZX$. Up to a factor they commute. Multiply $X$ and $Z$ by any numbers other than $0$ you like: they will never commute.
   - *Afterwards the reader can* read from squares and commutators of lifts which of the four groups one has
   - *Afterwards the reader can* show that a quotient that is abelian up to factors cannot always be made abelian by factors
   - *Afterwards the reader can* list the central extensions by a finite cyclic group
   - *Needs* [Which groups have a given cyclic quotient and a given abelian kernel?](#cocycle): The cyclic case, and squares of lifts.
   - *Needs* [What are the groups of order up to fifteen?](#small-groups): The names of the groups of order $8$.
   - *Leads to* [Is there one cover above all others?](#cocycle): Is there one central extension from which all others come?
   - *For the writer:* The eight forms give the elementary abelian group once, $C_4\times C_2$ three times, $D_4$ three times and $Q_8$ once. The wrong turn: the commutator pairing alone should decide. It does not, since $D_4$ and $Q_8$ have the same one. Prove the two identities for commutators with a central value on the page; no finished reading has them. Of the last atom show parts (a) and (c); part (b) belongs to higher cohomology.
8. **What if the normal subgroup is not abelian?** *(tangent)* 2 atoms.
   - *Answer:* Then the average is in general not defined, since a product of errors can depend on their order. But if $N$ is a finite normal subgroup whose order is coprime to its finite index, there is still a complement. One goes down to smaller groups, by the normaliser of a Sylow subgroup and by dividing out its centre, until the kernel is abelian.
   - *Opening:* The matrices with two rows, entries modulo $3$ and determinant $1$ form a group of order $24$ with a normal subgroup of order $8$, the quaternion group. The quotient has order $3$. Average the errors of a section as before. In which order does one multiply them? And yet there is a complement: the powers of the matrix with the rows $(1,1)$ and $(0,1)$.
   - *Afterwards the reader can* say which two steps of the averaging fail
   - *Afterwards the reader can* prove the existence of a complement by induction on the order
   - *Afterwards the reader can* recognise a complement by its order alone
   - *Needs* [Why do coprime orders always split?](#cocycle): The induction ends there.
   - *Needs* [What does the normaliser of a Sylow subgroup contain?](#sylow): The argument of Frattini.
   - *Needs* [Why is there a subgroup of the full power of $p$?](#sylow): Sylow subgroups of the kernel.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): A nontrivial group of prime power order has a centre that is not trivial.
   - *Needs* [Which subgroups does a quotient have?](#homs): One passes to quotients and back.
   - *Needs* [What does the diamond of subgroups say?](#homs): It compares the quotient of the normaliser with that of the group.
   - *Leads to* [How many groups have order $pq$?](#small-groups): In a group of order $pq$ with primes $p<q$ the normal subgroup of order $q$ has the index $p$. The two orders are coprime, so the splitting used there is a case of this theorem, already with an abelian kernel.
   - *For the writer:* Used and not shown before: the centre of a normal subgroup is normal in the whole group. Prove it on the page in one line. Conjugation by a lift depends on the lift once $N$ is not abelian; this is the second step that fails.
9. **Is there one cover above all others?** *(tangent)* 2 atoms.
   - *Answer:* Exactly for perfect groups, those that are generated by commutators. The kernel of the universal central extension is then the second homology group. The formula of Hopf expresses this group by the generators and relations of any presentation.
   - *Opening:* The dihedral and the quaternion group of order $8$ both lie centrally over the four-group. Look for one central extension of the four-group from which exactly one map leads to each of the others, where a map has to respect the projections to the four-group. Suppose that you have found it. Can you change one of its maps a little?
   - *Afterwards the reader can* show that a group with a universal central extension is perfect
   - *Afterwards the reader can* build the universal central extension of a perfect group from a presentation
   - *Needs* [Which groups cover a given group centrally?](#cocycle): Central extensions and commutators of lifts.
   - *Needs* [What may one choose freely?](#free): Free groups and maps out of them.
   - *Needs* [Does the order of the factors matter, and how much?](#solvable): The subgroup of commutators.
   - *Helped by* [Where is the best solution simply the first one?](categories.md#best-solution): The universal extension is a best solution in that sense.
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): The universal covering of a space has a similar name and a similar property. No theorem here connects the two.
   - *For the writer:* This reading waits for the readings on free groups and on commutators.

<a id="higher-cohomology"></a>

### What comes after fixed elements, homomorphic sections and classes of extensions?

1. **What does a short sequence of modules give?** 3 atoms.
   - *Needs, traced:* [Which groups have a given cyclic quotient and a given abelian kernel?](#cocycle) · [What does a subgroup know about the cohomology of the group?](#higher-cohomology)
2. **What does a subgroup know about the cohomology of the group?** 3 atoms.
   - *Needs, traced:* [What does the transfer map compute?](#fusion)

<a id="centre-commutators"></a>

### How far do the centre and the commutators determine each other?

1. **When does a large centre leave few commutators?** 3 atoms.
   - *Needs, traced:* [Why has a symmetric rule so few free numbers?](#complete-reducibility) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [Which generators of a subgroup obey no relation?](#free) · [What does the transfer map compute?](#fusion) · [What does dividing out the kernel leave?](#homs) · [How do indices multiply and intersect?](#index) · [What do centralisers and normalisers hold?](#quotient-group) · [Does the order of the factors matter, and how much?](#solvable)

## Taking apart

Series, their factors, and what the factors do and do not decide.

<a id="jordan-holder"></a>

### What is left when a group has been taken apart as far as it will go?

A list of simple groups, and the list is the same whichever way one goes. One can even point to the place on one route where each piece of the other route appears. The list is not the group, for the same pieces can often be put together in several ways. Some infinite groups have no last pieces. Then one can still refine any two routes until their pieces agree, up to their order.

*What belongs here.* A reading belongs if it takes a group apart along a chain of subgroups, each normal in the one before, and compares the quotients. Groups with abelian pieces only, the minimal normal subgroups, decompositions into direct factors and the ways to put two given pieces together have inquiries of their own.

1. **Do two complete dismantlings give the same pieces?** 3 atoms.
   - *Answer:* Yes. If every subgroup is normal in the one before and no further subgroup can be put in between without breaking this rule, then all routes from the group to $e$ have the same number of steps and the same quotients, up to isomorphism and order. A table of the intersections shows which piece of one route is which piece of the other.
   - *Opening:* Go down in $S_4$ from subgroup to subgroup until only $e$ is left, and never skip a subgroup that lies between. You can pass through groups with $24,6,2,1$ elements. That makes three steps. Or through $24,8,4,2,1$, which makes four. Now add one rule. Each subgroup has to be normal in the one before, and from now on only subgroups that keep this rule count as lying between. Do the two routes keep the rule? If not, at which steps do they break it? Find a route that is allowed. Then try to find two allowed routes with different numbers of steps, in $S_4$ or in the group of the hexagon.
   - *Afterwards the reader can* find a composition series of a small group, and all of them
   - *Afterwards the reader can* fill in the table for two given routes and read from it which pieces belong together
   - *Afterwards the reader can* say where a chain of subgroups breaks the rule
   - *Needs* [Which subgroups does a quotient have?](#homs): The subgroups between a normal subgroup and the group correspond to the subgroups of the quotient.
   - *Needs* [What does the diamond of subgroups say?](#homs): The product of a subgroup and a normal subgroup, and the quotient that both sides share.
   - *Needs* [How large is a product of two subgroups?](#fibres): The number of elements of a product of two subgroups.
   - *Helped by* [How is normality tested without testing everything?](#quotient-group): How one tests that a subgroup is normal.
   - *Leads to* [How does one find the pieces, and what do they count?](#jordan-holder): The list belongs to the group. How does one find it without trying all routes, and what does it tell?
   - *Leads to* [How many double cosets do the triangular matrices have?](#flags): For two full chains of subspaces the same table has one filled place in each row and column. There it is a permutation, and it is all that a change of basis cannot alter.
   - *For the writer:* Neither route of the opening is allowed. The first breaks the rule at the first step, because $S_3$ is not normal in $S_4$, and again in the step from six to two elements. The second breaks it at the first step too, because the group with eight elements is not normal. All allowed routes in $S_4$ pass through $A_4$ and $V_4$ and have the quotients $2,3,2,2$. In the group of the hexagon there are four routes. Three have the quotients $2,2,3$ and one has $2,3,2$. The wrong turn is to argue with numbers. The orders of the pieces multiply to the order of the group, and the factorisation into primes is unique. This is enough if all pieces have prime order. But $60$ can be one piece $A_5$ or four pieces, and an infinite group has no number at all. On the page after this one the reader even gets the factorisation of numbers out of the theorem. The proof to teach has no induction. In one step $G_i/G_{i+1}$ of the first route watch the images of the groups of the second route. They begin with everything and end with nothing. Each is normal in the one before, and the step is simple, so they fall exactly once. This is one filled place in each row. The quotient at a place is described without preferring one of the two routes, so there is also one in each column. The picture is the table for the hexagon, which the reader fills in with the formula for the size of a product. The two pieces with two elements have changed places, and the lists do not show that. Groups that lie between are inserted by the correspondence of subgroups. The proof with refinements is told with the word insert, because the term comes later. The closing problem is to be solved without the theorem just proved, with the lemma on two maximal normal subgroups as a hint. Close with x.grp.series.jordan-holder.09.
2. **How does one find the pieces, and what do they count?** 5 atoms.
   - *Answer:* Take any normal subgroup $N$. The pieces of $G$ are those of $N$ together with those of $G/N$. So the number of pieces adds up where the numbers of elements multiply. For a cyclic group with $n$ elements the pieces are the prime factors of $n$.
   - *Opening:* The group $S_4$ has $24$ elements and falls into four pieces. The group $S_{100}$ has a number of elements with $158$ digits, and it falls into two. The turns of Rubik's cube generate a group with $43\,252\,003\,274\,489\,856\,000$ elements. How many pieces do you expect, and how could one find them without going down through this group step by step? As a first step, look only at the places of the corners and edges, and forget how they are turned.
   - *Afterwards the reader can* find the pieces of a group from one normal subgroup
   - *Afterwards the reader can* prove that the factorisation of a whole number into primes is unique by looking at a cyclic group
   - *Afterwards the reader can* say why a subgroup can have more pieces than the group
   - *Needs* [Do two complete dismantlings give the same pieces?](#jordan-holder): The list of pieces does not depend on the route.
   - *Needs* [What can one note about a permutation if the notes are to be multiplied?](#alternating): The groups $A_n$ with $n\ge5$ are simple, and $S_n$ has no other normal subgroups besides $e$ and itself.
   - *Needs* [What does dividing out the kernel leave?](#homs): A homomorphism gives a normal subgroup and the quotient by it.
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](#cyclic): The subgroups of a finite cyclic group, one for each divisor.
   - *Helped by* [Why can a number not be factored in two ways?](numbers.md#division): The usual proof that prime factors are unique, with numbers alone.
   - *Leads to* [When do the pieces determine the group?](#jordan-holder): The pieces of the cube group are known. Is the group then known?
   - *Leads to* [What can stop the dismantling from ending?](#jordan-holder): Has every group such a list?
   - *For the writer:* The cube group has $21$ pieces, $A_8$, $A_{12}$, twelve groups with two elements and seven with three. The map to the two permutations finds them. Its kernel is commutative, so there the prime factors of its order are the pieces. Its image consists of the pairs of permutations with the same sign. That the six turns of the faces reach every position that satisfies the three conditions is quoted, with the source that the atom names. That the two signs agree is seen on the page, with grp.permutations.eg-sign-quarter-turn. A quarter turn moves four corners in a cycle and four edges in a cycle, so it changes both signs. The proof to teach cuts one route by $N$. Each step of the route appears either in $N$ or in $G/N$, because the image of $N\cap G_i$ in a simple step is everything or nothing. This is the table of the page before with only two rows. The atom uses an exercise for this step, and the page shows the step in full. The wrong turn is that a smaller group has fewer pieces. It is right for normal subgroups. But $A_4$ lies in $A_5$ and has three pieces, and $A_5$ has one. The step that breaks is that the image in a simple step is normal. Then the numbers. A factorisation of $n$ gives a route through the cyclic group with $n$ elements, and two factorisations give two routes. So the theorem on routes contains the theorem on prime numbers. The proof must not use the second one secretly. It needs only division with remainder for the subgroups of a cyclic group, and the page says so. The picture is a scale of orders from $1$ to a number with $158$ digits. The cyclic group with $1024$ elements stands at ten pieces, and $S_{100}$ far to the right at two. Close with the pieces of the invertible matrices with two rows over the field with three elements.
3. **When do the pieces determine the group?** 2 atoms.
   - *Answer:* In general they do not. The pieces do not say how they are put together, side by side or with one acting on the other or in still another way. But some lists leave only one way, for example two pieces $A_5$, or the primes $3,5,17$.
   - *Opening:* Five pieces with two elements each can be put together to $51$ different groups, and ten such pieces to more than $49$ billion. Two pieces $A_5$ with $60$ elements each give exactly one group. Why do two pieces with two elements leave a choice, and two pieces $A_5$ none? Begin with the smallest cases. Find all groups with two pieces of order two, and all groups with a piece of order two and one of order three.
   - *Afterwards the reader can* give two groups with the same pieces and prove that they are different
   - *Afterwards the reader can* decide for a list of primes whether only one group has these pieces
   - *Afterwards the reader can* use a centraliser to split off a direct factor
   - *Needs* [How does one find the pieces, and what do they count?](#jordan-holder): How one finds the pieces.
   - *Needs* [How does one find all symmetries of a group?](#aut): The number of automorphisms of small groups, and of cyclic ones.
   - *Needs* [How many groups have order $pq$?](#small-groups): The groups with $pq$ elements, one of them not commutative if $p$ divides $q-1$.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): A group with $p^k$ elements and $k\ge1$ has a centre that is not trivial.
   - *Needs* [What do centralisers and normalisers hold?](#quotient-group): A group acts on a normal subgroup by conjugation, and the kernel is the centraliser.
   - *Needs* [Why is there only one simple group of order sixty?](#no-simple-order): A simple group with $60$ elements is $A_5$.
   - *Needs* [How does one recognise a direct product from inside?](#direct): How one recognises a direct product from inside.
   - *Helped by* [Which orders allow only one group?](#small-groups): For which $n$ there is only one group with $n$ elements. The condition is the same as for lists of primes.
   - *Helped by* [What does the twist of a semidirect product do?](#complements): One group acts on another, and this gives a new group.
   - *Leads to* [Which tables of errors come from a group?](#cocycle): Two pieces are given, the lower one abelian. How does one list all the ways to put them together?
   - *Leads to* [In how many ways can a group be taken apart?](#jordan-holder): The three groups with the pieces $C_2$ and $A_5$ can be taken apart in two ways, in one way and in one way. How does one count the ways?
   - *For the writer:* The numbers of the opening are quoted, with grp.classification.eg-census-of-small-groups as source. Every group with $2^k$ elements has only pieces with two elements, and the page says so. Two pieces of order two give $C_4$ and $C_2\times C_2$, and a two and a three give $C_6$ and $S_3$. The wrong turn is to multiply the pieces. The upper piece is a quotient, and the group need not contain a copy of it beside the lower one. In $C_4$ the lower piece is $\{0,2\}$, and there is no second subgroup with two elements that one could multiply it with. The pieces $C_2$ and $A_5$ show all three positions. In the product they stand side by side, in $S_5$ the piece $C_2$ can only be on top, and in the matrices with determinant $1$ over the field with five elements only below. The picture has three towers of two blocks. Then the surprise. Let two pieces $A_5$ stand one above the other. The upper one acts on the lower one by conjugation. But the lower one is generated by a cycle of three letters and one of five, so it has at most $20\cdot24=480$ automorphisms, and the group has $3600$ elements. So something acts trivially, and what acts trivially is a normal subgroup that splits off. The page shows where this fails for $S_5$, where conjugation gives $120$ different automorphisms for $120$ elements, and for $C_2,C_2$, where the lower piece commutes with itself and hides in its own centraliser. The same idea decides the lists of primes. If the order of the cyclic group below is a product of different primes $q$, all different from $p$, a piece of order $p$ on top can act on it in a way that is not trivial only if $p$ divides some $q-1$. If it cannot act, all is commutative, because a group is commutative if the quotient by its centre is cyclic. The page proves this in two lines. That the condition for lists of primes is the condition for the number of elements on an earlier page is no accident, but there also groups with other pieces have to be excluded. The proof for lists of primes may be shortened if the reader has the page on numbers with only one group. Close with the pieces $C_2$, $A_6$, which are to be shown to belong to more than one group, and with $A_5$, $A_6$, which belong to only one. The hint is that $(1\,2\,3\,4\,5)$ and $(4\,5\,6)$ generate $A_6$. An automorphism keeps the orders but perhaps not the shape of the cycles, so all $144$ elements of order five and all $80$ of order three have to be counted. A last remark says that six pieces $A_5$ leave a choice again, because one of them can permute the other five.
4. **What can stop the dismantling from ending?** 3 atoms.
   - *Answer:* Two things. One may go down for ever without reaching the bottom, as in $\mathbb Z$. Or one may come to a group other than $1$ from which no next step exists, as at once in the group of all roots of unity of the orders $1,2,4,8,\dots$ A group has last pieces exactly if its chains of subnormal subgroups can neither fall nor rise for ever.
   - *Opening:* Divide $\mathbb Z$ by the even numbers. One piece with two elements is gone, and what is left to take apart, the even numbers, looks exactly like $\mathbb Z$. Now take all complex numbers $z$ for which one of $z^2,z^4,z^8,\dots$ is $1$, with multiplication. Divide this group by $\{1,-1\}$. What does the quotient look like? If such a group had a list of $l$ pieces, what would $l$ have to satisfy? Do you think that an infinite group can have a finite list of pieces at all?
   - *Afterwards the reader can* decide for a given infinite group whether it has a composition series
   - *Afterwards the reader can* prove with a copy of a group inside itself that it has none
   - *Afterwards the reader can* say which of the two things goes wrong in a given group
   - *Needs* [How does one find the pieces, and what do they count?](#jordan-holder): The numbers of pieces of $N$ and $G/N$ add up.
   - *Needs* [What becomes of even and odd when there are infinitely many points?](#alternating): The even permutations that move only finitely many of infinitely many points form a simple group.
   - *Helped by* [What are the subgroups of the integers?](#cyclic): The subgroups of $\mathbb Z$.
   - *Leads to* [What can be compared if the pieces are not the last ones?](#jordan-holder): The integers have no last pieces. Can one compare two routes nevertheless?
   - *Leads to* [Can one go on for ever naming elements that are missing?](rings.md#noetherian): For ideals too one asks which rising chains must stop. What does it have to do with generators?
   - *For the writer:* The quotient of the roots of unity by $\{1,-1\}$ is the same group again, since squaring has just this kernel and is onto. So $l=1+l$ in both cases, and there is no list. The first proof to teach is this one. The number of pieces falls whenever one divides by a normal subgroup other than $1$ or passes to a proper subnormal subgroup. So a group with a list is no copy of such a part of itself. The two groups fail in opposite ways. In $\mathbb Z$ each step exists, but the chain of the multiples of $2,4,8,\dots$ never arrives. Among the roots of unity every proper subgroup is finite, and they form one rising chain, so no proper subgroup is the largest, and the first step does not exist. The picture has two ladders, one without a lowest rung above the bottom and one without a highest rung below the top. The theorem says that these are the only two obstacles. Only the part on subnormal subgroups is shown. That chains are bounded in a group with a list follows from the first proof of the page, because the number of pieces falls at every proper step. The wrong turn is that a group with last pieces must be finite. The even permutations of infinitely many points that move only finitely many of them are one single piece. This group also shows why the word subnormal is needed, for it contains a proper copy of itself. And it contains subgroups that have no list, for example those made of infinitely many separate cycles of three points. The test with copies is not a criterion. The rational numbers have no list, but no proper subgroup of them is a copy, and no quotient by a subgroup other than $0$ is one. Close with x.grp.series.composition-series.14, five groups for which the reader decides.
5. **What can be compared if the pieces are not the last ones?** 3 atoms.
   - *Answer:* Any two routes can be refined until they have the same pieces, up to order. Each uses the steps of the other. It follows that all routes with only cyclic pieces have the same number of infinite pieces.
   - *Opening:* One person goes from $\mathbb Z$ to the multiples of $4$ and then to $0$. Another one goes to the multiples of $6$ and then to $0$. The pieces are $C_4$ and $\mathbb Z$ for the first and $C_6$ and $\mathbb Z$ for the second. Neither has made a mistake, and there are no last pieces to compare. Each of them may now insert more groups, but only groups that one gets from $4\mathbb Z$ and $6\mathbb Z$ by adding and by intersecting. Can they reach the same pieces? Which numbers come in?
   - *Afterwards the reader can* refine two given series until they agree
   - *Afterwards the reader can* find the number of infinite pieces of a group that is built from cyclic ones
   - *Afterwards the reader can* show with this number that two infinite groups are different, and say why equal numbers prove nothing
   - *Needs* [Do two complete dismantlings give the same pieces?](#jordan-holder): The table of intersections.
   - *Needs* [What does the diamond of subgroups say?](#homs): The quotient that a product and an intersection share.
   - *Needs* [When do two subgroups permute?](#fibres): The rule for a product with an intersection, which lets one exchange the two if one subgroup contains another.
   - *Needs* [What are the subgroups of the integers?](#cyclic): The subgroups of $\mathbb Z$, and the subgroups that two of them generate and share.
   - *Helped by* [How does a matrix describe an abelian group?](#fg-abelian): The number of factors $\mathbb Z$ of a commutative group with finitely many generators. Here it is seen from another side.
   - *Leads to* [What did the proof use of groups?](#jordan-holder): The proof uses intersections and products and little else. For what else does it work?
   - *Leads to* [What does equal dimension buy?](linear.md#dimension): The number of infinite pieces behaves like a dimension. What does a dimension decide for vector spaces?
   - *For the writer:* The first person inserts the multiples of $2$ and of $12$, and the second does the same. The multiples of $24$ alone would also do for both, and for any $a$ and $b$ the multiples of $ab$ do. But this is a trick for $\mathbb Z$, while intersections, and products with the next group, work in every group. The pieces are then $2,2,3,\mathbb Z$ and $2,3,2,\mathbb Z$. So the greatest common divisor and the least common multiple come in without being called. The wrong turn is to insert the intersections of $H_i$ with the groups $K_j$ of the other route between $H_i$ and $H_{i+1}$. The multiples of $6$ do not contain those of $4$. The repair is to multiply by $H_{i+1}$ first, and $4\mathbb Z+6\mathbb Z=2\mathbb Z$. The table is that of the first page, but a row can now have several filled places. Read along the rows, it is a refinement of the first route, and along the columns one of the second. The lemma that carries the name of a butterfly says only that one place gives the same quotient when one looks from both sides, and the page proves it with the middle quotient and not with a drawing of twelve groups. The picture is the table for $4$ and $6$ with the entries $2$ and $2$ in the first row and $3$ and $\mathbb Z$ in the second. The reader checks the rows and the columns against the two lists. One must not hope for a common refinement of the two routes themselves. In $C_2\times C_2$ two different routes with one group in the middle are already complete. Then a consequence. A non-zero subgroup of $\mathbb Z$ has finite index, so an infinite cyclic piece, however refined, contains exactly one infinite piece. So this number belongs to the group. It gives a new proof that $\mathbb Z^m$ and $\mathbb Z^n$ differ for $m\ne n$. It works also for groups that are not commutative, as for the group generated by the reflections of a line in two different points, where the number is $1$. Terms may be repeated in the table, and the example with the numbers $2$ and $3$ shows one. Close with this number for the matrices with three rows, whole entries, ones on the diagonal and zeros below. It is $3$.
6. **In how many ways can a group be taken apart?** *(tangent)* 3 atoms.
   - *Answer:* For a finite group other than $1$, add up the numbers of ways for all its maximal normal subgroups. A finite group has only one way exactly if of any two subnormal subgroups one contains the other.
   - *Opening:* Here are two groups with $1024$ elements and ten pieces of order two each. The cyclic one can be taken apart in only one way. The other one is the product of ten groups with two elements, and it can be taken apart in $10\,414\,855\,105\,976\,475$ ways. Where does this number come from? Begin with two and three factors. And in how many ways can one take apart the cyclic group with $60$ elements, and $S_{100}$?
   - *Afterwards the reader can* count the composition series of small groups
   - *Afterwards the reader can* recognise a group that has only one
   - *Afterwards the reader can* find a list of pieces whose order cannot be changed in a given group
   - *Needs* [Do two complete dismantlings give the same pieces?](#jordan-holder): Composition series, and maximal normal subgroups as first steps.
   - *Needs* [How does one find the pieces, and what do they count?](#jordan-holder): Every normal subgroup of a finite group lies on some route, and so does every subnormal one.
   - *Needs* [How many invertible matrices are there?](#gl): Counting vectors over a field with two elements.
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](#cyclic): The subgroups of a finite cyclic group.
   - *Leads to* [How many double cosets do the triangular matrices have?](#flags): The ways through a product of groups with $p$ elements are the full chains of subspaces. How do they lie to each other?
   - *Leads to* [What does a $q$ add to a binomial coefficient?](combinatorics.md#partitions): The number of ways for $C_p^n$ becomes $n!$ if one writes $1$ for $p$. What is behind this?
   - *For the writer:* The recursion is one line, for a way begins with a maximal normal subgroup and goes on inside it. For ten factors of order two there are $2^{10}-1$ first steps, because a subgroup of index two is given by a linear equation. Then $2^9-1$, and so on, and the product is the number of the opening. For $C_{60}$ the ways are the orders in which one can write the prime factors $2,2,3,5$, so there are twelve. For $S_{100}$ there is one. The wrong turn is that a group with only one way is cyclic. It is right for commutative groups and false for $S_3$. There the subgroup with three elements has to stay below, and the order $3,2$ of the quotients from the top does not occur. The picture has the ways of $C_{60}$ as paths in the diagram of the divisors, beside the single line of $C_{1024}$. The page is short and is for a reader who likes to count. For a cyclic group whose order is a product of $n$ different primes the number of ways is $n!$, and for $C_p^n$ it is the product of the numbers $1+p+\dots+p^{i-1}$. At $p=1$ this would be $n!$ too. The page says that this is only a likeness here and names the inquiry in which it becomes a theorem. Close with x.grp.series.composition-factors-in-practice.12, the numbers for the dihedral groups.
7. **What did the proof use of groups?** *(bridge)* 4 atoms.
   - *Answer:* Only that intersections, products and images of the allowed subgroups are allowed again. So one may prescribe a set of homomorphisms from the group to itself that each subgroup has to respect, and the table still works. Then the pieces also remember how the maps act on them. The case of vector spaces gives the dimension.
   - *Opening:* Turn the plane by a quarter, $A(x,y)=(-y,x)$, and calculate with $x$ and $y$ modulo a prime number $p$. Which lines through $0$ does the turn carry into themselves? Try $p=2$, $p=3$ and $p=5$. As a group the plane has $p^2$ elements and two pieces each time. How many pieces are there if one allows only subgroups that the turn carries into themselves? And which lines of the proof with the table have to be read again, if only such subgroups are allowed?
   - *Afterwards the reader can* name the maps, the allowed subgroups and the pieces in a new case
   - *Afterwards the reader can* find the pieces of a matrix with two rows modulo a prime
   - *Afterwards the reader can* prove with the theorem on routes that two finite bases of a vector space have the same number of elements
   - *Needs* [Do two complete dismantlings give the same pieces?](#jordan-holder): The proof with the table.
   - *Needs* [Which lines does a map keep?](linear.md#invariant): Lines that a matrix keeps, and eigenvalues.
   - *Needs* [What does it mean that a ring acts?](rings.md#ring-actions): A ring that acts on an abelian group.
   - *Helped by* [Which primes stay prime?](rings.md#gaussian): The prime numbers $2$, $3$ and $5$ behave in three different ways among the Gaussian integers.
   - *Helped by* [How is one basis exchanged for another?](linear.md#dimension): The usual proof that two bases have the same number of elements.
   - *Leads to* [Which equations have more solutions after dividing out than before?](algebra.md#exact): The numbers of pieces of $N$ and $G/N$ add up. An exact sequence is a way to write down such a situation with maps.
   - *Leads to* [What does a chief series see?](#minimal-normal): Take as maps all conjugations. The allowed subgroups are then the normal ones. What do the pieces look like?
   - *Leads to* [How does a submodule lie in a free module?](rings.md#pid-modules): For a matrix the pieces do not say everything. What is missing?
   - *For the writer:* For $p=5$ the turn keeps two lines, for $p=3$ none, and for $p=2$ exactly one. A kept line needs a number with $\lambda^2=-1$. So the plane has two pieces, one piece, and two equal pieces with only one way down. The reader goes through the proof of the first page with a pencil and marks each place where subgroup must now be allowed subgroup. There are intersections, products of two and images in a quotient, and nothing else. So the theorem holds with such maps at no cost. That the maps are homomorphisms is needed, for otherwise the product of two allowed subgroups need not be allowed. The wrong turn is to forget the maps in the result. For $p=5$ the two pieces are both $C_5$ as groups. But on one of them the turn multiplies by $2$ and on the other by $3$, and the theorem keeps them apart. And for $p=3$ the group has two pieces without the turn and one with it. The picture has three planes of $4$, $9$ and $25$ points with their kept lines. The table that compares the settings is in the atom, with no maps, conjugations, a ring and a field, and the page adds the matrix as the fifth case. For a field there is only one kind of piece, the line, so the list is a number, and this is the dimension. Only the case of two finite bases is shown. Both give complete routes, and the table is enough. That a space with a finite basis has no infinite one needs a bound which is left out. Then the join. Read $(x,y)$ as $x+yi$, and the turn is multiplication by $i$. The allowed subgroups belong to the ideals of the Gaussian integers that contain $p$, and the pieces are the Gaussian prime factors of $p$. So the question which primes stay prime was a question about pieces. The join uses that every ideal of the Gaussian integers has one generator, and the page says so. Close with parts (a) and (b) of x.grp.series.groups-with-operators.10, which ask the same for any matrix and its diagonal blocks. Its part (c) is the opening of this page and is replaced by a new matrix.

<a id="indecomposables"></a>

### Is a decomposition into indecomposable factors unique?

1. **What does an endomorphism do in the long run?** 7 atoms.
   - *Needs, traced:* [What does an isomorphism keep?](#homs) · [Which subgroups are kernels?](#homs)
2. **Why are the indecomposable factors determined?** 9 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [When does a normal subgroup split off by itself?](#indecomposables)
3. **Which familiar groups do not split?** *(tangent)* 7 atoms.
   - *Needs, traced:* [What can one note about a permutation if the notes are to be multiplied?](#alternating) · [How does one recognise a direct product from inside?](#direct) · [What does the diamond of subgroups say?](#homs) · [What do two mirrors make?](#small-specimens)
4. **When does a normal subgroup split off by itself?** *(tangent)* 6 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [What do centralisers and normalisers hold?](#quotient-group)

<a id="minimal-normal"></a>

### What are the smallest normal subgroups made of?

1. **Why is a minimal normal subgroup a power of a simple group?** 7 atoms.
   - *Needs, traced:* [Which subgroups can one name without pointing at them?](#aut) · [When does a normal subgroup split off by itself?](#indecomposables) · [How is normality tested without testing everything?](#quotient-group)
2. **What does a chief series see?** 7 atoms.
   - *Needs, traced:* [Which subgroups does a quotient have?](#homs) · [What did the proof use of groups?](#jordan-holder) · [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal)
3. **What is generated by the minimal normal subgroups?** 5 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct) · [When does a normal subgroup split off by itself?](#indecomposables) · [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal)
4. **How do subnormal subgroups behave?** *(tangent)* 8 atoms.
   - *Needs, traced:* [When do two subgroups give the same action?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [Which subgroups are kernels?](#homs) · [Which subgroups does a quotient have?](#homs) · [Why is a minimal normal subgroup a power of a simple group?](#minimal-normal) · [What do centralisers and normalisers hold?](#quotient-group) · [How do the cosets form a group?](#quotient-group) · [How is normality tested without testing everything?](#quotient-group)

<a id="solvable"></a>

### What controls a solvable group from within?

Its layers. A group is solvable if it can be built in finitely many steps from commutative layers. Commutators find these layers. In a finite solvable group the finest layers that are normal in the whole group are vector spaces over prime fields, the index of every maximal subgroup is the size of one of them, and going up through them one builds a subgroup for every set of primes. Conversely, the subgroups of a finite group betray whether it is solvable, and even whether all these layers are lines.

*What belongs here.* A reading belongs if it derives properties of a group from a chain of normal subgroups with commutative quotients, or shows that such a chain exists. Groups whose layers are central, the simple groups themselves and the solution of equations by radicals have inquiries of their own.

1. **Does the order of the factors matter, and how much?** 5 atoms.
   - *Answer:* Two products of the same elements in different orders differ by an element of $G'$, the subgroup generated by all commutators $aba^{-1}b^{-1}$. The quotient $G/G'$ is commutative, and every homomorphism from $G$ to a commutative group factors through it in exactly one way.
   - *Opening:* Multiply all six elements of $S_3$, each once, in an order that you choose. Do it again in a different order. Which results occur, and which never do? Then take the eight elements $\pm1,\pm i,\pm j,\pm k$ of the quaternion group. Before you compute, guess how many results are possible.
   - *Afterwards the reader can* find $G'$ from a normal subgroup with commutative quotient and a few commutators
   - *Afterwards the reader can* decide whether a quotient is commutative by looking at commutators only
   - *Afterwards the reader can* count the homomorphisms from a group to a cyclic group
   - *Needs* [How is normality tested without testing everything?](#quotient-group): How one tests that a subgroup is normal.
   - *Needs* [What does dividing out the kernel leave?](#homs): A homomorphism factors through the quotient by its kernel.
   - *Helped by* [Which questions about all groups does one group answer?](categories.md#best-solution): One object that answers all questions of a kind. Here $G/G'$ answers all questions about maps to commutative groups.
   - *Leads to* [Do nested commutators always come to an end?](#solvable): The subgroup $G'$ is again a group, with commutators of its own. What happens if one goes on?
   - *For the writer:* In $S_3$ every product is a transposition, and in the quaternion group it is $1$ or $-1$. The page proves that all products lie in one coset of $G'$. That they fill it for every finite group is a theorem of Dénes and Hermann and is only named. The wrong turn is to think that $G'$ is the set of the commutators. This set contains $e$ and is closed under inverses and conjugation, but a product of two commutators need not be a commutator. Small groups do not warn us. By a computer count the first groups where this fails have $96$ elements. The witness that is shown is larger, but it can be checked by hand. The table of $S_3$, coloured by the cosets of $A_3$, is the picture. With two colours it is symmetric.
2. **Do nested commutators always come to an end?** 5 atoms.
   - *Answer:* In a solvable group they do, after a fixed number of rounds. A group is solvable exactly if it has a finite chain of subgroups from the group down to $\{e\}$, each normal in the one before, with commutative quotients. Subgroups and quotients of solvable groups are solvable, and so is a group with a solvable normal subgroup and a solvable quotient by it. For $S_4$ three rounds are enough. For $S_5$ no number is.
   - *Opening:* Take any eight permutations of four books. Form four commutators from them in pairs, then two commutators from these four, then one from these two. Carry it out on the books, for a choice as wild as you like. Where do the books stand at the end? Now add a fifth book, take again eight permutations and three rounds, and do it several times. Is there a number of rounds after which the books are back whatever one has chosen?
   - *Afterwards the reader can* find the derived series of a given group
   - *Afterwards the reader can* prove that a group is solvable with one normal subgroup and its quotient
   - *Afterwards the reader can* prove that a group is not solvable by finding a subgroup other than $\{e\}$ in which every element is a product of commutators of its own elements
   - *Needs* [Does the order of the factors matter, and how much?](#solvable): The quotient by a normal subgroup is commutative exactly if it contains all commutators.
   - *Needs* [Do two complete dismantlings give the same pieces?](#jordan-holder): Chains of subgroups, each normal in the one before.
   - *Needs* [Which few permutations give all of them?](#cycles): The cycles of three letters generate $A_n$.
   - *Leads to* [What can five objects compute?](#solvable): Commutators of five letters never die. Can one use this?
   - *Leads to* [Which numbers of elements allow only solvable groups?](#solvable): Is there a way to see from the number of elements alone that a group is solvable?
   - *Leads to* [Why does the fifth degree fail?](fields.md#radicals): The word solvable comes from equations. This reading shows what the end of the commutators has to do with roots.
   - *For the writer:* With four books everything is back in place, whatever one has chosen. With five books and eight random permutations this happens only in about $33$ of $100$ cases, by an exact count with a computer. With more rounds the books are back more and more often, after seven rounds in more than $999$ of $1000$ cases. So trying at random suggests that ten rounds are enough. This is false, because a clever choice never ends, and the page says so. The three steps for four books are $S_4$, $A_4$, $V_4$, $1$. Solvable and soluble are the same word, and this is said once. The wrong turn is that each round makes the group smaller, so in a finite group it has to end. It breaks where $G'=G$. With five letters every cycle of three letters is a commutator of two others, and the page follows the five points one by one. With four letters the two spare letters would have to be equal, and the identity fails. The picture shows two staircases with $24,12,4,1$ and $120,60,60,60,\dots$ elements.
3. **What can five objects compute?** *(tangent)* 2 atoms.
   - *Answer:* Whether all of any number of switches are on. A fixed list of rearrangements, each of which looks at one switch, moves the objects exactly if all are on, and for $n$ switches fewer than $4n^2$ steps are enough. The commutator does the work, for it is $e$ as soon as one of its two entries is $e$. In a commutative group this is impossible even for two switches.
   - *Opening:* Four switches are hidden in four rooms. You own five books on a shelf and have no paper, and you do not trust your memory. You plan a tour of sixteen visits in advance. For each visit you also fix how you will rearrange the books if the switch is on. If it is off, you leave them as they are. At the end one look at the shelf shall tell whether all four switches are on. The books shall have moved in this one case only. Begin with two switches and four visits. And do you really need five books?
   - *Afterwards the reader can* write the list for two and for four switches
   - *Afterwards the reader can* say how to ask whether a given switch is off instead of on
   - *Afterwards the reader can* prove that no list works in a commutative group as soon as there are two switches
   - *Needs* [Do nested commutators always come to an end?](#solvable): With five letters a cycle of three letters is a commutator of two such cycles.
   - *Helped by* [Why can few layers not count?](computation.md#lower): What circuits with few layers cannot compute.
   - *Leads to* [Nearly everything is hard. Can one show a single hard thing?](computation.md#lower): Lists of this kind compute other yes-or-no questions too. Most questions about many switches need very long computations.
   - *For the writer:* For two switches take $\alpha$ if the first is on, $\beta$ if the second is on, then $\alpha^{-1}$ and $\beta^{-1}$ in the same way, where $\alpha$ and $\beta$ do not commute. For four switches each of the four entries is replaced by such a list of four. Here two cycles of three letters with one letter in common are wanted, because their commutator is again such a cycle, and so one can go on for ever. A cycle names books and not places, and the page fixes in which order products are read. The atom reads them from the right, so a tour takes its list from the end. The sixteen visits are printed once as four blocks of four, with the shelf after each block. That sixteen visits are the least number is not claimed. The wrong turn is to count. One moves the books one step round a cycle for each switch that is on. But then one switch alone already moves the books. In a commutative group no other plan helps, because the four outcomes for two switches are tied together by one equation. A theorem of Barrington says exactly what lists of polynomial length compute with five letters. It is quoted. Do not say that solvable groups cannot join the switches. With three books it can be done for every number of switches, but the lists of the closing problem grow exponentially. What a solvable group loses is nesting without end. With three books it fails at the second join. With four books it still works for four switches, but not for eight, since three rounds of commutators end there. To ask whether a switch is off one lets the books move if it is off, which the rules of the opening do not allow yet. The closing problem is $\texttt{x.grp.layers.three-books}$.
4. **How large can the step to a maximal subgroup be?** 7 atoms.
   - *Answer:* In a finite solvable group its index is a power of a prime. A normal chain that cannot be refined by normal subgroups has quotients that are vector spaces over prime fields. A maximal subgroup is, after dividing by a normal subgroup, a complement to one such layer, and its index is the number of elements of this layer.
   - *Opening:* A group acts on $m$ points so that every point can be brought to every other one. It also respects no grouping of the points into sets, apart from the two trivial ones, where each point is alone or all are together. For $m=4$ the group $S_4$ is an example, for $m=5$ the maps $x\mapsto ax+b$ with $a\ne0$ of the numbers modulo $5$. Both are solvable. Look for a solvable group that does this with $6$ points. If you do not find one, try $7$, $8$, $9$ and $10$, where the points may also be pairs or triples of numbers, and guess what is wrong with some of the numbers.
   - *Afterwards the reader can* list the maximal subgroups of a small solvable group with their indices and say which layer each one misses
   - *Afterwards the reader can* prove that a minimal normal subgroup of a finite solvable group is a vector space over a prime field
   - *Afterwards the reader can* show that a maximal subgroup is a complement of a commutative minimal normal subgroup that it does not contain
   - *Needs* [Do nested commutators always come to an end?](#solvable): Subgroups and quotients of solvable groups are solvable, and the derived series.
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): The points of a transitive action are the cosets of a stabiliser.
   - *Needs* [What does a block know about a stabiliser?](#blocks): The sets of a grouping that is respected belong to the subgroups above a stabiliser.
   - *Needs* [Which subgroups does a quotient have?](#homs): The subgroups above a normal subgroup are the subgroups of the quotient.
   - *Leads to* [Which primitive groups are affine?](#primitive): The points of the opening become the points of a space over a prime field, and the group acts by affine maps.
   - *Leads to* [May one ask for the parts of several primes at once?](#solvable): One can go up through the layers one by one. Which subgroups can one build on the way?
   - *For the writer:* For $6$ and $10$ points there is no solvable group. The other numbers up to $10$ are powers of primes, and for each of them there is one. A group that can bring every point to every other one, on at least two points, respects no other grouping exactly if the stabiliser of a point is a maximal subgroup, and this is the bridge from the opening to the question. Its index is the number of points. The converse is false. The simple group with $168$ elements has maximal subgroups of the indices $7$, $7$ and $8$ only, up to conjugation. The wrong turn is this. A finite solvable group has a chain with quotients of prime order, so a maximal subgroup should have prime index. In $A_4$ the subgroup $C_3$ is maximal and has the index $4$. The layers of prime order are normal in the one before, but not in the whole group. The picture is $S_4$ as three layers with $2$, $3$ and $4$ elements, the last one a plane with four points, and the maximal subgroups $A_4$, $D_4$ and $S_3$, each of which misses one layer.
5. **Which numbers of elements allow only solvable groups?** *(tangent)* 4 atoms.
   - *Answer:* All groups with $n$ elements are solvable exactly if no non-abelian simple group has an order that divides $n$. So a question about all groups becomes a question about simple ones. The smallest $n$ for which some group with $n$ elements is not solvable is $60$.
   - *Opening:* Up to isomorphism there are $6065$ groups with at most $200$ elements. How many of them do you expect to be not solvable, a half, a tenth, a hundredth? You know one with $60$ elements. Use it to make others, and say which numbers of elements you reach.
   - *Afterwards the reader can* decide from a list of the orders of simple groups whether a number allows only solvable groups
   - *Afterwards the reader can* prove by a smallest counterexample that a whole set of orders is harmless
   - *Needs* [Do nested commutators always come to an end?](#solvable): A group is solvable exactly if a normal subgroup and the quotient by it are.
   - *Needs* [What does a number forbid?](#no-simple-order): How one shows that no simple group has a given number of elements.
   - *Helped by* [Why is there only one simple group of order sixty?](#no-simple-order): Up to isomorphism $A_5$ is the only simple group with $60$ elements.
   - *Leads to* [What do representations prove about orders?](#no-simple-order): If only two primes divide the order, the group is solvable. The proof uses characters.
   - *For the writer:* Only six of the $6065$ groups are not solvable, one with $60$ elements, three with $120$, one with $168$ and one with $180$, counted with a computer. Up to $1000$ only twenty orders have a group that is not solvable, namely the multiples of $60$ and of $168$. The wrong turn is to ask only whether a simple group has exactly $n$ elements. None has $120$, but $S_5$ is not solvable. The divisors have to be asked too. The picture shows the numbers up to $1000$ with the twenty marked.
6. **May one ask for the parts of several primes at once?** 3 atoms.
   - *Answer:* In a finite solvable group one may. For every set of primes there is a subgroup whose order is exactly the part of $|G|$ made of these primes. Any two of them are conjugate, and every subgroup whose order has only these primes lies in one. In other groups such a subgroup may be missing.
   - *Opening:* By Sylow's theorem every group with $60=4\cdot3\cdot5$ elements has subgroups with $4$, with $3$ and with $5$ elements. Now combine two of the primes and ask for subgroups with $12$, $15$ and $20$ elements. Up to isomorphism there are $13$ groups with $60$ elements. In twelve of them all three exist. Which is the thirteenth, and which of the three does it have?
   - *Afterwards the reader can* find the Hall subgroups of a given solvable group and count them
   - *Afterwards the reader can* build a subgroup for a given set of primes layer by layer
   - *Afterwards the reader can* use the conjugacy of such subgroups to write a group as a product with a normaliser
   - *Needs* [How large can the step to a maximal subgroup be?](#solvable): The layers of a finite solvable group are groups of prime power order.
   - *Needs* [Why do coprime orders always split?](#cocycle): If a commutative normal subgroup and the quotient by it have orders without a common prime, there is a complement, and any two complements are conjugate.
   - *Needs* [Why is there only one simple group of order sixty?](#no-simple-order): Up to isomorphism $A_5$ is the only simple group with $60$ elements. A group with $60$ elements that is not solvable has to be simple, since all groups with fewer elements are solvable, and the page says so.
   - *Needs* [Why are they all conjugate?](#sylow): The case of one prime, which holds in every finite group.
   - *Leads to* [Can subgroups prove that a group is solvable?](#solvable): Only the group $A_5$ failed. Do such subgroups exist only in solvable groups?
   - *For the writer:* The thirteenth group is $A_5$. It has subgroups with $12$ elements and none with $15$ or $20$. The wrong turn is to multiply a Sylow subgroup for one prime by one for another. In the group of the $42$ maps $x\mapsto ax+b$ modulo $7$ there are seven subgroups with two elements and seven with three. Of the $49$ pairs only $7$ give a subgroup with six elements, namely those with the same fixed point. The choices have to fit together, and the proof makes them layer by layer. Only one situation is hard, namely a group with the wanted primes on top of a commutative layer with another prime. The picture is a ladder of layers. At each rung one keeps the layer or cuts it off. The group $S_4$ and the prime $2$ carry it, with a layer of four kept, one of three cut and one of two kept. For one prime this proves Sylow's theorem again, but only for solvable groups. The conjugacy also counts the subgroups, by the index of a normaliser. The product with a normaliser is shown at $S_4$ and $V_4$ here and used three pages later. Close with a normal subgroup $N$ that is solvable, while $G/N$ need not be. If $G/N$ has a subgroup for the given primes, so has $G$, and the reader climbs the layers of $G$ inside $N$.
7. **Can subgroups prove that a group is solvable?** 4 atoms.
   - *Answer:* Yes. If for every prime $p$ there is a subgroup whose index is the full power of $p$ in $|G|$, then the finite group $G$ is solvable. The intersections of such subgroups give a subgroup for every set of primes, and among them Sylow subgroups, one for each prime, any two of which commute as sets.
   - *Opening:* There is a simple group with $168=8\cdot3\cdot7$ elements. It has a subgroup of index $8$ and one of index $7$. Show that it has none of index $3$. Now let a finite group have, for each prime $p$ that divides its order, a subgroup whose index is the full power of $p$ in this order. Intersect two of these subgroups. How many elements does the intersection have? What do you expect of such a group?
   - *Afterwards the reader can* compute the order of an intersection of subgroups whose indices have no common prime
   - *Afterwards the reader can* make Sylow subgroups that commute as sets from one subgroup for each prime, whose index is the full power of this prime
   - *Afterwards the reader can* say where the proof breaks if one of the primes is missing
   - *Needs* [May one ask for the parts of several primes at once?](#solvable): Finite solvable groups have a subgroup for every set of primes.
   - *Needs* [How large can the step to a maximal subgroup be?](#solvable): A minimal normal subgroup of a finite solvable group has prime power order.
   - *Needs* [What do representations prove about orders?](#no-simple-order): A group whose order has at most two prime divisors is solvable.
   - *Needs* [How large is a product of two subgroups?](#fibres): The number of elements of a product of two subgroups.
   - *Leads to* [When does every divisor have its subgroup?](#solvable): For the parts of $|G|$ without a common prime everything is settled. What about the other divisors, such as $6$ in $12$?
   - *For the writer:* A subgroup of index $3$ gives a homomorphism to $S_3$ that is not trivial, and its kernel is not $1$ because the group has more than six elements. So a simple group with $168$ elements has no such subgroup. For the general theorem this does not help, because the indices can be large, and not simple is weaker than solvable. In a smallest counterexample one of the given subgroups is solvable, and a minimal normal subgroup of it lies in a second one. All conjugates then stay in this second one, so the group is not simple. This needs a third prime. For two primes the theorem is Burnside's. The wrong turn is to take one or two such subgroups as good evidence. The group $A_5$ has one, and the simple group with $168$ elements has two of three.
8. **When does every divisor have its subgroup?** 5 atoms.
   - *Answer:* It does if there is a normal chain, with all terms normal in the whole group, whose quotients have prime order. Such a finite group is called supersolvable. Then the primes can also be sorted, so that the largest one lies at the bottom. The converse is false for a single group. The group $S_4$ has a subgroup for every divisor but no such chain.
   - *Opening:* The group $A_4$ has $12$ elements and no subgroup with $6$. The group $S_4$ contains $A_4$ and has $24$ elements. Look in it for subgroups with $1,2,3,4,6,8,12$ and $24$ elements. Do you find all of them? If so, how can the larger group be better than the smaller one inside it?
   - *Afterwards the reader can* decide whether a small group is supersolvable
   - *Afterwards the reader can* sort the layers of a supersolvable group so that the primes do not increase from the bottom up
   - *Afterwards the reader can* build a subgroup for a given divisor of the order of a supersolvable group
   - *Needs* [How large can the step to a maximal subgroup be?](#solvable): The finest normal layers, and the index of a maximal subgroup as the size of one of them.
   - *Needs* [Why do coprime orders always split?](#cocycle): A commutative normal subgroup whose order has no common prime with its index has a complement.
   - *Needs* [How many groups have order $pq$?](#small-groups): In a group with $pq$ elements the subgroup for the larger prime is normal.
   - *Leads to* [What do the maximal subgroups betray of the layers?](#solvable): Maximal subgroups of a finite supersolvable group have prime index. What if one knows only that?
   - *For the writer:* All eight subgroups exist in $S_4$. A subgroup with six elements of $S_4$ is a copy of $S_3$ and does not lie in $A_4$. So having a subgroup for each divisor does not pass to subgroups, while being supersolvable does. The wrong turn is to go down in $A_4$ through $V_4$ and $C_2$ with quotients $3,2,2$ and to think that this is a chain of the wanted kind. The last subgroup is not normal in $A_4$, so one cannot divide by it. The heart of the sorting is a group with $pq$ elements and $p<q$. It has only one subgroup with $q$ elements, so this one may go below. The picture shows a tower of primes before and after the sorting. The invertible triangular matrices over a field with $p$ elements carry a full chain of subspaces into itself, and this looks like the chain here.
9. **What do the maximal subgroups betray of the layers?** 3 atoms.
   - *Answer:* Whether all of them have prime order. A finite group is supersolvable exactly if every maximal subgroup has prime index. One need not know beforehand that the group is solvable.
   - *Opening:* The maximal subgroups of $S_4$ have the indices $2$, $3$ and $4$, and those of $A_5$ have the indices $5$, $6$ and $10$. Now you hear of a finite group and are told only that the index of every maximal subgroup is a prime. This excludes both groups. Nothing is said about normal subgroups, or about whether the group is solvable. What would you try to prove about it first? Begin with the largest prime that divides the number of elements. How many Sylow subgroups can there be for it?
   - *Afterwards the reader can* decide from a table of maximal subgroups whether a finite group is supersolvable
   - *Afterwards the reader can* find the size of a minimal normal subgroup from a maximal subgroup that misses it, in a solvable group
   - *Afterwards the reader can* prove that an automorphism is the identity if it moves elements only within the cosets of a normal chain and its order has no common prime with the order of the group
   - *Needs* [When does every divisor have its subgroup?](#solvable): Supersolvable groups, and the prime index of their maximal subgroups.
   - *Needs* [How large can the step to a maximal subgroup be?](#solvable): Minimal normal subgroups of solvable groups, and maximal subgroups as complements.
   - *Needs* [May one ask for the parts of several primes at once?](#solvable): Complements of a Sylow subgroup, and the product of a normal subgroup with a normaliser.
   - *Needs* [What does the normaliser of a Sylow subgroup contain?](#sylow): A group is the product of a normal subgroup and the normaliser of a Sylow subgroup of it.
   - *Needs* [How does one find all symmetries of a group?](#aut): The automorphisms of a group with $p$ elements form a commutative group with $p-1$ elements.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): In a group whose order is a power of $p$, counting conjugates modulo $p$ finds elements in the centre.
   - *Leads to* [What if every subgroup has a subgroup for every divisor?](#solvable): The group $S_4$ has a subgroup for every divisor and is not supersolvable. What does one have to ask of the divisors instead?
   - *Leads to* [What may be left out of every generating set?](#nilpotent): The hidden floor lay in the intersection of all maximal subgroups. What else lies in it?
   - *For the writer:* The start of the proof is two problems with solutions. In $\texttt{x.grp.solvable.supersolvable-groups.14}$ a count of the Sylow subgroups modulo the largest prime $p$ shows that the Sylow subgroup $P$ is normal, and then that the group is solvable. This one is done in the text. The other, $\texttt{x.grp.solvable.supersolvable-groups.15}$, says what a smallest counterexample looks like and is done with guided pauses. If a maximal subgroup misses a minimal normal subgroup $N$, its index is the size of $N$, so $N$ has prime order. The wrong turn is to stop here. Every maximal subgroup may contain $N$, as with $\{1,-1\}$ in the quaternion group, and then no index tells the size of $N$. There is a group with $48$ elements, $C_4\times C_4$ with three elements acting on it, in which the only minimal normal subgroup has four elements and lies in all maximal subgroups. There the indices are $3$ and $4$, and it is the layer above that betrays the hidden one. This is the theorem in one example. The way out in general is that a complement $Q$ of $P$ acts on the layers above $N$ in a known way, and that, because $N$ lies in every maximal subgroup, an element of $Q$ which acts trivially on $P/N$ is $e$. So $Q$ acts on $N$ by maps that commute and satisfy $\alpha^{p-1}=1$. Such maps have a common eigenvector. That they commute would not be enough, as $C_3$ on $V_4$ inside $A_4$ shows. To find an eigenvector of one map, multiply a vector by $\alpha-1$, $\alpha-2$, and so on up to $\alpha-(p-1)$, and take the last result that is not $0$. The picture is a tower of lines over a hidden floor, with a group acting from the side. An older proof uses the Fitting subgroup and is named in the margin. Close with the theorem on the quotient by the intersection of all maximal subgroups. The reader proves it in three lines from both directions of the theorem.
10. **What if every subgroup has a subgroup for every divisor?** *(tangent)* 1 atoms.
   - *Answer:* Then the finite group is supersolvable, and the converse holds too. So the group $S_4$ failed only because the condition was asked of the whole group and not of its subgroup $A_4$.
   - *Opening:* The group $S_4$ has a subgroup for each divisor of $24$, but its subgroup $A_4$ has none with six elements. Ask more of a finite group. Every subgroup shall have a subgroup for every divisor of its own order. Which groups with at most $24$ elements that you know pass this test? If a group fails it, take a smallest subgroup that fails. Which divisor do you expect it to lack?
   - *Afterwards the reader can* find in a group that is not supersolvable a subgroup that lacks a divisor
   - *Afterwards the reader can* prove a theorem on a finite group by an induction in which all proper subgroups are known
   - *Needs* [What do the maximal subgroups betray of the layers?](#solvable): Prime index of all maximal subgroups is enough.
   - *Needs* [When does every divisor have its subgroup?](#solvable): Subgroups for all divisors, layers of prime order and the normal Sylow subgroup for the largest prime.
   - *Needs* [May one ask for the parts of several primes at once?](#solvable): Complements of a Sylow subgroup.
   - *Needs* [Why is a subgroup of smallest prime index normal?](#index): A subgroup whose index is the smallest prime divisor of the order is normal.
   - *For the writer:* In a smallest group that fails to be supersolvable the proof uses only two divisors, those with the smallest prime $q$ and with the largest prime $p$ as index. So such a group lacks a subgroup of index $q$ or of index $p$. The group $A_4$ lacks index $2$. The first subgroup, of index $q$, gives the normal Sylow subgroup $P$. The second one, of index $p$, cuts a piece of index $p$ out of $P$, and this piece is compared with the piece that a maximal subgroup cuts out. The wrong turn is an induction over quotients, as for solvable groups. The condition passes to subgroups at once, but that it passes to quotients is not clear before the theorem is proved. The picture is the diamond of the two pieces of $P$, with the same quotient on both sides. The theorem is known, and the page must not call it new. Close with $\texttt{x.grp.solvable.supersolvable-groups.17}$, which counts the supersolvable subgroups of $S_4$.

<a id="nilpotent"></a>

### How far is a group from commuting, and how is the distance measured?

Take commutators with everything, again and again. In a nilpotent group nothing is left after a fixed number of rounds, and this number, the class, measures the distance. It is at most $1$ exactly for the commutative groups. For finite groups the same groups appear under other names. They are those in which the primes do not disturb each other, those whose commutators are never needed for generating, and those in which a test with two elements always ends. The share of the pairs that commute measures the distance in another way, and near the top it moves only in jumps.

*What belongs here.* A reading belongs if it measures how far commutators reach, or compares a finite group with its nilpotent part. Properties of the groups with a power of a prime as their order, the layers as a Lie ring and the counting of conjugacy classes have inquiries of their own.

1. **How many commutators can one nest before nothing is left?** 6 atoms.
   - *Answer:* In a nilpotent group a fixed number, the class. One can count it from above, by taking commutators with the whole group again and again, or from below, by dividing by the centre again and again. The subgroups on the two ways may differ, but the number of steps is the same.
   - *Opening:* Eight lamps stand in a circle, and one of them is on. At each tick every lamp compares itself with its right neighbour. After the tick it is on exactly if the two were different. What happens in the end? Now take six lamps, and then seven.
   - *Afterwards the reader can* find both series for the symmetry group of a regular polygon
   - *Afterwards the reader can* prove that a group is not nilpotent by finding where a series stops moving
   - *Afterwards the reader can* find the class of a small group by dividing by the centre
   - *Needs* [Does the order of the factors matter, and how much?](#solvable): Commutators, and the commutative quotient by the subgroup that they generate.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): A group whose order is a power of a prime has a centre that is not trivial, unless the group is trivial.
   - *Needs* [What does the twist of a semidirect product do?](#complements): One group acts on another, and this gives a new group.
   - *Helped by* [What do the powers of a nilpotent matrix show?](linear.md#annihilate): A map of which some power is $0$.
   - *Leads to* [What do the orders of elements say about a finite group?](#nilpotent): For groups of prime power order the rounds always end. What does this say about all finite groups?
   - *Leads to* [How fast do nested commutators sink?](#nilpotent): Here one entry of each commutator is any element of the group. What if both entries are commutators?
   - *For the writer:* The tick is the commutator with the turn of the circle, and this carries the page. It is said right after the lamps have gone dark. For $1,2,4,8,16$ lamps everything goes dark, and with one lamp on at the start it takes exactly that many ticks. For all other numbers one lit lamp never goes dark. The wrong turn is that each round loses something, so in a finite group it has to end. With three lamps the pattern with one light becomes one with two lights, and the three patterns with two lights follow each other for ever. In the same way $S_3$ stops at $A_3$. On the lamps the commutator with the turn, or with its inverse, is the linear map $T-1$, and modulo $2$ its eighth power is $T^8-1=0$. The pages before write $aba^{-1}b^{-1}$ for the commutator, the atoms here $a^{-1}b^{-1}ab$. No subgroup changes with it, and the page says so once. The picture has the circle of eight in nine rows, the last one dark. Close with $\texttt{x.grp.nilpotent.central-series.12}$.
2. **How fast do nested commutators sink?** 7 atoms.
   - *Answer:* Depths add. If $a$ lies in the $i$th and $b$ in the $j$th term of the lower central series, their commutator lies in the term $i+j$. So $k$ rounds in which commutators are paired with each other lead down to the term $2^k$. A group of class $c\ge1$ needs at most $\lfloor\log_2c\rfloor+1$ such rounds.
   - *Opening:* Take four matrices with four rows, with ones on the diagonal and zeros below it. Above the diagonal put any numbers. Begin with matrices that have a single entry there, and choose some that do not commute. Form a commutator from the first two and one from the last two, and then the commutator of these two. What comes out? Try to find a choice with another result. Then nest differently. Start with one matrix, and in each round take the commutator of the last result with one more matrix. After how many rounds does the same happen for every choice? What do you expect for eight matrices with eight rows, first in pairs and then one by one?
   - *Afterwards the reader can* bound the derived length of a nilpotent group by its class
   - *Afterwards the reader can* use two trivial triple commutators to show that a third one is trivial
   - *Afterwards the reader can* find the depth of a triangular matrix and of a commutator of two
   - *Needs* [How many commutators can one nest before nothing is left?](#nilpotent): The lower central series and the class.
   - *Needs* [Do nested commutators always come to an end?](#solvable): The derived series, which pairs commutators with each other.
   - *Leads to* [What bracket do commutators leave on the layers?](#dimension-subgroups): On the layers of the lower central series the identity with three words becomes the identity of Jacobi.
   - *Leads to* [What fixes every layer of a chain?](#nilpotent): The lemma on three subgroups also works if one of them is a group of symmetries.
   - *For the writer:* With four rows two rounds in pairs always end in the identity, and one by one it takes three. With eight rows it is three rounds against seven, because the class of the group is $7$. Both times the depth has to reach the number of rows. In pairs it doubles in each round, and one by one it grows by one. This contrast carries the page. The wrong turn is to move brackets as in a product. For subgroups $[[H,K],L]$ and $[H,[K,L]]$ differ already in $S_3$. What is true is a law with three terms in a circle, and its proof writes three words whose neighbours cancel. The picture is a matrix in which the first diagonal that is not zero sinks by addition. Close with $\texttt{x.grp.nilpotent.commutator-calculus.17}$, which shows that the bound is reached for every $c$.
3. **What do the orders of elements say about a finite group?** 4 atoms.
   - *Answer:* If the order of $xy$ is always the product of the orders of $x$ and $y$ when these have no common prime, then the finite group is nilpotent, and it is the direct product of its Sylow subgroups. This is also the same as each of the following. Every proper subgroup is smaller than its normaliser. Every maximal subgroup is normal. Any two elements whose orders have no common prime commute.
   - *Opening:* In $C_3\times D_4$ an element of order $3$ times one of order $4$ always has the order $12$. In $S_3$ an element of order $3$ times one of order $2$ has the order $2$. About a third finite group you know only one thing: whenever the orders of $x$ and $y$ have no common prime, the order of $xy$ is their product. Nobody has said that anything commutes. What can you prove?
   - *Afterwards the reader can* decide from the Sylow subgroups, or from orders of elements, whether a finite group is nilpotent
   - *Afterwards the reader can* go from any subgroup of a finite nilpotent group to the whole group through normalisers
   - *Afterwards the reader can* give a normal subgroup for each divisor of the order of a finite nilpotent group
   - *Needs* [How many commutators can one nest before nothing is left?](#nilpotent): Nilpotent groups, among them all groups of prime power order.
   - *Needs* [Which group is the direct product of its Sylow subgroups?](#sylow): A finite group all of whose Sylow subgroups are normal is their direct product.
   - *Needs* [Why is there a subgroup of the full power of $p$?](#sylow): For each prime there is a subgroup with the full power as its order.
   - *Needs* [What does the normaliser of a Sylow subgroup contain?](#sylow): A subgroup that contains the normaliser of a Sylow subgroup is its own normaliser.
   - *Leads to* [What may be left out of every generating set?](#nilpotent): All maximal subgroups of such a group are normal. What do all of them have in common?
   - *Leads to* [Do two elements suffice to see that a finite group is not nilpotent?](#nilpotent): What does a finite group look like that just misses these conditions?
   - *For the writer:* One count carries the page. Choose a Sylow subgroup for each prime and multiply one element from each. If orders multiply, all these products are different, so every element of the group is one of them, and then each Sylow subgroup contains all elements of its kind. The wrong turn is to look at one pair and to conclude that it commutes. In $C_3\times S_3$ there is a pair of orders $3$ and $2$ whose product has the order $6$ and which does not commute. The list of equivalent conditions is closed with short steps. The first page gives that a product of finitely many nilpotent groups is nilpotent. The page on Sylow normalisers gives that a Sylow subgroup is normal as soon as normalisers grow or maximal subgroups are normal. The picture is a box with one edge for each prime, and it is filled exactly once. Close with $\texttt{x.grp.nilpotent.finite-characterisation.16}$, a search among small groups which prepares the page on groups that are almost nilpotent. Its last part is proved, and its conjecture is left open here.
4. **What may be left out of every generating set?** 5 atoms.
   - *Answer:* Exactly the elements that lie in all maximal subgroups. They form the Frattini subgroup $\Phi(G)$. A set of elements generates a finite group as soon as it does so modulo $\Phi(G)$. And a finite group is nilpotent exactly if all its commutators may be left out.
   - *Opening:* Choose two elements of $D_4$ at random, with repetition allowed. The chance that they generate the group is $\frac38$. Check this. Now do the same in the symmetry group of a regular polygon with $512$ corners, which has $1024$ elements. How does the chance change? Guess before you compute.
   - *Afterwards the reader can* find the Frattini subgroup of a small group from its maximal subgroups
   - *Afterwards the reader can* count generating pairs in a quotient instead of in the group
   - *Afterwards the reader can* decide whether a finite group is nilpotent from its maximal subgroups
   - *Needs* [What do the orders of elements say about a finite group?](#nilpotent): A finite group is nilpotent exactly if its maximal subgroups are normal.
   - *Needs* [What does the normaliser of a Sylow subgroup contain?](#sylow): A group is the product of a normal subgroup and the normaliser of a Sylow subgroup of it.
   - *Helped by* [What do the maximal subgroups betray of the layers?](#solvable): There a layer lay in the intersection of all maximal subgroups, and no index could show its size.
   - *Leads to* [What do the maximal subgroups of a $p$-group meet in?](#p-groups): For a group of prime power order the quotient by the Frattini subgroup is a vector space, and generators become a matter of dimension.
   - *Leads to* [When do generators at one point generate?](rings.md#local): For finitely generated modules over a ring with only one maximal ideal there is a part that may always be left out too. For finite commutative groups of prime power order the two theorems are the same.
   - *Leads to* [How large can a finite solvable group be over its largest nilpotent normal subgroup?](#nilpotent): In a finite group the part that may be left out is always nilpotent and normal. Is there a largest subgroup of this kind?
   - *For the writer:* The chance is $\frac38$ in both groups, because both have the quotient $C_2\times C_2$ modulo the Frattini subgroup, and there six of the sixteen ordered pairs generate. This carries the page. The wrong turn is to think of bases, where a list from which nothing can be dropped always has the same length. In $\mathbb Z/30$ such lists have one, two or three elements. For infinite groups the first proof needs Zorn's lemma, and in $\mathbb Q$ every single element may be left out, though not all of them together. The picture shows $D_4$ as four cosets above $C_2\times C_2$, and the pairs that generate above are those over pairs that generate below. Close with $\texttt{x.grp.nilpotent.frattini-subgroup.13}$.
5. **How large can a finite solvable group be over its largest nilpotent normal subgroup?** 5 atoms.
   - *Answer:* Two nilpotent normal subgroups of classes $c$ and $d$ generate one of class at most $c+d$. So a finite group has a largest one, the Fitting subgroup $F$. If the group is solvable, everything that commutes with $F$ lies in $F$, and the number of elements of $G$ divides $|Z(F)|\cdot|\operatorname{Aut}(F)|$.
   - *Opening:* A finite solvable group has a normal subgroup $V$ with four elements, and every nilpotent normal subgroup lies in $V$. Can the group have a million elements? Can it have a hundred? Look first for such groups that you know.
   - *Afterwards the reader can* find the Fitting subgroup of a small group
   - *Afterwards the reader can* bound a finite solvable group by its Fitting subgroup
   - *Afterwards the reader can* say why the bound fails if the group is not solvable
   - *Needs* [How fast do nested commutators sink?](#nilpotent): The commutator of a product of normal subgroups, and the depth of nested commutators.
   - *Needs* [Do nested commutators always come to an end?](#solvable): The last non-trivial term of the derived series is commutative.
   - *Needs* [What do the orders of elements say about a finite group?](#nilpotent): In a finite nilpotent group elements whose orders have no common prime commute.
   - *Needs* [What does the normaliser of a Sylow subgroup contain?](#sylow): A group is the product of a normal subgroup and the normaliser of a Sylow subgroup of it.
   - *Needs* [How does one find all symmetries of a group?](#aut): The automorphisms of the two groups with four elements.
   - *Leads to* [What does a chief series see?](#minimal-normal): The Fitting subgroup is what acts trivially on every layer of a normal chain that cannot be refined.
   - *Leads to* [What do the maximal subgroups betray of the layers?](#solvable): The theorem on prime indices has an older proof that uses this subgroup.
   - *For the writer:* The action on $F$ by conjugation carries the page. The question what an element does to $V$, and what can be said about one that does nothing, comes after the reader has tried. The group of the opening has at most $24$ elements, and the closing problem $\texttt{x.grp.quiet.four-elements}$ finds that only $C_4$, $C_2\times C_2$, $A_4$ and $S_4$ are possible. The wrong turn is to forget the word solvable. In $A_5$ the largest nilpotent normal subgroup is trivial, everything commutes with it, and it says nothing about the group. A second one is to forget the word normal, since $S_3$ is generated by two nilpotent subgroups. The picture shows $S_4$ over $V$, with $S_3$ moving the three other elements. The older proof of Huppert's theorem, $\texttt{grp.solvable.huppert-converse.proof-act-on-the-minimal-normal-subgroup}$, can be read after this page, and one closing paragraph says how. It also needs that a finite group is nilpotent if its quotient by the Frattini subgroup is. In it the quotient by $F$ turns out to be commutative, because $F$ is all that acts trivially on lines.
6. **Do two elements suffice to see that a finite group is not nilpotent?** 4 atoms.
   - *Answer:* Yes, if they are chosen well. A finite group is nilpotent exactly if for any two elements the sequence $y,[y,x],[[y,x],x],\dots$ reaches $e$. One can read this off from the groups that are not nilpotent while all their proper subgroups are. Such a group consists of a normal subgroup for one prime and a cyclic group for a second prime that moves it.
   - *Opening:* Choose two elements $x$ and $y$ of a finite group. Then a machine runs. In each round it replaces $y$ by the commutator $[y,x]=y^{-1}x^{-1}yx$, always with the same $x$, and it stops when $y$ becomes $e$. Try it in $S_3$, for each choice. For which choices does it never stop? In a nilpotent group it always stops, because there nested commutators end whatever the entries are. Now suppose that in some finite group the machine stops for every choice. Must nested commutators end too if a new element may be chosen in each round?
   - *Afterwards the reader can* find two elements for which the machine never stops, in a finite group that is not nilpotent
   - *Afterwards the reader can* find the subgroups of a small group that are not nilpotent while all their proper subgroups are
   - *Afterwards the reader can* prove a property of finite groups by looking at a smallest counterexample whose shape is known
   - *Needs* [What do the orders of elements say about a finite group?](#nilpotent): The descriptions of finite nilpotent groups by normalisers and Sylow subgroups.
   - *Needs* [How large can the step to a maximal subgroup be?](#solvable): Finite solvable groups. If such a group is not trivial, it has a normal subgroup whose index is a prime.
   - *Leads to* [What do nilpotent operators share?](algebra.md#lie-solvable): Engel's theorem says the same about Lie algebras of finite dimension. The two statements are alike, but neither proof gives the other.
   - *Leads to* [How many steps does it take to reach a power of a commutator?](#nilpotent): In a group of class two the machine stops after two rounds at the latest. What else can one compute there?
   - *For the writer:* In $S_3$ the machine stops exactly if $x$ is $e$ or a cycle of three letters, or if $y$ is $e$ or $x$. If $x$ is a transposition and $y$ a cycle of three letters, then $[y,x]=y^{-2}=y$, and nothing ever moves. If $y$ is another transposition, the first round gives such a cycle. The lamps of the first page are a machine of this kind, with the turn of the circle, or its inverse, as $x$. The proof of the test is short once the shape of the smallest groups that are not nilpotent is known, and this shape is the second result of the page. That such a group is solvable is stated, and only the idea of its proof is told. The wrong turn is that a group is nilpotent if all its proper subgroups are, and $S_3$ and $A_4$ refute it. That it suffices to look at all subgroups with two generators follows from the test in a line. For infinite groups the test fails. There is a group in which every element has a power of $2$ as its order and every two elements generate a finite group. There the machine always stops, and the group is not nilpotent. The picture shows the machine on $S_3$ as arrows, one drawing for each kind of $x$. Close with $\texttt{x.grp.quiet.games-without-end}$.
7. **How many steps does it take to reach a power of a commutator?** 4 atoms.
   - *Answer:* In a group of class two $[x^m,y^n]=[x,y]^{mn}$, so commutators measure an area. In the Heisenberg group over the integers the $m$th power of the central element $[x,y]$, for $m\ge1$, is reached with $2\lceil2\sqrt m\,\rceil$ factors $x^{\pm1},y^{\pm1}$, and not with fewer.
   - *Opening:* Take whole numbers as entries and matrices with three rows, ones on the diagonal and zeros below. Let $x$ have one more $1$ in the first row and second column, and $y$ one more in the second row and third column. You may multiply by $x$, $y$ and their inverses. You want the matrix whose only other entry is $10\,000$, in the upper right corner. With $xyx^{-1}y^{-1}$ you get a $1$ there. How many factors do you need for $10\,000$?
   - *Afterwards the reader can* compute powers and commutators in a group of class two
   - *Afterwards the reader can* find a shortest product for a given entry in the corner and prove that it is shortest
   - *Afterwards the reader can* read commutators as a form on the quotient by the centre, which is a commutative group
   - *Needs* [How many commutators can one nest before nothing is left?](#nilpotent): Groups of class two, in which all commutators commute with everything.
   - *Helped by* [Why does a circle enclose the largest area?](analysis.md#fourier-series): The shortest closed curve around a given area.
   - *Leads to* [How close to commuting can a finite group come without commuting?](#nilpotent): Commutators in class two are a form on the quotient by the centre. What does the form say about the number of pairs that commute?
   - *Leads to* [How fast can a group grow?](#shape): How many elements can one reach with a given number of factors?
   - *For the writer:* The walk carries the page. The factors $x$ and $y$ are steps in a grid, and the corner entry is the area that the walk goes round, counted with a sign. So $400$ factors are enough, and no fewer. The first wrong turn is to pay four factors for each unit, which costs $40\,000$. The second one is the hope that a walk which goes round twice encloses more, and the proof excludes it without any drawing. For most areas no rectangle fits, and a rectangle with a step in its border does it. The subgroup of the powers of $z$ is a straight line in itself, but from outside its points lie much closer together. The circle is the best curve in the plane, and on the grid nearly square rectangles take its place. The two theorems are only alike. Close with $\texttt{x.grp.quiet.dearer}$. The atom on the group writes its elements as $x^ay^bz^c$. This matrix has the corner entry $c+ab$, and the page says so in one line. The opening uses $xyx^{-1}y^{-1}$ and the atoms on class two $x^{-1}y^{-1}xy$, and in class two these are the same element. That commutators are a form on the quotient by the centre comes last, in a few lines, because the next page uses it.
8. **How close to commuting can a finite group come without commuting?** 2 atoms.
   - *Answer:* At most $\frac58$ of all pairs commute, and near the top the share moves only in jumps. If more than half of all pairs commute, there is at most one commutator besides $e$, and the share is $1$ or $\frac12(1+4^{-s})$ with $s\ge1$. Each of these numbers occurs. Exactly one half is reached by groups that are not nilpotent, such as $S_3$.
   - *Opening:* Choose two elements of a finite group at random, with repetition allowed. In $D_4$ they commute with the chance $\frac58$, in $S_3$ with the chance $\frac12$. Now take all triples $(a,b,c)$ in which $a$ and $b$ are pairs of bits and $c$ is one bit, with the product $(a,b,c)(a',b',c')=(a+a',\,b+b',\,c+c'+a_1b_1'+a_2b_2')$, modulo $2$. In this group with $32$ elements the chance is $\frac{17}{32}$. Look for a finite group with a chance between $\frac{17}{32}$ and $\frac58$. Try direct products, larger dihedral groups and triangular matrices, and write down what you get, also if it is far away.
   - *Afterwards the reader can* find the share of commuting pairs from the classes of conjugate elements
   - *Afterwards the reader can* prove from a count that all commutators commute with everything
   - *Afterwards the reader can* find all possible shares above one half
   - *Needs* [How many steps does it take to reach a power of a commutator?](#nilpotent): If all commutators are central, the commutator of a product is the product of the commutators.
   - *Needs* [How likely is it that two elements commute?](#orbit-counting): The number of commuting pairs is the number of elements times the number of classes.
   - *Leads to* [What does the commutator make of a group with small centre?](#p-groups): The smallest groups that reach the values have a centre with two elements. How do they look for other primes?
   - *For the writer:* There is no group between $\frac{17}{32}$ and $\frac58$. The search of the opening is meant to come back empty, and the page asks why. The next values are $\frac{65}{128}$ and $\frac{257}{512}$. The counting is the page. An element outside the centre commutes with at most half of all elements, so the average leaves almost no room for elements that commute with only a third. The wrong turn is to think that such elements are rare but possible. A trick excludes them. One writes such an element as a product of two elements that each commute with half of the group, and nearly every element can be a factor. Then the element commutes with only a quarter of the group, and also with each of these factors, which are at least half of the group. After this every centraliser has index one or two, and there is only one commutator besides $e$. The index of the centre is found by splitting off two elements that do not commute. Direct products of two groups that do not commute multiply the shares, and $\frac58\cdot\frac58$ is below one half. A search by computer through all groups with at most $100$ elements finds only $1$, $\frac58$ and $\frac{17}{32}$ above one half. It stands before the proof, as the reason for a guess. The result is known, and the page names its sources. The picture has the tables of three groups with the commuting pairs in black, and beside them the line from $\frac12$ to $1$ with its points, which crowd towards $\frac12$. Close with $\texttt{x.grp.quiet.over-s3}$.
9. **What fixes every layer of a chain?** *(tangent)* 2 atoms.
   - *Answer:* Take a chain of normal subgroups that leads from $G$ down to $\{e\}$ in $n\ge1$ steps, and all automorphisms that move each element of a term only within its coset of the next term. They form a nilpotent group of class at most $n-1$. So nilpotent groups arise as groups of symmetries.
   - *Opening:* A machine changes a string of eight bits. To each bit it adds, modulo $2$, some of the old bits before it, and which ones is fixed by the wiring. Let the machine run again and again on its own result. Choose a wiring, as wild as you like, and find a number of runs after which every string is back. Then take two machines with different wirings and run them in turn.
   - *Afterwards the reader can* recognise a group of such symmetries and bound its class
   - *Afterwards the reader can* find the order of such a machine
   - *Afterwards the reader can* say when such a symmetry has to be the identity
   - *Needs* [How fast do nested commutators sink?](#nilpotent): The lemma on three subgroups.
   - *Needs* [What does the twist of a semidirect product do?](#complements): A group together with a group of its symmetries.
   - *Needs* [What do the maximal subgroups betray of the layers?](#solvable): If the orders have no common prime, such a symmetry is the identity.
   - *Leads to* [What do the Sylow subgroups of matrices and of permutations belong to?](#sylow): For a full chain of subspaces over a field with $p$ elements these symmetries form a Sylow subgroup.
   - *Leads to* [How many complements are there?](#complements): For a chain with two steps each symmetry is recorded by its displacement. This satisfies the equation that there counts complements.
   - *For the writer:* The machine is $1+N$ with $N^8=0$, and modulo $2$ its eighth power is $1+N^8=1$. So after eight runs the string is back whatever the wiring, and after fewer for some wirings. The wrong turn is that a symmetry is the identity if it does nothing on every layer. This is true if its order has no common prime with the order of the group. The machines show that it is false in general. The proof uses the lemma on three subgroups a second time, now inside the group that the symmetries form together with the group. The picture is the triangular matrix with its sinking diagonals, which now moves strings. Close with $\texttt{x.grp.nilpotent.stability-groups.14}$.

## Abelian groups

A complete answer in the finitely generated case, and the first signs of where it stops.

<a id="fg-abelian"></a>

### What is an abelian group made of, and where does the description stop?

If finitely many elements generate it, it is a product of cyclic groups, and one table of whole numbers with its rows and columns simplified says which. The orders of the finite factors can be chosen larger than $1$ and so that each divides the next, and then these orders and the number of infinite factors are determined. The description stops in two places. For a subgroup inside such a group, even its own description together with that of the quotient does not say how it lies there. And without a finite list of generators it already fails for the rational numbers.

*What belongs here.* A reading belongs if it takes a commutative group with finitely many generators to pieces, compares two such groups, or counts what lies inside them. Groups that need infinitely many generators, homomorphisms into the circle, modules over other rings and products of groups in general have inquiries of their own.

1. **Is there one element that knows the orders of all the others?** **Exists:** `dev.grp.abelian.exponent.hundred-factors`. 3 atoms.
   - *Answer:* In a finite commutative group, yes. The exponent of a group is the smallest $n\ge1$ with $g^n=e$ for all $g$, and in such a group a single element has this order. So the largest order is a multiple of all others.
   - *Opening:* Take a whole number that ends in $1$, $3$, $7$ or $9$ and multiply it by itself until there are $100$ equal factors. The last three digits are $001$. For $3$ the result is $515377520732011331036461129765621272702107522001$. There are $400$ possible endings of such numbers, and in a group with $400$ elements one is only sure that the $400$th power of everything is $1$. Could fewer than $100$ factors do it for all of them? And if not, is there one number that shows this alone?
   - *Afterwards the reader can* find the exponent of the group of units modulo a given number
   - *Afterwards the reader can* find an element that has the exponent as its order
   - *Afterwards the reader can* prove that a finite commutative group is cyclic exactly if its exponent is its number of elements
   - *Needs* [What is the order of a product of commuting elements?](#order-of-element): Two commuting elements of orders $m$ and $n$ give an element whose order is the least common multiple, though it need not be their product.
   - *Needs* [Why does the order of an element divide the order of a finite group?](#order-of-element): The order of an element divides the number of elements.
   - *Helped by* [Why are the units modulo a prime cyclic?](#cyclic): The units modulo a prime form a cyclic group. Here a second proof falls out.
   - *Leads to* [Why is every finite abelian group a product of cyclic groups?](#fg-abelian): One element knows the exponent. What is left of the group if its powers are taken away?
   - *For the writer:* The exponent $100$ works, because $a^{100}$ has the remainder $1$ modulo $125$ and $a^2$ has the remainder $1$ modulo $8$ for odd $a$. The number $3$ alone excludes everything smaller, since $3^{20}$ ends in $401$ and $3^{50}$ in $249$, and a smaller exponent for all would divide $20$ or $50$. Is there always such an element? The page recalls how two commuting elements give one whose order is the least common multiple. What is new is that one element serves for all. The wrong turn is that this must be so in every finite group, since one can always collect the orders. In $S_3$ the orders are $1,2,3$ and the exponent is $6$. The proof to teach takes an element of the largest order $m$ and one whose order does not divide $m$. One prime shows this, and at this prime one trades a part of the first element for a part of the second and gets a larger order. The picture shows two rows of columns, one column for each prime, as high as its exponent in the order. The new element takes the higher column at each place. The reader finds the step that uses commuting. Close with x.grp.abelian.exponent.09, the test for cyclic groups by the exponent.
2. **Why is every finite abelian group a product of cyclic groups?** **Exists:** `dev.grp.abelian.splitting.a-bad-partner`. 2 atoms.
   - *Answer:* An element whose order is the exponent generates a direct factor. The rest is smaller, and its exponent divides the old one. So one takes one cyclic factor after another, and their orders divide one another.
   - *Opening:* An odd number has one of eight remainders modulo $16$. The powers of $3$ are $3,9,11,1$. The other four are $-3,-9,-11,-1$. So each odd remainder is $\pm3^i$ in exactly one way. Suppose that you had not thought of $-1$ and had taken $5$, which is not a power of $3$ either. Its order is four, so there are $16$ products $3^i5^j$ for eight remainders. How often does each one appear? Can you change $5$ by a power of $3$ so that every remainder appears once again?
   - *Afterwards the reader can* write a given group of units as a product of cyclic groups
   - *Afterwards the reader can* say why an element of smaller order need not split off
   - *Afterwards the reader can* extend a homomorphism from a subgroup by one element, and say when it is impossible
   - *Needs* [Is there one element that knows the orders of all the others?](#fg-abelian): Some element has the exponent as its order.
   - *Needs* [How does one recognise a direct product from inside?](#direct): How one recognises a direct product from inside.
   - *Needs* [What does dividing out the kernel leave?](#homs): Kernels of homomorphisms.
   - *Helped by* [What makes a section a homomorphism?](#complements): A homomorphism onto a subgroup that is the identity there splits it off.
   - *Leads to* [When are two lists of cyclic groups the same group?](#fg-abelian): The factors were chosen. Could another choice give other orders?
   - *Leads to* [Which abelian groups can always be divided?](#infinite-abelian): The proof extended a homomorphism, and needed that an equation $w^d=h$ can be solved. In which groups can one always do this?
   - *For the writer:* The products give all eight remainders, each one twice, since $3^2=5^2=9$. The repair is near. The coset of $5$ is $5,15,13,7$, and $15$ and $7$ have the order two. So one must choose well in the coset. The page on the units modulo a power of two had written the same eight remainders as $\pm5^i$, and this page refers to it in a line. The proof finds the choice without looking for it. It turns the question round and builds a homomorphism of the whole group onto the powers of $u$ that is the identity on them. Then its kernel is the rest. One extends it by one element $x$ after another. If $x^d$ is the first power of $x$ at which the homomorphism is already defined, one needs $w$ with $w^d=f(x^d)$. Among the powers of $u$ this can be solved, because the order of $u$ is a multiple of all orders. This is the only place where the exponent is used, and the reader should find it. The wrong turn is greedy. Take an element of largest order, then one of largest order outside its powers, and so on. It is the attempt with $5$. The two other refuted claims weaken the hypothesis, once to any cyclic subgroup, with the squares in $C_4$, and once to one that lies in no larger cyclic one. The picture has the eight remainders as two rings of four, plus and minus, and beside it the bad choice, where the ring of $5$ crosses the ring of $3$ at $1$ and $9$. Written in the additive way the same proof returns in later inquiries. As a closing problem the reader splits the units modulo $24$ and modulo $40$ and finds all complements in one of the two cases.
3. **When are two lists of cyclic groups the same group?** **Exists:** `dev.grp.abelian.two-lists.counting-solutions`. 5 atoms.
   - *Answer:* If the equation $x^n=e$ has the same number of solutions in both products for every $n$. For cyclic groups with $n_1,\dots,n_s$ elements this number is $\prod_i\gcd(n,n_i)$. Two forms make the answer visible, a list of prime powers, and a list in which each order divides the next.
   - *Opening:* Which of these three are the same group, $C_6\times C_{20}\times C_{45}$, $C_{10}\times C_{60}\times C_9$, $C_{15}\times C_{30}\times C_{12}$? Each has $5400$ elements. And here are two with $16$ elements in which no element has an order above $4$, $C_4\times C_4$ and $C_4\times C_2\times C_2$. What can you count in a group to be sure that two of them differ?
   - *Afterwards the reader can* decide whether two products of cyclic groups are isomorphic
   - *Afterwards the reader can* pass from the list of prime powers to the list in which each order divides the next, and back
   - *Afterwards the reader can* list all commutative groups with a given number of elements, and count them
   - *Needs* [Why is every finite abelian group a product of cyclic groups?](#fg-abelian): Every finite commutative group is a product of cyclic groups.
   - *Needs* [When is a product of cyclic groups cyclic?](#direct): A product of two cyclic groups is cyclic exactly if their orders have no common divisor.
   - *Helped by* [Which numbers tell two groups apart?](#small-groups): Numbers that tell finite groups apart, and where they fail.
   - *Leads to* [Which groups lie inside a finite abelian group, and how?](#fg-abelian): The list of prime powers is known. What can one read from it about the inside of the group?
   - *Leads to* [What does a diagram show?](combinatorics.md#partitions): For $p^a$ elements there are as many commutative groups as ways to write $a$ as a sum.
   - *For the writer:* Of the three products the first two agree, and the third is different. There $x^3=e$ has $27$ solutions, in the others $9$. The wrong turn is that the number of elements and the exponent suffice. They do up to $15$ elements, and at $16$ stand the two groups of the opening, with $4$ and $8$ solutions of $x^2=e$. Add the smallest number of generators, and it goes well below $128$, where $C_2\times C_8\times C_8$ and $C_4\times C_4\times C_8$ agree in all three. So one counts all solutions. The proof to teach reads the list back from the counts. The number of factors whose order $p^k$ divides is the logarithm to the base $p$ of the quotient of two counts, and the counts know nothing about the factors. The picture is a diagram of boxes for one prime, with a row of $k$ boxes for each factor $C_{p^k}$. The rows are the factors, and the columns are the counts. Taking $p$th powers removes the first column. On the page on telling groups apart the numbers of elements of each order failed at $16$, for $C_4\times C_4$ and $C_2\times Q_8$. If both groups are commutative, they decide. That is one of the parts of the theorem. A number to remember is that there are exactly $121$ commutative groups with a million elements, since $6$ can be written as a sum in $11$ ways. Close with the problem for which numbers of elements every commutative group is cyclic.
4. **Which groups lie inside a finite abelian group, and how?** **Exists:** `dev.grp.abelian.inside.boxes-in-boxes`. 2 atoms.
   - *Answer:* Exactly those for which, for each prime, the list of its powers fits under that of the group, the largest below the largest, the second below the second. The same groups occur as quotients. But the lists do not say how a subgroup lies in the group.
   - *Opening:* The group $C_8\times C_8\times C_2$ has $128$ elements. Does a copy of $C_4\times C_4\times C_4$ with its $64$ elements lie in it? And one of $C_8\times C_4\times C_2$, with $64$ elements too? The numbers of elements allow both. Which one is contained? And in $C_8\times C_4\times C_2$ there are several copies of $C_4\times C_2$. Are they all in the same position, or can you find something in which two of them differ?
   - *Afterwards the reader can* decide whether one finite commutative group is contained in another, and build the copy
   - *Afterwards the reader can* find a subgroup with $d$ elements for each divisor $d$ of the number of elements
   - *Afterwards the reader can* tell two subgroups apart that have the same type and the same quotient
   - *Needs* [When are two lists of cyclic groups the same group?](#fg-abelian): The counts of the solutions of $x^n=e$ give back the list of prime powers.
   - *Needs* [Which subgroups can one name without pointing at them?](#aut): What can be described without pointing at an element is kept by every symmetry.
   - *Helped by* [Which subgroups does a product have besides the obvious ones?](#direct): A product has subgroups that are no products.
   - *Leads to* [What are the subgroups of $\mathbb Z^n$?](#fg-abelian): So far all groups were finite. A commutative group with finitely many generators is what is left of $\mathbb Z^n$ if one divides by a subgroup. What do these subgroups look like?
   - *Leads to* [Why are there as many small subgroups as large ones?](#fg-abelian): Which types occur is known. How many subgroups are there of each type?
   - *Leads to* [Why is there a subgroup of the full power of $p$?](#sylow): In a group that is not commutative a subgroup with $d$ elements may be missing, as in $A_4$ for $d=6$. What can be saved?
   - *For the writer:* The first copy does not exist. In the large group $x^4=e$ has $4\cdot4\cdot2=32$ solutions, and in $C_4\times C_4\times C_4$ it has $64$. The second copy exists, factor by factor. The wrong turn is to compare factor by factor from the start, as if a subgroup were the product of its parts in the factors. The diagonal of $C_2\times C_2$ is not. So one compares the sets of the solutions of $x^{p^k}=e$, which need no factors. The proof to teach has three lines. The classes of these solutions for $k$ modulo those for $k-1$ form a group in the subgroup and a group in the whole, and the first lies in the second. So each column of boxes for the subgroup is at most as high as that of the whole. The picture is a diagram of boxes inside another one. Then the first place where the description stops. In $C_4\times C_2$ two subgroups with two elements have different quotients. So one also prescribes the quotient, and one hopes that now some symmetry of the group carries the one subgroup to the other. The new refuted claim shows two subgroups of $C_8\times C_4\times C_2$, of the same type and with the same quotient. In the one all elements of order two are squares, in the other not, and symmetries respect squares. Subspaces of a vector space of finite dimension have no position beyond their dimension, but subgroups have. As a closing problem the reader finds all types of subgroups of $C_9\times C_3\times C_3$ and one subgroup for each.
5. **What are the subgroups of $\mathbb Z^n$?** **Exists:** `dev.grp.abelian.lattices.one-point-in-three`. 4 atoms.
   - *Answer:* They look like $\mathbb Z^m$ with $m\le n$. A subgroup of $\mathbb Z^n$ has a basis with at most $n$ elements. Unlike a subspace it can have as many basis elements as the whole and still be smaller, and then a determinant says by how much.
   - *Opening:* Every commutative group with two generators is what is left of the points of the plane with whole coordinates, if one counts some of them as zero. The points that count as zero can be added and subtracted. Suppose that they are one point in two, that is, that they and one shift of them fill all the points. Draw the possible sets. There are three. How many are there if they are one in three, and if they are one in four? For one in $1,2,3,4,5,6$ the numbers are $1,3,4,7,6,12$. Guess the rule.
   - *Afterwards the reader can* find a basis of a subgroup of $\mathbb Z^n$ that is given by generators
   - *Afterwards the reader can* find the index of a subgroup from a determinant
   - *Afterwards the reader can* list all subgroups of $\mathbb Z^2$ with a small index
   - *Needs* [What are the subgroups of the integers?](#cyclic): The subgroups of $\mathbb Z$ are the sets of multiples of one number.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The determinant as the factor by which a map changes areas.
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The index, and cosets that fill a group.
   - *Helped by* [When does a family give every vector exactly one name?](linear.md#basis): Bases of vector spaces. Some of what holds there fails here.
   - *Leads to* [How does a matrix describe an abelian group?](#fg-abelian): A lattice divided by a subgroup is a commutative group. Is every one of this kind?
   - *Leads to* [Which abelian group does a random matrix give?](#fg-abelian): The subgroups are counted here by their index. Which quotients occur how often?
   - *Leads to* [How many generators does a part of a free group need?](#free): Subgroups of free groups are free too. But there a subgroup may need more generators than the whole.
   - *For the writer:* The numbers in the opening are the sums of the divisors of the index. For one in four the seven lattices are drawn side by side, each with a box of four points. The wrong turn is to argue as with vectors. There one extends vectors without a relation to a basis, and as many as the dimension fill the space. Here $(2,0)$ lies in no basis of $\mathbb Z^2$, and the multiples of $2$ have a basis of one element, as $\mathbb Z$ does. What breaks is the division by a coefficient. The proof to teach looks at the last coordinate. Its values are the multiples of some $d$. Choose one vector with the value $d$, and everything else is a vector with last coordinate $0$. So the proof that there is a basis, the triangular form of the basis and the count are one idea. A subgroup of index $n$ in the plane is a triple. There are a divisor $e$ of $n$ for the first coordinate, then $d=\frac ne$ for the second, and $e$ places for the vector at the height $d$. So there are as many as the sum of the divisors. For the powers of a prime the counts for all $\mathbb Z^k$ fit into one product, and this returns on the page about random matrices. For $k>2$ the page only states the count and links its proof. The page uses the word lattice for $\mathbb Z^n$ and says so. As a closing problem the reader finds a basis of the subgroup of $\mathbb Z^3$ of all vectors whose sum is divisible by $4$ and whose first entry is even, and its index in two ways.
6. **How does a matrix describe an abelian group?** **Exists:** `dev.grp.abelian.matrix.four-friends`. 5 atoms.
   - *Answer:* Write the relations between the generators as rows of whole numbers. Changing the generators and the relations means operations on columns and rows without any division. They lead to a diagonal in which each entry divides the next. So every commutative group with finitely many generators is $\mathbb Z^s$ times a product of finite cyclic groups. The number $s$ and the entries other than $1$ and $0$ are determined by the group.
   - *Opening:* Four friends sit at a table and have coins, and debts are allowed. In a move one of them gives one coin to each of the three others, or takes one from each. Anna has four coins and the others have none. Can Berta get all four? Try it. Now Anna has three coins and the others none. Can Berta get all three? If you do not succeed, find something about the four numbers that no move changes. Have you then found everything that no move changes?
   - *Afterwards the reader can* find the group that belongs to given generators and relations
   - *Afterwards the reader can* bring a matrix of whole numbers to its diagonal form
   - *Afterwards the reader can* decide for friends on a small graph whether one position can be reached from another
   - *Needs* [What are the subgroups of $\mathbb Z^n$?](#fg-abelian): Subgroups of $\mathbb Z^n$ have a basis, and the determinant gives the index.
   - *Needs* [When are two lists of cyclic groups the same group?](#fg-abelian): The list in which each order divides the next is determined.
   - *Needs* [Why does every road lead to the same reduced matrix?](linear.md#elimination): Row operations, where one may divide by any number except $0$. Here one may not.
   - *Needs* [What does dividing out the kernel leave?](#homs): A homomorphism onto a group describes this group as a quotient.
   - *Helped by* [What is left when both bases are free?](linear.md#rank): Rows and columns are changed at the same time, with division.
   - *Helped by* [What does one see if one lets the letters commute?](#presentations): A group given by relations has a table of whole numbers, and this page reads it.
   - *Leads to* [Why are there as many small subgroups as large ones?](#fg-abelian): Subgroups of a finite commutative group are read from factors of a matrix.
   - *Leads to* [Which abelian groups can always be divided?](#infinite-abelian): The rational numbers have no such list. What takes its place?
   - *Leads to* [How far does elimination get if it may not divide?](rings.md#pid-modules): The same proof works with polynomials in place of whole numbers, and then it sorts linear maps.
   - *For the writer:* With four coins it works. Anna gives one to each, and then Berta takes one from each. With three it never does. A move changes all four numbers by the same amount modulo $4$, since $-3$ and $1$ have the same remainder. So the differences modulo $4$ stay. For four friends they are everything. If two positions have the same total and the same differences modulo $4$, one repeats one move until all numbers agree modulo $4$, and four coins can be passed on. So there are $16$ classes for each total. What was calculated is $\mathbb Z^4$ divided by the four rows of a matrix. The seats are the generators and the moves are the relations. Its diagonal form is $1,4,4,0$, so the group is $C_4\times C_4\times\mathbb Z$, and the last factor is the total. The page uses rows for relations. Whoever writes the relations as columns works with the transpose. For a square matrix both give isomorphic groups, since from $PAQ=D$ follows $Q^TA^TP^T=D^T=D$. Two later pages need this. The wrong turn is to diagonalise as over a field and to divide by an entry. From the diagonal $2,3$ one gets the identity matrix, and a group with six elements has disappeared. Only operations that can be undone among whole numbers are allowed. A second trap is that a diagonal is not yet the answer. The diagonals $4,6$ and $2,12$ give the same group. The proof to teach takes among all matrices that can be reached one that has an entry other than $0$ of the smallest absolute value. If this entry did not divide everything, a remainder would be smaller. It is the algorithm of Euclid in two directions. The matrix of the friends contains the entry $-1$ and never needs a remainder, so the page shows the step on the diagonal $4,6$. That the numbers are determined is seen in three lines. An isomorphism keeps the elements of finite order, for these the page on two lists decides, and the rest is $\mathbb Z^s$, whose number of classes modulo $2$ is $2^s$. In the margin stands that $16$ is also the number of trees on four points and that for every connected graph the classes for one total are as many as the trees that reach all its points, with the link to grp.sums.coins, whose proof is not on the page. The picture is the table with the friends and beside it the matrix on its way to the diagonal. The end shows in one paragraph where the description stops, at the rational numbers. No element except $0$ has finite order there, any two elements are multiples of one, and still there is no basis. Close with x.grp.sums.missing-edge, where two of the four friends do not know each other and the matrix has to be reduced. A second problem is x.grp.sums.ring, where the friends sit in a ring. There the reader may quote the theorem from the margin.
7. **Why are there as many small subgroups as large ones?** *(bridge)* **Exists:** `dev.grp.abelian.turned-over.the-same-from-behind`. 3 atoms.
   - *Answer:* Because the subgroups of a finite commutative group can be turned upside down. A subgroup is a way to write one matrix as a product of two, up to a change of basis between them, and transposing exchanges the two. So there are as many subgroups of one type with a quotient of another type as with the types exchanged, and the counts multiply as in a commutative ring.
   - *Opening:* Count the subgroups with $1,2,4,8,16$ elements. In $C_8\times C_2$ there are $1,3,3,3,1$, in $C_4\times C_4$ there are $1,3,7,3,1$, and in $C_2\times C_2\times C_2\times C_2$ there are $1,15,35,15,1$. Each row is the same from behind. In $S_3$ it is not so. There are three subgroups with two elements and one with three. What could the partner of a subgroup be? Test your idea on $C_4$.
   - *Afterwards the reader can* turn a statement on subgroups of a finite commutative group into one on quotients
   - *Afterwards the reader can* find all counts for the group with the prime powers $p^2$ and $p$
   - *Afterwards the reader can* multiply types in the ring of this page
   - *Needs* [How does a matrix describe an abelian group?](#fg-abelian): A matrix and its transpose have the same diagonal form.
   - *Needs* [What are the subgroups of $\mathbb Z^n$?](#fg-abelian): The subgroups of $\mathbb Z^n$ have a basis.
   - *Needs* [Which subgroups does a quotient have?](#homs): The subgroups of a quotient correspond to the subgroups between.
   - *Needs* [How many invertible matrices are there?](#gl): Counting lists of independent vectors over a field with $p$ elements.
   - *Helped by* [Which subgroups does a product have besides the obvious ones?](#direct): A subgroup of a product need not be a product.
   - *Leads to* [Why does one formula count for all primes?](#fg-abelian): In $C_4\times C_4$ there are seven subgroups with four elements, and in $C_p\times C_p$ there are $p+1$ with $p$. What do such numbers have in common for all primes?
   - *Leads to* [How many characters has a finite abelian group?](#duality-ab): Homomorphisms into the circle form a group of the same type, and the partner of a subgroup consists of those that are $1$ on it.
   - *For the writer:* The wrong turn is that the partner of a subgroup is a complement. In $C_4$ the subgroup with two elements has none. Then the new idea. Write the group as $\mathbb Z^k$ divided by the columns of a diagonal matrix $C$. A subgroup belongs to a lattice between the two, with a basis $A$, and then $C=AB$. The quotient is described by $A$ and the subgroup by $B$. Another basis of the lattice changes $A$ into $AU$ and $B$ into $U^{-1}B$, and this changes nothing in the two groups. Now transpose. $C$ stays, the factors change places, and a matrix has the same diagonal form as its transpose. Do it first for $C_4$ and for $C_4\times C_2$ with matrices on the page. The picture is the diagram of the $15$ subgroups of $C_4\times C_4$, in rows of $1,3,7,3,1$, and the same turned over. For $C_2^4$ the subgroups are subspaces, and here one counts lists of independent vectors as on the page on matrices, and divides. The end is a surprise. Multiply two types by adding up all types that contain a subgroup of the first kind with a quotient of the second, each as often as it happens. This product is associative, since both ways of putting brackets count the chains with three steps, and it is commutative by the pairing. So counting subgroups is calculating in a commutative ring. The first products to calculate are $u_{(1)}u_{(1)}=u_{(2)}+(p+1)u_{(1,1)}$ and $u_{(1)}u_{(1,1)}=u_{(2,1)}+(p^2+p+1)u_{(1,1,1)}$. The proof of the atom uses the pairing with homomorphisms into the circle, and the page puts the matrices in its place. As a closing problem the reader finds the table of counts for the group with the prime powers $p^2$ and $p^2$.
8. **Which abelian group does a random matrix give?** *(tangent)* **Exists:** `dev.grp.abelian.random.coin-table`. 3 atoms.
   - *Answer:* At a prime $p$, a large random matrix of whole numbers gives the group $M$ with a probability that is one over the number of symmetries of $M$, times the same factor for all. The more symmetries a group has, the more rarely one meets it.
   - *Opening:* Fill a large square table with whole numbers between $0$ and $2^{20}-1$, each found by throwing a coin twenty times. Read the columns as relations. They give a commutative group. Unless the determinant is zero, which almost never happens, it is finite. Write it as a product of cyclic groups of prime power order and keep only the factors whose order is a power of $2$. Which groups with eight elements will you meet more often, $C_8$ or $C_2\times C_2\times C_2$? And how much more often?
   - *Afterwards the reader can* calculate how likely a small group is
   - *Afterwards the reader can* find the number of symmetries of a small commutative group
   - *Afterwards the reader can* explain by orbits why objects are counted with the weight one over the number of their symmetries
   - *Needs* [What are the subgroups of $\mathbb Z^n$?](#fg-abelian): The number of subgroups of a given index in $\mathbb Z^k$, and its product for the powers of a prime.
   - *Needs* [How does a matrix describe an abelian group?](#fg-abelian): A matrix gives a commutative group.
   - *Needs* [How many invertible matrices are there?](#gl): How likely a large square filled by tossing a coin can be inverted. This page is the sequel.
   - *Needs* [When are cases equally likely?](probability.md#chance-means): Probabilities as numbers of cases, if all cases are equally likely. Here all tables with a fixed range of entries are.
   - *Needs* [How does one find all symmetries of a group?](#aut): The symmetries of small groups, counted.
   - *Helped by* [How do you count orbits when the stabilisers differ?](#orbit-counting): An orbit has as many elements as the group has, divided by those that keep a point.
   - *Leads to* [When do generators at one point generate?](rings.md#local): Elements generate a commutative group with $p^n$ elements exactly if they do so after one divides by $p$. In which other situations does one point decide?
   - *For the writer:* The cyclic group is $42$ times as likely, because it has $4$ symmetries and the other one has $168$. Nobody told the coins what a symmetry is. The wrong turn is that all groups with eight elements are equally likely, or that the entries of the diagonal are random. The point to see is that a group is met as often as it can be presented. A presentation is a homomorphism from $\mathbb Z^k$ onto $M$, and two of them have the same kernel exactly if a symmetry of $M$ carries one to the other. So the number of kernels is the number of homomorphisms divided by the number of symmetries. That the columns generate a given kernel has a probability that depends only on the index of the kernel. It contains the factor $|M|^{-k}$, and this cancels the number $|M|^k$ of all homomorphisms. This is the second step. The $42$ and the percentages below are limits for large tables. For ten rows the quotient is $42.25$. The trivial group and $C_2$ appear equally often, each in about $29$ percent of all cases. Then the theorem of Hall. Count the subgroups of $\mathbb Z^k$ with a given index twice, by their triangular bases and by their quotients, and let $k$ grow. Over all groups at one prime the numbers one over the number of symmetries have the same sum as the numbers one over the number of elements, though order by order the two agree only for the trivial group. The picture has bars for the groups with $1,2,4,8$ elements, with the heights $1,1,\frac12,\frac16,\frac14,\frac18,\frac1{168}$. In number theory a similar law seems to hold for certain finite groups that belong to square roots, after Cohen and Lenstra. That is a conjecture, and the page says which parts are open after a check of the present state. Close with a table with two rows and two columns and entries modulo $4$. The formula gives $\frac{96}{256}$ for the trivial group and $\frac{72}{256}$ for $C_2$, and a list of all $256$ tables confirms it. For $C_4$ the list gives $\frac{72}{256}$ and the formula would give half of it. Which hypothesis has failed? The limit of the products with $k$ is used in the second theorem, and the page explains it in words.
9. **Why does one formula count for all primes?** *(tangent)* **Exists:** `dev.grp.abelian.polynomials.one-formula`. 2 atoms.
   - *Answer:* Because each type is a combination of products of the simplest ones, in which every element is killed by $p$, and for these the counting is about subspaces over the field with $p$ elements. Subspaces are counted by polynomials in $p$.
   - *Opening:* In $C_{p^3}\times C_{p^2}\times C_p$ count the subgroups that are isomorphic to $C_{p^2}\times C_p$ and have a quotient isomorphic to $C_{p^2}\times C_p$. For $p=2$ there are $9$, for $p=3$ there are $20$, for $p=5$ there are $54$, for $p=7$ there are $104$. Find a formula, and test it on the fourth number. These are four different groups that have nothing to do with each other. Why should there be one formula?
   - *Afterwards the reader can* count the subgroups killed by $p$ with a given quotient from a diagram of boxes
   - *Afterwards the reader can* find one of these polynomials by solving a small triangular system
   - *Needs* [Why are there as many small subgroups as large ones?](#fg-abelian): The ring in which types are multiplied.
   - *Needs* [How many invertible matrices are there?](#gl): Counting over a field with $p$ elements.
   - *Helped by* [What does a $q$ add to a binomial coefficient?](combinatorics.md#partitions): The polynomials that count subspaces.
   - *Leads to* [What does a $q$ add to a binomial coefficient?](combinatorics.md#partitions): The polynomials that count subspaces have many other meanings.
   - *For the writer:* The formula is $2p^2+p-1$. The coefficient $-1$ shows that no fixed list of powers of $p$ adds up to it for all primes. So one cannot expect to sort the subgroups, in the same way for all $p$, into kinds whose numbers are powers of $p$. It is also not clear that there is a formula at all, because for each prime the group is another one. The example calculates the number by hand, and the proof of the theorem does the same in general. First come the simple types $e_r$, the groups with $p^r$ elements in which every element is killed by $p$. The product of the $e_r$ that belong to the columns of the diagram contains its type once and otherwise only types that are smaller in a fixed order. So the matrix between types and such products is triangular with ones on its diagonal, and it can be inverted without fractions. Then only the simple types remain, and there one counts layer by layer. A subspace is built from its part in the smallest layer upwards, and at each layer one chooses a subspace and a linear map. The picture is the diagram with its columns as layers and a subspace cutting through them. The page is for a reader who likes to calculate, and it keeps the inversion for the end. That the leading coefficients of these polynomials count tableaux is a theorem in Macdonald's book on symmetric functions. It is named and not proved, and so is the statement that the ring of types is the ring of symmetric functions. Close with the subgroups of type $(2,1)$ with a quotient of type $(2,1)$ in the group of type $(2,2,1,1)$. For $p=2$ there are $72$.

<a id="infinite-abelian"></a>

### What can happen in an abelian group without finitely many generators?

1. **Which abelian groups can always be divided?** 8 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice) · [What does dividing out the kernel leave?](#homs) · [What do the elements of finite order form?](#infinite-abelian) · [What is the group of all roots of unity of prime power order?](#infinite-abelian)
2. **What is the group of all roots of unity of prime power order?** 7 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](#homs) · [What are the subgroups of the rational numbers?](#infinite-abelian) · [How many patterns can fill the plane?](#rotations)
3. **What are the subgroups of the rational numbers?** 13 atoms.
   - *Needs, traced:* [How do the cosets form a group?](#quotient-group) · [What does a set of elements generate?](#subgroups)
4. **When does a group fail to be a sum?** 6 atoms.
   - *Needs, traced:* [How does one recognise a direct product from inside?](#direct)
   - *Missing, statement:* Ulm's theorem for countable abelian $p$-groups (statement, Ulm invariants, and the case of finite length). Says how far the description does reach; without it the inquiry has no end.
5. **What do the elements of finite order form?** 8 atoms.
   - *Needs, traced:* [Is there one element that knows the orders of all the others?](#fg-abelian) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [How do the cosets form a group?](#quotient-group)

<a id="duality-ab"></a>

### What do its maps to the circle know about an abelian group?

1. **How many characters has a finite abelian group?** 5 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What do the elements of finite order form?](#infinite-abelian)
2. **Why does the double dual give the group back?** 4 atoms.
   - *Needs, traced:* [How many characters has a finite abelian group?](#duality-ab) · [What does dividing out the kernel leave?](#homs) · [How do the cosets form a group?](#quotient-group)
3. **What are the orthogonality relations for?** 4 atoms.
   - *Needs, traced:* [How many characters has a finite abelian group?](#duality-ab) · [What do commuting operators share?](linear.md#several)

## One prime at a time

What the primes in the order show, and what a single prime power can hide.

<a id="sylow"></a>

### How much of a finite group can be read off at one prime?

A subgroup $S$ whose order is the full power of $p$, and with it every $p$-subgroup up to conjugation. All such $S$ are conjugate, and their number is $1$ modulo $p$. What is invisible at one prime is how the parts at different primes act on each other.

*What belongs here.* A reading belongs if it proves or uses the existence, conjugacy or number of the subgroups of full $p$-power order, or finds them in a known group. Using them to list groups, or to show that a group is not simple, has its own inquiries.

1. **Why is there a subgroup of the full power of $p$?** **Exists:** `dev.grp.sylow.existence.full-power-subgroup`. 5 atoms.
   - *Answer:* Because the number of subsets of size $p^n$ is prime to $p$. The group moves them about by multiplication, so some orbit has size prime to $p$. The stabiliser of a subset in it has order $p^n$.
   - *Opening:* In a group of order $24$ there need be no element of order $8$. Must there be a subgroup of order $8$? Lagrange's theorem permits it. But it also permits a subgroup of order $6$ in $A_4$, and the classes of $A_4$ have shown that there is none.
   - *Afterwards the reader can* prove existence by choosing the set on which to act, and compare this with the proof by induction on the order
   - *Afterwards the reader can* bound the stabiliser of a subset
   - *Afterwards the reader can* show, once one subgroup of the full order is known, that a $p$-subgroup which lies in no larger one has the full order
   - *Needs* [What does a prime see of a group action?](#fixed-points): An orbit of size prime to $p$ exists when the set has size prime to $p$.
   - *Needs* [What do rings of beads know about prime numbers?](#fixed-points): The number of subsets of size $p^n$ is prime to $p$.
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): The stabiliser of a coset is a conjugate. It is used to show that a maximal $p$-subgroup has the full order.
   - *Needs* [How does turning a word round prove Cauchy's theorem?](#fixed-points): The case of one factor $p$, and the first step of the proof by induction.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): The class equation, for the proof by induction.
   - *Needs* [Which subgroups does a quotient have?](#homs): The proof by induction brings a subgroup back from a quotient.
   - *Leads to* [What does a binomial coefficient know about primes?](numbers.md#primes-first): For a prime $p$ the number $\binom{p^nm}{p^n}$ leaves the same remainder as $m$ on division by $p$. A theorem of Kummer says how often $p$ divides $\binom{a+b}{a}$. It is the number of carries when $a$ and $b$ are added in base $p$.
2. **Why are they all conjugate?** **Exists:** `dev.grp.sylow.conjugacy.conjugate-and-counted`. 5 atoms.
   - *Answer:* Let a $p$-subgroup $T$ act on the cosets of $S$. Their number is prime to $p$, so $T$ fixes a coset $gS$, which says that $T \le gSg^{-1}$. If $S$ acts by conjugation on the Sylow $p$-subgroups themselves, for the same prime $p$, it fixes only itself, and their number is $1$ modulo $p$.
   - *Opening:* A group of order $24$ has one or three subgroups of order $8$, and one or four of order $3$. No other number can occur.
   - *Afterwards the reader can* place any $p$-subgroup inside a conjugate of $S$
   - *Afterwards the reader can* list the numbers of Sylow subgroups that the two tests on the order allow, by divisibility and by the remainder modulo $p$
   - *Afterwards the reader can* use that a Sylow subgroup is normal exactly when it is the only one
   - *Needs* [Why is there a subgroup of the full power of $p$?](#sylow): There is an $S$ to act on.
   - *Needs* [What does a prime see of a group action?](#fixed-points): A fixed coset is found by counting modulo $p$.
   - *Leads to* [What does a number forbid?](#no-simple-order): The possible numbers alone settle many orders.
   - *Leads to* [Why do coprime orders always split?](#cocycle): A normal Sylow subgroup always has a complement.
   - *Leads to* [Which triangles can be reached?](linear.md#invariant): In a group of invertible matrices over the field with $p$ elements the theorem says that for every subgroup of order a power of $p$ there is one basis in which all its matrices are triangular, with ones on the diagonal.
3. **What does the normaliser of a Sylow subgroup contain?** **Exists:** `dev.grp.sylow.normaliser-self-normalising.back-inside`. 6 atoms.
   - *Answer:* Of the $p$-elements only those of $S$, and it is its own normaliser. It also reaches past normal subgroups: if $P$ is Sylow in a normal subgroup $N$, then $G = N\,N_G(P)$. So $G/N$ is already seen in the normaliser of $P$.
   - *Opening:* In $A_4$ take a subgroup of order three. In $S_4$ it is normalised by six elements. These six and $A_4$ together make all of $S_4$.
   - *Afterwards the reader can* apply the Frattini argument to move a question into a normaliser
   - *Afterwards the reader can* prove that a subgroup containing $N_G(S)$ is its own normaliser
   - *Afterwards the reader can* find the order of a normaliser from the number of conjugates
   - *Afterwards the reader can* sharpen the congruence for the number of Sylow subgroups when any two of them meet in little
   - *Afterwards the reader can* find the normaliser of a Sylow $2$-subgroup of $A_5$ by conjugating it with an element that moves the omitted letter
   - *Needs* [Why are they all conjugate?](#sylow): Two conjugates of $P$ in $G$ are already conjugate in $N$.
   - *Needs* [What do centralisers and normalisers hold?](#quotient-group): What a normaliser is.
   - *Leads to* [What do the orders of elements say about a finite group?](#nilpotent): All Sylow subgroups normal is the same as every proper subgroup having a larger normaliser.
   - *Leads to* [Which groups can a figure in the plane have?](geometry.md#plane-motions): The same step proves that every motion of the plane is a shift after a motion that fixes a chosen point. The shifts alone already carry any point to any other, as $N$ does with its Sylow subgroups.
   - *Leads to* [What does the procedure of Gram and Schmidt give?](linear.md#nearest): The step back inside the subgroup also works for matrices. Gram and Schmidt show that rotations and reflections alone can carry the standard chain of subspaces to every other. So every invertible real matrix is an orthogonal matrix times an upper triangular one.
4. **What happens to Sylow subgroups in subgroups and quotients?** **Exists:** `dev.grp.sylow.sylow-of-subgroup.cut-and-divide`. 7 atoms.
   - *Answer:* In a quotient the image of $S$ is a Sylow subgroup, and in a normal subgroup so is the intersection with $S$. In an arbitrary subgroup the intersection may be too small, but some conjugate of $S$ meets it as it should.
   - *Opening:* In $S_4$ let $S$ have order eight. Cut it with $A_4$, and the four elements left are Sylow in $A_4$. Cut it with the group generated by a transposition, and sometimes only the identity is left.
   - *Afterwards the reader can* find Sylow subgroups of subgroups, quotients and products from those of the whole
   - *Afterwards the reader can* compute the largest normal $p$-subgroup as an intersection
   - *Afterwards the reader can* compare numbers of Sylow subgroups of a group with those of a normal subgroup and of a quotient
   - *Afterwards the reader can* find a Sylow subgroup of any finite group inside a group of matrices, a second proof that there is one
   - *Needs* [Why are they all conjugate?](#sylow): Every $p$-subgroup lies in a conjugate of $S$.
   - *Needs* [What does the diamond of subgroups say?](#homs): The orders of $PN/N$ and $P \cap N$.
   - *Helped by* [Why is there a subgroup of the full power of $p$?](#sylow): The first proof, with which the one inside matrices is compared.
   - *Leads to* [Which primes lie over a given one?](rings.md#integral): The two theorems are only alike. Every Sylow subgroup of a subgroup is cut out by one of the whole group, and in an integral extension of commutative rings every prime ideal of the smaller ring is cut out by one of the larger.
5. **Which group is the direct product of its Sylow subgroups?** **Exists:** `dev.grp.sylow.all-normal.product-of-its-sylows`. 3 atoms.
   - *Answer:* One in which each of them is normal. Then subgroups for different primes commute and the group is their direct product, seen from inside. Without normality the Sylow subgroups still generate the group, and that is all.
   - *Opening:* Choose one Sylow subgroup for each prime that divides $|G|$. Their orders multiply to $|G|$. In $S_3$ even the sets multiply to the whole group, $C_3 C_2 = S_3$, and yet $S_3$ is not $C_3 \times C_2$. What is missing?
   - *Afterwards the reader can* prove that every group of certain orders is a direct product
   - *Afterwards the reader can* reduce a question on such a group to one prime at a time
   - *Needs* [Why are they all conjugate?](#sylow): Normal means unique.
   - *Needs* [How does one recognise a direct product from inside?](#direct): Normal subgroups with trivial intersection multiply directly.
   - *Leads to* [What do the orders of elements say about a finite group?](#nilpotent): These groups have many other descriptions.
   - *Leads to* [What does a finite commutative ring fall into?](rings.md#split-ring): A finite commutative ring other than zero is a product of local rings, and the number of elements of each is a power of a prime. But one prime may occur several times.
6. **What do the Sylow subgroups of matrices and of permutations belong to?** *(bridge)* **Exists:** `dev.grp.sylow.flags.what-each-one-belongs-to`. 6 atoms.
   - *Answer:* Each belongs to something one can see. In $GL_n(\mathbb{F}_q)$, at the prime dividing $q$, it belongs to a flag, a point on a line on a plane and so on. In $S_p$ it belongs to a circle on which the $p$ points are placed, with a direction to go round it. The subgroup holds $p - 1$ such circles, one for each size of the step, so for $p > 2$ the circles outnumber the subgroups. In $S_{p^k}$ it belongs to circles of circles.
   - *Opening:* In $GL_3(\mathbb{F}_2)$, of order $168$, there are $21$ subgroups of order eight. In the plane with seven points there are $21$ pairs of a point and a line through it.
   - *Afterwards the reader can* find Sylow subgroups of $GL_n(\mathbb{F}_q)$ at the prime dividing $q$, and of $S_n$
   - *Afterwards the reader can* triangularise a $p$-group of matrices in characteristic $p$
   - *Afterwards the reader can* prove Wilson's theorem by counting Sylow subgroups
   - *Afterwards the reader can* count those of $GL_n(\mathbb{F}_q)$ by flags, and those of $S_p$ by dividing the number of $p$-cycles by $p - 1$
   - *Needs* [Why are they all conjugate?](#sylow): One found is all found.
   - *Needs* [What does a prime see of a group action?](#fixed-points): On a vector space other than $\{0\}$ over the finite field the number of fixed vectors is a multiple of $p$. Since $0$ is fixed, some other vector is too.
   - *Helped by* [What does the twist of a semidirect product do?](#complements): Circles of circles are repeated semidirect products.
   - *Leads to* [How many double cosets do the triangular matrices have?](#flags): Compare two flags.
   - *Leads to* [When does a plane made only of points and lines have coordinates?](geometry.md#projective): For matrices of size three over $\mathbb{F}_q$ a flag is a point of a projective plane together with a line through it. The number of these pairs is the number of Sylow subgroups for the prime that divides $q$.
   - Joins: [What does a group acting on copies of another group look like?](#wreath)

<a id="fusion"></a>

### What does a prime see of conjugacy in the whole group?

1. **When does a normal complement at a prime exist?** 6 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What do centralisers and normalisers hold?](#quotient-group) · [Why are they all conjugate?](#sylow)
   - *Missing, statement:* Frobenius's criterion for a normal $p$-complement. The library has Burnside's; the reading compares them.
2. **What does the transfer map compute?** 5 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [Does the order of the factors matter, and how much?](#solvable)
3. **What are the groups whose Sylow subgroups are all cyclic?** *(tangent)* 7 atoms.
   - *Needs, traced:* [How does one find all symmetries of a group?](#aut) · [Which subgroups can one name without pointing at them?](#aut) · [Why do coprime orders always split?](#cocycle) · [Why has a cyclic group one subgroup for each divisor?](#cyclic) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [When does a normal complement at a prime exist?](#fusion) · [What is the largest group that obeys given relations?](#presentations) · [Does the order of the factors matter, and how much?](#solvable) · [What happens to Sylow subgroups in subgroups and quotients?](#sylow)
4. **Where is the conjugacy of $p$-elements decided?** 0 atoms.
   - *Missing, statement:* Alperin's fusion theorem: conjugation of subsets of a Sylow subgroup is a chain of conjugations in normalisers of its subgroups. The atlas asks whether the pattern can be studied without the group. This is the first theorem of that study.
   - *Missing, definition:* A fusion system on a finite $p$-group, with the fusion system of a group. Needed to state the question of the inquiry at all.

<a id="dimension-subgroups"></a>

### What does linear algebra see of a group of prime power order?

1. **When is a $p$-group a vector space?** 12 atoms.
   - *Needs, traced:* [How many invertible matrices are there?](#gl)
2. **How does a code correct an error?** *(bridge)* 7 atoms.
   - Joins: [Can the groups of prime power order be sorted at all?](#p-groups) · [How can a message survive errors?](probability.md#noisy)
3. **What does the $p$-th power map do?** 5 atoms.
   - *Needs, traced:* [What does dividing out the kernel leave?](#homs) · [Which subgroups are kernels?](#homs)
4. **What bracket do commutators leave on the layers?** 0 atoms.
   - *Missing, statement:* The Lie ring attached to a central series: the commutator induces a bracket on the sum of the factors. Carries "linear algebra sees" beyond elementary abelian groups; also the bridge to Lie algebras.
5. **How slowly can a central series descend?** 0 atoms.
   - *Missing, statement:* A $p$-group of maximal class of order $p^n$ is generated by two elements and has exactly one normal subgroup of each index $p^k$ with $2 \le k \le n$. A place to see that the sorting never becomes a list.

<a id="p-groups"></a>

### Can the groups of prime power order be sorted at all?

1. **What do the maximal subgroups of a $p$-group meet in?** 8 atoms.
   - *Needs, traced:* [Which symmetries does a group make by itself?](#aut) · [When is a $p$-group a vector space?](#dimension-subgroups) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [Which subgroups does a quotient have?](#homs) · [What does a set of elements generate?](#subgroups)
2. **How many subgroups of each order are there?** 8 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [What does a group learn by conjugating itself?](#fixed-points) · [What do the maximal subgroups of a $p$-group meet in?](#p-groups)
3. **Which groups of order $p^3$ are there?** 10 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points)
4. **Which $p$-groups have a cyclic subgroup of index $p$?** 10 atoms.
   - *Needs, traced:* [Why has a cyclic group one subgroup for each divisor?](#cyclic)
5. **What does the commutator make of a group with small centre?** 15 atoms.
   - *Needs, traced:* [What do the maximal subgroups of a $p$-group meet in?](#p-groups)
6. **What are the fourteen groups of order sixteen?** 5 atoms.
   - *Needs, traced:* [What does an isomorphism keep?](#homs) · [Which subgroups does a quotient have?](#homs) · [What does a set of elements generate?](#subgroups)
7. **How large can the automorphism group be?** *(tangent)* 8 atoms.
   - *Needs, traced:* [How does one find all symmetries of a group?](#aut) · [Which symmetries does a group make by itself?](#aut) · [How many invertible matrices are there?](#gl) · [What do the maximal subgroups of a $p$-group meet in?](#p-groups)
   - *Missing, proof:* Gaschütz: a finite $p$-group of order at least $p^2$ has an outer automorphism of order a power of $p$. `grp.pgroups.outer-automorphism-of-p-power-order` proves the abelian case only.
8. **What are the symmetries of a small $p$-group?** *(tangent)* 6 atoms.
   - *Needs, traced:* [Which symmetries does a group make by itself?](#aut) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does dividing out the kernel leave?](#homs) · [What are all the homomorphisms out of a cyclic group?](#homs)

## Permutations

Cycles, signs, blocks, and the groups that move points as they like.

<a id="cycles"></a>

### What does the shape of a permutation decide?

A permutation of finitely many points falls apart into cycles in one way only, and the list of their lengths, its shape, decides everything that does not depend on the names of the points: the order, the conjugates, how many exchanges are needed to make it, and whether their number is even or odd. Two permutations of the same points have the same shape exactly when one becomes the other by renaming.

*What belongs here.* A reading belongs if it reads something off the cycles of a permutation of finitely many points, or says how all permutations are made from simple ones. Why the alternating group is simple, and which subgroups a symmetric group has, belongs to the next inquiry. How a group permutes the points of an action belongs to orbits and coset actions.

1. **How is a permutation cut into cycles?** **Exists:** `dev.grp.permutations.cycle-decomposition.eight-shuffles`. 5 atoms.
   - *Answer:* Follow a point until it comes back. Its journey is a cycle, different journeys never meet, and together they are the permutation. So the permutation can be cut into disjoint cycles in one way only, and it is back at the start after $m$ steps exactly when each length divides $m$.
   - *Opening:* Cut a deck of 52 cards into exact halves and interleave them perfectly, so that the top card stays on top. After eight such shuffles the deck is as it was. Put the two jokers in and do the same with 54 cards: now it takes 52 shuffles. How can one know this without shuffling?
   - *Afterwards the reader can* write a permutation, also one given as a product, as disjoint cycles, reading a product from right to left
   - *Afterwards the reader can* find the order of a permutation from its cycles, and the least number of points on which an order is possible (the page derives it)
   - *Afterwards the reader can* describe the cycles of a power of a cycle
   - *Afterwards the reader can* say why the cycles must be disjoint before their lengths decide the order
   - *Needs* [What do adding, shuffling and turning have in common?](#group-laws): Permutations are composed and undone, and the right one acts first.
   - *Needs* [When do the powers of an element come back?](#order-of-element): The steps after which something is back are the multiples of the first such step. Here it is used for one point at a time.
   - *Helped by* [What does a map forget?](logic.md#maps): An equivalence relation cuts a set into classes. For a permutation $\sigma$ of a finite set, relate $x$ to $y$ if some power of $\sigma$ sends $x$ to $y$. The classes are the cycles of $\sigma$, and each fixed point is a class by itself.
   - *Leads to* [What is the order of a product of commuting elements?](#order-of-element): Disjoint cycles commute, and their orders combine to the least common multiple. For commuting elements in general the order of the product divides it, and may be smaller.
   - *Leads to* [How many necklaces, bracelets and coloured cubes are there?](#orbit-counting): A colouring is left alone by a permutation exactly when each cycle has one colour. So with $k$ colours the number of these colourings is $k$ to the number of cycles, fixed points counted.
   - *For the writer:* The wrong turn is to take the least common multiple of the lengths of any cycles whose product is given. $(1\,2)(2\,3)$ breaks it: two exchanges, and order three. Begin with the deck of eight cards, where the cycles can be drawn, and come back to 52 and 54 at the end. In these shuffles the cycle of $1$ alone gives the order, so they never need the least common multiple: bring $(1\,2)(3\,4\,5)$ against the belief that the longest cycle decides. On the positions $0,\dots,n-2$ of a deck of $n$ cards, $n$ even, the shuffle is doubling modulo $n-1$, and the last card stays. The order is therefore the least $m$ for which $n-1$ divides $2^m-1$: it is $8$ for $51$ and $52$ for $53$. The page may leave this to a computation of the longest cycle, since the cycle of $1$ alone decides the order: if $2^m\cdot1$ is $1$, then $2^m x$ is $x$ for every $x$. For an infinite set a cycle need not close, and a product of infinitely many cycles has no meaning yet. One line says this.
2. **When are two permutations conjugate?** **Exists:** `dev.grp.permutations.conjugacy-is-cycle-type.other-names`. 5 atoms.
   - *Answer:* Exactly when they have equally many cycles of each length. The permutation $\sigma\tau\sigma^{-1}$ is $\tau$ with every point renamed by $\sigma$, and a renaming can carry the cycles of one onto those of the other as soon as the lengths agree.
   - *Opening:* Two people watch the same shuffle, but they have numbered the places differently. How can they find out that it is the same one? Then the Enigma machine: a board of cables exchanged letters before they entered the wheels, and exchanged them again on the way out. With the six cables of 1932 there are more than a hundred thousand million ways to plug them. Marian Rejewski and his colleagues later found the daily settings with the help of something that the cables cannot change.
   - *Afterwards the reader can* compute a conjugate by renaming, without multiplying
   - *Afterwards the reader can* find one permutation that carries a given one to another, and then all of them
   - *Afterwards the reader can* count the permutations of a given shape, and those that commute with a given one
   - *Afterwards the reader can* see that the shapes on $n$ points are the ways to write $n$ as a sum
   - *Needs* [How is a permutation cut into cycles?](#cycles): The cut into cycles is unique, so the list of lengths belongs to the permutation.
   - *Helped by* [How many conjugates has a subgroup or an element?](#orbit-counting): The number of conjugates times the number of commuting elements is the order of the group. Here both are counted directly.
   - *Leads to* [What does an eigenvalue depend on?](linear.md#invariant): If the points get new names by $\sigma$, a permutation $\tau$ becomes $\sigma\tau\sigma^{-1}$, and the lengths of its cycles stay the same. If the basis is changed, the matrix $A$ of an operator becomes $SAS^{-1}$, and its eigenvalues stay the same.
   - *Leads to* [When do two subgroups give the same action?](#coset-actions): If a group moves points, the elements that keep one point and those that keep its image are conjugate subgroups. This is the same renaming.
   - *Leads to* [What does a group learn by conjugating itself?](#fixed-points): In a finite group the sizes of the classes add up to the order of the group, and each divides it.
   - *For the writer:* The wrong turn is the order in place of the shape: $(1\,2)$ and $(1\,2)(3\,4)$ both have order two. A single position of the wheels gives an Enigma permutation that is always thirteen disjoint exchanges, so its shape says nothing. Rejewski used the product of two of them, at two positions three steps apart, and there the shape does vary. The cables cancel in the middle: $(SPS^{-1})(SQS^{-1})=S(PQ)S^{-1}$. Begin with a renaming that is not its own inverse, since the cables hide on which side $\sigma^{-1}$ stands. Sources: A. Kuhl, Rejewski's catalog, Cryptologia 31 (2007), for the six cables of 1932, their number of ways and the catalogue; M. Rejewski, An application of the theory of permutations in breaking the Enigma cipher, Applicationes Mathematicae 16 (1980): the products and that their cycle lengths do not depend on the plugs. In 1932 he knew the plugs from French material, so the invariance served the daily settings, not the wiring. With six cables on 26 letters there are $26!/(14!\,6!\,2^6)=100\,391\,791\,500$ ways. One count gives both numbers: fill a row of empty brackets of the given lengths with the $n$ points, in $n!$ ways, and ask how many fillings spell the same permutation. That number is also the number of renamings that leave the permutation as it is. The structure of the centraliser as a product of two subgroups is left to a link. In a subgroup of $S_n$ the same shape is not enough: in the group of the identity and the three permutations that swap two pairs, $(1\,2)(3\,4)$ and $(1\,3)(2\,4)$ are not conjugate.
3. **What is the sign of a permutation?** **Exists:** `dev.grp.permutations.sign.twenty-five-exchanges`. 7 atoms.
   - *Answer:* Every permutation of finitely many points can be made by exchanging two points at a time, in many ways. The number of exchanges is not determined, but whether it is even or odd is. The sign is $+1$ or $-1$ accordingly. It respects products, and for two or more points it is the only map onto $\lbrace1,-1\rbrace$ that does.
   - *Opening:* Eight books stand in a row. Again and again you take two of them and exchange their places. After exactly 25 exchanges, can all of them stand where they stood at the beginning?
   - *Afterwards the reader can* write a permutation as a product of exchanges, with as few as possible
   - *Afterwards the reader can* find the sign from the cycles, and from the pairs that stand in the wrong order
   - *Afterwards the reader can* prove that no product of an odd number of exchanges is the identity, and say which quantity the proof watches
   - *Afterwards the reader can* decide whether an arrangement can be reached by moves of known sign, and say what a sign alone does not prove
   - *Afterwards the reader can* show that the even permutations are a normal subgroup, and that for $n\ge2$ they are half of all
   - *Needs* [How is a permutation cut into cycles?](#cycles): The proof counts cycles, fixed points included.
   - *Needs* [When are two permutations conjugate?](#cycles): All exchanges are conjugate, so a homomorphism into a commutative group cannot tell them apart. Only the last part, on uniqueness, uses it.
   - *Needs* [Which subgroups are kernels?](#homs): The even permutations are the kernel of a homomorphism, and therefore normal.
   - *Helped by* [Why is a subgroup of index two normal?](#index): The even permutations are the first example of a subgroup with one other coset that is worth knowing by heart.
   - *Leads to* [Why are all volumes multiples of one?](linear.md#determinant): A volume with a sign becomes its negative when two edges are exchanged. All ways to restore the first order need an even number of exchanges, or all need an odd number. So the signs in the formula for the determinant are well defined.
   - *Leads to* [What does dividing out the kernel leave?](#homs): All odd permutations have the same image. What is left of $S_n$ when the even ones are forgotten is a group with two elements, for $n\ge2$.
   - *Leads to* [How small must a primitive group be?](#primitive): For $n\ge3$ the even permutations carry any $n-2$ different points to any $n-2$ different points, in any order. The question becomes what else of a group of permutations forces it to contain them.
   - *For the writer:* The wrong turn is to look for the number of exchanges: $(1\,3)=(1\,2)(2\,3)(1\,2)$ has one and three. Then ask whether the parity could go wrong as well, for with other generators it does: $(1\,2\,3)$ three times is the identity. So something about exchanges must be used, and the thing to watch is the number of cycles, which each exchange changes by exactly one. This proof gives the formula and the least number at once. The proof with inversions watches another number and does not need cycles. Set the two side by side as one idea with two counters, and put the polynomial of differences into a map of proofs, with what each shows. In the proof with cycles only multiplication on the right is needed; the left follows by conjugating. The fifteen puzzle ([[comb.games.fifteen]]) is the best use: a sign and the place of the empty cell forbid that the tiles 14 and 15 alone be exchanged. That everything the sign allows can be reached is a second theorem, which this page does not prove. Another wrong turn: every exchange must be undone by the same exchange, so they pair off. But $(1\,2)(2\,3)(1\,2)(1\,3)$ is the identity, and $(2\,3)$ and $(1\,3)$ occur once each. Uniqueness comes last, and needs only that a cycle is a product of exchanges. In the uniqueness say: onto $\lbrace1,-1\rbrace$, for $n\ge2$. For $n\le1$ all permutations are even.
4. **Which few permutations give all of them?** **Exists:** `dev.grp.permutations.transposition-graph.five-chairs`. 4 atoms.
   - *Answer:* A set of exchanges gives all permutations exactly when the lines that they draw between the points connect them. So $n-1$ well-chosen exchanges are enough, and fewer never are. If other permutations are allowed, two are enough. The even permutations are given by the cycles of length three.
   - *Opening:* Five chairs stand round a table, numbered 1 to 5, with a person on each. Two things are allowed: whoever sits on chairs 1 and 2 may exchange places, or everybody moves on by one chair. Can every seating be reached? With four chairs, let the chairs 1 and 3 exchange instead of 1 and 2. Now only eight of the 24 seatings appear. What went wrong?
   - *Afterwards the reader can* decide from a drawing whether a set of exchanges generates $S_n$, and describe what it generates if not
   - *Afterwards the reader can* turn a product of exchanges of neighbours into sorting, and back
   - *Afterwards the reader can* show that an exchange and a full cycle generate everything, or find the pattern that they keep
   - *Afterwards the reader can* write an even permutation as a product of cycles of length three
   - *Needs* [How is a permutation cut into cycles?](#cycles): Each permutation is a product of cycles.
   - *Needs* [When are two permutations conjugate?](#cycles): Conjugating moves an exchange to other points.
   - *Needs* [What is the sign of a permutation?](#cycles): Every permutation is a product of exchanges, and the even ones use an even number.
   - *Needs* [What does a set of elements generate?](#subgroups): What a set of elements generates is everything that can be written with them and their inverses.
   - *Helped by* [When can one get from every point to every other?](combinatorics.md#graph-means): Allow some exchanges of $n$ points, and draw a line between two points whenever they may be exchanged. The allowed exchanges give all permutations exactly when this graph is connected. Otherwise no point can leave its component.
   - *Leads to* [How few lines hold everything together?](combinatorics.md#graph-means): The smallest sets of exchanges that give all permutations are the trees on the points.
   - *Leads to* [Why does the fifth degree fail?](fields.md#radicals): Take an irreducible polynomial of prime degree $p$ over the rationals with exactly two roots that are not real. Its group contains an exchange, by complex conjugation, and a cycle of length $p$, so it contains every permutation of the roots.
   - *For the writer:* The two openings are one theorem: the exchange of $a$ and $b$ with the full cycle of $n$ points gives everything exactly when $b-a$ and $n$ have no common divisor but one. Let the reader find the pattern that the four people keep: who sits opposite whom. The wrong turn is that any $n-1$ exchanges are enough; three exchanges that close a triangle among four points leave the fourth alone. Say chairs and not people: if two fixed persons exchange wherever they sit, the exchange commutes with moving on, and five people reach only ten seatings. The full theorem on the fifteen puzzle can be a last problem here: round trips of the empty cell give cycles of length three, and those of consecutive places generate all even permutations ([[grp.permutations.smaller-generating-sets-of-an]]).
5. **How many cycles has a permutation on average?** **Exists:** `dev.grp.permutations.average-number-of-cycles.hundred-boxes`. 2 atoms.
   - *Answer:* On $n$ points it has $1+\tfrac12+\dots+\tfrac1n$ on average, fixed points counted. A cycle of length $k$ is met $\tfrac1k$ times on average, for every $n\ge k$, because the length of the cycle through a given point takes each value from $1$ to $n$ equally often.
   - *Opening:* The names of a hundred people lie in a hundred closed boxes, one in each, placed at random. One after another, each may open fifty boxes, and closes them again without a word to the others. Before the first one begins they may agree on a plan. All win if everybody finds their own name. If they open boxes at random, each has a chance of one half, and all together practically none. There is a plan with which they win in more than three cases out of ten.
   - *Afterwards the reader can* count the permutations in which a given point lies in a cycle of a given length
   - *Afterwards the reader can* find an average by counting pairs of a permutation and a point in two ways
   - *Afterwards the reader can* compute the chance that some cycle is longer than half of all points
   - *Needs* [How is a permutation cut into cycles?](#cycles): Each point lies in exactly one cycle.
   - *Helped by* [How do you count orbits when the stabilisers differ?](#orbit-counting): The average number of fixed points is the number of orbits. For all permutations of $n\ge1$ points it is one.
   - *Helped by* [What does one learn by counting the same thing twice?](combinatorics.md#counting-means): List all pairs of a permutation of $n$ points and a point on one of its cycles of length $k$. Counted by points there are $n!$ pairs. Each cycle gives $k$ pairs. So all permutations together have $n!/k$ cycles of length $k$.
   - *Helped by* [What is the sign of a permutation?](#cycles): For two of the problems. An exchange cuts a cycle into two, and one half of all permutations are even.
   - *Helped by* [When are two permutations conjugate?](#cycles): The number of cycles of length $k$ gives a second way to the average.
   - *Leads to* [Why may expectations always be added?](probability.md#independence): In a random permutation of $n\ge1$ points each point stays in its place with the chance $\frac1n$. So on average exactly one point stays. The averages may be added although the points influence each other: if all others stay, the last one must.
   - *Leads to* [How can one see whether an infinite sum has a value?](analysis.md#series): The sum $1+\tfrac12+\tfrac13+\dots$ passes every bound, but slowly. A permutation of a million points has on average between fourteen and fifteen cycles.
   - *For the writer:* The plan: open the box with your own number, then the box with the number found there, and go on. Everybody wins exactly when no cycle is longer than fifty. At most one cycle can be longer than half of all points, so the chance of a long one is the average number of long ones, $\tfrac1{51}+\dots+\tfrac1{100}$, about $0.688$. This needs the names numbered as the boxes are, and all arrangements equally likely. The step is the reading's own and belongs in its mathematics. That the plan is the best possible is a theorem: E. Curtin and M. Warshauer, The locker puzzle, Mathematical Intelligencer 28 (2006). Each person still wins with chance one half. The plan only makes the wins happen together. An average number is a chance only where there can be at most one: on three points there is one fixed point on average, and the chance of having any is $\tfrac46$. The page needs only the first reading of this inquiry, except for two closing problems, which use the third.
6. **Can another plan for the boxes be better?** *(tangent)* **Exists:** `dev.grp.permutations.best-plan.open-boxes`. 2 atoms.
   - *Answer:* No. Let opened boxes stay open, and let everybody stop at their own name. Then no plan loses anything, all plans win equally often, and following the names from box to box still wins the old game whenever it wins the new one. For $2m$ people with $m$ boxes each the best chance is $1-(\tfrac1{m+1}+\dots+\tfrac1{2m})$, which falls towards $1-\log2$.
   - *Opening:* A hundred people may agree on a plan and then win with the chance $0.3118\ldots$ by following the names from box to box. A plan may be much more complicated. Already four people with two boxes each have $108^4$ plans. How can one know that none of them is better, if nobody can try them all?
   - *Afterwards the reader can* find a bound for all plans by changing the game
   - *Afterwards the reader can* say why a row of numbers and a plan determine the arrangement, and why the row alone determines the turns
   - *Afterwards the reader can* compute the greatest chance when each person may open at least half of the boxes
   - *Needs* [How is a permutation cut into cycles?](#cycles): Each point lies in exactly one cycle.
   - *Needs* [How many cycles has a permutation on average?](#cycles): The plan of the loops, and the chance that some cycle is longer than half of all points.
   - *For the writer:* The wrong turn is the game with open boxes in which people may help each other. It is easier than the old one, but too easy: four people win it with the chance $\tfrac12$, and that no plan beats one half was clear from the first person alone. What has to be forbidden is exactly the help. The tool lets the reader put a plan for three people together. Every plan wins the open game for four of the six arrangements, and only six of the $1728$ plans keep all four when the boxes are closed again. The idea is that of E. Curtin and M. Warshauer.

<a id="alternating"></a>

### Why is the alternating group simple?

Because one even permutation, used again under other names, gives all of them. If the renaming moves only three points, a permutation and its renamed inverse cancel almost everywhere, and with at least five points a second step of the same kind leaves a cycle of three points. So for $n\ge5$ a normal subgroup of $A_n$ is trivial or everything. The other pages are consequences and limits of this. For $n\ge5$ a homomorphism from $S_n$ that is neither injective nor trivial sees only the sign, and $S_n$ has no transitive action on fewer than $n$ points, except on one or two. With infinitely many points the sign itself is lost.

*What belongs here.* A reading belongs if it asks what a permutation becomes when it is multiplied by renamed copies of itself, which renamings are even, or what follows from this for the subgroups and the images of the symmetric and the alternating groups. The cycles, the sign and the generators belong to the inquiry before. The additional symmetry of the group on six points and the actions without blocks have inquiries of their own.

1. **What can be made of a single permutation if one may rename the points?** 5 atoms.
   - *Answer:* Everything even, if there are at least five points and the permutation is even and not the identity. Four uses under well-chosen names, two of them backwards, give a cycle of three points, and these cycles give the rest. So a normal subgroup of $A_n$ is $\{e\}$ or $A_n$.
   - *Opening:* A hundred cards lie in a row. One move is allowed, the exchange of the first card with the second, the third with the fourth, and so on, all fifty pairs at once. You may also use the move after the places have been given other numbers, by an even renaming. Even is asked because we want to stay among the even permutations, and the move is one of them, with its fifty exchanges. Can you make three cards change places in a circle and leave the other $97$ where they are? Every use moves all hundred cards.
   - *Afterwards the reader can* make a cycle of three points from a given even permutation
   - *Afterwards the reader can* say for each step how many points it needs, and which step fails for four points
   - *Afterwards the reader can* prove that $A_n$ is simple for $n\ge5$
   - *Needs* [Which few permutations give all of them?](#cycles): The cycles of length three generate the even permutations.
   - *Needs* [When are two permutations conjugate?](#cycles): A conjugate is the same permutation with renamed points.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): A normal subgroup is a union of classes, and $A_5$ as an example.
   - *Needs* [When does a subgroup of small index force a nontrivial normal one?](#index): What a simple group is.
   - *Leads to* [When can a cycle be turned round by an even renaming?](#alternating): Here all renamings had to be even, and two spare points made this possible. What happens without spare points?
   - *Leads to* [What can one note about a permutation if the notes are to be multiplied?](#alternating): A normal subgroup is what one forgets of a group. Now one knows how little there is to choose.
   - *Leads to* [What do the roots do when a coefficient goes round a loop?](fields.md#radicals): With five points one can write each cycle of three points as a commutator of two others, and so on without end. No formula with roots can follow this.
   - *Leads to* [Which matrix groups are simple?](#simplicity): Matrices that fix every vector of a hyperplane take the place of the cycles of three points as generators. The proof is another one, by an action without blocks.
   - *For the writer:* Two wrong turns. First, every use moves each card, and renaming does not change the shape, so nothing small can come out. It breaks when one undoes the move under slightly different names, since then only the difference remains. With $g=(1\,2\,3)$ and $h=(1\,3\,5)$ and the move $x$ one gets $w=gxg^{-1}x^{-1}=(1\,3)(2\,4)$ and $hwh^{-1}w^{-1}=(1\,5\,3)$. Do this with cards on a table before anything is named. The second wrong turn is to add up the sizes of the classes, as for $A_5$. This also works for six, seven and eight points and stops at nine, as the next page shows. Here one sentence with a link is enough. Then the theorem. The proof to teach is that of grp.renaming.three-cycle, where the reader watches how many points are still moved. The commutator is read in two ways, once as a product of two uses and once as something that moves few points. That the uses give all even permutations is shown here without the bound $4(n-2)$, which is a link, since the page on generators does not prove its bound. The theorem on simple groups follows in three lines. Put the other two proofs of grp.permutations.an-simple into a map of proofs, the one that goes down to the group that keeps a point, with the same first step, and the one with four cases by shape. For four points let the reader find the place where the proof asks for a fifth point. The problem x.grp.permutations.a5-simple.06 has another false proof for four points, with a product calculated wrongly, and comes as a drill. The picture has two rows of a hundred places with the arcs of the move above and those of the renamed move below. All arcs cancel except at four places. Close with x.grp.renaming.three-uses, which shows that four uses are the least for the move of the opening.
2. **When can a cycle be turned round by an even renaming?** 4 atoms.
   - *Answer:* A cycle through all $k$ points, $k$ odd, can be turned round evenly exactly if $k$ leaves the remainder $1$ when it is divided by $4$. If at least two points look on, it always can. Behind this stands a more general fact. Two even permutations of the same shape may be renamed into each other by odd renamings only. For $n\ge2$ this happens exactly for the shapes whose cycle lengths, fixed points counted, are odd and all different. The permutations of such a shape form two classes of the same size in $A_n$.
   - *Opening:* Seven people sit in a circle and pass a parcel to the left. By changing seats they want it to go through the same people the other way round. Can this be done with an even number of exchanges of any two people? Try it with five people first and then with seven. And does it help if others sit beside the circle and only look on?
   - *Afterwards the reader can* decide from the shape whether a class falls into two, and how large the halves are
   - *Afterwards the reader can* find an even renaming between two even permutations of the same shape, or show that there is none
   - *Afterwards the reader can* decide when a permutation and its inverse are conjugate in $A_n$
   - *Needs* [What can be made of a single permutation if one may rename the points?](#alternating): With two points to spare a renaming can be made even.
   - *Needs* [When are two permutations conjugate?](#cycles): The renamings that leave a permutation as it is, counted by its cycles.
   - *Needs* [What is the sign of a permutation?](#cycles): The sign of a cycle.
   - *Helped by* [How many conjugates has a subgroup or an element?](#orbit-counting): The number of conjugates is the index of the group of commuting elements.
   - *Helped by* [What becomes of a conjugacy class that lies in a normal subgroup?](#orbit-counting): There a class falls into parts of equal size in a normal subgroup, and an odd permutation that commutes with $x$ keeps the class of $x$ in one piece.
   - *Leads to* [Can one halve the group of the tetrahedron?](#larger-specimens): The turns of a tetrahedron are $A_4$. No turn carries a third of a turn to the left about a corner to one to the right. A mirror does.
   - *Leads to* [What can one note about a permutation if the notes are to be multiplied?](#alternating): Back to the main line. The first page has the normal subgroups of $A_n$. What are those of $S_n$?
   - *For the writer:* The page is here because the first page always renamed evenly, and this one asks when that is possible. The answers are $5$ yes, $7$ no, $9$ yes, and $7$ with one onlooker no, with two onlookers yes. The reason to be found is short. Fix one person and exchange the others in pairs. These are $\frac{k-1}2$ exchanges for $k$ people. All other ways differ from this one by moving everybody on in the circle, and this is even for an odd $k$. So the sign is the same for all ways, and for seven it is odd. Two people who look on exchange their places, and this changes nothing in the circle. The two wrong turns are refuted claims. The first is that a class falls into two if all cycles have odd length. It breaks at a cycle of three among five points, by $(4\,5)$. The second is that then a permutation and its inverse lie in different halves. It breaks at the cycle $x=(1\,2\,3\,4\,5)$, which goes to $x^{-1}$ by $(2\,5)(3\,4)$. To $x^2$ it goes only by odd renamings, such as $(2\,3\,5\,4)$. The proof that teaches most is the repair. If an odd $c$ commutes with $x$, then $\sigma$ and $\sigma c$ do the same to $x$, and one of them is even. The first page used the exchange of two spare points in this way, and here is the converse. The numbers $1+15+20+12+12=60$ get their reasons here, after an earlier page has used them. The picture has seven points on a circle with a mirror line and three pairs, and beside it two points joined by one more exchange. The shapes that fall into two are, for $n\ge2$, as many as the partitions whose diagram is its own mirror image, by comb.partitions.diagrams, which is worth a margin note. An earlier page has the general theorem on classes in a normal subgroup of prime index and some of the cases. New here are the exact list of shapes and the answer to the question of the inverse for every shape. With the list the reader can also add up the sizes of the classes for nine points, where eight of them have together exactly one third of all elements, so the counting proof of the first page's theorem stops there. Close with the shape of lengths $7$ and $3$ among ten points, a class that falls into two halves, each of which still contains the inverses of its elements, since two lengths leave the remainder $3$. The problem x.grp.permutations.class-splitting.08 can be given before the opening is resolved, and .09 is a drill.
3. **What can one note about a permutation if the notes are to be multiplied?** 4 atoms.
   - *Answer:* If the note of a product follows from the notes of its factors, then for $n\ge5$ there are only three kinds. One notes nothing, or the sign, or everything. For four points there is one more, how the three divisions into two pairs change places.
   - *Opening:* Two people each see one shuffle of the same cards and write a short note about it. From the two notes alone a third person has to find the note for both shuffles, one after the other. The words even and odd would do. The whole shuffle, written down, would do as well, but it is not short. The number of cards that stay would not do. With five cards, $(1\,2)$ twice leaves all five in place, and $(1\,2)$ followed by $(3\,4)$ leaves one, although each of these shuffles alone leaves three. Is there anything between the sign and the whole shuffle?
   - *Afterwards the reader can* test whether a quantity of permutations respects products
   - *Afterwards the reader can* turn such a quantity into a normal subgroup and back
   - *Afterwards the reader can* find all homomorphisms from $S_n$ to a given finite group that are not injective, for $n\ge5$
   - *Afterwards the reader can* calculate the image of a permutation of four points among the permutations of the three pairings
   - *Needs* [What can be made of a single permutation if one may rename the points?](#alternating): A normal subgroup of $A_n$ is trivial or everything for $n\ge5$.
   - *Needs* [What does dividing out the kernel leave?](#homs): The image of a homomorphism is known up to isomorphism once its kernel is known.
   - *Needs* [What does the action on cosets forget?](#coset-actions): The kernel of an action, and the group of the three pairings of four points as an example.
   - *Leads to* [How many values can a formula take when its unknowns change places?](#alternating): If a group acts on few things, the action is such a note. So few things are hard to find.
   - *Leads to* [When is an automorphism conjugation by a permutation?](#outer-six): Notes that forget nothing are automorphisms, if they are again permutations of the same points. Are they all renamings?
   - *For the writer:* Begin with five cards, so that nobody meets the exception too early. Then comes the note for four points, which the reader has seen as an action on an earlier page and now sees as a note. Four teams play each other on three days, with the matches $12|34$, $13|24$ and $14|23$. Write down only what a shuffle of the teams does to the days. There are $24$ shuffles and six notes, and the notes can be multiplied. The wrong turn is that four things give three, three give two by the sign, and so five will give four. First the count does not fit, since five teams have fifteen pairs of disjoint matches. Then the first page forbids it for good. A note that takes two different shuffles for the same takes some $x\ne e$ for $e$. If it does so for an even $x\ne e$, then it does so for every even one. The proof that teaches most meets a normal subgroup with $A_n$. If they have only $e$ in common, the sign is injective on the subgroup. So it has at most two elements, and a permutation that no renaming changes would be needed for the second. Translate notes, homomorphisms and kernels into each other explicitly, once with a table. The list for $S_4$ is proved by what a single element forces, since the sizes of its classes were added up on an earlier page. Of this proof the page gives the half on $S_4$. The picture has the three days as three pairs of parallel lines on four points, and beside it the two towers $S_4>A_4>V>\{e\}$ and $S_n>A_n>\{e\}$. For four roots of an equation the three sums $\alpha_1\alpha_2+\alpha_3\alpha_4$ and so on are permuted as the days are, and they are the roots of a cubic equation whose coefficients are calculated from those of the quartic. The atom fld.inverse-galois.resolvent does this calculation, for a quartic that is irreducible and separable. Close with one of the existing problems x.grp.permutations.s4-and-a4.*, chosen by the writer, and with the question which homomorphisms lead from $S_5$ to $S_4$.
4. **How many values can a formula take when its unknowns change places?** 3 atoms.
   - *Answer:* As many as the index of the group that leaves the formula alone, and every subgroup of $S_n$ is such a group. For $n\ge5$ unknowns the number is $1$, $2$ or at least $n$. For four unknowns $3$ occurs as well, and from there comes the helping equation of degree three for an equation of degree four.
   - *Opening:* Write the four unknowns of $x_1x_2+x_3x_4$ in all $24$ orders. Only three different formulas appear. So the formula has three values, where a value is a formula that one gets by changing the places of the unknowns, and no number is put in. Can you find a formula in five unknowns with exactly three or exactly four values? The number of values always divides $120$, the number of orders, and $3$ and $4$ do.
   - *Afterwards the reader can* count the values of a formula with a group that leaves it alone
   - *Afterwards the reader can* write down a formula for a given group of permutations
   - *Afterwards the reader can* exclude small indices with the kernel of an action
   - *Needs* [What can one note about a permutation if the notes are to be multiplied?](#alternating): The kernel of a homomorphism from $S_n$ is one of three subgroups for $n\ge5$.
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): A subgroup of index $m$ gives an action on $m$ things.
   - *Needs* [When does a subgroup of small index force a nontrivial normal one?](#index): A subgroup of small index contains a normal subgroup that is not small. The page also shows that $S_5$ has no subgroup of index three.
   - *Leads to* [What becomes of even and odd when there are infinitely many points?](#alternating): With more unknowns the sign stays the only short note. Does it stay when their number has no end?
   - *Leads to* [Why does the fifth degree fail?](fields.md#radicals): A helping equation whose roots are the values of a formula in the five roots has degree $1$, $2$ or at least $5$. If one first solves the equation of degree two, only even permutations are left, and among them the number of values is $1$ or at least $5$. So the way that works for degree four stops here.
   - *Leads to* [When is an automorphism conjugation by a permutation?](#outer-six): Six pentagons with their pentagrams are permuted by the permutations of five points. How do five points give six things?
   - *For the writer:* The wrong turn is to look for the formula. Taking $x_1x_2+x_3x_4$ and ignoring $x_5$ gives $15$ values, $x_1$ gives $5$, the product of all differences gives $2$ and the sum gives $1$. Nothing lies between two and five. The reason stands on an earlier page. The three or four values would be permuted, and this action would forget something, since $120$ permutations do not fit into the $24$ of four things. So it would forget all even permutations, and at most two values would remain. This is the proof to teach, for the values themselves, with the atom on subgroups as its translation. That $S_5$ has no subgroup of index three is known, so the page recalls it in a line. New are the formulas, the index four, all $n\ge5$ and the converse. The converse surprises, since every group of permutations is the group of some formula. One adds the images of $x_1x_2^2\cdots x_n^n$, first for the three turns of three unknowns. The page says once that $\sigma$ writes $x_{\sigma(i)}$ in place of $x_i$, and that this makes $(\sigma\tau)f=\sigma(\tau f)$. The table of the orders of subgroups of $S_5$ shows that of the sixteen divisors only $3$, $4$ and $8$ never occur as an index. For $8$ the subgroup would have $15$ elements, so it would lie in $A_5$ with index four, which the theorem on $A_n$ forbids. The page may say that Lagrange found in the three values the reason for the solution of the quartic, and the writer checks date and source before a year is printed. The picture is a row of the divisors of $120$ with a formula at each one that occurs. For four unknowns the page shows the equation $y^3-by^2+(ac-4d)y-(a^2d-4bd+c^2)$ for the roots of $x^4+ax^3+bx^2+cx+d$, with a link, and tests it with the roots $1,2,3,4$, where the values are $10,11,14$. That the way stops does not prove that no other way exists, and the page says so. Close with x.grp.renaming.five-unknowns, where the pentagon and its star give the numbers $12$ and $6$. Its part (d) uses that a polynomial in five unknowns has only one factorisation. The reader who does not know this leaves (d) out.
5. **What becomes of even and odd when there are infinitely many points?** 4 atoms.
   - *Answer:* The permutations that move only finitely many points keep their sign, and the even ones among them form an infinite simple group. But the sign cannot be extended to all permutations, because an exchange of two points becomes a commutator. For a countably infinite set the group of all permutations has exactly four normal subgroups.
   - *Opening:* A hotel has a room for every whole number, also for the negative ones. All guests in the rooms $2k$ and $2k+1$ with $k\ge0$ change places. Then all with $k\ge1$ do the same. Now only the guests of the rooms $0$ and $1$ have changed places. But the second action is the first one, moved on by two rooms. Suppose there were a rule for even and odd that respects products. Can the two actions be of different kinds? And of what kind is then a single exchange?
   - *Afterwards the reader can* say what remains of the sign for infinitely many points, and why not more
   - *Afterwards the reader can* write an exchange of two points as a commutator
   - *Afterwards the reader can* place a given permutation of the natural numbers in the chain of the four normal subgroups
   - *Needs* [What can one note about a permutation if the notes are to be multiplied?](#alternating): The list for finitely many points, and its proof by meeting $A_n$.
   - *Needs* [What can be made of a single permutation if one may rename the points?](#alternating): The product of a renamed permutation and the inverse of the permutation.
   - *Needs* [Which subgroups are kernels?](#homs): Normal subgroups and kernels are the same.
   - *Leads to* [What can stop the dismantling from ending?](#jordan-holder): The group of all permutations of the natural numbers has a simple piece at the bottom, then one with two elements. What is on top is simple too, since there is no normal subgroup between.
   - *For the writer:* Let the reader try to save the sign, as a product of infinitely many signs or with another rule. The hotel breaks every such rule at once, because it uses only that the sign respects products and that the numbers $1$ and $-1$ commute. In letters $(0\,1)=a\,s\,a^{-1}s^{-1}$, where $a$ is the first action and $s$ is the step by two rooms. For finitely many points this cannot happen, since every commutator is even. The hotel escapes because its shift has no end. Then what remains, the finitary permutations. Two of them always live on finitely many points together. One enlarges this set to at least five points, uses the first page, and has the proof that the even ones form a simple group. Last the theorem on the four normal subgroups, which is called after Schreier and Ulam. The writer checks the older source by Onofri before a name is printed. Its first step is the commutator of the first page again. There $g$ was small, so that little was left. Here $g$ is large, so that much is left, an exchange of infinitely many pairs with infinitely many numbers at rest. The rest is a game with pairs, and the reader can play it. The end is the argument of the third page once more, where a normal subgroup is met with $A_n$. Say in two lines that every permutation of an infinite set moves its points in separate cycles, some of them endless in both directions, and that renaming works as for finitely many points. For larger sets there are further normal subgroups. For every infinite cardinal number that is not larger than the set, the permutations that move fewer points than this form one. The page states this without proof. If the page becomes too long, the steps from exchanges with room to all permutations go into a fold. The picture is the hotel with two rows of arcs that cancel except for one arc. Close with x.grp.renaming.place. Its part (c) uses that the set of real numbers is not countable, which the page says with a link.

<a id="blocks"></a>

### When can the points be divided into blocks that the group respects?

1. **What does a block know about a stabiliser?** 6 atoms.
   - *Needs, traced:* [What does a product receive, and what does it send?](#direct)
2. **How is a group with blocks built from smaller ones?** 3 atoms.
   - *Needs, traced:* [What does a block know about a stabiliser?](#blocks) · [How is a permutation cut into cycles?](#cycles) · [When are two permutations conjugate?](#cycles) · [Which subgroups are kernels?](#homs)

<a id="primitive"></a>

### What are the actions without blocks made of?

1. **What does a normal subgroup do in a primitive group?** 6 atoms.
   - *Needs, traced:* [How does turning a word round prove Cauchy's theorem?](#fixed-points) · [What does a group learn by conjugating itself?](#fixed-points)
2. **Which primitive groups are affine?** 6 atoms.
   - *Needs, traced:* [When is a $p$-group a vector space?](#dimension-subgroups) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What is the largest group in which a group is normal and regular?](#wreath)
3. **How small must a primitive group be?** 5 atoms.
   - *Needs, traced:* [Which few permutations give all of them?](#cycles) · [What is the sign of a permutation?](#cycles) · [When are two permutations conjugate?](#cycles) · [What does a set of elements generate?](#subgroups)
4. **What do the orbits on pairs draw?** 4 atoms.
   - *Needs, traced:* [How does turning a word round prove Cauchy's theorem?](#fixed-points) · [How do you count orbits when the stabilisers differ?](#orbit-counting)
   - *Missing, statement:* The theorem of O'Nan and Scott: the types of finite primitive groups by their socle. The answer to the inquiry's question. The library has the affine case and the product action only.

<a id="multiply"></a>

### How many points can a group send wherever it likes?

1. **What does two-fold transitivity force?** 7 atoms.
   - *Needs, traced:* [What does a prime see of a group action?](#fixed-points) · [What can be done with slides alone?](#gl)
2. **Which groups are sharply transitive on triples?** 6 atoms.
   - *Needs, traced:* [What does a prime see of a group action?](#fixed-points) · [Which finite groups turn a sphere?](#rotations)
3. **What is a group in which only the identity fixes two points?** 4 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [How does turning a word round prove Cauchy's theorem?](#fixed-points) · [What do characters prove about groups that counting does not?](#induction) · [How do you count orbits when the stabilisers differ?](#orbit-counting) · [Do its values determine a polynomial?](rings.md#polynomial-choices) · [What does a normal subgroup do in a primitive group?](#primitive) · [How many groups have order $pq$?](#small-groups)
   - *Missing, statement:* Zassenhaus's theorem on sharply 2-transitive finite groups: they come from near-fields (statement and the reduction to an elementary abelian normal subgroup). The library has the examples and Frobenius groups, not the reason the examples are all.

<a id="outer-six"></a>

### Why has the symmetric group on six points one symmetry too many?

1. **When is an automorphism conjugation by a permutation?** 8 atoms.
   - *Needs, traced:* [What can one note about a permutation if the notes are to be multiplied?](#alternating) · [How is a permutation cut into cycles?](#cycles) · [Which few permutations give all of them?](#cycles) · [What is the sign of a permutation?](#cycles) · [When are two permutations conjugate?](#cycles)
2. **How do six points give six other points?** 8 atoms.
   - *Needs, traced:* [What can one note about a permutation if the notes are to be multiplied?](#alternating) · [Where do the other symmetries come from?](#aut) · [Is every transitive action an action on cosets?](#coset-actions) · [How is a permutation cut into cycles?](#cycles) · [What is the sign of a permutation?](#cycles) · [When are two permutations conjugate?](#cycles) · [Which groups are sharply transitive on triples?](#multiply) · [When is an automorphism conjugation by a permutation?](#outer-six)

<a id="perm-machine"></a>

### How can a machine know a huge group from two permutations?

1. **What does a base with stabilisers say about the order?** 2 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [When do blocks multiply?](#quotient-group)
   - *Missing, statement:* Schreier's lemma turned into the algorithm of Schreier and Sims, with its invariant and its proof of termination. The reading is about this algorithm and it is not in the library (only fr/135 and the base bound).
   - *Missing, example:* The Schreier–Sims run for the group of the $2\times2\times2$ cube. One worked case the reader can follow by hand.

## Groups of matrices

Linear groups through what they move: lines, flags, mirrors and lattices.

<a id="gl"></a>

### Which things are carried to one another by exactly one invertible matrix?

Ordered bases, first of all. Between two of them there is exactly one invertible matrix, so counting matrices is counting bases. If only sliding is allowed, the determinant of the basis is kept and nothing else is. If one sees only lines, one line more than a basis is needed, and a common factor stays unseen. For a single matrix one follows the vectors which together with their images span the space, if there are any. Any one of them gives the matrix a normal form, and what commutes with the matrix carries any of them to any other in exactly one way.

*What belongs here.* A reading belongs if it finds things that a group of invertible matrices carries to one another in exactly one way, and learns something about the group from them. Chains of subspaces belong to the inquiry on flags. The simplicity of the groups that remain when scalars are forgotten belongs to simplicity, groups that are sharply transitive on triples of points belong to multiple transitivity, and the geometry of points and lines belongs to projective geometry.

1. **How many invertible matrices are there?** 5 atoms.
   - *Answer:* As many as ordered bases, because exactly one invertible matrix carries the standard basis to a given one. Over a field with $q$ elements a basis is chosen vector by vector, and this gives $(q^n-1)(q^n-q)\cdots(q^n-q^{n-1})$. Compared with all matrices this is a share that falls as $n$ grows, but never below a bound that depends only on $q$.
   - *Opening:* Fill a square of a hundred rows and a hundred columns with zeros and ones, tossing a coin for each place, and calculate modulo $2$. There are $2^{100}-1$ ways in which a sum of some columns could be zero. Each has the chance $2^{-100}$, and any one of them would make the matrix not invertible. How likely is it that none happens?
   - *Afterwards the reader can* count invertible matrices, and matrices of determinant one, over a finite field
   - *Afterwards the reader can* say how likely it is that the next column spoils an independent list
   - *Afterwards the reader can* explain why the share of the invertible matrices does not tend to zero
   - *Needs* [What may a linear map do on a basis?](linear.md#basis): A linear map may do anything on a basis, and is known from it.
   - *Needs* [What is left of a group if we keep only how it moves itself?](#fibres): A torsor is a set of things that a group carries to one another in exactly one way.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The determinant is multiplicative.
   - *Needs* [What does dividing out the kernel leave?](#homs): The matrices of determinant one are the kernel of the determinant, and their cosets are all of one size.
   - *Helped by* [How is one basis exchanged for another?](linear.md#dimension): An independent list of $n$ vectors is a basis.
   - *Helped by* [How do you count orbits when the stabilisers differ?](#orbit-counting): A second way to the closing problem.
   - *Leads to* [What can be done with slides alone?](#gl): The group has a part that keeps the volume. What moves does this part consist of?
   - *Leads to* [What does a diagram show?](combinatorics.md#partitions): As $n$ grows the share tends to the product of all $1-q^{-j}$. Euler's pentagonal number theorem turns this same product into a series with few terms, which begins $1-q^{-1}-q^{-2}+q^{-5}+q^{-7}$.
   - *Leads to* [How do you count orbits when the stabilisers differ?](#orbit-counting): The average number of vectors that an invertible matrix fixes is the number of orbits of the group on vectors.
   - *For the writer:* One idea carries the page. A matrix is the list of its columns, so an invertible matrix is a basis. Recall in two lines why the bases are a torsor. Let the reader first count the six matrices for $n=2$, $q=2$. The wrong turn is the count $(q^n-1)(q^{n-1}-1)\cdots$, where a new vector is only kept from being zero after the old ones are divided out. It gives $3$ for $n=q=2$, and what it forgets is that multiples of the old columns may be added. Then return to the coin. The dangers are $2^{100}-1$, each with the chance $2^{-100}$, so on average about one of them comes true. One might expect that a matrix hardly ever escapes. But an average of one does not mean that one comes true nearly every time. Sometimes three or more sums vanish at once, and $29$ matrices in $100$ have none. The danger comes almost only from the last few columns, and the answer is about $0.289$. Say that the theorem gives bounds and that this number is a calculation with $n=100$. Picture: squares filled with the shares for $n=1,\dots,6$ that soon hardly shrink any more. Close with x.grp.invertible.two-vectors-on-average, whose last part is this average. It can be done directly, because each non-zero vector goes to each non-zero vector equally often.
2. **What can be done with slides alone?** 3 atoms.
   - *Answer:* Everything that keeps the determinant, that is, the volume with its sign. A slide adds a multiple of one vector of a basis to another. The slides together give all matrices of determinant one. So between two bases with the same determinant there is exactly one matrix of determinant one, and slides make it. Each slide is a commutator, apart from $2\times2$ matrices over the field with two elements. So, with this one exception, a homomorphism to an abelian group cannot see slides, and all that it can use of a matrix is the determinant.
   - *Opening:* Mark the two sides at one corner of a square as $u$ and $v$. A shear adds a multiple of one side to the other. The area never changes. Can shears alone turn $u$ into $v$, and $v$ into $-u$?
   - *Afterwards the reader can* write a matrix of determinant one as a product of slides
   - *Afterwards the reader can* decide whether one basis can be turned into another by slides
   - *Afterwards the reader can* find all homomorphisms from the invertible matrices to an abelian group, and name the exception
   - *Needs* [How many invertible matrices are there?](#gl): A matrix is the list of its columns, and the matrices of determinant one are a subgroup.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The determinant is multiplicative, and a slide keeps it.
   - *Needs* [Which subgroups are kernels?](#homs): What a homomorphism sends to the identity.
   - *Needs* [What is the sign of a permutation?](#cycles): The sign of a permutation is multiplicative.
   - *Helped by* [Why does every road lead to the same reduced matrix?](linear.md#elimination): Reducing a matrix by operations on rows. There one may also exchange and scale rows, and here one may only slide.
   - *Leads to* [How much of a matrix can be read off from lines?](#gl): Slides do not notice a change of the volume, and lines will not notice a common factor.
   - *Leads to* [Why are all volumes multiples of one?](linear.md#determinant): A function of $n$ vectors that no slide changes, and that is multiplied by $c$ whenever one vector is, is a multiple of the determinant. That is a theorem about functions, and this page is its companion about groups.
   - *Leads to* [Is a space nothing but its pieces side by side?](topology.md#connected): Over the real numbers each slide can be done gradually, by letting its factor grow from $0$. So the matrices of determinant one form one piece, by the theorem of this page.
   - *For the writer:* Open with the square and let the reader look for the three shears. The answer turns $(u,v)$ into $(v,-u)$. The example with three transvections turns the other way, so change all its signs. Say early that a slide changes the basis when it stands on the right, and the coordinates when it stands on the left. The reduction uses both sides, and at determinant one all slides can be brought to one side. The page defines only the matrices $E_{ij}(c)$ and calls them slides. The definition of a transvection without coordinates is linked once. State only the first part of the theorem, about slides along the vectors of a basis. The wrong turn is the wish to exchange $u$ and $v$, which the area with its sign forbids unless $-1=1$. With it x.grp.invertible.slides is solved on the page. Do the reduction with slides once on a matrix with numbers before the general proof. In the second half define a commutator in one line, and ask what a homomorphism to an abelian group can remember. The exception is worth a pause. For $n=2$ over the field with two elements all determinants are $1$, and still the sign of the permutation of the three vectors is left over. Picture: four parallelograms, from the square to the turned square. Close with x.grp.invertible.counting-homomorphisms.
3. **How much of a matrix can be read off from lines?** 4 atoms.
   - *Answer:* All of it except a common factor. A matrix that keeps every line is a scalar matrix, and these are also the matrices that commute with all invertible ones. To know a matrix up to a factor one need not watch all lines. It is enough to watch $n+1$ of them, if every $n$ of these span the space, and their images may be any lines with the same property.
   - *Opening:* You see only lines through $0$, and no lengths. An invertible real $3\times3$ matrix maps each of the three axes to itself. Must it map every line to itself? And if it keeps a fourth line as well?
   - *Afterwards the reader can* find all matrices with given images of $n+1$ lines, or say why the lines are badly chosen
   - *Afterwards the reader can* prove that a matrix commuting with all invertible matrices is scalar
   - *Afterwards the reader can* explain what is lost if a matrix is replaced by its action on lines
   - *Needs* [How many invertible matrices are there?](#gl): Between two ordered bases there is exactly one invertible matrix.
   - *Needs* [What does the action on cosets forget?](#coset-actions): The kernel of an action is what the action forgets.
   - *Helped by* [How much of a projective map must one know to know all of it?](geometry.md#projective): The same theorem. There the maps of points are the subject and the factor cannot be seen. Here the matrix is the subject, and the question is what the lines do not show.
   - *Leads to* [When are two matrices of size two the same up to a change of basis?](#gl): So far the whole group acted. What can one follow if only one matrix is given?
   - *Leads to* [What are states and observables?](physics.md#measurement): A pure state of a quantum system is a line in a complex space, so a unitary operator and its multiples by a number of length one move the pure states alike. The converse follows from the theorem of this page.
   - *Leads to* [Which matrix groups are simple?](#simplicity): What remains of the matrices of determinant one, seen on lines, is nearly always a simple group.
   - *For the writer:* Three axes are kept by every diagonal matrix, so the first answer is no. The wrong turn is that any fourth line settles it. If it lies in the plane of two axes, as the line through $e_1+e_2$ does, then $\operatorname{diag}(1,1,2)$ keeps all four. The argument breaks where the fourth vector is a sum of only two basis vectors, and so the right condition is found by mending it. The proof on frames counts the freedom. There are $n$ factors, one for each axis, and the last line forces them to be equal, so one common factor remains. Give it for $n=3$ and link the general proof. It shows at once that a matrix which keeps every line is scalar, and that a matrix which keeps three lines of a plane multiplies this plane by one number. The next two pages use that. Say once that two lines through zero are meant to be compared, never lengths. Then ask for the matrices that commute with all invertible ones. They keep every line, so the same theorem finds them. Use only the first part of the theorem on the centre. For a line through $v_1$ take a basis $v_1,\dots,v_n$ and the matrix with $v_1\mapsto v_1$ and $v_i\mapsto v_i+v_{i-1}$ for $i\ge2$. It keeps no other line, so a matrix that commutes with it keeps this one. Picture: three axes and a fourth line, once in a plane of two axes and once in the open. Close with x.grp.invertible.three-lines.
4. **When are two matrices of size two the same up to a change of basis?** 2 atoms.
   - *Answer:* If neither is scalar, exactly if they have the same trace and the same determinant. A matrix that is not scalar moves some vector $v$ off its line. In the basis $v,gv$ the matrix contains nothing but its trace and its determinant. So over a field with $q$ elements there are $q(q-1)$ classes of invertible matrices that are not scalar and $q-1$ scalar ones, in all $q^2-1$.
   - *Opening:* The matrices $\begin{pmatrix}0&-5\\1&0\end{pmatrix}$ and $\begin{pmatrix}1&-3\\2&-1\end{pmatrix}$ look unlike each other. Both have the square $-5$ times the identity. Is there a basis with rational entries in which the first becomes the second? And one with integer entries, whose inverse matrix has integer entries too?
   - *Afterwards the reader can* find a matrix that conjugates one $2\times2$ matrix to another, or show that there is none
   - *Afterwards the reader can* count the conjugacy classes of invertible $2\times2$ matrices over a finite field without a list of types
   - *Afterwards the reader can* explain where a field was used, with two integer matrices that no integer change of basis makes equal
   - *Needs* [How many invertible matrices are there?](#gl): Between two bases there is exactly one invertible matrix.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Conjugacy classes.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The determinant does not depend on the basis.
   - *Needs* [How much of a matrix can be read off from lines?](#gl): A matrix that keeps every line of the plane is scalar.
   - *Helped by* [When does one vector carry the whole operator?](linear.md#annihilate): The same idea in any dimension, where not every matrix has such a vector.
   - *Leads to* [What commutes with a matrix?](#gl): How large is each class? This depends on what commutes with the matrix.
   - *Leads to* [How do forms and ideals correspond?](numbers.md#binary-forms): The determinant of the matrix with the columns $v$ and $gv$ is a quadratic form in $v$. An integer change of basis of determinant $1$ carries form to form, and one of determinant $-1$ carries a form to minus the other. This decides the second question of the opening, and there one asks in general which forms are the same.
   - *Leads to* [Is there a normal form when the eigenvalues are missing?](linear.md#canonical): In higher dimension one vector may not be enough, and several take its place.
   - *For the writer:* The page rests on one matrix. For each vector $v'$ that $g'$ moves off its line exactly one matrix carries $v,gv$ to $v',g'v'$, and it conjugates $g$ to $g'$. The Cayley–Hamilton theorem is not needed. Write $g^2v=av+b\,gv$. In the basis $v,gv$ the trace is $b$ and the determinant $-a$, and both are the same in every basis. For the trace this follows from $\operatorname{tr}(XY)=\operatorname{tr}(YX)$. The part of the lemma on what commutes is left for the next page. The wrong turn is "same polynomial, therefore conjugate". The identity and a slide refute it, and the proof shows where a vector that leaves its line is needed. After the theorem count the classes at once from pairs of trace and determinant, and only then look at the table of types. Show the table without proof of its sizes and say that the next page finds them with one idea. The last section returns to the opening. Trace $0$ and determinant $5$ both times, so over the rational numbers they are conjugate. Do not write the matrix down. Ask where one divided. The vectors $v,gv$ are a basis over a field, but with integers they need not reach every integer vector. Close with x.grp.invertible.only-with-fractions, which asks for an integer change of basis. Picture: the plane with $v$, $gv$ and $g^2v$ as a sum of multiples of the two.
5. **What commutes with a matrix?** 3 atoms.
   - *Answer:* If some vector and its images span the space, then there is exactly one commuting matrix for each place to which this vector may be sent. The invertible ones carry the vectors with this property to one another, each to each in exactly one way. So there are as many of them as such vectors. For a $2\times2$ matrix over a field with $q$ elements, which is not scalar, their number is $q^2-1-r(q-1)$, where $r$ is the number of lines that the matrix maps into themselves. A line that is sent to $0$ counts.
   - *Opening:* Three lamps stand in a row. At every tick each pattern moves one place to the left, and the new lamp on the right is lit if exactly one of the first two was. From dark, dark, lit the row runs through all seven patterns that are not wholly dark. Take any rule that turns patterns into patterns, respects addition modulo $2$ and can be undone. For which of these rules does it not matter whether the rule or the tick comes first?
   - *Afterwards the reader can* count the invertible matrices that commute with a given one by counting vectors
   - *Afterwards the reader can* find the size of the conjugacy class of a $2\times2$ matrix by looking at the lines that it keeps
   - *Afterwards the reader can* show that a matrix which runs through all non-zero vectors commutes only with its powers and with zero
   - *Needs* [When are two matrices of size two the same up to a change of basis?](#gl): A vector that leaves its line gives a basis.
   - *Needs* [How much of a matrix can be read off from lines?](#gl): A matrix that keeps three lines of the plane is scalar.
   - *Needs* [How many conjugates has a subgroup or an element?](#orbit-counting): The size of a class is the index of the centraliser.
   - *Needs* [What is left of a group if we keep only how it moves itself?](#fibres): A group that moves things in exactly one way has as many elements as there are things.
   - *Helped by* [When does one vector carry the whole operator?](linear.md#annihilate): There one learns which matrices commute, namely the polynomials in the matrix. Here one counts the invertible ones.
   - *Helped by* [Is there a field with $8$ elements, and is there only one?](fields.md#finite-fields): For every power of a prime there is a field with so many elements.
   - *Leads to* [When may a design exist?](combinatorics.md#designs): The powers of a matrix that runs through all non-zero vectors also move all lines round in one circle. For $n=3$ the lines in one plane then give a difference set. Singer's theorem on difference sets, proved there, carries this over.
   - *Leads to* [What does a recurrence know about its solutions?](combinatorics.md#series-memory): The lamps obey the recurrence $x_{m+3}=x_{m+1}+x_m$ modulo $2$. A sequence is known from three neighbouring terms, as a commuting matrix is known from one vector.
   - *Leads to* [How likely is it that two elements commute?](#orbit-counting): How likely is it that two invertible $2\times2$ matrices over a field with $q$ elements commute? The number of classes on the page before gives the answer, $\frac1{q(q-1)}$.
   - *For the writer:* The page is about counting. Prove in three lines that one vector decides, and spend the time on the vectors that can be reached. Keep the lamps through the page. A rule that can be exchanged with the tick is known from what it does to one pattern, because every other pattern is some number of ticks away. So there are seven invertible ones and they are the ticks themselves. Then drop the assumption that every vector is reached and see what remains. The wrong turn is that only powers of a matrix commute with it. Here that is true, but the diagonal matrix with the entries $1$ and $2$ over the field with five elements has four powers, and all sixteen invertible diagonal matrices commute with it. Then complete the table of the page before, with $r=0,1,2$. The case $r=0$ makes the commuting matrices, together with zero, a field. They commute with one another, because each is a polynomial in the matrix. Each except zero can be undone, because the matrix keeps the kernel of a commuting matrix, so this is $0$ or everything. In one remark say that the field with $q^2$ elements is seen here inside the matrices, that its non-zero elements are the powers of one of them, and that a Singer cycle is the same in dimension $n$. This is quoted and not proved here. The example of order seven has the transposed matrix, so its vectors come in another order than the lamps. Picture: the seven patterns on a circle with an arrow for each tick. The lamps are worked out on the page, and the last part of x.grp.invertible.lamps is the proof from memory. Close with x.grp.invertible.round-shift, where the number changes with the field.

<a id="flags"></a>

### How do flags organise all invertible matrices?

1. **What stabilises a flag?** 9 atoms.
   - *Needs, traced:* [What does a determinant say where one cannot divide?](linear.md#determinant)
2. **How many double cosets do the triangular matrices have?** 9 atoms.
   - *Needs, traced:* [What does a determinant say where one cannot divide?](linear.md#determinant) · [What stabilises a flag?](#flags)
3. **Which axioms does this pattern satisfy?** 1 atoms.
   - *Needs, traced:* [Which few permutations give all of them?](#cycles) · [How many double cosets do the triangular matrices have?](#flags)
   - *Missing, definition:* A building as a set of chambers with a distance in a Coxeter group. The question of the atlas "of which geometry is it the shadow" cannot be stated without it.
   - *Missing, statement:* A group with a BN-pair acts strongly transitively on a building, and a strongly transitive action on a thick building gives a BN-pair. The answer.

<a id="rotations"></a>

### Which groups can turn a sphere or a pattern into itself?

Few, because turns are held together by the points that they fix. Take one point from each orbit of such points, and add up $1-\frac1m$ for the orders $m$ of their stabilisers. For a finite group of $N$ rotations of the sphere the sum is $2-\frac2N$, and for a pattern in the plane without mirrors and glides, but with turns, it is exactly $2$. The first equation leaves two families and three single lists of orders, and each list belongs to one group up to a rotation of space. The second leaves four lists. Maps that reverse the orientation at most double such a group. The sum is found on the sphere and again in the plane, and the pages between supply the lattice.

*What belongs here.* A reading belongs if it asks what turns can live together, on a sphere, on a lattice or in a pattern. Single maps that keep distances, finite figures in the plane and the regular solids belong to the inquiry on distances. Single groups of solids belong to the larger specimens. Extensions of a lattice for their own sake belong to cocycles.

1. **Which finite groups turn a sphere?** 4 atoms.
   - *Answer:* The rotations about one axis, those of a prism, and those of the tetrahedron, the cube and the icosahedron. Each rotation other than the identity fixes two opposite points. If one counts the pairs of a rotation and a fixed point in two ways, an equation in whole numbers is left, and it has only these solutions.
   - *Opening:* Hold a cube inside a sphere. Mark each point of the sphere that some rotation of the cube, other than the identity, leaves in its place. There are six over the middles of faces, eight over the corners and twelve over the middles of edges, in all $26$. The cube has $24$ rotations, two fewer. Is that an accident? Try a brick, and a pyramid over a square.
   - *Afterwards the reader can* find the orbits of the fixed points of a finite group of rotations, and the stabilisers
   - *Afterwards the reader can* derive the equation by a count, and solve it
   - *Afterwards the reader can* say which part of the classification the equation gives and which part it does not
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): The size of an orbit is the index of the stabiliser.
   - *Needs* [How do you count orbits when the stabilisers differ?](#orbit-counting): Counting pairs of a group element and a point that it fixes.
   - *Needs* [What does an orthogonal map look like?](linear.md#spectral): Each rotation of space other than the identity has one axis.
   - *Helped by* [Which regular solids are there, and why no others?](geometry.md#plane-motions): The solids whose rotations appear, and a first look at this count.
   - *Leads to* [Why does a rotation of space have two quaternions?](#rotations): How does one calculate with rotations of space at all?
   - *Leads to* [Which triangles tile which surface?](geometry.md#hyperbolic): The triples $(2,2,m)$, $(2,3,3)$, $(2,3,4)$, $(2,3,5)$ are also those for which a triangle with the angles $\frac\pi p,\frac\pi q,\frac\pi r$ exists on the sphere. The theorem on such triangles gives the same list, because the condition on the angles says that their sum is more than $\pi$.
   - *Leads to* [What does one lose by watching only the axes of a cube?](#larger-specimens): What the $24$ rotations of the cube permute.
   - *For the writer:* The whole page is one count done twice. Let the reader do it for the cube first, where $23$ rotations with two points each make $46=6\cdot3+8\cdot2+12\cdot1$. The wrong turn is that the order tells the group. Three groups of rotations have $24$ elements, one about an axis, one of a prism over a regular polygon with twelve corners, and the one of the cube. The equation gives numbers and not the group. That these decide the group up to a rotation of space is quoted from the theorem on finite subgroups, and the page says so. The written reading on the regular solids already counts for the cube, so go quickly there and spend the time on solving the equation. Show only the row of the cube from the table of poles, since the closing problem asks for another row. A pyramid over a square has two points and four rotations, so the guess "two more" needs the number of orbits. Picture: the sphere with the $26$ points in three colours. Close with x.grp.centres.fourteen-poles.
2. **Why does a rotation of space have two quaternions?** 4 atoms.
   - *Answer:* Conjugation with $\cos t+\sin t\,u$ turns space about the axis $u$ by $2t$. So $q$ and $-q$ give the same rotation, and products of quaternions give products of rotations. One cannot choose one of the two signs for each rotation so that products still fit.
   - *Opening:* Turn a book by a half about the upright axis, and then by a half about the axis that points towards you. The result is a half turn about the third axis, and in the other order it is the same half turn. The quaternions $i$, $j$, $k$ behave almost like these three half turns. But $ij=k$ and $ji=-k$. Where does the sign come from?
   - *Afterwards the reader can* find the axis and the angle of a product of two rotations with quaternions
   - *Afterwards the reader can* find the quaternions of a given rotation
   - *Afterwards the reader can* prove that the unit quaternions are not a direct product of the rotations and a group of order two
   - *Needs* [What does dividing out the kernel leave?](#homs): The rotations are the quotient of the unit quaternions by $1$ and $-1$.
   - *Needs* [Is there a figure whose motions form the quaternion group?](#small-specimens): The rules for $i$, $j$, $k$.
   - *Needs* [What does an orthogonal map look like?](linear.md#spectral): Each rotation of space has an axis.
   - *Helped by* [How does one show that a normal subgroup has no complement?](#complements): How one shows that a normal subgroup has no complement.
   - *Leads to* [What do quaternions know about rotation?](physics.md#spin): In physics a particle can feel the difference between the two signs.
   - *Leads to* [Why do loops form a group?](topology.md#loops-first): After one full turn the quaternion has gone from $1$ to $-1$, and after two it is back. That no continuous choice of a sign exists is a theorem on paths of rotations.
   - *Leads to* [Which rotations can a lattice have?](#rotations): From a sphere to a lattice.
   - *For the writer:* The page explains one fact, that the angle is doubled, and the sign in the opening follows from it. A half turn belongs to a quarter of the circle, and two quarters make $-1$. Here $u$ is a quaternion $xi+yj+zk$ of length $1$, read as a point of the sphere. Recall in the margin how two such quaternions are multiplied, that lengths multiply, and what the inverse is. Show the proof that conjugation with $\cos t+\sin t\,u$ turns by $2t$ with $u=i$ first. The wrong turn is that $-1$ is only an extra sign, so that the group would be the rotations times a group of two elements. It breaks because the quaternions contain a single element of order two, while there are many half turns. The written reading on orthogonal maps already finds the axis of two quarter turns with matrices. Do the same product once with quaternions, in one line. Say that the list of finite groups of quaternions follows from the page before, and give only its shape, twice as many elements for each group, and the cyclic groups of odd order besides. Picture: a circle of quaternions wound twice round a circle of rotations. Close with x.grp.centres.two-diagonals.
3. **Which rotations can a lattice have?** 3 atoms.
   - *Answer:* In the plane and in space only those of order $1$, $2$, $3$, $4$ and $6$. In a basis of the lattice the rotation is a matrix of integers, so its trace is an integer. The trace of a rotation of the plane by $t$ is $2\cos t$, and that is an integer for few angles. In dimension four a map of order five becomes possible. It turns two planes at once, by different angles.
   - *Opening:* Try to draw a pattern of points with two properties. It falls on itself whenever one of its points is pushed, without turning, to another. And a fifth of a full turn about one of the points carries it to itself. Take a shortest arrow from this point to another, and turn it four times by a fifth. Add two of the five arrows that are not neighbours. How long is the sum?
   - *Afterwards the reader can* write a symmetry of a lattice as a matrix of integers
   - *Afterwards the reader can* prove in two ways that a lattice in the plane has no fivefold symmetry
   - *Afterwards the reader can* say which step of each proof stops working in dimension four
   - *Needs* [What does a matrix know about a map?](linear.md#basis): The matrix of a map in a basis, and what a change of basis does to it.
   - *Needs* [Which groups can a figure in the plane have?](geometry.md#plane-motions): Rotations of the plane and shifts.
   - *Needs* [What does an orthogonal map look like?](linear.md#spectral): A rotation of space has an axis, so its trace is $1+2\cos t$.
   - *Helped by* [How many invertible matrices are there?](#gl): The number of invertible matrices over a finite field is used in the closing problem.
   - *Leads to* [Must a pattern with two centres repeat?](#rotations): Here the shifts were given. Must a pattern have any?
   - *Leads to* [What is a good basis of a lattice?](geometry.md#lattice-points): A shortest vector and a next one make a basis from which one can read the lattice.
   - *Leads to* [Does some congruence see every subgroup of finite index?](#integer-matrices): A finite group of integer matrices is still seen without loss modulo $3$. The theorem says it for every odd prime.
   - *For the writer:* Two proofs and what each of them sees, that is the page. The shortest arrow can be drawn, and it needs that a lattice has no arbitrarily short arrows. The trace needs only integer entries, and so it also speaks about higher dimensions. In the opening the reader finds a shorter arrow from two of the five, and then a shorter one again. The wrong turn is "five is impossible for every lattice". It breaks at the size of the trace. In dimension two it is at most $2$ in absolute value and equals $2\cos t$, but in dimension four it is $2\cos s+2\cos t$, and the sum can be an integer although neither term is one. The proof with arrows fails there too. The five arrows no longer lie in one plane, so the sum of two need not be shorter. Do not show the example in dimension four, since the closing problem asks for it. The theorem modulo $3$ is stated for the problem. Picture: five arrows from one point, and the shorter sum of two of them. Close with x.grp.centres.order-five.
4. **Must a pattern with two centres repeat?** 2 atoms.
   - *Answer:* Two turns about different centres always make a shift. Undo the second, undo the first, do the second, do the first. The turning cancels and the moving does not. If one of the turns is not a half turn, it carries this shift to a second one in another direction. Suppose in addition that for each distance only finitely many motions of the group move a given point by at most this distance. Then the pattern repeats in two directions like a wallpaper.
   - *Opening:* Mark two points on a table and lay a sheet of paper over them. Turn the sheet back by a third about the second mark, and back by a third about the first. Then turn it forward by a third about the second, and forward by a third about the first. The marks never move. The sheet is straight again. Is it where it was?
   - *Afterwards the reader can* calculate the shift that two turns about different centres produce
   - *Afterwards the reader can* decide whether a group of motions is a crystallographic group, from the definition
   - *Afterwards the reader can* say what two half turns make, and why they do not fill the plane
   - *Needs* [Which rotations can a lattice have?](#rotations): The orders that a lattice allows.
   - *Needs* [Which groups can a figure in the plane have?](geometry.md#plane-motions): The kinds of motions of the plane, and that shifts form a normal subgroup.
   - *Needs* [Which subgroups are kernels?](#homs): The linear part is a homomorphism, and the shifts are its kernel.
   - *Helped by* [Does the order of the factors matter, and how much?](#solvable): Commutators in general.
   - *Leads to* [How many kinds of centres can a pattern have?](#rotations): Such a pattern has many centres. How many kinds?
   - *Leads to* [What is a good basis of a lattice?](geometry.md#lattice-points): The shifts of a pattern form a lattice, by the theorem of Bieberbach, which holds in every dimension.
   - *Leads to* [Does the order of the factors matter, and how much?](#solvable): Rotations about one point commute, so every commutator of motions that keep the orientation is a shift. So two steps lead from such a group to the identity. A group is solvable if finitely many steps do.
   - *For the writer:* One calculation carries the page, $v=(1-A)(1-B)(p-q)$. Here the motion on the right is done first, so $ghg^{-1}h^{-1}$ means the order of the opening. The shift vanishes only if the centres agree. The written reading on figures in the plane computes one such case for a brooch, so recall it in a line. It stops at one shift. Here the turn makes a second one, and the pattern fills the plane. The wrong turn is "few motions near each point, therefore it repeats". A single glide repeated for ever, or a screw in space with an angle that never closes, has no shifts in enough directions, or none at all. The screw stands in the theorem of Bieberbach as its warning. State that theorem for all dimensions and prove only the theorem of this page. In the plane two independent shifts and discreteness give a lattice directly, by a shortest shift and a next one. Two half turns give shifts in one direction only, as on a ribbon. Say where the proof uses that one turn is no half turn. Picture: four copies of a flag on the sheet, one after each of the four moves. Close with x.grp.centres.two-quarters.
5. **How many kinds of centres can a pattern have?** 1 atoms.
   - *Answer:* Two centres are of one kind if a motion of the pattern carries one to the other. A pattern without mirrors and glides that has centres has three or four kinds. If $m_1,\dots,m_k$ are the orders of one centre of each kind, then the numbers $1-\frac1{m_i}$ add up to $2$. So the orders are $2,2,2,2$ or $3,3,3$ or $4,4,2$ or $6,3,2$. This finds the orders $2$, $3$, $4$ and $6$ a second time.
   - *Opening:* Take endless squared paper, and move it only by shifts and turns. Mark all points about which it can be turned into itself. The crossings allow quarter turns, and so do the middles of the squares, but no motion carries a crossing to a middle. The middles of the sides allow only half turns. These are three kinds. For a kind of order $m$ write down $1-\frac1m$. The sum is $\frac34+\frac34+\frac12=2$. Try the same with a honeycomb.
   - *Afterwards the reader can* find all kinds of centres of a given pattern and their orders
   - *Afterwards the reader can* count the fixed points of a turn up to the shifts with a determinant
   - *Afterwards the reader can* prove the equation, and explain why the sphere has $2-\frac2N$ where the plane has $2$
   - *Needs* [Which finite groups turn a sphere?](#rotations): The same count on the sphere.
   - *Needs* [Must a pattern with two centres repeat?](#rotations): The shifts of a pattern form a lattice, and what is left after them is a finite group.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): A determinant measures how a map changes areas.
   - *Helped by* [How do you count orbits when the stabilisers differ?](#orbit-counting): The count of pairs again.
   - *Helped by* [Why do all the cosets of a subgroup have the same size?](#fibres): The index of a subgroup.
   - *Leads to* [How many patterns can fill the plane?](#rotations): What do mirrors and glides add?
   - *Leads to* [Which triangles tile which surface?](geometry.md#hyperbolic): For three kinds of centres the equation says that a triangle with the angles $\frac\pi{m_1},\frac\pi{m_2},\frac\pi{m_3}$ has the sum of its angles equal to $\pi$. More than $\pi$ belongs to the sphere and less to the hyperbolic plane. The theorem on such triangles carries this over.
   - *Leads to* [How many necklaces, bracelets and coloured cubes are there?](#orbit-counting): There too one counts what each motion leaves in its place, and gets the number of orbits.
   - *For the writer:* The page repeats the count on the sphere and asks what changes. On the sphere each turn has two fixed points. In the plane each turn has one, but up to shifts there are more of its kind. A half turn has $4$, a third $3$, a quarter $2$ and a sixth $1$, and the general number is $\det(1-A)$. The wrong turn is to count one centre for each turn, as the first line of the proof seems to say. It breaks because the turns with one linear part are infinitely many, and their centres fall into several classes. Do squared paper in full. There $2+4+2=8=2\cdot4$. Then prove that the numbers always add up to $2n$, where $n$ is the number of different linear parts, because the rotations of a finite group have the sum $0$. On the sphere the pairs are $2(N-1)$ and here $2n$, and this is the whole difference between $2-\frac2N$ and $2$. The step that a determinant is an index is shown with a picture of a slanted cell and quoted for the general case. Do not do the pattern with thirds of a turn on the page, since the closing problem asks for it. Picture: one cell of the squared paper with its centres in three colours. Close with x.grp.centres.two-thirds.
6. **How many patterns can fill the plane?** **Exists:** `dev.grp.crystal.seventeen.footprints`. 6 atoms.
   - *Answer:* Seventeen, if patterns with isomorphic groups count as one. Without mirrors and glides there are five groups. If nothing is left beside the shifts but one reflection, there are three. With turns and reflections there are nine: put the origin into a centre of the largest order, and a motion that turns the plane over can send it to at most four places, up to shifts.
   - *Opening:* Footprints in the snow go left, right, left, right. Beside this row lie many others, each a copy of the first pushed straight sideways. Each step carries the left foot to the right one by a reflection followed by a shift along the row. Still there is no line in which the picture is its own mirror image. How can a pattern use a reflection and have no mirror? And how many ways are there to combine shifts, turns, mirrors and glides?
   - *Afterwards the reader can* find the shifts, the turns, the mirrors and the glides of a pattern
   - *Afterwards the reader can* tell the three groups with one reflection apart by their glides and mirrors
   - *Afterwards the reader can* find out where a motion can send a centre, and count the cases
   - *Afterwards the reader can* name the kind of a pattern from its centres and mirrors
   - *Needs* [How many kinds of centres can a pattern have?](#rotations): The patterns that do not turn the plane over.
   - *Needs* [What makes a section a homomorphism?](#complements): When a quotient of a group sits inside the group.
   - *Needs* [What does the twist of a semidirect product do?](#complements): The five groups are semidirect products of the shifts with a cyclic group.
   - *Needs* [Must a pattern with two centres repeat?](#rotations): Crystallographic groups, their shifts and their linear parts.
   - *Needs* [Which groups can a figure in the plane have?](geometry.md#plane-motions): Glides.
   - *Leads to* [Which groups have a given cyclic quotient and a given abelian kernel?](#cocycle): Which groups have the shifts as a normal subgroup and a reflection as the quotient? The theorem on cyclic quotients answers with the shifts that the reflection fixes, divided by those of the form $a+\sigma a$. This group has two elements if the shifts have a basis along and across the mirror, which gives pm and pg. It has one element if the reflection exchanges two basis shifts, which gives cm.
   - *Leads to* [What does a section fail by?](#cocycle): The footprints show that a quotient need not sit inside the group.
   - *For the writer:* All seventeen kinds are proved. The wrong turn is that every pattern group contains its point group, as it is true for turns. The footprints refute it. The square of each element that turns the plane over is a shift along the row by twice an odd number of steps, so never the identity. The reflection acts on the shifts in one of two ways, and in the first it can be lifted with order two or not. With turns and reflections one idea carries every case: the image of a full centre is a full centre. The case of thirds is an exercise, that of halves a table. Close with x.grp.centres.hidden-glides and x.grp.crystal.thirteen.

<a id="reflections"></a>

### What does a group generated by mirrors remember of its mirrors?

Everything, if one also keeps the few mirrors that generate it. The mirrors of a finite group cut space into rooms, and the group moves the rooms to one another in exactly one way. The walls of one room generate the group. The least number of these generators needed for an element is the number of mirrors between a room and its image. The orders of the products of two generators are a complete set of relations, and these orders may be prescribed freely. If the group alone is kept, the mirrors can be lost. Two mirrors in the plane that meet at $30^\circ$ generate a group of twelve elements with six mirrors. The mirrors of a prism over an equilateral triangle generate the same group, with four mirrors.

*What belongs here.* A reading belongs if it learns something about a group from the places of its mirrors, or about the mirrors from the group. Which diagrams of mirrors exist belongs to the classification of Lie algebras. How many mirrors one orthogonal map needs belongs to the symmetries of a form. Braids belong to their own inquiry, and so do the triangles that tile the hyperbolic plane.

1. **What does one room between the mirrors know of all the others?** 2 atoms.
   - *Answer:* Everything. The mirrors of a finite group cut space into rooms. For any two rooms exactly one element of the group carries the first to the second. So there are as many rooms as elements, and the reflections in the walls of one room generate the whole group.
   - *Opening:* Two mirrors stand upright and meet at an angle of $60^\circ$, with a candle between them. Reflect the candle in both mirrors, reflect the images again, and go on. There are six candles in the end. Now open the mirrors to $72^\circ$. Five such angles fill the whole turn. Are there five candles?
   - *Afterwards the reader can* find all images of a point under two mirrors, and say for which angles there are finitely many
   - *Afterwards the reader can* find the walls of a room and show that they generate the group
   - *Afterwards the reader can* count a group by counting rooms
   - *Needs* [Which maps keep distances?](geometry.md#plane-motions): The reflection in a hyperplane, and the product of two reflections of the plane in lines that meet.
   - *Needs* [What is left of a group if we keep only how it moves itself?](#fibres): A group that carries things to one another in exactly one way has as many elements as there are things.
   - *Helped by* [Which groups can a figure in the plane have?](geometry.md#plane-motions): The finite groups of motions of the plane.
   - *Leads to* [How are the shortest words found?](#reflections): The elements of the group are the rooms, and the generators are the walls of one room. How many walls must one pass to come from one room to another?
   - *Leads to* [What does one lose by watching only the axes of a cube?](#larger-specimens): The nine mirrors of the cube cut space into $48$ rooms, one for each symmetry of the cube. The $24$ rotations are the elements that are products of an even number of reflections.
   - *Leads to* [How many necklaces, bracelets and coloured cubes are there?](#orbit-counting): A room with its walls contains exactly one point of each orbit. In general, counting orbits needs an average. Here one can point to them.
   - *For the writer:* Open with the two mirrors and let the reader draw. At $72^\circ$ the guess of five candles fails. The product of the two reflections is a turn by $144^\circ$, which has order five, so the group has ten elements and five mirrors, and neighbouring mirrors are $36^\circ$ apart. The two given mirrors are not the walls of one room. There are ten candles, and only five if the candle stands on the mirror in the middle. At $37^\circ$ there are $360$ candles, unless the candle stands on a mirror, and for some angles the images never end. Then give the words. A root is one of the two unit vectors at right angles to a mirror. A vector $v$ that lies on no mirror chooses the positive roots, and the simple ones among them belong to the walls of the room of $v$. Prove the theorem on simple roots in full, or at least its first two parts and why the walls generate. The library states the theorem on rooms for root systems. For every finite group of mirrors it is short. Let $x$ lie on no mirror, and among the images $wx$ take one with the largest inner product with $v$. For a simple root $\alpha$ we have $(s_\alpha wx,v)=(wx,v)-2(wx,\alpha)(\alpha,v)$, and this is not larger, so $(wx,\alpha)>0$, since $wx$ is on no mirror. So $wx$ is in the room of $v$. For the other half, an element that carries the room of $v$ to itself sends all positive roots to positive ones. That only the identity does this is proved by leaving out two factors, as in the second step for root systems. The page does it once and calls it folding, because the next page uses it again. Return to permutations. The mirrors are the places where two coordinates are equal, a room is an order of the coordinates, and there are $n!$ rooms. Picture: the wedge of $36^\circ$ with its ten copies, light and dark in turn. Close with x.grp.reflections.stabiliser.
2. **How are the shortest words found?** 1 atoms.
   - *Answer:* By never taking a wall twice. Each word in the generators is a walk from room to room. The least number of letters for an element is the number of mirrors that separate the first room from its image. As long as one has not arrived, some step crosses a mirror that must be crossed anyway, and any such step is a good one. In a word that is too long two letters can be left out.
   - *Opening:* Ten volumes stand on a shelf in the reverse order, and only neighbours may be exchanged. What is the least number of exchanges? Suppose you plan nothing and only make sure that each exchange puts two volumes into the right order. Can this take longer?
   - *Afterwards the reader can* find the length of an element by counting mirrors or inversions
   - *Afterwards the reader can* find a shortest word one letter at a time, without planning
   - *Afterwards the reader can* shorten a word that is too long by leaving out two of its letters
   - *Needs* [What does one room between the mirrors know of all the others?](#reflections): Rooms, positive and simple roots, and that only the identity keeps a room.
   - *Needs* [Which few permutations give all of them?](#cycles): The exchanges of neighbours generate all permutations.
   - *Needs* [What is the sign of a permutation?](#cycles): Inversions, and the sign as the parity of their number.
   - *Leads to* [When do two words give the same element?](#reflections): There are many shortest words for one element. What do they have in common?
   - *Leads to* [How many double cosets do the triangular matrices have?](#flags): The lengths count matrices. Over a field with $q$ elements the invertible matrices fall into one double coset of the upper triangular ones for each permutation $w$, and the one for $w$ is $q^{\ell(w)}$ times as large as the group of invertible upper triangular matrices.
   - *Leads to* [Does it matter in which order one cancels?](#free): In a free group a word can be shortened only where a letter stands next to its inverse. With mirrors the two letters that can be left out may stand far apart.
   - *For the writer:* Solve the shelf first. There are $45$ pairs, each must be exchanged once, and an exchange of neighbours changes only one pair. If the order is not yet right, some two neighbours stand wrongly. So every careless road has $45$ steps. The general theorem repeats this sentence by sentence. A pair becomes a positive root, a wrong pair becomes a positive root that turns negative, and "an exchange changes one pair" becomes the second part of the theorem on simple roots. Then draw the walk. The word $s_1s_2\cdots s_k$ visits the rooms $C$, $s_1C$, $s_1s_2C$ and so on. Neighbours in this list share a wall. The letter gives the kind of wall, and the place of the wall depends on the letters before it. This is the usual point of confusion, so let the reader follow one word of three letters in the plane. Deletion is folding. If the walk passes the mirror $H$ twice, reflect the part between the two passages in $H$. The part keeps its letters, and the two letters at $H$ disappear. Show this in the picture and then read the proof in the atom, which says the same with roots. The wrong turn is to expect that a word without two equal neighbouring letters is shortest. The word $s_1s_2s_1s_2$ for three volumes has four letters, and its value $s_2s_1$ needs two. Picture: the hexagon of the six rooms for three volumes, with a walk and its folded form. Close with x.grp.reflections.alternating-sum.
3. **When do two words give the same element?** 2 atoms.
   - *Answer:* Two shortest words for the same element differ only by moves $sts\cdots=tst\cdots$, each side with as many letters as the order of $st$. Any other word can be brought to a shortest one by these moves and by cancelling equal neighbours, so it never has to become longer on the way. It follows that the orders of the products of two generators are relations from which all others follow.
   - *Opening:* Four volumes are reversed by six exchanges of neighbours. One person exchanges at the places $1,2,1,3,2,1$ and another at the places $3,2,3,1,2,3$. Allowed are only two changes to such a list. Neighbours $1$ and $3$ may change places, and $1,2,1$ may be replaced by $2,1,2$, or $2,3,2$ by $3,2,3$, and back. Can the first list be turned into the second?
   - *Afterwards the reader can* turn one shortest word into another by moves on two letters
   - *Afterwards the reader can* decide whether two words give the same element, without ever writing a longer word
   - *Afterwards the reader can* write down a presentation of a finite group of mirrors from the angles between the walls of a room
   - *Needs* [How are the shortest words found?](#reflections): Length, deletion and exchange.
   - *Leads to* [May one choose the orders freely?](#reflections): The orders of the products describe the group. Which orders are possible?
   - *Leads to* [What is the largest group that obeys given relations?](#presentations): The second theorem says that a finite group of mirrors is the largest group generated by elements that obey the relations $s^2=e$ and $(st)^{m(s,t)}=e$. Every other such group is a quotient of it.
   - *Leads to* [What are the relations between crossings?](#braids): Keep the moves and give up the cancellation of $s$ with $s$. From the exchanges of neighbours one gets the braids. By the first theorem each permutation still has one well defined braid, which any of its shortest words gives.
   - *Leads to* [Can innocent relations force everything to be $e$?](#presentations): For relations of other kinds a trivial word may have to become very long before it becomes short. With mirrors this never happens.
   - *For the writer:* The lists in the opening can be connected in six changes. One way is $121321$, $212321$, $213231$, $231231$, $231213$, $232123$, $323123$. Let the reader try, and do not say at first that it is always possible. There are $16$ shortest words for this element, and all are connected. The proof of the first theorem is the page. Two words begin with $s$ and with $t$. Then the element begins with the longest word in $s$ and $t$, in both forms. So there are two words between the given ones, and induction does the rest. Prove it first for permutations and $s_1,s_2$, where the longest word has three letters. The wrong turn is that moves alone are enough for every two words with the same value. The words $ss$ and $tt$ have the same value and no move applies. What fails is that they are not shortest, and the proof uses this when it takes a letter away. Then the second theorem follows in a few lines, and one learns an algorithm. Say once what is special. For groups given by relations in general there is no procedure that decides whether a word is trivial. Link that and do not prove it. Picture: the $24$ orders of four volumes as the corners of a solid with eight hexagons and six squares. A shortest word is a shortest walk along the edges from one corner to the opposite one, and a move pushes the walk over one face. Close by asking for a presentation of the symmetries of the cube from the angles $90^\circ$, $60^\circ$ and $45^\circ$ between the walls of a room.
4. **May one choose the orders freely?** 1 atoms.
   - *Answer:* Yes. Take any finite number of letters whose squares are trivial, and for each pair a whole number that is at least two, or no condition. In the largest group with these relations every product of two letters has exactly the prescribed order. The group is a group of real matrices. Its generators are reflections for a form that need not be positive, and this is why there may be infinitely many elements.
   - *Opening:* We want three mirrors, such that the products of two of them have the orders $2$, $3$ and $7$. The angles between them would be $90^\circ$, $60^\circ$ and a seventh of $180^\circ$. In the plane three mirrors bound a triangle, and its angles add up to $180^\circ$. On a sphere the sum is larger. Here it is less than $176^\circ$. Is there still a group with these orders?
   - *Afterwards the reader can* write down the matrices that belong to a table of orders
   - *Afterwards the reader can* tell from the coefficients of a root whether a word becomes longer
   - *Afterwards the reader can* explain why prescribed orders cannot become smaller here, although this happens with other relations
   - *Needs* [When do two words give the same element?](#reflections): The relations of a finite group of mirrors.
   - *Needs* [How are the shortest words found?](#reflections): The sign of a root tells whether a letter makes a word longer.
   - *Leads to* [Which triangles tile which surface?](geometry.md#hyperbolic): The triangle with the orders $2,3,7$ exists in the hyperbolic plane, where the angles of a triangle add up to less than $180^\circ$. Its copies fill that plane.
   - *Leads to* [What is the largest group that obeys given relations?](#presentations): A group is defined by letters and relations, and it is not clear what survives in it. A homomorphism to matrices proves that something does.
   - *Leads to* [Which mirrors can meet if whole numbers must stay whole?](#reflections): Every order may be prescribed. What if the mirrors must also respect a pattern of whole numbers?
   - *For the writer:* The difficulty is that relations may force more than they say. If $x^2=e$ and $x^3=e$, then $x=e$. So the reader should doubt. The way out is to build matrices that obey the relations and to see the orders there. Do two letters first. Take a basis $\alpha_s,\alpha_t$ and demand $\beta(\alpha_s,\alpha_t)=-\cos\frac\pi m$, as for the walls of a room. The product is a turn by $\frac{2\pi}m$ in this plane, so its order is $m$ and not a proper divisor. With no condition the number is $-1$, and the product has infinite order. For more letters, use one basis vector for each letter. Each pair behaves as in its own plane, and this already answers the question of the opening. Then comes the second theorem, that nothing is lost. The matrices of a word are the identity only if the word is trivial in the group. State the rule of signs, that all coefficients of $w\alpha_s$ have one sign, and prove it from the step about two letters. In the atom these are the first four steps. The last steps, about the cone, are quoted for the reader who asks where the rooms are now. They lie in the dual space, and together with their walls they fill a cone and not always the whole space. The wrong turn is to look for the mirrors in ordinary space. For the orders $3,3,3$ there is a model in the plane, the three sides of an equilateral triangle, but the group is infinite. For $2,3,7$ there is none in the plane or on the sphere. The form is then not positive, and the page shows this with one vector for the orders $3,3,3$, where $\alpha_1+\alpha_2+\alpha_3$ is orthogonal to everything. Say that the orders $2,3,5$ belong to the mirrors of the icosahedron. Picture: three triangles with their neighbours, on the sphere, in the plane and in the hyperbolic plane. Close with the question for which two letters the group is finite, and what its order is.
5. **Which mirrors can meet if whole numbers must stay whole?** 3 atoms.
   - *Answer:* Only mirrors at $90^\circ$, $60^\circ$, $45^\circ$ or $30^\circ$. If each of two reflections changes the root of the other by a whole multiple of its own, the product of the two whole numbers is $4\cos^2\theta$. This is less than $4$, so it is $0$, $1$, $2$ or $3$. In the plane this leaves four systems of roots. In every dimension the table of these whole numbers for the walls of one room determines all roots, up to an isomorphism.
   - *Opening:* Choose two whole numbers $p,q\ge1$ and begin with the pair $(1,0)$. Replace $y$ by $px-y$, then $x$ by $qy-x$, then again $y$, and go on. For $p=q=1$ the pair $(1,0)$ is back after six steps. For $p=1$ and $q=2$ it takes eight. For which $p$ and $q$ does it ever come back?
   - *Afterwards the reader can* find the angle and the quotient of the lengths of two roots from two whole numbers
   - *Afterwards the reader can* construct the four systems in the plane from two roots
   - *Afterwards the reader can* compute all roots from the table of whole numbers for the simple ones
   - *Needs* [What does one room between the mirrors know of all the others?](#reflections): Roots, simple roots and rooms.
   - *Needs* [Which maps keep distances?](geometry.md#plane-motions): The product of two reflections is a rotation by twice the angle between the mirrors.
   - *Helped by* [Which rotations can a lattice have?](#rotations): The same four angles appear there, twice as large and for turns.
   - *Leads to* [Which diagrams are possible?](algebra.md#lie-classification): Put a dot for each wall and join two dots by as many lines as the product of their two whole numbers. In the plane this gives four pictures. Which pictures exist in higher dimension?
   - *Leads to* [Which rotations can a lattice have?](#rotations): A turn that keeps a lattice of the plane has a whole number as its trace. The product of our two reflections turns by $2\theta$, and its trace is $4\cos^2\theta-2$. So the two pages find their angles from the same fact.
   - *Leads to* [Which diagrams have a positive form?](algebra.md#gabriel): The same pictures with single lines answer a question about linear maps, in which no mirror appears.
   - *For the writer:* Let the reader play. With $pq=1,2,3$ the pair returns after $6$, $8$ and $12$ steps, and for $pq\ge4$ never. The two steps are reflections, written in the coordinates of a basis of two roots, and their product is a matrix with determinant $1$ and trace $pq-2$. For $pq\ge4$ the numbers grow again and again, and $(1,0)$ never returns. This is a small calculation that the page does itself, since the library has no atom for it. Then turn to the geometry. If a finite group contains both reflections, there is an inner product that both keep, and then $pq=4\cos^2\theta$. The two numbers depend on the lengths, and their product depends only on the angle. That is the whole proof of the table. Give the definition of a root system only now, as the set that the game leaves behind. The wrong turn is that all angles $\frac\pi m$ are possible, as on the first page. The five mirrors of a regular pentagon form a finite group, but no choice of lengths makes all the numbers whole. The step that fails is the one from an angle to an integer. Show the four systems in one picture with their rooms, $4$, $6$, $8$ and $12$. State the theorem on the table of whole numbers and prove only how the roots are found from it, by reflecting the simple roots until nothing new appears. Come back to the question of the inquiry. For $r\ge3$ the systems $B_r$ and $C_r$ have the same mirrors and different whole numbers, so the group does not remember the lengths. Close with the task to find all roots from the table with $p=1$ and $q=3$.
6. **What does the element that turns everything over do?** 3 atoms.
   - *Answer:* It carries a room to the opposite one, so it crosses every mirror once, and it is the only element of the greatest length. It is its own inverse. Followed by the map $x\mapsto-x$ it permutes the walls of the room. If this permutation is trivial, and only then, the map $x\mapsto-x$ is itself a product of the mirrors.
   - *Opening:* The map $x\mapsto-x$ sends each point of space to the opposite point. The cube has nine mirrors through its centre and the regular tetrahedron has six. Can $x\mapsto-x$ be made by reflecting in mirrors of the cube, one after another? And in mirrors of the tetrahedron?
   - *Afterwards the reader can* find the longest element and its length
   - *Afterwards the reader can* decide whether $x\mapsto-x$ is a product of the given mirrors
   - *Afterwards the reader can* count the mirrors from the order of the product of the walls
   - *Needs* [How are the shortest words found?](#reflections): The length is the number of positive roots that become negative.
   - *Needs* [What does one room between the mirrors know of all the others?](#reflections): Exactly one element carries one room to another.
   - *Needs* [Which mirrors can meet if whole numbers must stay whole?](#reflections): Root systems, for the second half of the page.
   - *Leads to* [How many double cosets do the triangular matrices have?](#flags): Over a finite field most invertible matrices, if the field is large, belong to the double coset of the longest permutation. For them elimination needs no exchange of rows, once the order of the rows is reversed.
   - *Leads to* [How is a permutation cut into cycles?](#cycles): For permutations of $n$ things the product of all exchanges of neighbours is one cycle of length $n$, in whatever order the exchanges are multiplied.
   - *Leads to* [What does one lose by watching only the axes of a cube?](#larger-specimens): The symmetries of the cube are its rotations and their products with $x\mapsto-x$. For the tetrahedron there is no such description, because $x\mapsto-x$ is missing.
   - *For the writer:* Try the solids first. The cube is easy, since three mirrors at right angles are enough. For the tetrahedron the map $x\mapsto-x$ does not even keep the solid, because it sends a corner to the middle of the opposite face, up to a factor. So the answer is no. The wrong turn is that the element which crosses all mirrors must be $x\mapsto-x$. It has to carry the room $C$ to $-C$, and $x\mapsto-x$ does this too. But for the tetrahedron the two differ by a symmetry of the room that is no element of the group. For four volumes on a shelf this is the reversal, and it exchanges the first and the last of the three walls. So the difference between the two maps is a symmetry of the picture of dots. The first theorem is short, and the reader can find it. The longest element of the previous shelf is the reversed order, with one crossing for each pair. The formula $\ell(w_0w)=\ell(w_0)-\ell(w)$ says that the walk to the opposite room can begin with any shortest walk. In the second half multiply the reflections in the walls of a room once each, in any order. For the cube the product has order $6$, and there are $3\cdot6=18$ roots, two for each of the nine mirrors. For the tetrahedron the order is $4$, and there are $3\cdot4=12$ roots for six mirrors. State the theorem on the number of roots and explain only the idea of its proof, a plane on which the product is a turn. Say that it is linked and not proved on the page. Picture: the sphere cut by the nine mirrors of the cube into $48$ triangles, with a room and its opposite, and the same for the six mirrors of the tetrahedron. Close with x.grp.root-systems.signed.

<a id="integer-matrices"></a>

### What does a group of integer matrices inherit from the real matrices around it?

1. **What are the integer matrices of determinant one made of?** 5 atoms.
   - *Needs, traced:* [Which subgroups are kernels?](#homs) · [How do the cosets form a group?](#quotient-group) · [What does a product over a common subgroup look like?](#trees)
2. **When do two matrices play ping-pong?** *(tangent)* 5 atoms.
   - *Needs, traced:* [Does it matter in which order one cancels?](#free) · [What may one choose freely?](#free) · [Which subgroups are kernels?](#homs)
3. **Does some congruence see every subgroup of finite index?** 0 atoms.
   - *Missing, statement:* Congruence subgroups: reduction $\mathrm{SL}_n(\mathbb{Z}) \to \mathrm{SL}_n(\mathbb{Z}/m)$ is onto. Needed for every statement about finite quotients of integer matrices.
   - *Missing, statement:* The congruence subgroup property fails for $\mathrm{SL}_2(\mathbb{Z})$ (a subgroup of finite index that is not a congruence subgroup). The surprise on which the inquiry turns; holds from free quotients already in the library.

## Simple groups

How one shows that nothing is hidden, and which small orders allow it.

<a id="simplicity"></a>

### How does one show that no normal subgroup is hidden?

1. **What does an action with a good stabiliser prove?** 8 atoms.
   - *Needs, traced:* [How large is a product of two subgroups?](#fibres) · [How much of a matrix can be read off from lines?](#gl) · [What can be done with slides alone?](#gl) · [What does the diamond of subgroups say?](#homs) · [Which subgroups does a quotient have?](#homs) · [What does two-fold transitivity force?](#multiply) · [What does a normal subgroup do in a primitive group?](#primitive) · [Does the order of the factors matter, and how much?](#solvable)
2. **Which matrix groups are simple?** 6 atoms.
   - *Needs, traced:* [What does a determinant say where one cannot divide?](linear.md#determinant) · [How much of a matrix can be read off from lines?](#gl) · [How many invertible matrices are there?](#gl) · [What can be done with slides alone?](#gl) · [Can one choose one of two matrices for each turn of the cube?](#larger-specimens)
3. **When are two simple groups the same?** 13 atoms.
   - *Needs, traced:* [What does equal dimension buy?](linear.md#dimension) · [What can be done with slides alone?](#gl) · [Which groups are sharply transitive on triples?](#multiply) · [What does an action with a good stabiliser prove?](#simplicity) · [Which matrix groups are simple?](#simplicity)
   - *Missing, proof:* $\mathrm{GL}_4(\mathbb{F}_2) \cong A_8$. `grp.linear.exceptional-isomorphisms` lists it and leaves this row unproved.
4. **Which simple groups are not in any family?** 4 atoms.
   - *Needs, traced:* [When does a normal complement at a prime exist?](#fusion) · [What does two-fold transitivity force?](#multiply) · [What does the normaliser of a Sylow subgroup contain?](#sylow)

<a id="small-groups"></a>

### How many groups have a given number of elements?

It depends on the prime factors, and hardly at all on the size. For the orders $pq$ and $p^2q$, with different primes $p$ and $q$, a normal Sylow subgroup is found by counting. A Sylow subgroup for the other prime is a complement, and one lists the actions of the complement up to renaming. A normal subgroup need not have a complement in general, as the subgroup of order two in $C_4$ shows. So this recipe does not reach the powers of a prime, and they resist.

*What belongs here.* A reading belongs if it lists all groups of certain orders, or proves that a list has no repetitions. Proving only that an order admits no simple group is the next inquiry.

1. **How many groups have order $pq$?** **Exists:** `dev.grp.sylow.order-pq.how-many-groups`. 7 atoms.
   - *Answer:* One or two. For primes $p < q$ the subgroup of order $q$ is normal and an element of order $p$ acts on it by an element $t$ with $t^p = 1$ modulo $q$. If $p$ does not divide $q-1$, only $t = 1$ is possible. If it does, all other $t$ give one group.
   - *Opening:* There is one group of order $15$, and there are two of order $21$. Both numbers are products of two odd primes. Where does the difference come from?
   - *Afterwards the reader can* find the number of groups of order $pq$ by looking at $q-1$
   - *Afterwards the reader can* write the non-abelian one as affine maps, and by generators and relations, with a proof that the relations leave $pq$ elements and no fewer
   - *Afterwards the reader can* explain why all solutions $t \ne 1$ give isomorphic groups, and why $t = 1$ gives another one
   - *Needs* [Why are they all conjugate?](#sylow): The subgroup of order $q$ is the only one.
   - *Needs* [What does the twist of a semidirect product do?](#complements): The action turns numbers $t$ into groups.
   - *Helped by* [When do two twists give the same group?](#complements): The renaming of the generator is the simplest case of the criterion.
   - *Leads to* [When does a power return to 1?](numbers.md#division): The solutions of $t^p = 1$ modulo a prime decide here. There one sees when powers of a remainder return to $1$.
   - *Leads to* [How does one show that an equation does not follow?](algebra.md#laws): One example in which the rules hold showed that the rules cannot make two of the $pq$ products equal. There you see that this is the only way it can go. If something does not follow from given laws, some example shows it.
2. **What are the groups of order $p^2q$?** **Exists:** `dev.grp.classification.order-p-squared-q.two-runs`. 4 atoms.
   - *Answer:* For different primes $p$ and $q$ one of the two Sylow subgroups is normal and the other is a complement. So every such group is a semidirect product, and there are two runs: the normal subgroup has order $p^2$, or it has order $q$. In each run one counts the actions up to renaming. The two groups in which nothing acts turn up in both runs and are counted once.
   - *Opening:* Suppose a group of order twelve has four subgroups of order three. They contain eight elements of order three. The four elements left over can make only one subgroup of order four.
   - *Afterwards the reader can* prove by counting elements that one Sylow subgroup is normal
   - *Afterwards the reader can* list the two groups of order $p^2$, the factors that can occur
   - *Afterwards the reader can* set up both runs for a given order, and say which groups are counted twice
   - *Needs* [How many groups have order $pq$?](#small-groups): The same plan with one factor fewer.
   - *Needs* [When do two twists give the same group?](#complements): Actions that give the same group.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Groups of order $p^2$ are abelian.
   - *Needs* [How does one recognise a direct product from inside?](#direct): Two subgroups of order $p$ that meet trivially make such a group a product.
   - *Helped by* [Which group is the direct product of its Sylow subgroups?](#sylow): The case in which both are normal.
   - *Leads to* [What does a number forbid?](#no-simple-order): For three different primes the count of elements still gives a normal subgroup, and there it is used against simple groups.
   - *Leads to* [Which lines does a map keep?](linear.md#invariant): The group $C_p \times C_p$ is a plane over the field with $p$ elements, and an element of order $q$ acts on it by a matrix. Does it keep a line?
3. **What are the groups of order $4\ell$, and of order $18$?** **Exists:** `dev.grp.classification.order-4p.twenty-and-twenty-eight`. 6 atoms.
   - *Answer:* For a prime $\ell \ge 5$ the groups of order $4\ell$ are $C_{4\ell}$, $C_{2\ell} \times C_2$, the dihedral group $D_{2\ell}$, the dicyclic group and, exactly when four divides $\ell - 1$, a fifth. In it an element of order four acts on $C_\ell$ and no power of it but the identity does nothing. Of order $18$ there are always five: $C_{18}$, $C_6 \times C_3$, $D_9$, $S_3 \times C_3$ and the group in which an involution inverts all of $C_3 \times C_3$.
   - *Opening:* There is a group of order $20$ in which an element of order four turns a subgroup $C_5$ by $x \mapsto x^2$, and neither that element nor its square leaves $C_5$ in peace. Can one build such a group of order $28$, with $C_7$ in place of $C_5$?
   - *Afterwards the reader can* carry out the scheme for orders $4\ell$ and $18$
   - *Afterwards the reader can* tell the resulting groups apart
   - *Needs* [What are the groups of order $p^2q$?](#small-groups): The scheme that is carried out.
   - *Needs* [Why are the units modulo a prime cyclic?](#cyclic): The automorphisms of $C_\ell$ form a cyclic group, and four divides its order or not.
   - *Needs* [When is a product of cyclic groups cyclic?](#direct): When a product of cyclic groups is cyclic.
   - *Leads to* [When is there a basis of eigenvectors?](linear.md#invariant): An element of order two acts on $C_3 \times C_3$ as an operator $T$ with $T^2 = 1$ over the field with three elements. It has a basis of eigenvectors, with eigenvalues $1$ or $-1$. The three possible pairs give three of the five groups of order $18$.
   - *Leads to* [How many numbers have the square one?](rings.md#first-rings): An automorphism $\beta$ with $\beta^2 = 1$ is a square root of one. It splits $P$ into a fixed and an inverted part because one can halve in $P$. There every square root of one becomes, by halving, an element equal to its own square.
   - *For the writer:* Two of the groups of order $18$ have nine involutions. Of these two only $D_9$ has an element of order nine.
4. **What are the groups of order up to fifteen?** **Exists:** `dev.grp.classification.up-to-fifteen.twenty-eight-groups`. 6 atoms.
   - *Answer:* There are $28$ of them. Order by order one asks for a large cyclic or normal subgroup and for its complement. Orders $8$ and $12$, with five groups each, need the most care, and $Q_8$ and the dicyclic group of order twelve are the two surprises. With order $8$ worked out first, the rest fits into one table.
   - *Opening:* Before order six every group is commutative. How many groups that you have not met appear before order sixteen?
   - *Afterwards the reader can* name the group from a few computed facts, for any order up to fifteen
   - *Afterwards the reader can* classify the groups of order $8$ by the largest order of an element: eight, four or two
   - *Afterwards the reader can* say which general theorem settles which order
   - *Needs* [What are the groups of order $p^2q$?](#small-groups): Order $12$ follows the scheme, and orders $4$ and $9$ are squares of primes.
   - *Needs* [Why is a subgroup of index two normal?](#index): In a group of order eight an element of order four generates a normal subgroup.
   - *Helped by* [How does one show that a normal subgroup has no complement?](#complements): The group $Q_8$ is not made of smaller ones by a complement.
   - *Helped by* [What are the groups of order $4\ell$, and of order $18$?](#small-groups): The scheme at work on larger orders.
   - *Leads to* [What is a topology on a finite set?](topology.md#without-distance): Another small list. Three points with names carry $29$ topologies, and only nine if the names are forgotten. Which of the two ways of counting was used here?
   - *For the writer:* Show that the groups in the list are different from their own data, such as orders of elements and centres. That such numbers always suffice up to order fifteen is proved only in the reading on telling groups apart.
5. **Which orders allow only one group?** **Exists:** `dev.grp.classification.cyclic-orders.only-one-group`. 2 atoms.
   - *Answer:* Exactly the $n$ that have no factor in common with $\varphi(n)$. If the square of a prime $p$ divides $n$, start from $C_p \times C_p$. If a prime factor $p$ divides $q - 1$ for another prime factor $q$, start from a non-abelian group of order $pq$. Multiplied by a cyclic group of the order that remains, either gives a second group. If neither happens, every group of order $n$ is cyclic.
   - *Opening:* Primes have one group. So have $15$, $33$, $35$ and $51$, but not $21$, $39$ or $55$.
   - *Afterwards the reader can* decide from the factorisation whether every group of order $n$ is cyclic
   - *Afterwards the reader can* follow a proof by a smallest counterexample
   - *Needs* [How many groups have order $pq$?](#small-groups): The obstruction for two primes.
   - *Needs* [When is a product of cyclic groups cyclic?](#direct): A product of cyclic groups of coprime orders is cyclic.
   - *Leads to* [When does a power return to 1?](numbers.md#division): The number $\varphi(n)$ decided everything here. There you see that it counts the remainders modulo $n$ that have an inverse, and how to find it from the prime factors of $n$.
6. **Which numbers tell two groups apart?** *(tangent)* **Exists:** `dev.grp.classification.order-statistics.counting-orders`. 3 atoms.
   - *Answer:* Up to order fifteen it is enough to know how many elements there are of each order. At sixteen this fails: $C_4 \times C_4$ and $C_2 \times Q_8$ have the same numbers, and one is commutative.
   - *Opening:* Each of two groups of order sixteen has one element of order one, three of order two and twelve of order four. Are they the same?
   - *Afterwards the reader can* use the numbers of elements of each order to name a small group
   - *Afterwards the reader can* choose a further invariant when they agree
   - *Needs* [What does an isomorphism keep?](#homs): What an isomorphism must keep.
   - *Needs* [What are the groups of order up to fifteen?](#small-groups): The list that is compared.
   - *Leads to* [What is a graph, and when are two graphs the same?](combinatorics.md#graph-means): For graphs one also looks for numbers that do not depend on names. The numbers of lines at the points are the first idea, and they too are not enough.
7. **What do the data sheets of small groups have in common?** *(tangent)* **Exists:** `dev.grp.zoo.data-sheets.few-points`. 5 atoms.
   - *Answer:* One method. Let the group act on few points, and sort its elements by their cycles or their multipliers. Conjugation then gives the classes and the centralisers. A normal subgroup is a union of classes whose order divides that of the group, and the unions that pass this test still have to be shown to be subgroups. The Sylow subgroups come last.
   - *Opening:* Twenty maps $x \mapsto cx + k$ of the integers modulo five. Four of them move every point, and each of the other fifteen that are not the identity fixes exactly one. How much of the group can be read off this sentence, and what needs a closer look?
   - *Afterwards the reader can* fill in the sheet of an unfamiliar small group from an action
   - *Afterwards the reader can* check a sheet by its class equation
   - *Afterwards the reader can* give two elements with equally many fixed points that are not conjugate
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Class sizes and normal subgroups.
   - *Needs* [Why are they all conjugate?](#sylow): Numbers of Sylow subgroups.
   - *Helped by* [What are the centre and the classes of a semidirect product?](#complements): The classes of an affine group.
   - *Leads to* [Which groups can a figure in the plane have?](geometry.md#plane-motions): None of the groups $F_{20}$, $C_7 \rtimes C_3$, $S_5$ and $A_5$ is the full group of symmetries of a figure in the plane. If such a group is finite, its members have a common fixed point, and this forces it to be cyclic or dihedral.

<a id="no-simple-order"></a>

### How does an order betray that a group is not simple?

By leaving too little room. The possible numbers of Sylow subgroups, the elements they need and the permutations they allow contradict each other for many orders. Up to two hundred such tests leave only eight orders that are not prime. Closer study leaves two of these, $60$ and $168$, and each belongs to one non-abelian simple group. Some tests rule out infinitely many orders at once. Characters rule out every order with only two different prime factors.

*What belongs here.* A reading belongs if it starts from the order of a finite group and concludes that the group has a normal subgroup besides the two obvious ones, or that a non-abelian simple group of that order is a known one. Proofs that a known family is simple belong elsewhere. Groups of prime order are simple too, and are left aside throughout.

1. **What does a number forbid?** **Exists:** `dev.grp.sylow.simple-orders.what-a-number-forbids`. 9 atoms.
   - *Answer:* Too many Sylow subgroups, for they would need more elements than there are. Too few as well: a finite non-abelian simple group whose order $p$ divides acts faithfully on its Sylow $p$-subgroups. If there are $k$ of them, its order divides $k!/2$. An order that is twice an odd number is excluded by parity alone.
   - *Opening:* Suppose a group of order $56$ has eight subgroups of order seven. Then it has $48$ elements of order seven, and eight elements are left, the identity among them. What can still be built from these eight?
   - *Afterwards the reader can* rule out non-abelian simple groups of a given order by the tests of number, room and factorial
   - *Afterwards the reader can* prove that no non-abelian simple group has fewer than sixty elements
   - *Afterwards the reader can* run four tests in a fixed order (prime power, twice an odd number, a forced Sylow subgroup, the factorial) and find the orders up to two hundred that pass them, $56$, $60$, $105$, $120$, $132$, $144$, $168$ and $180$
   - *Needs* [Why are they all conjugate?](#sylow): The possible numbers.
   - *Needs* [When does a subgroup of small index force a nontrivial normal one?](#index): A proper subgroup of finite index $k$ puts a simple group into $S_k$.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): A nontrivial group of prime power order has a nontrivial centre, so it is simple only if its order is prime.
   - *Helped by* [What are the groups of order $p^2q$?](#small-groups): The first orders in which elements are counted.
   - *Leads to* [What does one learn by counting the same thing twice?](combinatorics.md#counting-means): A simple group of order $30$ would need $44$ elements of orders $3$ and $5$, and there is no room. There you find the simplest such count. With more objects than boxes, some box holds at least two, because one box is at least average.
   - *Leads to* [What do ordinary integers know about a larger number?](numbers.md#whole-numbers): The sign of the permutation $x \mapsto tx$ is the determinant of its matrix. For numbers in a number field the determinant of $x \mapsto \alpha x$ is the norm, and it tells which whole numbers have a whole inverse.
   - *For the writer:* At $30$ assume that the group is simple and count: $6 \cdot 4 + 10 \cdot 2$ is more than $29$. The stronger statement on order $30$ is not needed. At $4095$ say why the subgroup of order $13$ in the normaliser of a Sylow $7$-subgroup is normal there, so that one normaliser lies in the other.
2. **Why is there only one simple group of order sixty?** **Exists:** `dev.grp.sylow.order-sixty.only-one-simple-group`. 4 atoms.
   - *Answer:* It must act on five things. The order alone allows $1$, $3$, $5$ or $15$ Sylow $2$-subgroups. Simplicity excludes one, and since the group acts faithfully on them, also three. If there are five, the normaliser of one has index five. If there are fifteen, two of them share an involution, and the normaliser of what they share has index five. The action on the five cosets is an isomorphism to $A_5$, and only then does one see that fifteen never occurs.
   - *Opening:* A simple group of order sixty permutes its six subgroups of order five. The group $A_5$ permutes five letters. Where do five things hide in a group that shows us six?
   - *Afterwards the reader can* say what the order alone allows for the Sylow numbers, and what it leaves open
   - *Afterwards the reader can* construct the subgroup of index five in both cases
   - *Afterwards the reader can* settle the open Sylow number once the group is known
   - *Needs* [What does a number forbid?](#no-simple-order): The tests narrow the numbers down.
   - *Needs* [When does a subgroup of small index force a nontrivial normal one?](#index): There is no subgroup of index two, three or four.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Groups of order four are abelian, and sums of class sizes show that $A_5$ is simple.
   - *Leads to* [Which numbers of elements allow only solvable groups?](#solvable): No non-abelian simple group has fewer than sixty elements, so all smaller groups are solvable.
   - *Leads to* [Which regular solids are there, and why no others?](geometry.md#plane-motions): The sixty rotations of the icosahedron form a simple group, so by this page they permute five things. Its fifteen axes of half turns fall into five triples at right angles, and these are the five. There you meet the solid.
3. **Why do two kinds of matrices give the same group of $168$ elements?** **Exists:** `dev.grp.zoo.psl2-f7-fano-model.two-models`. 6 atoms.
   - *Answer:* Because three matrices on one side obey the relations that define the group on the other. This gives a homomorphism from $PSL_2(\mathbb{F}_7)$ to $GL_3(\mathbb{F}_2)$, and it is not trivial. The first group is simple, so the map is injective, and since both have $168$ elements it is onto.
   - *Opening:* Take the two by two matrices over seven elements with determinant one, and do not distinguish $A$ from $-A$. Or take all invertible three by three matrices over two elements. Both groups have $168$ elements. The first moves the eight points of a line, the second the seven points of a plane. Can they still be the same group, and how would one find out?
   - *Afterwards the reader can* find the classes of $PSL_2(\mathbb{F}_7)$ from trace counts, centralisers and representatives, and conclude that it is simple
   - *Afterwards the reader can* define a homomorphism out of a group by checking relations on generators
   - *Afterwards the reader can* compare the two groups by the numbers of elements of each order
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Sums of class sizes rule out normal subgroups.
   - *Needs* [What is the largest group that obeys given relations?](#presentations): A homomorphism is a choice of elements that obey the relations.
   - *Helped by* [What do the Sylow subgroups of matrices and of permutations belong to?](#sylow): The $21$ pairs of a point and a line through it correspond to their stabilisers, the Sylow $2$-subgroups.
   - *Leads to* [When does a plane made only of points and lines have coordinates?](geometry.md#projective): The matrices in $GL_3(\mathbb{F}_2)$ are the symmetries of the smallest projective plane, which has seven points and seven lines.
   - *Leads to* [When does one vector carry the whole operator?](linear.md#annihilate): Let $g$ be a two by two matrix over a field that is not a multiple of $I$. Only the matrices $\alpha I + \beta g$ commute with $g$, because $v$ and $gv$ form a basis for some vector $v$. The same proof works in every dimension. If $v, gv, g^2v, \dots$ span the space, only polynomials in $g$ commute with $g$.
   - *For the writer:* Define both actions, on the line and on the plane. The three matrices obey the relations, but this alone does not make them a presentation. Show that they generate, by transvections, and that the group with these relations has at most $21 + 7 \cdot 21 = 168$ elements. Only then map out. The map is not trivial because the image of the first generator moves a vector. The trace is known only up to sign, and trace $2$ holds for the identity and for two classes more, because $-1$ is not a square modulo seven.
4. **How is a simple group of order $168$ pinned down?** **Exists:** `dev.grp.small-simple.one-six-eight.eight-points`. 2 atoms.
   - *Answer:* By its eight Sylow $7$-subgroups. The group acts on them faithfully, and one of them with its normaliser gives coordinates: the eight points become the projective line over $\mathbb{F}_7$. One more element, $z\mapsto-1/z$, which exchanges $0$ and $\infty$ and the other six points in pairs, generates the group with that normaliser, and so the group is $PSL_2(\mathbb{F}_7)$.
   - *Opening:* A simple group of order $168$ has eight subgroups of order seven, and nothing else is given. One of them fixes itself and turns the other seven round in a circle. Can the eight be numbered so that every element of the group becomes a fraction $\frac{az+b}{cz+d}$?
   - *Afterwards the reader can* say which Sylow numbers the arithmetic leaves open, and which argument settles each
   - *Afterwards the reader can* put coordinates on eight points so that the group consists of fractional linear maps
   - *Needs* [What does a number forbid?](#no-simple-order): The arithmetic of the Sylow numbers, and the faithful action.
   - *Needs* [Why do two kinds of matrices give the same group of $168$ elements?](#no-simple-order): The group that is found in the end.
   - *Needs* [What does the normaliser of a Sylow subgroup contain?](#sylow): The normaliser of a Sylow $7$-subgroup has order $21$ and fixes one point.
   - *Needs* [When does a normal complement at a prime exist?](#fusion): By Burnside's theorem no involution commutes with a whole Sylow $3$-subgroup.
   - *Needs* [What do the Sylow subgroups of matrices and of permutations belong to?](#sylow): The $21$ flags finish the count of the Sylow $2$-subgroups.
   - *Helped by* [Why is there only one simple group of order sixty?](#no-simple-order): The same plan in an easier case.
   - *Leads to* [What is a point at infinity?](geometry.md#projective): Why have seven numbers eight points? Every line has one point more than its numbers, the point at infinity.
5. **Which orders up to two hundred resist the simple tests?** **Exists:** `dev.grp.classification.simple-up-to-200.which-resist`. 3 atoms.
   - *Answer:* Eight of them pass the four tests. Room for elements removes $56$, $105$ and $132$. The orders $120$, $144$ and $180$ take real work: one looks at how two Sylow subgroups meet, or inside the alternating group into which the group would have to fit. What remains is $60$ and $168$, and both occur.
   - *Opening:* A simple group of order $120$ would lie in $A_6$, which has $360$ elements, as a subgroup of index three. Then $A_6$ would act on three cosets.
   - *Afterwards the reader can* count elements to remove an order that passes the tests
   - *Afterwards the reader can* use the normaliser of an intersection of two Sylow subgroups
   - *Afterwards the reader can* derive a contradiction inside $A_n$
   - *Needs* [What does a number forbid?](#no-simple-order): The tests that these orders pass.
   - *Needs* [Why is there only one simple group of order sixty?](#no-simple-order): The simple group of order $60$.
   - *Needs* [Why do two kinds of matrices give the same group of $168$ elements?](#no-simple-order): The simple group of order $168$.
   - *Needs* [What happens to Sylow subgroups in subgroups and quotients?](#sylow): How two Sylow subgroups can meet.
   - *Needs* [What can be made of a single permutation if one may rename the points?](#alternating): The group $A_6$ is simple, so it has no subgroup of index three.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Groups of order nine are abelian.
   - *Leads to* [Why does the fifth degree fail?](fields.md#radicals): A group is solvable if it can be taken apart into abelian steps. The order $60$ is the first at which this can fail. So the group of an equation over the rational numbers must have at least $60$ elements to forbid a solution by radicals. There you meet one with $120$.
6. **What do representations prove about orders?** **Exists:** `dev.grp.extensions.prime-power-class.two-primes`. 3 atoms.
   - *Answer:* That two primes are not enough: a group of order $p^aq^b$ is solvable. Let $c$ lie in a class whose size is a power of $p$ greater than one. Some irreducible character $\chi$, not the trivial one, has a degree prime to $p$ and does not vanish at $c$. Then $\chi(c)/\chi(1)$ is an algebraic integer and also an average of roots of unity. So $c$ acts as a scalar, and this forces a normal subgroup.
   - *Opening:* Both orders of non-abelian simple groups that have appeared so far have three different prime factors, $60 = 2^2 \cdot 3 \cdot 5$ and $168 = 2^3 \cdot 3 \cdot 7$. Can two suffice?
   - *Afterwards the reader can* deduce the theorem on two primes from the statement on classes of prime power size
   - *Afterwards the reader can* explain where the character is used, and how it is chosen
   - *Afterwards the reader can* say what the proof by characters achieves: it is short, and proofs without characters came much later
   - *Needs* [Why is there a subgroup of the full power of $p$?](#sylow): The centre of a Sylow subgroup supplies the element $c$.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): That centre is not trivial.
   - *Needs* [How many conjugates has a subgroup or an element?](#orbit-counting): The size of a class is the index of a centraliser, here a power of the other prime.
   - *Needs* [Why are characters orthogonal?](#characters): Two orthogonal columns of the table supply $\chi$.
   - *Needs* [What does a whole class of conjugate elements do?](#characters): A class acts on an irreducible representation as a number.
   - *Needs* [Where must a trace be zero?](#characters): Which averages of roots of unity are algebraic integers.
   - *Needs* [Which numbers of elements allow only solvable groups?](#solvable): It is enough that no non-abelian simple group has such an order.
   - *Helped by* [What does a number forbid?](#no-simple-order): What can be done without characters.
   - *Leads to* [When does a normal complement at a prime exist?](#fusion): What a normal complement forbids for the smallest prime in the order of a simple group.
   - *Leads to* [What do ordinary integers know about a larger number?](numbers.md#whole-numbers): Let an average of roots of unity be an algebraic integer inside the unit circle. The other roots of its minimal polynomial are such averages too. The product of all, the norm, is an integer smaller than $1$ in absolute value. So all are $0$.
7. **What does one involution know about a simple group?** *(bridge)* **Exists:** `dev.grp.small-simple.brauer-fowler.one-involution`. 1 atoms.
   - *Answer:* Enough to bound it. The order of a finite simple group with an involution $t$ is bounded in terms of the order of the centraliser of $t$ alone. So for a given group $C$ only finitely many finite simple groups have an involution whose centraliser is isomorphic to $C$, and one can begin to look for all of them.
   - *Opening:* In $A_5$ the centraliser of an involution has four elements. How large can a simple group be if its involutions commute with so little?
   - *Afterwards the reader can* show that the order of the centraliser of one involution bounds the order of a finite simple group
   - *Afterwards the reader can* explain why centralisers of involutions were a starting point for the classification of the finite simple groups
   - *Needs* [When does a subgroup of small index force a nontrivial normal one?](#index): A proper subgroup of bounded index bounds the order of a simple group.
   - *Needs* [How many conjugates has a subgroup or an element?](#orbit-counting): Classes are counted through centralisers.
   - *Leads to* [Which maps keep distances?](geometry.md#plane-motions): Two mirrors through one point make a rotation. There one sees how far mirrors reach. Every map of the plane that keeps all distances is made of at most three reflections.
   - Joins: [What does a prime see of conjugacy in the whole group?](#fusion) · [How does one show that no normal subgroup is hidden?](#simplicity)

## Words and relations

Free groups, presentations, and what can and cannot be read from them.

<a id="free"></a>

### Why is every subgroup of a free group free?

Because in a free group something is always left that nothing can cancel. A word in letters and their inverses is a walk in a tree, and cancelling only removes steps out and straight back. The elements of a subgroup $H$ are what one reads on the walks from the point $H$ back to $H$ in the graph of its cosets. A tree in this graph costs nothing, and each arrow outside the tree gives one generator with a letter in the middle that no neighbour can reach. So these generators obey no relation. From this follows how many generators a subgroup needs, and that two elements with any relation that is not trivial are powers of one element.

*What belongs here.* A reading belongs if it asks what can be done with words in letters and their inverses when no relation is given, or how one sees that some elements of a group satisfy none. Groups with given relations, free actions on trees, the folding of graphs and products with a common subgroup have inquiries of their own.

1. **Does it matter in which order one cancels?** 4 atoms.
   - *Answer:* No. Read the word as a walk in a tree, where a letter beside its inverse is a step out and straight back. Then cancelling does not change where the walk ends, and a word without such pairs is the straight way to its end. So each word has exactly one reduced form, and the reduced words form a group.
   - *Opening:* Two games with words. In the first there are the letters $a$ and $b$, and one may strike out the block $aba$ wherever it stands. In the second there are also the inverse letters $a^{-1}$ and $b^{-1}$, and one may strike out a letter together with its inverse when the two stand side by side, in either order. What is left closes up. Play the first game with $ababa$, twice and in different ways. Does the end depend on the order of the moves? Then play the second with a long word of your own. Can it happen there that one player strikes out everything and another gets stuck?
   - *Afterwards the reader can* reduce a word in one pass from left to right
   - *Afterwards the reader can* multiply and invert reduced words
   - *Afterwards the reader can* prove that two words stand for different elements of the free group
   - *Needs* [What does Cayley's embedding look like among all permutations?](#coset-actions): A group as a group of permutations of its own elements, also when it is infinite.
   - *Helped by* [What is the freest algebra with given laws?](algebra.md#laws): The freest algebra with given laws, where words are equal only if the laws force it.
   - *Leads to* [What may one choose freely?](#free): Now there is a group in which nothing holds except what holds in every group. What is it good for?
   - *Leads to* [Which groups act freely on a tree?](#trees): The tree of this page is moved by its own group so that no element except $e$ keeps a point or an edge. Which other groups can do this to a tree?
   - *For the writer:* The wrong turn is to define the product by cancelling where the two words meet, and to check $(uv)w=u(vw)$ by looking at the two places. This works as long as something of $v$ is left. It breaks for $u=ab$, $v=b^{-1}$, $w=a^{-1}$, where $v$ is used up and $a$ meets $a^{-1}$, two letters that were never neighbours. The page needs another view. The proof to teach watches the end of the walk instead of the word. The tree has four roads at each point, and the reader walks $abb^{-1}a^{-1}b$ with a finger, with its dead end. Then the group costs nothing more. The walk adds letters at the right end. For the group each letter is put at the left end, so that composing permutations, the last one first, gives the product of the words. That an inverse pair does nothing is checked in the same way. Each letter is a permutation of the reduced words, so every word is one, whatever is cancelled in it, and composing permutations of any set is associative. The page says in this sentence why permutations come in. The proof by comparing two deletions is a margin note, and it says why the first game fails while this one succeeds. In both games two moves can share a letter. In $aa^{-1}a$ both moves leave the same word. A number makes the second game vivid. Of the $256$ words with four letters exactly $28$ can be struck out completely, and of the $65536$ words with eight letters exactly $2092$. The drills reduce words and find the reduced form of a product.
2. **What may one choose freely?** 5 atoms.
   - *Answer:* The images of the letters, with no condition. A homomorphism from the free group on $X$ to a group $G$ is the same as a map from $X$ to $G$. So every group that is generated by $n$ elements is an image of the free group on $n$ letters. Elements of a group are a free basis of what they generate if the map that sends the letters to them sends no reduced word except the empty one to the identity.
   - *Opening:* A picture hangs on two nails, and it must fall if either nail is pulled out, no matter which. How does the cord have to run? Write $a$ and $b$ for one turn of the cord round the first and round the second nail, and $a^{-1}$ and $b^{-1}$ for turns in the other direction. To pull out the first nail means to strike out all $a$ and $a^{-1}$. Find a word that is not empty after cancelling, but becomes empty if either letter is struck out. Can it also be done with three nails, or with a hundred? And what else could one do with the letters besides striking them out?
   - *Afterwards the reader can* count the homomorphisms from a free group to a finite group
   - *Afterwards the reader can* decide whether a choice of images extends to a homomorphism, for a free group and for $\mathbb Z^2$
   - *Afterwards the reader can* write a given group as an image of a free group
   - *Needs* [Does it matter in which order one cancels?](#free): The reduced words form a group, and different reduced words are different elements.
   - *Needs* [What does dividing out the kernel leave?](#homs): The image of a homomorphism is the group divided by the kernel.
   - *Helped by* [Can one see how many generators a free algebra has?](algebra.md#laws): Homomorphisms counted for $\mathbb Z$ and $\mathbb Z^2$.
   - *Helped by* [What may a linear map do on a basis?](linear.md#basis): A linear map may do anything with the vectors of a basis. The same sentence with vector spaces.
   - *Leads to* [Which generators of a subgroup obey no relation?](#free): The words of even length form a group too. Can one choose some of them that generate all the others and obey no relation?
   - *Leads to* [When can $n$ words replace the $n$ letters?](#free): One can count homomorphisms. This already says how many letters a free group has.
   - *Leads to* [What is the largest group that obeys given relations?](#presentations): If the images have to obey given relations, the free group is too large. What takes its place?
   - *Leads to* [Which projective modules are not free?](rings.md#k0): A free group maps back along every surjective homomorphism onto it. For modules the same property defines the projective ones, and there it does not imply free.
   - *For the writer:* The word $aba^{-1}b^{-1}$ solves the case of two nails, and the reader should find it with a cord and two fingers. The wrong turn is that all that matters are the sums of the exponents. With two nails a word that is reduced and not empty has the property exactly if both sums are $0$. So one tries the same with three. It breaks at $aba^{-1}b^{-1}$ itself, seen as a word in $a,b,c$. All three sums are $0$, but pulling out the third nail changes nothing. After one of two nails is gone, only one letter is left, and there the sum decides. After one of three is gone, two letters are left. The way out is to hang the solution for two nails on a third one, $w\,c\,w^{-1}c^{-1}$. That pulling out a nail respects products is the moment at which the homomorphism appears, and then the theorem. The word $aba^{-1}b^{-1}$ lies in two kernels at once. To strike out a letter is to send it to the identity, and any other choice of images is allowed too, which is the title. The proof to teach is that the value of a word does not change when a pair is struck out. This is the reason why these pairs and nothing else are struck out. The words that go to the identity form the kernel, and if it holds only the empty word, the chosen elements are called a free basis of the group they generate. Most later pages use this. The contrast is $\mathbb Z^2$, where only commuting pairs extend. A problem on the page laws/count-the-generators has the numbers for $S_3$, and here one takes the $64$ pairs of $D_4$, of which $40$ commute. That a free group maps back is proved in a line, by choosing a preimage for each letter. Topology is only named. The turns of the cord are the loops in a plane without $n$ points. Pictures are two nails with the cord beside the word, and the same with one nail gone. Close with x.grp.letters.shorter-cord, where $16$ letters are enough for four nails.
3. **Which generators of a subgroup obey no relation?** 3 atoms.
   - *Answer:* Draw the cosets of the subgroup $H$ as points, and from each point an arrow for each letter. The elements of $H$ are the words read on the walks that begin and end at the point $H$. Choose a tree of arrows that reaches every point. Each arrow outside the tree gives an element of $H$, and these elements generate $H$ without any relation. So every subgroup of a free group is free.
   - *Opening:* Take all words of even length in $a$, $b$ and their inverses. Every such word is a product of words with two letters, and up to inverses there are six of these, $a^2$, $b^2$, $ab$, $ba$, $ab^{-1}$ and $a^{-1}b$. But six are too many. Find three from which one can make the others. Can some product of your three and their inverses still be the identity, other than by striking out neighbours? Or do they behave like three new letters? And how would you find such a list for a subgroup that has no pattern at all?
   - *Afterwards the reader can* draw the graph of the cosets of a subgroup that is given by a homomorphism to a small group
   - *Afterwards the reader can* find generators without a relation from a tree in this graph
   - *Afterwards the reader can* decide with the graph whether a word lies in the subgroup, and write it in the generators
   - *Needs* [Does it matter in which order one cancels?](#free): A reduced word that is not empty is not the identity.
   - *Needs* [What may one choose freely?](#free): Subgroups given as kernels of homomorphisms, and what a free basis is.
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The cosets of a subgroup.
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): If a group moves points and every point can be reached, the points are the cosets of the subgroup that keeps one of them.
   - *Helped by* [How few lines hold everything together?](combinatorics.md#graph-means): A connected graph contains a tree that reaches every point. There for finite graphs without loops and double edges.
   - *Leads to* [When can $n$ words replace the $n$ letters?](#free): Three words were enough for the words of even length. Could two other words do it as well, or is the number determined?
   - *Leads to* [How many generators does a part of a free group need?](#free): The three generators of the opening are more than the two letters. How many can it be?
   - *Leads to* [Where do coverings come from?](topology.md#coverings): The graph of the cosets is a covering of a graph with one point and one loop for each letter. The same theorem follows from the theory of coverings.
   - *Leads to* [Which groups act freely on a tree?](#trees): Free groups are exactly the groups that act on a tree so that no element except $e$ keeps a point or an edge, and this property passes to subgroups at once.
   - *Leads to* [How is a graph folded until it tells the truth?](#folding): If the subgroup is given by generators and not by a rule, one first has to find the graph.
   - *For the writer:* The wrong turn is to shorten the generators as long as a product of two of them is shorter than one of them, and then to stop. The list $a^2$, $ab$, $ba^{-1}$, $b^2$ cannot be shortened any more in this way. Except for an element times its inverse, no product of two of them or their inverses is shorter than two letters. Still $ba^{-1}\cdot ab\cdot b^{-2}=e$. It breaks at the factor $ab$ in the middle, which is eaten from both sides, half by each neighbour. What one needs is a letter in each generator that no neighbour can reach. Now draw the two cosets of the even words as two points with four arrows. One arrow is the tree. The three others give $ba^{-1}$, $a^2$ and $ab$, with the letter of the arrow in the middle. The proof to teach is for this graph first and then for all. Between two arrows outside the tree one goes inside it, so the walk never turns back, and a walk that never turns back reads a reduced word. This last step needs its reason. From each point exactly one step reads a given letter, so a letter followed by its inverse would go back along the same arrow. The second figure has three points and belongs to a subgroup that is not normal. That a figure with points and arrows is the graph of the cosets needs three lines. The words that lead from the first point back to it form $H$, and $Hg$ goes to the end of the walk $g$. Here words are walked from left to right, so the points are the cosets $Hg$, while earlier pages compose permutations from right to left. In the two figures both ways give the same subgroup, because each letter only exchanges points. A drill with a turn of three points has to say how it is read. If there are infinitely many cosets, the proof makes a choice for each point. With finitely many letters one can avoid it, by taking for each coset the first of its shortest words in the order of the dictionary. The atoms on graphs speak of graphs that need not be complete, and the page states the theorem only for the graph of the cosets, without the number of generators, which comes later. The two examples are used without their remarks on the rank. For $H=F$ there is one point with loops, and the letters come back. For $H=\{e\}$ the graph is the tree of the first page, and no arrow is left outside. The theorem in the title is a line at the end, and its proofs by coverings and by a free action on a tree are named with links. For subgroups with finitely many generators there is also Nielsen's method. It goes on changing the list, also by moves that keep the total length, and the library only quotes its two main steps. The proof by rewriting is this one in the language of words. That any choice of representatives would do in place of a tree is the second refuted claim, and it takes two lines. For $H=\langle a^2\rangle$ in the free group on $a$, take $a^3$ in place of $a$ for the second coset. The generators become $a^{-2}$ and $a^4$, and they satisfy a relation. Close with x.grp.free.nielsen-schreier.08, where $a^2$, $ab$, $b^2$ turn out to be free generators of the even words that come from no tree. A drill is x.grp.free.nielsen-schreier.05, done with walks on three points.
4. **When can $n$ words replace the $n$ letters?** 4 atoms.
   - *Answer:* As soon as they generate the free group on $n$ letters. Then they satisfy no relation, and one need not look for one. Fewer than $n$ words never generate it. More than $n$ words may generate it, but then they always satisfy a relation.
   - *Opening:* In the free group on $a$ and $b$ take the two words $x=abbab$ and $y=bab$. Write $a$ and $b$ as products of $x$, $y$ and their inverses. So the two words generate everything. But could they still satisfy some long relation that nobody has seen yet? Before you answer, look at a small group. In $S_3$ there are $36$ pairs $(g,h)$. Replace each of them by the pair $(ghhgh,hgh)$. Is a pair lost? Does one appear twice? And what has this to do with the question about relations?
   - *Afterwards the reader can* recognise that $n$ words can replace the $n$ letters, by writing the letters in the new words
   - *Afterwards the reader can* find for a given reduced word that is not empty a finite group in which it is not the identity
   - *Afterwards the reader can* prove that the free group on three letters is not generated by two elements
   - *Needs* [What may one choose freely?](#free): Homomorphisms out of a free group are free choices of images, and one can count them. Also what a free basis is.
   - *Helped by* [When does a family give every vector exactly one name?](linear.md#basis): Vectors that generate and vectors without a relation.
   - *Helped by* [Can one see how many generators a free algebra has?](algebra.md#laws): The number of letters seen from the homomorphisms to a group with two elements.
   - *Helped by* [Which generators of a subgroup obey no relation?](#free): Lists of words that satisfy no relation, found from a graph.
   - *Leads to* [How many generators does a part of a free group need?](#free): The number of free generators is determined. What is it for a subgroup?
   - *Leads to* [Which equations can two words satisfy?](#free): Two words that satisfy a relation do not generate a free group on two letters. What do they generate?
   - *Leads to* [How is a subgroup of finite index counted?](#folding): Each homomorphism to the permutations of $k$ points gives subgroups of index at most $k$. So one can count such subgroups.
   - *Leads to* [What if a group is glued to itself?](#trees): There one meets a group with two generators and one relation that has a surjective endomorphism which is not injective.
   - *For the writer:* With $x=abbab$ and $y=bab$ one gets $b=yyx^{-1}$ and $ab=xy^{-1}$, so the two words generate the group. This explains why no pair of a finite group is lost. The wrong turn is to argue as for vector spaces, to leave out what is superfluous until nothing can be left out, and to call the rest a basis. It breaks already in $\mathbb Z$, where $2$ and $3$ generate, neither can be left out, and $3\cdot2=2\cdot3$ is a relation. In a vector space one solves a relation for one vector, and here one cannot divide by the exponents. The way that works is to count. If $\varphi$ sends the letters to the new words, then composing with $\varphi$ is an injective map on the set of homomorphisms to a finite group, so it is surjective. The finite groups lend this to an infinite group. So a word that is a relation would be the identity in every finite group. The second new proof shows that no reduced word except the empty one is like this. One moves a point along a row, one step for each letter, and the prescriptions never contradict each other, because no letter stands beside its inverse. The picture has the row of five points for $aba^{-1}b^{-1}$. Permutations are composed here, so the last letter acts first, and the page says so. That the number of letters can be seen from the $2^n$ homomorphisms to a group of two elements is on the page laws/count-the-generators and is proved again here in two lines. The page ends with a warning that infinitely many letters behave differently. Leaving out the first letter and moving all others one place down is surjective and not injective. As a closing problem the reader decides for some lists of words whether they can replace the letters, and exhibits a finite group for the word $a^2b^2a^{-2}b^{-2}$. The group $S_3$ does not do it, because its squares commute, and $A_4$ does.
5. **How many generators does a part of a free group need?** 3 atoms.
   - *Answer:* A subgroup of index $k$ in a free group on $n$ letters is free on $k(n-1)+1$ elements, so for $n\ge2$ the number grows with the index. For other groups the same number is only an upper bound. A subgroup of infinite index may need infinitely many generators.
   - *Opening:* Take the pairs of whole numbers whose entries are both divisible by $10$. Two of them generate all others, $(10,0)$ and $(0,10)$. Now take the words in $a$ and $b$ in which the exponents of $a$ have a sum divisible by $10$, and those of $b$ too. How many words does one need to generate all these? Make a guess. And how many if both sums have to be $0$?
   - *Afterwards the reader can* calculate the number of generators from the index, and for a free group on at least two letters the index from the number, if the index is known to be finite
   - *Afterwards the reader can* bound the number of generators of a subgroup of finite index in any group with finitely many generators
   - *Afterwards the reader can* give a subgroup of the free group on two letters that needs infinitely many generators
   - *Needs* [Which generators of a subgroup obey no relation?](#free): One generator for each arrow outside a tree.
   - *Needs* [What may one choose freely?](#free): Every group with $d$ generators is an image of the free group on $d$ letters.
   - *Needs* [When can $n$ words replace the $n$ letters?](#free): The number of elements in a basis of a free group is determined, and fewer never generate it.
   - *Leads to* [Which equations can two words satisfy?](#free): Among the subgroups of the free group on two letters are some that need three or a hundred generators. What do those look like that are generated by two elements?
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): Points minus arrows of a finite graph is multiplied by $k$ if the graph is covered $k$ times. For closed surfaces the same holds for the Euler characteristic.
   - *Leads to* [How large is an intersection?](#folding): How many generators does the intersection of two subgroups need, if each of them needs finitely many? In a free group finitely many are enough again.
   - *For the writer:* For the first question of the opening the answer is $101$, for the second no finite number is enough. The wrong turn is that a part cannot need more than the whole, as for the dimension of a subspace. There the reason is the exchange of vectors. One solves a combination for one of its vectors and divides by its coefficient. Among whole numbers one cannot always divide, and still two pairs are enough in $\mathbb Z^2$. There all the elements $a^ib^{10}a^{-i}$ are the same, and in the free group they are all different. This is where the many generators come from. The proof counts arrows. For $k$ points there are $kn$ arrows, and $k-1$ of them lie in the tree. For a hundred points this is $200-99=101$. The picture is squared paper as the graph of the cosets, first with ten by ten points closed up to a ring in both directions, and then without end, with a tree like a comb, one line of $a$-arrows and all lines of $b$-arrows. For other groups the count still gives generators, but some may be superfluous. For the pairs with an even first entry the count gives $a^2$, $b$ and $aba^{-1}$, and in $\mathbb Z^2$ the last two coincide. So the formula becomes a bound, and this is proved by going up to the free group and coming down again. A small group may lie in a larger one that has fewer generators, but a subgroup with finite index in a free group on two letters has at least two generators, and with three letters the number is always odd. The reader finds which numbers occur. As a closing problem the reader finds for a given number $m\ge2$ a subgroup of the free group on two letters that needs exactly $m$ generators.
6. **Which equations can two words satisfy?** 4 atoms.
   - *Answer:* None that is not trivial, unless the two words are powers of one element. In that case they commute. Also, the elements that commute with a given $g\ne e$ are the powers of a single element. They form a free group in which $g$ commutes with everything, and from two letters on there is no such $g$.
   - *Opening:* The words $u=abababab$ and $v=ababab$ satisfy $u^3=v^4$, since both sides are $ab$ written twelve times. Look for two other words with $u^3=v^4$, such that $u$ and $v$ are not both powers of one word, where negative powers count too. Or choose another equation between two words, such as $uuvu^{-1}vvv=e$, but not one that holds for all words, and look for a solution that is not of this simple kind. Does a clever choice of the equation help?
   - *Afterwards the reader can* solve equations such as $x^n=w$ and $xw=wx$ in a free group
   - *Afterwards the reader can* prove that a given group is not a subgroup of a free group, from a relation that is not trivial between two elements that are not powers of one element
   - *Afterwards the reader can* use the theorem on subgroups in place of a calculation with words
   - *Needs* [Which generators of a subgroup obey no relation?](#free): Every subgroup of a free group is free.
   - *Needs* [When can $n$ words replace the $n$ letters?](#free): Two elements that generate a free group on two letters satisfy no relation, and fewer than $n$ elements do not generate the free group on $n$ letters.
   - *Needs* [What do centralisers and normalisers hold?](#quotient-group): The elements that commute with a given one form a subgroup, and the centre.
   - *Leads to* [When are two words the same up to conjugation?](#free): Two words may also be the same up to conjugation. How does one see this?
   - *Leads to* [How does one see that two matrices satisfy no relation?](#free): Outside free groups two elements may fail to commute and still satisfy a relation. How does one prove that they satisfy none?
   - *Leads to* [What do single elements do?](#negative): In a larger class of groups an element of infinite order commutes with not much more than its own powers.
   - *For the writer:* The wrong turn is to compare $uv$ and $vu$ letter by letter. If nothing cancels, this works, and the shorter word is a beginning of the longer one. It breaks when something cancels, as for $u=ba^2b^{-1}$ and $v=ba^3b^{-1}$. A smaller trap is the guess that one of two commuting elements is a power of the other, and $a^2$ and $a^3$ show that this is false. The proof to teach looks at no word at all. The group generated by $u$ and $v$ is free and needs at most two generators. If it needed two, then $u$ and $v$ could replace the letters and would satisfy no relation. So it needs at most one. Most of what the pages before have shown meets in five lines, and the reader should have the chance to find them. The second proof is of the same kind. The elements that commute with $g$ form a free group in which $g$ commutes with everything, and from two letters on only $e$ does this. The page states the theorem as in the answer above, without the root and without the second section of the atom. That two elements do not generate a free group on more than two letters, also on infinitely many, takes a line. Map it onto the one on three letters. The picture is the group as a bunch of lines, the largest cyclic subgroups, which meet only in $e$. Two elements lie on one line or satisfy nothing. The contrast is a group without elements of finite order in which $u^2=v^2$ holds with $u\ne v$. For three elements the theorem is false, as $a$, $b$ and $ab$ show. As a closing problem the reader shows that a free group is not a product of two groups that are both not trivial. That $\mathbb Z^2$ is not contained in a free group is a drill.
7. **When are two words the same up to conjugation?** *(tangent)* 2 atoms.
   - *Answer:* Write each word round a ring and cancel round the ring. The two words are conjugate exactly if the same ring is left, wherever one begins to read it.
   - *Opening:* Is $a^2b^2$ conjugate to $b^{-1}ab^2ab$? The first has four letters and the second six. And is $abab$ conjugate to $a^2b^2$? They have the same letters equally often. Look for a way to decide such questions without trying one conjugation after the other.
   - *Afterwards the reader can* decide whether two words are conjugate, and find an element that conjugates one into the other
   - *Afterwards the reader can* list the conjugacy classes whose shortest words have a given small length
   - *Afterwards the reader can* count words up to rotation
   - *Needs* [Does it matter in which order one cancels?](#free): Every word has exactly one reduced form.
   - *Needs* [What may one choose freely?](#free): The sum of the exponents of a letter is a homomorphism.
   - *Helped by* [What do rings of beads know about prime numbers?](#fixed-points): Rings of beads, and what turning them says about prime numbers.
   - *Leads to* [How is the word problem solved at a glance?](#negative): In larger classes of groups one can still decide by shortening whether a word is the identity.
   - *Leads to* [Why do loops form a group?](topology.md#loops-first): Conjugate elements of the group of loops are loops that can be moved into each other if the beginning may move as well.
   - *For the writer:* The answer to the first question is yes, by $ab$, while conjugating by $b$ alone gives $ab^2a$, the same ring read from another place, and to the second no. The wrong turn comes in two steps. First one tests with the sums of exponents. They agree for $abab$ and $a^2b^2$. Then one strips a first and a last letter that are inverse to each other from each word, as long as there are such and compares what is left as words. This breaks for $ab$ and $ba$, where nothing can be stripped and the words differ by a turn. So one has to write the word round a ring. The proof to teach peels the conjugating element off letter by letter. The picture shows rings of beads in four colours in which no bead lies beside its inverse. Close with x.grp.letters.rings, which counts such rings. For three letters there are $28$ words and $12$ rings, and for an odd prime number $p$ of letters the count shows that $p$ divides $3^p-3$. An earlier page has the same argument with beads that may lie anywhere.
8. **How does one see that two matrices satisfy no relation?** 2 atoms.
   - *Answer:* Watch a point. If $a^n$ throws all of a set $B$ into a set $A$ for every whole number $n\ne0$, and $b^n$ throws all of $A$ into $B$ for every $n\ne0$, and the two sets are not empty and have no common point, then no reduced word in $a$ and $b$ except the empty one is the identity. So the matrices $\begin{pmatrix}1&2\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\2&1\end{pmatrix}$ generate a free group.
   - *Opening:* Somebody has multiplied the matrices $a=\begin{pmatrix}1&2\\0&1\end{pmatrix}$ and $b=\begin{pmatrix}1&0\\2&1\end{pmatrix}$ and their inverses, in any order and each as often as it was wanted, and shows you only the result, $\begin{pmatrix}-19&12\\-8&5\end{pmatrix}$. Can you find a word in $a$, $b$ and their inverses with this result? Could another word give it too, if a letter never stands beside its inverse?
   - *Afterwards the reader can* read the word from the matrix
   - *Afterwards the reader can* prove that two elements satisfy no relation by finding two sets
   - *Afterwards the reader can* find a relation between the two matrices with $1$ in place of $2$
   - *Needs* [Does it matter in which order one cancels?](#free): Reduced words as elements of the free group.
   - *Needs* [What may one choose freely?](#free): A choice of two elements gives a homomorphism from the free group on two letters.
   - *Needs* [What is an arbitrary action made of?](#coset-actions): A group that acts on a set.
   - *Leads to* [How can a ball be cut into two balls?](#amenable): Two rotations of a sphere without a relation are what cuts a ball into two balls.
   - *Leads to* [Why is the modular group a free product?](#trees): With $1$ in place of $2$ the matrices generate all whole-numbered matrices of determinant $1$. What relations do they satisfy?
   - *Leads to* [Why are groups of matrices no counterexamples?](#burnside): These matrices satisfy no relation. At the other end are groups in which each element has finite order. If such a group is finitely generated and consists of matrices over a field of characteristic $0$, it is finite.
   - *For the writer:* Multiplying from the left by $a^{\pm1}$ changes the first row, and by $b^{\pm1}$ the second. This hint comes after the reader has tried. In the first column $-19$ is larger in size than $-8$. So the last step on the left was a power of $a$. Undo it and get $(-3,-8)$, then $b$ and get $(-3,-2)$, then $a$ and get $(1,-2)$, then $b^{-1}$ and get $(1,0)$. What is left is a matrix with this first column, so a power of $a$, and the second column says which. Here it is $(0,1)$, so the word was $abab^{-1}$. This is the algorithm of Euclid with even multiples. The wrong turn is that two elements which do not commute and have infinite order satisfy no relation, as is true inside a free group. With $1$ in place of $2$ it breaks, since $(ab^{-1}a)^4=e$. In the proof the inequality $|x+2ny|\ge2|n||y|-|x|>|y|$ for $|x|<|y|$ is the place where $2$ is needed, and with $1$ it fails for $n=\pm1$. Then the general theorem. First take words that begin and end with a power of $a$. Such a word throws $B$ into $A$, and there is a point in $B$, so it is not the identity. Every other word is conjugated into this form. The page also says that it is not enough to check the letters and their inverses, since all powers are needed. The picture has the plane with the two double cones $|x|>|y|$ and $|x|<|y|$, and the four steps of the opening as jumps between them. Close with x.grp.free.ping-pong.15, which describes the group by remainders modulo $4$, so that the reader can tell at a glance whether a matrix is a word in $a$ and $b$.

<a id="folding"></a>

### What can a finite graph say about a subgroup of a free group?

1. **How is a graph folded until it tells the truth?** 7 atoms.
   - *Needs, traced:* [Which generators of a subgroup obey no relation?](#free)
2. **How large is an intersection?** 6 atoms.
   - *Needs, traced:* [How is a graph folded until it tells the truth?](#folding) · [Which generators of a subgroup obey no relation?](#free) · [Which subgroups are kernels?](#homs)
3. **How is a subgroup of finite index counted?** 4 atoms.
   - *Needs, traced:* [Is every transitive action an action on cosets?](#coset-actions) · [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a prime see of a group action?](#fixed-points) · [How is a graph folded until it tells the truth?](#folding) · [Does it matter in which order one cancels?](#free) · [What may one choose freely?](#free) · [What does dividing out the kernel leave?](#homs) · [What are all the homomorphisms out of a cyclic group?](#homs) · [How do indices multiply and intersect?](#index) · [What does a set of elements generate?](#subgroups)

<a id="presentations"></a>

### What does a list of relations know about its group?

Everything, for it describes one group, the largest one that is generated by elements with these relations. The question is how one gets it out of the list. Calculating with the relations shows only that elements are equal, and a model, that is, a group in which the relations hold, shows only that elements are different. Where the two meet, the group is known. So eight elements come out of Hamilton's line, and sixty out of three short relations. Some lists give infinite groups, some give nothing at all, some cannot be cut to a finite list, and no quick look tells which.

*What belongs here.* A reading belongs if a group is given only by letters and relations and one asks for its size, its quotients, its name or a shorter list. Free groups come before. Products over a common subgroup, the relations between reflections, the groups in which all orders are bounded, and the question what no procedure can decide have inquiries of their own.

1. **What is the largest group that obeys given relations?** 5 atoms.
   - *Answer:* A relation says that a word in the letters is $e$. The largest group is the free group on the letters, divided by the smallest normal subgroup that contains the relations. Every group generated by elements that obey the relations is an image of it. So to define a homomorphism out of it one chooses images for the letters and checks the relations, and nothing else.
   - *Opening:* Two elements $a$ and $b$ obey $b^2=e$ and $bab^{-1}=a^2$. Nothing is said about the order of $a$. A group generated by two such elements consists of all products of $a$, $b$ and their inverses. How many elements can it have at most? Try to calculate a power of $a$ in two ways. Then take $b^3=e$ and $bab^{-1}=a^{10}$ instead. Can $a$ have infinite order now, and which number of elements is certainly enough?
   - *Afterwards the reader can* decide whether a choice of images for the letters extends to a homomorphism
   - *Afterwards the reader can* derive a relation from others, and write it as a product of conjugates
   - *Afterwards the reader can* count the homomorphisms from a group given by relations to a small group
   - *Needs* [What may one choose freely?](#free): A homomorphism out of a free group is a free choice of images.
   - *Needs* [What does dividing out the kernel leave?](#homs): A homomorphism that kills a normal subgroup is one of the quotient.
   - *Needs* [How is normality tested without testing everything?](#quotient-group): The smallest normal subgroup that contains given elements.
   - *Helped by* [What are all the homomorphisms out of a cyclic group?](#homs): The homomorphisms out of a cyclic group. There is one letter and one relation.
   - *Helped by* [What does the twist of a semidirect product do?](#complements): One group acting on another gives a new group, which serves as a model here.
   - *Leads to* [How is a familiar group recognised from its relations?](#presentations): For six elements a glance at $S_3$ was enough. How does one do it for a list whose group one does not recognise?
   - *Leads to* [What does one see if one lets the letters commute?](#presentations): If the images commute, the relations become linear equations.
   - *For the writer:* Conjugating twice gives $a=b^2ab^{-2}=a^4$, so $a^3=e$, and the six products $a^ib^j$ are all. In $S_3$ they are different. For the second list $a^{999}=e$, and the largest group has $2997$ elements. There are two wrong turns. The first is to divide by the subgroup that the relations generate. It is not normal, and the page needs the products of conjugates. So "to follow from relations" gets its meaning. The second is to read $a^5=e$ as the order of $a$. Add it to the first list, and $a^3=a^5=e$ leaves $a=e$ and a group of two elements. Of the theorem on the groups with $a^m=b^n=e$ and $bab^{-1}=a^t$ the page shows how the order of $a$ collapses, and it quotes with a link that nothing more collapses. How one proves this in general is the subject of the next page. The proof to teach is that of von Dyck's theorem in three lines. The homomorphism from the free group kills the relations, so it kills the smallest normal subgroup that contains them, so it is one of the quotient. The picture has the largest group at the top and the groups generated by solutions below it, for the opening with six, two and one elements. A join that is carried by the theorem on these groups goes to decimal fractions. If $m$ has no common divisor with $10$, then $a^m=b^n=e$ and $bab^{-1}=a^{10}$ leave $a$ the order $m$ exactly if $10^n$ has the remainder $1$ modulo $m$, that is, if the decimals of $\frac1m$ repeat after $n$ places. For $m=37$ and $n=3$ they do, $\frac1{37}=0.027027\dots$. For the decimals of $\frac1m$ and of $\frac{10^n}m$ after the point are the same exactly if $m$ divides $10^n-1$. Close with a count of the homomorphisms from the first group of the opening to $S_4$. There are $34$.
2. **How is a familiar group recognised from its relations?** 5 atoms.
   - *Answer:* By two arguments from opposite sides. The relations bring every word into one of $N$ forms, so there are at most $N$ elements. A group with $N$ elements that is generated by a solution of the relations shows that there are not fewer.
   - *Opening:* In $1843$ Hamilton wrote $i^2=j^2=k^2=ijk=-1$. Leave out the $-1$, which means a number and not yet an element, and keep only $i^2=j^2=k^2=ijk$, for three elements of some group. Nobody says any more that the common value $z$ satisfies $z^2=e$. Does it follow? And how many elements can a group have at most that is generated by three such elements?
   - *Afterwards the reader can* bring the words of a group with few relations into a short list of forms
   - *Afterwards the reader can* prove for a short list of relations which group it gives
   - *Afterwards the reader can* find the mistake in an argument that uses only one of the two sides
   - *Needs* [What is the largest group that obeys given relations?](#presentations): A group that is generated by a solution of the relations is an image of the largest one.
   - *Needs* [What are the groups of order up to fifteen?](#small-groups): The quaternion group and the dihedral groups.
   - *Leads to* [How does one count a group that nobody has shown us?](#presentations): Here one had to guess the forms. Is there a way that finds them without a guess?
   - *Leads to* [Which finite groups turn a sphere?](#rotations): The group of Hamilton's line lies over the three half turns of a box. Which other finite groups of rotations are there?
   - *For the writer:* From $ijk=k^2$ comes $ij=k$, and from $ijk=i^2$ comes $jk=i$. So $jij=i$, and $i$ turns $j$ into $j^{-1}$. But $i$ commutes with $i^2=j^2$. So $j^2=j^{-2}$, and $z^2=e$. The reader can find these three lines alone. The wrong turn is to be content with three elements that obey the line. In $C_2\times C_2$ the three elements of order two obey it, with $z=e$, and there are only four elements. The other half alone does not do it either. The eight words $i^aj^b$ with $a<4$ and $b<2$ do not show that they are different, and in the second refuted claim such a list is too long. The proof to teach is one line. A map of a finite set onto a set that is at least as large is a bijection. The picture is a pair of jaws, eight from above by calculating and eight from below by the quaternions, with $C_2\times C_2$ as a model that leaves a gap from four to eight. Then the page goes through the dihedral groups, once with a rotation and a reflection and once with two reflections. Close with x.grp.free.presentations-of-standard-groups.16, six lists for groups with $12$ elements, to be sorted. A drill is x.grp.free.presentations-of-standard-groups.13, where the lines of a proof have to be put in order.
3. **How does one count a group that nobody has shown us?** 5 atoms.
   - *Answer:* One counts the cosets of a subgroup. Each new coset gets a number, and the relations say when two numbers mean the same coset. If the table closes, the number of its rows is the index. If the index is finite and one works through all rows in turn, the table does close, but nobody can say beforehand how long it takes.
   - *Opening:* The relations $a^2=b^3=(ab)^5=e$ say little. Try to list the elements, $e,a,b,ab,ba,aba,bab,\dots$, and see whether an end is in sight. Now do not count elements but sets of elements. There are at most five powers of $ab$. Call the set of these powers $H$, and write $Ha$ for the set of all $ha$ with $h$ in $H$. Then $Hab$ is $H$ again. How many different sets can you find by multiplying with $a$ and with $b$ on the right? Remember that $b^3=e$. How large can the group be then?
   - *Afterwards the reader can* fill a table of cosets by hand up to twelve rows
   - *Afterwards the reader can* read permutations from a closed table
   - *Afterwards the reader can* say what an unfinished table proves and what it does not
   - *Needs* [How is a familiar group recognised from its relations?](#presentations): An upper bound and a model of the same size give the group.
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): A group moves the cosets of a subgroup.
   - *Helped by* [Which generators of a subgroup obey no relation?](#free): The cosets as points with an arrow for each letter.
   - *Helped by* [Which few permutations give all of them?](#cycles): Every permutation is a product of exchanges of neighbours.
   - *Leads to* [If $a$, $b$ and $ab$ have finite order, must the group be finite?](#presentations): With $5$ in the last relation the table closes after twelve rows. What happens with $6$ or $7$?
   - *Leads to* [How are the shortest words found?](#reflections): The three rules for exchanges of neighbours are the first case of the rules for mirrors.
   - *For the writer:* The table of the opening closes with twelve rows, so there are at most $60$ elements, and the proof of the theorem on the orders $2,3,n$ (grp.free.polyhedral-presentations) has all its entries. Two permutations of five points show that there are $60$. The rows are numbered in the order in which they are met. There are two wrong turns. The first is to stop when all relations close in the table. For the infinite cyclic group and the subgroup of the squares one row with a loop passes every test, and the index is $2$, because the entry was invented and not forced. The second is to say that there are already so many rows, so the group is at least so large. For $a^2=a^3=e$ two rows stand there until the third power makes them one. So the page first asks that the table has finitely many rows and no gaps and that each letter permutes the rows, and then names four conditions. The relations close at every row, the generators of the subgroup close at the first row, every row can be reached from it, and every entry is true, that is, it holds for the cosets in the group. The page proves that together they give the index. The cosets here are the sets $Hg$, and they are moved by multiplication from the right, not from the left as on the page about transitive actions. So a word is read from left to right. The page says so, because permutations are multiplied the other way round in this library. The theorem to teach is about ten books on a shelf. Exchanges of neighbours satisfy three kinds of rules. Doing one twice does nothing, exchanges that do not touch commute, and two that touch satisfy $sts=tst$. Does every other rule among them follow, in a group with $3628800$ elements? One looks only at ten cosets and goes from ten books to nine. The picture has the twelve rows as points, with $a$ as edges and $b$ as triangles, and the walks with five steps closing one after the other. That the procedure stops if the index is finite is stated with its condition, that no row and no relation is put off for ever, and its proof is only linked. The numbers of the rows are called rows, so that $1$ is never the neutral element. Close with x.grp.free.presentations-of-standard-groups.03, the table for $a^2=b^3=(ab)^4=e$ and the powers of $ab$, which has six rows.
4. **If $a$, $b$ and $ab$ have finite order, must the group be finite?** 2 atoms.
   - *Answer:* No. The largest group generated by $a$ and $b$ in which $a$, $b$, $ab$ have the orders $l,m,n\ge2$ is finite exactly if $\frac1l+\frac1m+\frac1n>1$. Then every group generated by two such elements is finite. If the sum is at most $1$, one sees in a single number that the largest group is infinite. The number is the trace of the commutator of two well chosen matrices.
   - *Opening:* The relations $a^2=b^3=(ab)^n=e$ give groups with $6$, $12$, $24$ and $60$ elements for $n=2,3,4,5$. Find a formula for these four numbers, and guess what comes for $n=6$ and for $n=7$. For $n=6$ look for a word in $a$ and $b$ that has a chance of infinite order. It helps to think of turns of the plane by $180$ and by $120$ degrees about two different points.
   - *Afterwards the reader can* decide for any three orders whether the largest group is finite
   - *Afterwards the reader can* find an element of infinite order in a group generated by elements of finite order
   - *Afterwards the reader can* use matrices up to sign as a model for relations
   - *Needs* [How does one count a group that nobody has shown us?](#presentations): The group with the orders $2,3,5$ has $60$ elements.
   - *Needs* [What is the largest group that obeys given relations?](#presentations): Matrices that obey the relations give a homomorphism.
   - *Needs* [What does a linear map do to every volume?](linear.md#determinant): The determinant of a product is the product of the determinants.
   - *Needs* [Which lines does a map keep?](linear.md#invariant): The eigenvalues are the roots of a polynomial, and for two rows its coefficients are the trace and the determinant.
   - *Needs* [When is there a basis of eigenvectors?](linear.md#invariant): A matrix with two different eigenvalues is similar to a diagonal one.
   - *Helped by* [Which finite groups turn a sphere?](#rotations): The groups with $12$, $24$ and $60$ elements as rotations of regular solids.
   - *Helped by* [Must a pattern with two centres repeat?](#rotations): Two turns about different points of the plane can make a shift.
   - *Leads to* [Which triangles tile which surface?](geometry.md#hyperbolic): Why does the sum of the three angles decide? For the triangles one can see it.
   - *Leads to* [Why is the modular group a free product?](#trees): All groups with the orders $2$, $3$ and any $n$ are images of one group, that of the matrices of whole numbers with determinant $1$, up to sign.
   - *Leads to* [Which small exponents are safe?](#burnside): Two generators and their product of finite order are not enough. What if every element has the same bounded order?
   - *For the writer:* The four numbers are $\frac{12n}{6-n}$. Written as $2/(\frac12+\frac13+\frac1n-1)$ the formula shows the criterion already, and $2/(\frac1l+\frac1m+\frac1n-1)$ is the number of elements in every finite case. For $n=6$ one divides by zero, and for $n=7$ the formula is negative. One might think that there is no such group then. There is one, and $a$, $b$, $ab$ still have the orders $2,3,7$. The wrong turn is that every word comes to an end because the letters and their product do. The word to follow is $aba^{-1}b^{-1}$. For $n=6$ the plane helps. There $a$ and $b$ are turns by $180$ and $120$ degrees about two points, and the turns cancel in this word, so it is a shift. For $n=7$ there are no such turns, and one needs another model. For all $n$ at once two matrices help. The page says how one finds them. One prescribes the determinant $1$ and the traces $2\cos\frac\pi l$ and $2\cos\frac\pi m$ and makes the product triangular with the eigenvalues $w$ and $w^{-1}$, where $w=-e^{i\pi/n}$. For the orders $2,3,n$ the trace of the commutator is $4\cos^2\frac\pi n-1$, that is, $-1$, $0$, $1$, $1.618\dots$, $2$, $2.246\dots$ for $n=2,\dots,7$. A matrix with determinant $1$ and trace above $2$ has an eigenvalue above $1$, so its powers never come back. At trace $2$ the matrix is $1+N$ with $N^2=0$ and $N\ne0$, and its powers are $1+kN$. A trace below $2$ alone proves nothing. That the group is finite then comes from the tables. The page does this case first, where the calculation has four lines, and then the general one, where the number is $2$ plus sixteen times a product of four cosines. The first of them, $\cos\frac{\alpha+\beta+\gamma}2$, is positive, zero or negative as the angle sum is below, at or above $180$ degrees, and the other three are always positive. This calculation is folded, but the matrices and the three orders stay in the text, since the next page uses them for $3,5,2$. So the triangle appears in the formula, though nobody drew one. The page needs matrices up to sign, and says in two lines that they form a group. The picture is a number line with $2$ marked and the values on it, and above it three triangles, on a sphere, in the plane and in the hyperbolic plane. The table for $n=5$ is known from the page before and is not repeated. The atoms on the pair of the tetrahedron and the plane use the inverse of the commutator, and the page says so. Close with x.grp.obey.seven, where the reader finds permutations of seven points with the orders $2,3,7$. They generate a finite group, so a finite group can have these orders, and only the largest one is infinite. Its question on commutative images looks forward to the next page.
5. **What does one see if one lets the letters commute?** 4 atoms.
   - *Answer:* A table of whole numbers, the sums of the exponents, and so a system of linear equations. If there are fewer relations than letters, the group is infinite, whatever the relations are. But this shadow can be trivial though the group is not.
   - *Opening:* Take three letters and write down two relations between them, each a word of length one thousand, and hide them. Somebody who has not seen them claims that your group is infinite. How can one know that? With two letters and two relations nobody could be so sure. Take $(ab)^2=a^3$ and $a^3=b^4$. There are at least $24$ elements, since two permutations of four points obey the relations and generate $S_4$. Now let $a$ and $b$ commute, and count what is left.
   - *Afterwards the reader can* calculate the largest commutative quotient from a list of relations, for small lists
   - *Afterwards the reader can* show that a finite group needs at least as many relations as generators
   - *Afterwards the reader can* explain why a group with a trivial shadow need not be trivial
   - *Needs* [What is the largest group that obeys given relations?](#presentations): A homomorphism is a choice of images that obey the relations.
   - *Needs* [How many solutions does a system of linear equations have?](linear.md#elimination): A system of linear equations with more unknowns than equations has a solution that is not zero.
   - *Needs* [How does one count a group that nobody has shown us?](#presentations): The group with the orders $2,3,5$ has $60$ elements and is $A_5$.
   - *Needs* [If $a$, $b$ and $ab$ have finite order, must the group be finite?](#presentations): The matrices that obey the relations up to sign.
   - *Leads to* [How does a matrix describe an abelian group?](#fg-abelian): The table of exponents is a matrix of whole numbers. How does one read the whole commutative group from it?
   - *Leads to* [When are two lists the same group?](#presentations): Two groups can have the same shadow. How does one tell them apart?
   - *For the writer:* The person in the opening looks for a homomorphism to $\mathbb Z$. It needs three whole numbers for the letters that satisfy two linear equations, and three unknowns with two equations always have a solution besides zero. Multiply by a common denominator, and the group has an infinite image. So a fact about equations decides about groups in which nobody can calculate. For the two relations between two letters the equations $2a+2b=3a=4b$ give $a=2b$ and then $6b=4b$, so $2b=0$ and $a=0$. Two elements are left of at least $24$. The permutations are $a=(1\,2\,3)$ and a cycle of four points, and the page takes a pair whose product has order two. The wrong turn is that a trivial shadow means a trivial group. Change the $4$ into a $5$, that is, take $(ab)^2=a^3=b^5$. The exponents give $a=2b$ and $6b=5b$, so nothing is left. But the relations hold for two permutations of five points that generate $A_5$. The common value $a^3$ goes to $e$ there. Is it $e$ in the group itself? The matrices of the page before send it to $-1$, so the group is still larger. A machine finds $120$ elements, and the page says that this is a computation. Poincaré met this group in $1904$. It showed him that a space can have the shadow of a sphere and not be one. That is told in two sentences as history, and the writer checks the source. The picture is a relation as a path on squared paper, where the shadow keeps only the end of the path. Close with the question which finite groups can be given by as many relations as letters, tried for $C_n$, for the quaternion group and for $C_2\times C_2$. There the reader finds two letters and three relations, and two never suffice. The linear equations do not show this, since they allow it. The proof of the last atom measures the relations once more, now up to conjugation. If there are as many as letters, there is no room among them for the commutator. But the group of the square shows that there must be. It stands at the end of the page and may be folded.
6. **When are two lists the same group?** 5 atoms.
   - *Answer:* If one can be changed into the other by adding or leaving out relations that follow from the rest, and letters that only abbreviate a word. For two finite lists of isomorphic groups there is always such a way with finitely many steps, but nobody can say beforehand how long it is. To show that two groups are different, one can compare the homomorphisms onto a finite group. This often works, but not always.
   - *Opening:* Here are three lists with two letters and one relation, $xyx=yxy$, then $a^2=b^3$, then $a^2=b^5$. Two of them give the same group, in the sense that one can translate the letters of each into words of the other and back. Which two? It does not help to let the letters commute, for then $\mathbb Z$ is left each time. Look for words in $x$ and $y$ that could play the parts of $a$ and $b$.
   - *Afterwards the reader can* leave out a letter that a relation expresses by the others
   - *Afterwards the reader can* show by a chain of steps that two lists give the same group
   - *Afterwards the reader can* tell two groups apart by counting homomorphisms
   - *Needs* [What is the largest group that obeys given relations?](#presentations): What it means that a relation follows from others.
   - *Needs* [What does one see if one lets the letters commute?](#presentations): The largest commutative quotient.
   - *Helped by* [Which numbers tell two groups apart?](#small-groups): Numbers that tell finite groups apart.
   - *Leads to* [Can a group with two generators need infinitely many relations?](#presentations): All steps here began with finite lists. Is there always one?
   - *Leads to* [Why have the two presentations of the trefoil the same group?](topology.md#knots): The first list is read from a drawing of the trefoil knot, and the second from a rope wound round a ring. This page is why they agree.
   - *Leads to* [When do finite quotients decide equality of words?](#undecidable-words): No procedure decides for any two lists whether they give the same group. When do finite images at least decide whether two words are equal?
   - *For the writer:* With $a=xyx$ and $b=xy$ one gets $a^2=xyx\cdot xyx=xyx\cdot yxy=(xy)^3=b^3$. So the first two lists belong together. The wrong turn is to simplify each list until nothing can be simplified, and then to compare. It breaks at $aba^{-1}=b^2$, $bab^{-1}=a^2$. In neither relation does a letter occur only once, so none can be struck out, and still the group is trivial. It helps to add the relation $ba=e$, which follows from the two, so the way leads uphill. The proof of Tietze's theorem goes through the list that contains both. From each side one adds what follows and ends at the union. The page says why this is no method. The isomorphism is put in at the start. Then the third list. If $n$ is odd and $a^2=b^n$ is mapped onto a dihedral group with $2k$ elements, $k\ge3$ odd, then the common value commutes with everything, so it goes to $e$, and $b$ becomes a rotation whose order divides $n$. So the group with $n=5$ has the symmetries of the pentagon as an image and not those of the triangle, and with $n=3$ it is the other way round. All odd $n\ge1$ give different groups, and all have the same shadow. The picture shows two lists as valleys and their union as the pass between them. Close with x.grp.free.tietze.11, where a step is missing in a proof that a group is trivial.
7. **Can a group with two generators need infinitely many relations?** *(tangent)* 2 atoms.
   - *Answer:* Yes. If there is a finite list for some generators, then finitely many entries of every list with finitely many letters are enough. So one infinite list in which no entry follows from the others settles it. There are even uncountably many groups with two generators, and only countably many finite lists.
   - *Opening:* A street has a lamp at each whole number. You stand at $0$ and know two moves. With $t$ you walk one house on, and with $a$ you switch the lamp where you stand. The rules are easy to see. Switching twice does nothing, and it does not matter whether you switch here first or $k$ houses further on, for each $k=1,2,3,\dots$ Suppose that somebody has never seen the street and knows only the first million of these rules. Can they derive the next one from them? If you think not, invent a street in which the first million rules hold and the next one fails.
   - *Afterwards the reader can* show that a relation does not follow from others by a model that breaks only this one
   - *Afterwards the reader can* decide whether an infinite list can be cut to a finite one, in simple cases
   - *Afterwards the reader can* count groups up to isomorphism by counting pairs of generators
   - *Needs* [What is the largest group that obeys given relations?](#presentations): Permutations that obey the relations give a homomorphism.
   - *Needs* [What fits into a list?](logic.md#sizes): A union of countably many countable sets is countable.
   - *Helped by* [When are two lists the same group?](#presentations): Relations that follow from others may be left out.
   - *Leads to* [What are the symmetries of a set in blocks?](#wreath): In the street the shifts move the lamps, and the lamps are copies of $C_2$. What do the symmetries of a set in blocks look like in general?
   - *Leads to* [Can innocent relations force everything to be $e$?](#presentations): A list may be infinite and necessary. It may also be short and say more than one sees.
   - *For the writer:* The million rules are not enough, and one false street shows it. Put three things at each house instead of a lamp, and let $a$ act at two houses only. At the house $0$ it exchanges the first two things, and at the house $m$ the last two. Walking $k$ houses before switching and walking back afterwards moves these two places by $k$. The two moves meet at a house only if $k=m$, and there they do not commute. So all rules hold except the one for the distance $m$. This is stronger than asked, since each single rule is independent of all others. The wrong turn is that an infinite list proves that no finite one exists. The list $a^2,a^4,a^6,\dots$ is just $a^2$. The worry behind it is that other letters might do better, and the first theorem answers it. Its proof translates both lists into each other and uses that a translation needs only finitely many relations. Then a surprise that costs four lines more. For each set of distances take only these rules. Different sets give different normal subgroups of the free group on two letters. One group can come from only countably many of them, because it has only countably many pairs of elements. So there are uncountably many groups with two generators, and most of them have no finite list. That the list of all rules gives the group of the street follows from the theorem of Baumslag, with a link, and is a line here. The picture is the street with its two special houses. Close with x.grp.free.tietze.13, that a finite group with finitely many letters never needs an infinite list.
8. **Can innocent relations force everything to be $e$?** *(tangent)* 3 atoms.
   - *Answer:* Yes. If elements stand in a circle and each one squares the next by conjugation, then in every finite group all of them are $e$, however many there are. With two or three elements this holds in every group. With four it does not. There is an infinite group with four such elements, but no finite group can show that they need not be $e$.
   - *Opening:* Look for elements $a,b,c,d$ of a finite group, not all of them $e$, with $aba^{-1}=b^2$, $bcb^{-1}=c^2$, $cdc^{-1}=d^2$ and $dad^{-1}=a^2$. Without the last relation it is easy. Take $a=(1\,2)$, $b=(1\,2\,3)$ and $c=d=e$. Can you close the circle? You may use any finite group, with a million elements if you like.
   - *Afterwards the reader can* show that a short list of relations gives the trivial group
   - *Afterwards the reader can* use the smallest prime divisor of an order for a descent
   - *Afterwards the reader can* explain why finite models may be unable to show that a group is not trivial
   - *Needs* [What is the largest group that obeys given relations?](#presentations): A homomorphism to a finite group is a solution of the relations there.
   - *Needs* [When do the powers of an element come back?](#order-of-element): The order of an element, and which powers are $e$.
   - *Needs* [When does a power return to 1?](numbers.md#division): The powers of a number modulo a prime number, and when they return to $1$.
   - *Helped by* [What does one see if one lets the letters commute?](#presentations): A trivial shadow does not show that a group is trivial.
   - *Leads to* [What does a product over a common subgroup look like?](#trees): Why is the group with four letters infinite? One builds it from smaller groups that share a subgroup.
   - *Leads to* [When do finite quotients decide equality of words?](#undecidable-words): For which groups can finite images show that an element is not $e$?
   - *For the writer:* The proof to teach looks at one relation first. If $b\ne e$ and $a$ has the order $k$, then $b=a^kba^{-k}=b^{2^k}$, so the order of $b$ divides $2^k-1$. Let $p$ be the smallest prime divisor of the order of $b$. The powers of $2$ modulo $p$ come back to $1$ after more than one and fewer than $p$ steps, and this number of steps divides $k$. So the order of $a$ has a prime divisor smaller than $p$. Round the circle the smallest prime divisor falls for ever, and this is impossible. The wrong turn is that then the relations kill everything, since in a finite group only $e$ solves them. For two letters it is so, and the four lines $ab=b^2a=b\cdot ba=b\cdot a^2b$, so $ba=e$, are a good exercise. For four letters it is false. That the group is infinite is quoted with its proof in the atom, since it needs products over a common subgroup. The page says plainly that it quotes. What the reader can see here is one relation alone. The maps $x\mapsto2x$ and $x\mapsto x+1$ of the line satisfy the first one, and both have infinite order. Finite models were enough on the page about Hamilton's line, and here they are not. The picture is a staircase in a circle that goes down at every step. Close with x.grp.obey.exponents, which asks for which other exponents in place of $2$ the circle leaves nothing.

<a id="burnside"></a>

### When do bounds on the orders of elements make a group finite?

1. **Which small exponents are safe?** 2 atoms.
2. **Why are groups of matrices no counterexamples?** 2 atoms.
   - *Needs, traced:* [What is a completion?](rings.md#completion) · [Can infinitely many equations say more than finitely many?](rings.md#noetherian) · [Why are maximal ideals points?](rings.md#nullstellensatz)
   - *Missing, proof:* Groups of exponent 3 and of exponent 4 with finitely many generators are finite. grp.free.burnside-small-exponents quotes both; exponent 3 has a short proof.
3. **How does a short list of relations leave an infinite group?** 4 atoms.
   - *Needs, traced:* [When can $n$ words replace the $n$ letters?](#free) · [What do the maximal subgroups of a $p$-group meet in?](#p-groups) · [What is the largest group that obeys given relations?](#presentations)

<a id="undecidable-words"></a>

### What can no procedure decide about a presentation?

1. **When do finite quotients decide equality of words?** 5 atoms.
   - *Needs, traced:* [What may one choose freely?](#free)
   - *Missing, statement:* A finitely presented group with unsolvable word problem exists (Novikov–Boone), with the embedding steps from a machine to HNN extensions. The library has HNN extensions and halting, and nothing that joins them.
   - *Missing, statement:* The theorem of Adian and Rabin: no procedure decides a Markov property. The inquiry's strongest answer.

## Groups seen from afar

A group as a space: trees, growth, negative curvature, averages.

<a id="trees"></a>

### What does a group look like from the tree it acts on?

1. **Which groups act freely on a tree?** 7 atoms.
   - *Needs, traced:* [Does it matter in which order one cancels?](#free)
2. **What does a product over a common subgroup look like?** 9 atoms.
   - *Needs, traced:* [What does a set of elements generate?](#subgroups)
3. **What if a group is glued to itself?** 4 atoms.
   - *Needs, traced:* [What does a product over a common subgroup look like?](#trees)
4. **Why is the modular group a free product?** 5 atoms.
   - *Needs, traced:* [Which subgroups are kernels?](#homs) · [If $a$, $b$ and $ab$ have finite order, must the group be finite?](#presentations) · [How do the cosets form a group?](#quotient-group) · [What does a product over a common subgroup look like?](#trees)
5. **How is a group read off from any tree it acts on?** 0 atoms.
   - *Missing, statement:* The structure theorem of Bass and Serre: a group acting on a tree is the fundamental group of a graph of groups. The library has the two one-edge cases only.
   - *Missing, statement:* Kurosh's theorem on subgroups of free products. The natural first use of the structure theorem.

<a id="shape"></a>

### What does a group look like from far away?

1. **Do the generators matter?** 4 atoms.
   - *Needs, traced:* [Which generators of a subgroup obey no relation?](#free) · [What does a set of elements generate?](#subgroups)
2. **How fast can a group grow?** 3 atoms.
   - *Needs, traced:* [Which groups allow a mean?](#amenable)
   - *Missing, statement:* Gromov's theorem on polynomial growth (quoted), with the theorem of Milnor and Wolf for solvable groups proved. Two readings already speak of growth types and cannot say which groups grow polynomially.
3. **How many ways lead to infinity?** 0 atoms.
   - *Missing, definition:* The number of ends of a finitely generated group, with $0, 1, 2$ or infinitely many. The atlas asks what can be seen at infinity.
   - *Missing, statement:* A group with two ends is virtually infinite cyclic. First theorem about ends.

<a id="negative"></a>

### What does negative curvature force on a group?

1. **Why are all triangles thin?** 4 atoms.
   - *Needs, traced:* [Do the generators matter?](#shape)
2. **How is the word problem solved at a glance?** 3 atoms.
   - *Needs, traced:* [What do the numbers of words of each length know about a language?](computation.md#finite-memory)
3. **What do single elements do?** 4 atoms.
   - *Needs, traced:* [How does one see that two matrices satisfy no relation?](#free) · [How is the word problem solved at a glance?](#negative) · [Why are all triangles thin?](#negative)
4. **What is at infinity?** 2 atoms.
   - *Needs, traced:* [Does it matter in which order one cancels?](#free) · [What does the hyperbolic plane look like from inside?](geometry.md#hyperbolic)

<a id="amenable"></a>

### Which infinite groups can be averaged over?

1. **How can a ball be cut into two balls?** 5 atoms.
2. **Which groups allow a mean?** 4 atoms.
   - *Needs, traced:* [How can a ball be cut into two balls?](#amenable) · [If any finitely many wishes can be granted, can all?](topology.md#compact) · [What does it cost that every product of compact spaces is compact?](topology.md#compact)
3. **What does a random walk know about amenability?** 1 atoms.
4. **Can a group be amenable without being built from the obvious ones?** 2 atoms.
   - *Needs, traced:* [Which groups allow a mean?](#amenable)
5. **Which groups refuse to be averaged over?** 0 atoms.
   - *Missing, definition:* Kazhdan's property (T). The atlas's opposite of amenability; nothing in the library.
   - *Missing, statement:* A discrete amenable group with property (T) is finite; $\mathrm{SL}_3(\mathbb{Z})$ has property (T) (the second part quoted). Gives the opposite its content and a bridge to expanders.

<a id="braids"></a>

### What do strands know that permutations forget?

1. **What are the relations between crossings?** 5 atoms.
2. **How does a braid act on loops?** 4 atoms.
   - *Needs, traced:* [What are the relations between crossings?](#braids)
3. **Which braids close to the same knot?** *(bridge)* 4 atoms.
   - *Needs, traced:* [What does a polynomial attached to a knot detect?](topology.md#knots) · [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory)
   - Joins: [How does a solution of the Yang–Baxter equation tie a knot?](algebra.md#yang-baxter)
   - *Missing, proof:* Markov's theorem: braids with isotopic closures are joined by conjugations and stabilisations. `grp.braids.markov` quotes the hard direction, and two readings rest on it.

## Groups acting on vectors

Averages, traces and what they prove; then the cases where averaging fails.

<a id="complete-reducibility"></a>

### When does a linear action fall into pieces?

Whenever one can average over the group. Take any way of splitting off a kept subspace, carry it round by all elements and take the average. If the group is finite and its order can be divided by in the field, this gives a splitting that the group keeps, and so the space falls into pieces that cannot be split again. Between two such pieces no map commutes with the group, unless it is zero or makes them the same. This is why a matrix with much symmetry has so few free numbers. All pieces together turn the group, with sums allowed, into a product of rings of matrices. If the order of the group is zero in the field, the simplest action already refuses to split. If the group is infinite, all depends on whether an average exists and on whether what one wants to average stays bounded.

*What belongs here.* A reading belongs if it splits a linear action of a group, or finds what commutes with one, by averaging. What the traces of the pieces know belongs to characters. Rings whose modules all split belong to semisimple rings, and what remains if the order of the group is zero in the field belongs to modular representations. Which infinite groups allow an average belongs to amenable groups.

1. **Can what a group keeps always be split off?** 3 atoms.
   - *Answer:* For a finite group, exactly if its order is not zero in the field. Choose any projection onto the kept subspace, conjugate it by every element of the group and take the average. The result is a projection that commutes with the group, and what it sends to zero is a kept complement. Repeating this one gets pieces that contain no smaller kept subspace. If the order is zero in the field, the lists indexed by the group itself give an example that does not split.
   - *Opening:* A list of three numbers is its average, taken three times, and a list whose sum is zero. If the three places are permuted, both parts are permuted by themselves. Now take lists of two numbers and calculate modulo $2$. Which lists have the sum zero, and which are constant?
   - *Afterwards the reader can* correct a splitting that is not kept by the group into one that is, by averaging
   - *Afterwards the reader can* split a small permutation action into pieces that cannot be split
   - *Afterwards the reader can* say where the argument divides, and give an example where one may not divide
   - *Needs* [What does a kept subspace look like in the matrix?](linear.md#invariant): A kept subspace, and what it does to the matrix of a map.
   - *Needs* [How is one basis exchanged for another?](linear.md#dimension): A basis of a subspace can be extended, so every subspace has a complement.
   - *Needs* [What do adding, shuffling and turning have in common?](#group-laws): The elements $hg$ run through the whole group if $g$ does.
   - *Helped by* [How do you count orbits when the stabilisers differ?](#orbit-counting): The projection onto the vectors that nothing moves, whose trace counts orbits.
   - *Leads to* [Why has a symmetric rule so few free numbers?](#complete-reducibility): The average is a map that commutes with the group. Which maps do so if nothing can be split?
   - *Leads to* [Why do coprime orders always split?](#cocycle): The same average, taken over the errors of a choice of representatives, shows that a normal abelian subgroup has a complement if its order and its index have no common divisor.
   - *Leads to* [What is left of simplicity?](#modular-reps): If the order is zero in the field, kept subspaces remain, but complements may be missing.
   - *For the writer:* Modulo $2$ the lists $(0,0)$ and $(1,1)$ are both the constant ones and those with sum zero. So the two parts of the opening fall on each other, and this is the example that refuses to split. Keep it in the margin through the whole proof and ask at each line whether it still holds. Then do the average with numbers. For three places take the projection onto the lists with sum zero that takes the whole sum away from the third place. It does not commute with the permutations. Its six conjugates take the sum away from one of the three places, two of them from each, and the average takes a third of it from every place. The reader sees the formula before it is written. Give the general proof with one picture in words. Each conjugate is again a projection onto the same subspace, because the group keeps this subspace. An average of projections onto one subspace is a projection onto it. And a group element only changes the order of the summands. The second proof averages a scalar product and takes the vectors at right angles. Compare the two in one paragraph. The first needs only division, and the second needs positivity but shows more, namely that every finite group of real matrices consists of orthogonal ones in a suitable basis. The wrong turn is that the complement is determined. If the group acts by signs alone, every line can be split off in many ways. Picture: three skew lines beside a plane and their average. Close with x.grp.extensions.representations-and-maschke.14.
2. **Why has a symmetric rule so few free numbers?** 4 atoms.
   - *Answer:* Because it must commute with the group, and between pieces that cannot be split almost nothing commutes. A map that commutes with the group has a kernel and an image that the group keeps. So between two such pieces it is zero or invertible. Over the complex numbers, or any field in which every polynomial that is not constant has a root, it is a number on each piece, if the piece has finite dimension. It follows that for a finite abelian group all pieces are lines.
   - *Opening:* Three towns are joined by roads. A rule computes from three numbers, one for each town, three new ones, and it is linear. If the towns are renamed, the rule stays the same. How many numbers must one know to know the rule? And for a hundred towns?
   - *Afterwards the reader can* count the free numbers of a matrix that commutes with a given action
   - *Afterwards the reader can* show that a map between two pieces is zero or invertible
   - *Afterwards the reader can* explain why commuting operators of finite order have a common basis of eigenvectors over the complex numbers, and why not over the real ones
   - *Needs* [Can what a group keeps always be split off?](#complete-reducibility): Actions of finite groups split into pieces.
   - *Needs* [Which lines does a map keep?](linear.md#invariant): Eigenvectors, and that a complex matrix has one.
   - *Helped by* [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral): Operators that commute share eigenvectors.
   - *Leads to* [What does a group become if one may also add?](#complete-reducibility): Knowing what commutes with an action, can one find the action itself?
   - *Leads to* [Why are characters orthogonal?](#characters): Average an arbitrary linear map between two different pieces. The result commutes with the group, so it is zero. Written out in coordinates this gives equations between the traces.
   - *Leads to* [What does Schur's lemma say of a ring?](rings.md#semisimple): The same argument for modules over any ring gives a ring in which every element except zero is invertible.
   - *For the writer:* Do the towns by hand. A rule that does not notice names has one number on the diagonal and one beside it. So two numbers are enough, for three towns and for a hundred. Then ask why two. The lists split into the constant ones and those with sum zero. On each part the rule is a multiple, and these are the two numbers. This needs that the part with sum zero cannot be split. The example shows it for three towns. For a hundred say it without proof, since the direct calculation of the matrix has already given the answer. Schur's lemma has two halves with different reasons. The first uses only that kernel and image are kept, and it holds over every field. For the second one takes an eigenvalue $\lambda$ and looks at $T-\lambda$, which commutes too and is not invertible. So it is zero. Let the reader find this step. The wrong turn is that only numbers commute. Turns of the real plane by a third commute with all turns, and no real line is kept. There is no eigenvalue, and the step fails exactly there. Over the complex numbers the plane splits into two lines. For abelian groups let the group itself play the role of the commuting maps. Each element acts as a number on each piece, so each piece is a line. Finish with a sentence on physics. If a molecule has a symmetry, the matrix of its vibrations commutes with the group, and equal frequencies come from pieces of dimension more than one. Picture: a square of matrix entries with two colours. Close with x.grp.extensions.representations-and-maschke.11.
3. **What does a group become if one may also add?** 1 atoms.
   - *Answer:* Over the complex numbers, a product of rings of matrices. There is one ring for each kind of piece, and its size is the dimension of the piece. So the squares of the dimensions add up to the order of the group, and there are as many kinds of pieces as conjugacy classes. The reason is that a group acting on itself contains every kind of piece, each as often as its dimension.
   - *Opening:* Take the six permutations of three things and allow sums with complex coefficients, such as $2g-3h$. They are multiplied by multiplying out. This is a ring of dimension six in which one cannot always cancel. The rings of matrices of sizes $1$, $1$ and $2$ have together the dimension $1+1+4=6$. Is this an accident?
   - *Afterwards the reader can* find the dimensions of all pieces for a small group from its order and its classes
   - *Afterwards the reader can* find how often each piece occurs when a group acts on itself
   - *Afterwards the reader can* explain why the number of kinds of pieces is the number of conjugacy classes
   - *Needs* [Can what a group keeps always be split off?](#complete-reducibility): Every action of a finite group on a complex space of finite dimension splits into pieces.
   - *Needs* [Why has a symmetric rule so few free numbers?](#complete-reducibility): Between different pieces nothing commutes, and on one piece only numbers do.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Conjugacy classes.
   - *Needs* [What inside a ring shows that it is a product?](rings.md#split-ring): How a ring shows that it is a product.
   - *Leads to* [When does a group algebra fall apart?](rings.md#semisimple): Over other fields rings with division take the place of the complex numbers.
   - *Leads to* [How is a character table filled in?](#characters): As many kinds of pieces as classes, so the traces fill a square table.
   - *Leads to* [How many characters has a finite abelian group?](#duality-ab): For an abelian group all rings of matrices have size one, and the algebra is a product of $|G|$ copies of the complex numbers. This is the finite Fourier transform.
   - *For the writer:* Begin with the smallest case. For the group with two elements $\frac12(1+t)$ and $\frac12(1-t)$ are idempotents with product zero, and the algebra is $\mathbb C\times\mathbb C$. Here one already sees where one divides by the order of the group. The proof needs one unusual idea. A ring can be found again from the maps that commute with its left multiplications, because these are the right multiplications. Say it first for the group. A map from the group to itself that commutes with all multiplications from the left is a multiplication from the right. Then the same with sums. Now count in two ways. A homomorphism from the group algebra to a piece $V$ may send the element $1$ anywhere, so there are $\dim V$ independent ones. By Schur's lemma their number is also how often $V$ occurs. This is the heart, so give it a line of its own. For the number of kinds compare the centres. The centre of a ring of matrices consists of the numbers, and an element of the group algebra is central exactly if its coefficients are constant on classes. The wrong turn is that the algebra knows the group. The two non-abelian groups with eight elements both have five classes and four homomorphisms to the numbers, so both give $1+1+1+1+4=8$ and the same algebra. State this as a warning and let the reader check the numbers. Picture: a square of side six with blocks of sizes $1,1,2,2$ on the diagonal. Close with x.grp.chars.order-p-cubed.
4. **What does averaging prove, and over what may one average?** *(bridge)* 9 atoms.
   - *Answer:* An average turns something that depends on a choice into something that the group keeps. It gives kept complements, kept scalar products, invariant polynomials and invariant ways to measure. One can average over a finite group if its order can be divided by, over a compact group because it has exactly one invariant mean for continuous functions, and over some infinite groups without any topology, such as all soluble ones. Then the mean is found by a choice, and it speaks only about bounded functions. This is why the integers have a mean and still have actions that do not split.
   - *Opening:* The integers act on the plane, $n$ by $(x,y)\mapsto(x+ny,y)$. The line $y=0$ is kept, and no other line is. So this action does not split. But for a bounded sequence of numbers one can form averages over longer and longer stretches. If one can average over the integers, why does the proof for finite groups fail?
   - *Afterwards the reader can* say what was averaged in a proof and which property of the mean was used
   - *Afterwards the reader can* decide whether a proof by averaging carries over to an infinite group
   - *Afterwards the reader can* tell apart means that are unique, means that exist by choice, and groups that have none
   - *Needs* [Can what a group keeps always be split off?](#complete-reducibility): The average of a projection over a finite group.
   - *Needs* [How do you count orbits when the stabilisers differ?](#orbit-counting): The average number of fixed points.
   - *Leads to* [Why are there finitely many generators?](rings.md#invariants): The average of a polynomial over a finite group is invariant, and taking the average is a projection onto the invariants that respects multiplication by them. This is what makes finitely many of them generate the rest.
   - *Leads to* [When does a group algebra fall apart?](rings.md#semisimple): In the group algebra the sum of all elements plays the role of the average. For Hopf algebras there is an element of this kind too, and all modules split exactly if a certain number belonging to it is not zero.
   - *Leads to* [Which groups refuse to be averaged over?](#amenable): A free group on two letters has no mean, and from this one gets the paradox of the ball.
   - *Leads to* [When are there no exceptions at all?](dynamics.md#ergodic): A continuous map of a compact space always has an invariant mean. If it has only one, the averages along every orbit converge to it.
   - Joins: [When do finitely many invariants suffice?](rings.md#invariants) · [When does every module fall into simple ones?](rings.md#semisimple) · [Which infinite groups can be averaged over?](#amenable) · [When does the average over time equal the average over space?](dynamics.md#ergodic)
   - *For the writer:* The page has a table as its skeleton. The rows are finite groups, compact groups, soluble groups and a single map of a compact space. The columns are what one averages, why the mean exists, whether it is unique, and what one gets. Fill it with the reader row by row and link every theorem. Nothing long is proved here. Then return to the opening, which is the point of the page. Conjugate the projection $(x,y)\mapsto(x,0)$ by the element $n$. It becomes $(x,y)\mapsto(x-ny,0)$, and these entries are not bounded in $n$. A mean for bounded functions says nothing about them. For a compact group the entries are continuous, so bounded, and the proof goes through word by word. The wrong turn is that a mean is a sum over the group divided by its order. For the integers each finite set has mean zero, and still the whole has mean one. So means need not respect infinite sums, and this is the price. State what kind of average is used at each place. For finite groups a sum, for continuous functions on a compact group a linear map that is positive on every function $f\ge0$ other than zero, and for sets of integers only additivity for two sets. The uniqueness in the compact case is worth a line, because it makes the left mean equal to the right one. Picture: three machines with an arbitrary thing going in and a kept thing coming out. Close by asking for a mean on the finite subsets and their complements in the integers, and why it does not answer the question for all sets.

<a id="characters"></a>

### Why does the trace remember the whole representation?

One trace says little. But the traces of all powers of an element give all its eigenvalues, and the average over the group is the dimension of the space of vectors that nothing moves. Apply this average to the maps between two representations. For irreducible ones it is $0$ or $1$, so their characters are perpendicular, and the list of traces determines the representation. The irreducible characters fill a square table. It shows all normal subgroups, its entries are whole algebraic numbers, and it counts the solutions of some equations in the group.

*What belongs here.* A reading belongs if it asks what the traces of a complex representation of a finite group know or count. How the representations of a subgroup produce those of the group, the tables of the symmetric groups and of matrix groups, and other fields have inquiries of their own.

1. **What does the sum of a diagonal know?** 4 atoms.
   - *Answer:* For an element $g$ of order $n$ the trace is a sum of $n$th roots of unity, one for each eigenvalue. The traces of $e,g,g^2,\dots,g^{n-1}$ together say how often each root occurs. And the average of the traces over the whole group is the dimension of the space of vectors that no element moves.
   - *Opening:* A complex matrix $M$ has seven rows. You know that $M^3=1$ and that its trace is $1$. Nothing else is told. Find its eigenvalues, with the number of times that each occurs. Then try the same for a matrix with two rows, $M^4=1$ and trace $0$.
   - *Afterwards the reader can* find the eigenvalues of a matrix of finite order from the traces of its powers
   - *Afterwards the reader can* find the dimension of the space of fixed vectors by an average
   - *Afterwards the reader can* say what it means if the absolute value of a trace is as large as the dimension
   - *Needs* [Can what a group keeps always be split off?](#complete-reducibility): An average over a finite group gives something that commutes with the group, and every action splits into irreducible parts.
   - *Needs* [Why has a symmetric rule so few free numbers?](#complete-reducibility): For a finite commutative group all irreducible parts are lines.
   - *Needs* [Which lines does a map keep?](linear.md#invariant): Eigenvalues and eigenvectors. The page adds that the trace is the sum of the eigenvalues, each as often as it occurs.
   - *Leads to* [Why are characters orthogonal?](#characters): The average counts fixed vectors. Which fixed vectors tell two representations apart?
   - *Leads to* [How are invariants counted?](rings.md#invariants): The same average, for the action on the polynomials of each degree, counts the invariant polynomials.
   - *For the writer:* The eigenvalues are roots of unity, and this carries the page. In the first case let $1,\omega,\omega^2$ occur $a,b,c$ times. Since $1+\omega+\omega^2=0$ is up to a factor the only relation between them with rational coefficients, $a-1=b=c$, and $a+b+c=7$ gives $3,2,2$. The wrong turn is that dimension and trace are always enough. For $M^4=1$ the matrices with the eigenvalues $1,-1$ and $i,-i$ both have the trace $0$, and the trace of $M^2$ decides. That the average of the matrices themselves is a projection to the fixed vectors is proved here, and its trace is the dimension. In general the number of times that $\zeta$ occurs is $\frac1n\sum_k\chi(g^k)\zeta^{-k}$. This is the theorem on fixed vectors for the cyclic group, after each $g^k$ has been multiplied by $\zeta^{-k}$. For a permutation of points the trace is the number of fixed points, so the average of the fixed points is the number of orbits, which the reader may know. The picture shows roots of unity as arrows laid end to end. They reach their full length only if all point the same way. Close with $\texttt{x.grp.extensions.characters.07}$.
2. **Why are characters orthogonal?** 4 atoms.
   - *Answer:* Take two representations $V$ and $W$. The function $\overline{\chi_V}\,\chi_W$ is the character of the space of linear maps from $V$ to $W$, and its average is the dimension of the space of those maps that commute with the group. For irreducible $V$ and $W$ Schur's lemma says that this is $1$ or $0$. So the number of times that an irreducible part occurs is an inner product, and representations with equal characters are isomorphic.
   - *Opening:* The group of the six permutations of three points also acts on the nine ordered pairs of points, and so on a space with nine dimensions, by six matrices with together $486$ entries. You see only the six traces. They are $9$ for the identity, $1$ for each of the three exchanges, and $0$ for the two cycles. The group has three irreducible representations. On one line all elements act as $1$, with the traces $1,1,1$. On another line the exchanges act as $-1$, with the traces $1,-1,1$. The third is a plane with the traces $2,0,-1$. How often does the plane occur in the space of dimension nine? Find the answer, and then look for a way to get it without finding the two other numbers.
   - *Afterwards the reader can* split a representation into its kinds of parts without finding a single subspace
   - *Afterwards the reader can* test whether a representation is irreducible
   - *Afterwards the reader can* use the character of the group acting on itself
   - *Needs* [What does the sum of a diagonal know?](#characters): The average of a character is the dimension of the space of fixed vectors.
   - *Needs* [Why has a symmetric rule so few free numbers?](#complete-reducibility): Schur's lemma, and the action on the space of linear maps.
   - *Helped by* [What does a tensor product do to maps?](linear.md#tensors): The trace of the action on linear maps is a product of two traces.
   - *Leads to* [How is a character table filled in?](#characters): The irreducible characters are perpendicular. Are there enough of them to fill a square?
   - *Leads to* [What are the pure waves on a group?](#compact-groups): For a compact group the sum becomes an integral, and the characters are orthonormal again.
   - *Leads to* [What are the orthogonality relations for?](#duality-ab): For a commutative group all irreducible characters have degree one, and the relations become those between waves.
   - *For the writer:* One idea carries the page. Three equations for three unknown numbers solve the opening, but for a group with a hundred kinds of parts one wants each number by itself. To compare two spaces, look at the maps between them and count those that commute with the group. The nine dimensions are two trivial lines, one line on which exchanges act as $-1$, and three planes. The first wrong turn is to add over the three classes instead of the six elements, since a character is constant on classes. This gives $\frac53$ for the norm of the plane, and problem $\texttt{x.grp.extensions.characters.10}$ stands here. The second one is to use the test with norm one over the real numbers. A third of a turn of the real plane keeps no line, and the norm is $2$. The step that fails is the number in Schur's lemma. The proof with matrix entries is told in one paragraph. It shows more. If the matrices are chosen unitary, all their entries are perpendicular as functions on the group, and this is the form that is used for compact groups. The group acting on itself has the character $|G|$ at $e$ and $0$ elsewhere, so each irreducible part occurs as often as its degree. The picture has three perpendicular arrows in space for $S_3$, with the columns stretched by the square roots of the class sizes. Close with the first two parts of $\texttt{x.grp.extensions.characters.17}$.
3. **How is a character table filled in?** 3 atoms.
   - *Answer:* Some rows can be seen: homomorphisms to numbers, the fixed points of an action less one, if the norm is then one, and the rotations of a solid. Others arise from these by a change of names or by multiplication with a row of degree one. The rest follows because rows are perpendicular, and columns too.
   - *Opening:* The $60$ rotations of an icosahedron form a group with five classes. So it has five irreducible representations, and the squares of the five dimensions add up to $60$. One of them is $1$. Find the other four. There is only one answer. One of the dimensions belongs to the space in which the solid stands. Where are the others? And for a turn by a fifth, what are the traces in the five spaces?
   - *Afterwards the reader can* complete a character table from a few rows
   - *Afterwards the reader can* find a row from an action on points or from a solid
   - *Afterwards the reader can* read the sizes of the classes from the columns
   - *Needs* [Why are characters orthogonal?](#characters): Rows are perpendicular, and a character with norm one is irreducible.
   - *Needs* [What does a group become if one may also add?](#complete-reducibility): There are as many irreducible representations as classes, and the squares of their dimensions add up to the order of the group.
   - *Needs* [Does the order of the factors matter, and how much?](#solvable): The commutative quotient by the subgroup of the commutators.
   - *Needs* [Can one watch less of an icosahedron and still see a group?](#larger-specimens): The rotations of the solid are the even permutations of five things, and they form five classes.
   - *Leads to* [What does a whole class of conjugate elements do?](#characters): The first rows always came from an action that one could see. Is there a way that needs no such luck?
   - *Leads to* [Which do not?](#finite-lie-reps): For the two by two matrices over a finite field the visible rows are not all, and the others have to be constructed.
   - *For the writer:* The table of the icosahedron is the thread of the page, and it is filled in front of the reader. The dimensions are $1,3,3,4,5$. A turn by the angle $\theta$ has the trace $1+2\cos\theta$, and for a fifth and two fifths of a turn these are the two numbers $\varphi$ and $1-\varphi$ with the sum $1$ and the product $-1$. The wrong turn is to look for the second space of dimension $3$ by looking at the solid from another side. A change of the basis changes no trace. The second one uses the same sixty matrices with other names. An element that acts by a fifth of a turn in the first acts by two fifths in the second. Why does an odd permutation of the names give something new, and an even one not? The dimension $4$ comes from five points, and the last row from the group acting on itself. Then the reader looks down the columns. The squares in them add up to $60,4,3,5,5$, and different columns are perpendicular. This is proved by computing one trace twice, on the group and on the blocks of matrices. So the table knows the sizes of the classes. Rows of degree one come at the end, with $S_4$, which has two of them. The icosahedron has only one, since every rotation of it is a product of commutators. The picture has the icosahedron with a fifth and with two fifths of a turn, beside the two columns with the golden ratio. Close with $\texttt{x.grp.extensions.characters.03}$, for which the page gives the four classes of $A_4$ and its subgroup of commutators.
4. **What does a whole class of conjugate elements do?** 2 atoms.
   - *Answer:* Add all elements of a class. The sum commutes with the group, so on each irreducible representation it acts as a number. These numbers are algebraic integers. They satisfy the equations by which the classes multiply, and there are no other solutions in which the class of the identity has the number $1$. So the multiplication of the classes gives the whole character table, without any representation in sight.
   - *Opening:* In the group of the six permutations of three points let $t$ be the sum of the three exchanges and $c$ the sum of the two cycles. If one multiplies out, one finds $t^2=3e+3c$, $tc=2t$ and $c^2=2e+c$. Check this. Now read $t$ and $c$ as unknown numbers and $e$ as $1$, and solve the three equations. How many solutions are there? Compare them with the character table of the group.
   - *Afterwards the reader can* compute the number by which a class acts
   - *Afterwards the reader can* find a character table from the multiplication of the classes
   - *Afterwards the reader can* explain why a number such as $\frac{12\varphi}3$ is whole although $\frac\varphi3$ is not
   - *Needs* [How is a character table filled in?](#characters): The table of the icosahedron, and what a character table is.
   - *Needs* [Why are characters orthogonal?](#characters): The three characters of the group of three points.
   - *Needs* [Why has a symmetric rule so few free numbers?](#complete-reducibility): What commutes with an irreducible representation is a number.
   - *Needs* [What does a group become if one may also add?](#complete-reducibility): The group algebra, and that its centre has the sums over the classes as a basis.
   - *Needs* [Which numbers deserve to be called whole?](numbers.md#whole-numbers): An eigenvalue of a matrix with integer entries is an algebraic integer, and these numbers form a ring.
   - *Leads to* [What does the table know about the group, and what has it lost?](#characters): The table and the multiplication of the classes know the same. How much of the group is this?
   - *Leads to* [What do characters count?](#characters): A product of classes becomes a product of numbers. What can be counted in this way?
   - *Leads to* [Which numbers can be degrees?](#characters): The number of a class is whole. What does this say about the dimensions?
   - *For the writer:* The three solutions carry the page. From $c^2=2+c$ one gets $c=2$ and $t=\pm3$, or $c=-1$ and $t=0$. These are the sizes of the classes times the values divided by the degree, for the three rows. The wrong turn is to expect that the value divided by the degree is already whole, because the value is. For a fifth of a turn of the icosahedron $\frac\varphi3$ is not whole, and only the size $12$ of the class makes $4\varphi$, a root of $x^2-4x-16$. That each row gives a solution is one line. The converse direction is one line too. The numbers of the classes, written as lists with one entry for each row, are linearly independent, so the table determines how the classes multiply. That there are no others needs the centre of the group algebra, which is a product of lines, and a homomorphism to the numbers can see only one of them. The picture shows the multiplication table of the classes of $S_3$ and the three points in the plane that solve it. Close with $\texttt{x.grp.rows.a4-from-classes}$, where the table that closed the last page comes out of multiplication alone, and the cube roots of unity appear although nobody looked for them.
5. **What does the table know about the group, and what has it lost?** 4 atoms.
   - *Answer:* It knows the order, the centre and all normal subgroups, and it knows which classes contain the inverses of their elements. In general it does not know in which class the square of an element lies. If one adds this, one can count square roots, and one sees which representations can be written with real matrices. Even then the table does not always determine the group.
   - *Opening:* The symmetries of a square and the eight quaternions $\pm1,\pm i,\pm j,\pm k$ form two groups with eight elements. Both have five classes. Fill in the two tables and compare them. In the first group six elements satisfy $x^2=e$, and in the second only two. Where in the tables do you see this?
   - *Afterwards the reader can* list all normal subgroups from a character table
   - *Afterwards the reader can* decide from the table whether a group is simple
   - *Afterwards the reader can* count the square roots of an element, if the classes of the squares are known
   - *Needs* [How is a character table filled in?](#characters): The table and its columns.
   - *Needs* [What does a whole class of conjugate elements do?](#characters): The table determines how the classes multiply.
   - *Needs* [What does the sum of a diagonal know?](#characters): A character has its value at the identity only at elements that act as the identity, and the value at the inverse is the complex conjugate.
   - *Leads to* [What do the solids have to do with it?](algebra.md#lie-classification): The rotation groups of the solids are covered by groups of matrices with two rows that are twice as large. Multiply the rows of their tables by the row of degree two. This draws a graph, and these graphs return elsewhere.
   - *Leads to* [Where do the irreducible ones live?](#symmetric-reps): In a symmetric group each class contains the inverses of its elements, so all entries are real. More is true there, since all representations can be written with rational numbers.
   - *For the writer:* Two tables that are the same and two groups that are not carry the page. The wrong turn is to argue that a character determines its representation, so equal tables give equal groups. That theorem compares two representations of one group. Between two groups the table gives a bijection of the classes. It even respects how the classes multiply, but it does not come from a bijection of the elements that respects products. One thing that is missing is the map from the class of $x$ to the class of $x^2$. Even with this map the group is not always determined. The two non-commutative groups with $27$ elements have the same table and the same squares of classes. With the squares the average $\nu(\chi)$ of the values at the squares is $1$ for the square and $-1$ for the quaternions in the row of degree $2$, and the count of the square roots of $e$ gives $4+2=6$ and $4-2=2$. For $A_5$ no row except the first has its degree a second time, so the group is simple, and this is read off in a second. The proof needs symmetric and alternating bilinear forms, and the page recalls them in a line. The theorem on the real rows is proved with two permutation matrices with the same trace. It shows again how much a trace knows. That the powers of one faithful row contain all rows is told with the table of $S_4$, and its proof is linked. The picture has one table and two families of arrows above it, from each class to the class of the squares. Close with the last part of $\texttt{x.grp.extensions.characters.09}$, on the normal subgroups of $S_4$, and with $\texttt{x.grp.extensions.characters.08}$, on the rows that are zero outside the centre.
6. **What do characters count?** 5 atoms.
   - *Answer:* Solutions of equations in the group. On each irreducible representation a class acts as a number, so a product of classes becomes a product of numbers, and the regular character reads off the coefficient. In this way the table counts products of factors from given classes, commutators, and the homomorphisms from the group of a surface with handles. If one also knows the classes of the squares, it does the same for surfaces with crosscaps.
   - *Opening:* Four cards lie in a row. Two cards chosen at random change places, and this is done four times. In how many of the $6^4=1296$ ways are the cards back in order? After an even number of exchanges only $12$ orders are possible, so one expects about $\frac{1296}{12}=108$. Count with one, two and three exchanges first, and then decide whether $108$ is right. And how would you count for ten exchanges?
   - *Afterwards the reader can* count the ways to write an element as a product of elements from given classes
   - *Afterwards the reader can* decide from the table whether an element is a commutator
   - *Afterwards the reader can* count the solutions of an equation with several commutators
   - *Needs* [What does a whole class of conjugate elements do?](#characters): The number by which a class acts.
   - *Needs* [Why are characters orthogonal?](#characters): The character of the group acting on itself.
   - *Needs* [What does the table know about the group, and what has it lost?](#characters): The average over the squares that belongs to a row.
   - *Helped by* [What is the group of a union?](topology.md#van-kampen): The group of a surface has the letters of a polygon as generators and one relation.
   - *Leads to* [How large can a set be if it contains no product of two of its elements, equal or not?](#characters): The table counts the solutions of $xy=z$ in classes. What can one say for sets that are not classes?
   - *Leads to* [How does one tell two surfaces apart?](topology.md#surfaces): The counts depend only on the surface. Taken for all finite groups together, they show how many handles or crosscaps it has.
   - *Leads to* [What does it forget last?](probability.md#chains): The quotients of the values at an exchange by the degrees are the eigenvalues of the random exchanges. The $-1$ of the sign shows that exchanges alone never mix the cards.
   - *For the writer:* There are $120$ ways, since each of the six exchanges is reached by $20$ ways with three exchanges. To each of the three double exchanges lead $104$ ways, and to each of the eight cycles of three letters $108$, and $120+3\cdot104+8\cdot108=1296$. That parity is the only thing a shuffle remembers is the wrong turn. For ten exchanges counting by hand stops, and here the page begins. In the right coordinates a product of classes is a product of numbers, and the regular character gives the coefficient in two lines. For an even number $k$ of exchanges there are $\frac{6^k}{24}(2+18\cdot3^{-k})$ ways. So parity is remembered for ever, and all the rest is forgotten like $3^{-k}$. The sum of all commutators is a number on each irreducible representation too, and this gives the test for commutators. The older proofs in the library go through inner products, and they are linked. The last part is about surfaces. For a surface with $g$ handles the number of homomorphisms is $|G|\sum(|G|/\chi(e))^{2g-2}$. For $g=0$ the same formula gives $1$, because the squares of the degrees add up to the order. For $g=1$ it is the number of commuting pairs. Crosscaps take one paragraph. No surface with handles tells the two groups with eight elements of the page on the table apart. One crosscap does, since it counts the solutions of $x^2=e$, two do not, and three do again, with $288$ against $224$. If the reader has not met the group of a surface, the equations stand for themselves. The picture is an octagon whose sides are glued to a surface with two handles. Close with $\texttt{x.grp.chars.commutators-a5}$.
7. **Which numbers can be degrees?** 3 atoms.
   - *Answer:* Only divisors of the order of the group, and none larger than the index of a commutative subgroup. The reason for the first is that $|G|$ divided by the degree is a sum of products of whole algebraic numbers. In a group of odd order all degrees are odd, and so the order alone fixes the number of classes up to multiples of sixteen.
   - *Opening:* A group with $21$ elements that is not commutative has five classes of conjugate elements. So it has five irreducible representations, and the squares of their dimensions add up to $21$. Find the dimensions. Now look at more such groups. Those with $27$, $39$, $55$ and $57$ elements have $11$, $7$, $7$ and $9$ classes. Subtract the number of classes from the number of elements, also for $21$. What do you see? Is it the same for the non-commutative groups with $6$, $8$ and $12$ elements that you know?
   - *Afterwards the reader can* find all possible lists of degrees for a small order
   - *Afterwards the reader can* bound the degrees by a commutative subgroup
   - *Afterwards the reader can* predict the number of classes in a group of small odd order
   - *Needs* [What does a whole class of conjugate elements do?](#characters): The number by which a class acts is an algebraic integer.
   - *Needs* [What does a group become if one may also add?](#complete-reducibility): There are as many irreducible representations as classes, and the squares of their dimensions add up to the order.
   - *Needs* [Why are characters orthogonal?](#characters): An irreducible character other than the trivial one has the average zero.
   - *Needs* [Which numbers deserve to be called whole?](numbers.md#whole-numbers): A rational number that is an algebraic integer is an integer.
   - *Helped by* [How likely is it that two elements commute?](#orbit-counting): The number of classes counts the commuting pairs.
   - *Leads to* [Where must a trace be zero?](#characters): The number that a class gives is whole. What if its size has no common prime with the degree?
   - *Leads to* [What do two subgroups do to an induced representation?](#induction): For a commutative normal subgroup the degree even divides the index. This is a theorem of Itô, and the comparison with a normal subgroup is the first step to it.
   - *For the writer:* The dimensions are $1,1,1,3,3$. The degree is another word for the dimension. The differences are $16$, $16$, $32$, $48$ and $48$, and they are the sums of the numbers $d^2-1$ over all degrees $d$. For $S_3$, $D_4$ and $A_4$ they are $3$, $3$ and $8$, so it matters that the order is odd. The word whole carries the page. The quotient of $|G|$ by the degree is written with numbers that are whole, and a rational number that is whole in this sense is an integer. The wrong turn is that every list of divisors with the right sum of squares occurs. Ten ones and a two give $14$, and $2$ divides $14$. But ten rows of degree one mean that the commutators generate a subgroup of index $10$, and $10$ does not divide $14$. A second one is that the degree divides the index of every commutative subgroup, and $A_5$ refutes it with $5$ and $12$. For odd order only the first row is real. The others come in pairs of equal odd degree, and an odd square is one more than a multiple of $8$. So a non-commutative group with $21$ elements has $5$ classes, before anybody has looked at it. The picture has $21$ dots, three single ones and two squares of nine. Close with $\texttt{x.grp.extensions.characters.13}$, and for more with $\texttt{x.grp.extensions.characters.05}$.
8. **Where must a trace be zero?** 4 atoms.
   - *Answer:* An irreducible character of degree above one is zero at some element. If the size of a class and the degree have no common prime, the character is zero on this class, or the class acts by numbers. Both come from the fact that a whole number other than zero cannot be smaller than one.
   - *Opening:* The page prints the tables of $S_3$, $D_4$, $A_4$, $S_4$ and $A_5$. Look at the rows of degree above one. Each of them contains a $0$. A value is a sum of roots of unity. Such a sum can be $0$, but nothing seems to force it. Is this an accident of small groups? Then look at $A_5$ alone and write the size of the class and the degree beside each $0$.
   - *Afterwards the reader can* predict zeros in a table before it is known
   - *Afterwards the reader can* prove that a value is an integer from the powers of an element
   - *Afterwards the reader can* pass from one value to the product of its conjugates
   - *Needs* [What does a whole class of conjugate elements do?](#characters): The number by which a class acts is an algebraic integer.
   - *Needs* [How is a character table filled in?](#characters): The tables of the examples.
   - *Needs* [Why are characters orthogonal?](#characters): The squares of the absolute values in a row have the average one.
   - *Needs* [What does the sum of a diagonal know?](#characters): Values are sums of roots of unity.
   - *Needs* [Which numbers deserve to be called whole?](numbers.md#whole-numbers): A rational number that is an algebraic integer is an integer.
   - *Needs* [When are two permutations conjugate?](#cycles): Permutations with the same cycle lengths are conjugate. So a permutation is conjugate to its powers with coprime exponents.
   - *Needs* [What does a group of automorphisms fix?](fields.md#galois): A number that all symmetries of a Galois extension of the rational numbers fix is rational.
   - *Needs* [Which square roots hide in a regular polygon?](fields.md#galois): The symmetries of the field that a root of unity generates.
   - *Helped by* [What do ordinary integers know about a larger number?](numbers.md#whole-numbers): The product of all conjugates of an algebraic integer is an integer.
   - *Leads to* [What do representations prove about orders?](#no-simple-order): A class whose size is a power of a prime and greater than one. The columns give a row other than the first whose degree is prime to it and whose value on the class is not zero, and then the class acts by numbers.
   - *For the writer:* That there is no whole number between $0$ and $1$ carries the page, and why every row of degree above one has a zero is its main question. All proofs use the images of a value under the symmetries of a field of roots of unity. If all images are equal, the value is an integer, and in any case their product is. That there are all these symmetries is quoted openly. The wrong turn is that the average of a character is $0$, so positive and negative values must cross zero. Values are separate numbers, and $1,-1$ has the average $0$ without a zero. What perpendicularity gives is that the squares of the absolute values have the average $1$, while the first is at least $4$. So some values are smaller than $1$. Now take together the generators of one cyclic subgroup. The product of their values is an integer. If it is not $0$, the average of the squares over them is at least $1$, because an arithmetic mean is not smaller than the geometric one, and the total is too large. The second theorem explains all zeros of $A_5$, since in a simple group that is not commutative no element except $e$ acts as a number in a row of degree above one. The pairs of class size and degree are $20,3$ twice, $15,4$, and $12,5$ twice. A second wrong turn is that coprime numbers always give a zero. In $S_4$ the row of degree $2$ has the value $2$ on the class with three elements, because this class acts as the identity. And for $S_4$ the theorem does not explain all zeros, since the row of degree $2$ is zero on both classes with six elements, and in $D_4$ it explains none. The same symmetries of roots of unity show that all entries for the symmetric groups are integers. The picture is the table of $A_5$ with its zeros marked. Close with $\texttt{x.grp.rows.zeros-from-sizes}$, where the reader predicts zeros in a table that nobody has shown.
9. **How large can a set be if it contains no product of two of its elements, equal or not?** *(tangent)* 2 atoms.
   - *Answer:* Never larger than half of the group, and the odd permutations show that half is possible. If all irreducible representations except the trivial one have a dimension of at least $d$, and $d$ is large, much less room is left. Any three sets with $|A||B||C|>|G|^3/d$ contain $a,b,c$ with $ab=c$.
   - *Opening:* Half of all permutations are odd, and the product of two odd permutations is never odd. So there is a set with half of all elements that contains no product $ab$ of its elements, also not for $a=b$. Consider now the matrices with two rows and determinant $1$ over the integers modulo a prime $p$. Show that a coset of a subgroup, other than the subgroup itself, is always such a set. For $p=2$, $3$ and $5$ one gets in this way a half, a third and a fifth of all elements. Is there a number, perhaps $\frac1{100}$, such that for every $p$ there is a set with at least this share?
   - *Afterwards the reader can* bound a set without products from the smallest degree
   - *Afterwards the reader can* bound the smallest degree from below by the eigenvalues of one element
   - *Afterwards the reader can* explain why an eigenvalue has to occur often if a group commutes with the map
   - *Needs* [What does the sum of a diagonal know?](#characters): Eigenvalues of the elements of a group.
   - *Needs* [Can what a group keeps always be split off?](#complete-reducibility): Every eigenspace that the group keeps splits into irreducible parts.
   - *Needs* [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral): A selfadjoint map has an orthonormal basis of eigenvectors.
   - *Leads to* [Which sums are all different?](numbers.md#additive): A finite set of nonzero integers always has a part without sums that is larger than a third. In groups such a guarantee fails.
   - *Leads to* [Which do not?](#finite-lie-reps): The bound $\frac{p-1}2$ is reached. Which representations are so small, and where do they come from?
   - *For the writer:* Repetition carries the page. Multiplying by a set $A$ is a linear map $L$ that commutes with the group acting from the other side. So does $L^*L$, whose eigenvalues are not negative and whose trace is only $|G||A|$. Away from the constants each eigenvalue occurs at least $d$ times, so the trace has no room for a large one. The wrong turn is to go on with cosets. A subgroup of index $n>1$ gives an action on $n$ points and so a representation of dimension $n-1$ without fixed vectors. So $n-1$ is at least the smallest degree, and the share $\frac1n$ tends to $0$. The theorem says that the share of every other set without products tends to $0$ too. The smallest degree is at least $\frac{p-1}2$, because a shear is conjugate to its powers with square exponents, so one eigenvalue $\zeta$ brings all $\zeta^{a^2}$. For $p=1009$ this is $504$, which is more than $7^3$, so a set without products has less than a seventh of all elements. For large $p$ any fixed share is impossible. The picture is a square of zeros and ones, with a mark where $xy^{-1}$ lies in $A$. Close with $\texttt{x.grp.rows.half-without-products}$.

<a id="induction"></a>

### How do the representations of a subgroup produce those of the group?

1. **What is adjoint to restriction?** 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](#characters)
2. **What do two subgroups do to an induced representation?** 3 atoms.
   - *Needs, traced:* [Why has a symmetric rule so few free numbers?](#complete-reducibility) · [What is adjoint to restriction?](#induction)
3. **Do small subgroups give everything?** 3 atoms.
   - *Needs, traced:* [What is adjoint to restriction?](#induction) · [What do two subgroups do to an induced representation?](#induction)
4. **What do characters prove about groups that counting does not?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Why do all the cosets of a subgroup have the same size?](#fibres) · [What does a group learn by conjugating itself?](#fixed-points) · [What is adjoint to restriction?](#induction) · [What do representations prove about orders?](#no-simple-order) · [Do nested commutators always come to an end?](#solvable) · [Which numbers of elements allow only solvable groups?](#solvable) · [Why is there a subgroup of the full power of $p$?](#sylow)
   - Joins: [How does an order betray that a group is not simple?](#no-simple-order)

<a id="symmetric-reps"></a>

### What do the representations of the symmetric groups count?

1. **Where do the irreducible ones live?** 4 atoms.
   - *Needs, traced:* [Can what a group keeps always be split off?](#complete-reducibility) · [Why has a symmetric rule so few free numbers?](#complete-reducibility)
2. **How are their characters computed?** 4 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](#characters) · [How is a determinant computed cleverly?](linear.md#determinant) · [Where do the irreducible ones live?](#symmetric-reps)
3. **How do matrices and permutations determine each other on tensors?** *(bridge)* 2 atoms.
   - *Needs, traced:* [What does a group become if one may also add?](#complete-reducibility) · [Which matrices generate everything?](rings.md#semisimple) · [What are its representations?](algebra.md#sl2)
   - Joins: [Why does $\mathfrak{sl}_2$ control so much?](algebra.md#sl2)

<a id="finite-lie-reps"></a>

### What are the representations of the two by two matrices over a finite field?

1. **Which come from the triangular matrices?** 3 atoms.
   - *Needs, traced:* [How is a character table filled in?](#characters) · [Why are characters orthogonal?](#characters) · [What are the orthogonality relations for?](#duality-ab) · [When are two matrices of size two the same up to a change of basis?](#gl) · [How many invertible matrices are there?](#gl) · [What does an endomorphism do in the long run?](#indecomposables) · [What is adjoint to restriction?](#induction)
2. **Which do not?** 4 atoms.
   - *Needs, traced:* [How is a character table filled in?](#characters) · [Why are characters orthogonal?](#characters) · [Why has a symmetric rule so few free numbers?](#complete-reducibility) · [What are the orthogonality relations for?](#duality-ab) · [Which come from the triangular matrices?](#finite-lie-reps) · [When are two matrices of size two the same up to a change of basis?](#gl) · [What is adjoint to restriction?](#induction)
   - *Missing, statement:* The principal series and cuspidal pattern for $\mathrm{GL}_n(\mathbb{F}_q)$: every irreducible lies in the induction of a cuspidal of a Levi subgroup. Says what of the $2\times2$ case is general.

<a id="modular-reps"></a>

### What goes wrong when the characteristic divides the order?

1. **What is left of simplicity?** 4 atoms.
   - *Needs, traced:* [Can what a group keeps always be split off?](#complete-reducibility) · [What does a group become if one may also add?](#complete-reducibility) · [What does a prime see of a group action?](#fixed-points) · [What is the Jacobson radical?](rings.md#radical)
2. **How are the projective modules sized?** 4 atoms.
   - *Needs, traced:* [What does a group become if one may also add?](#complete-reducibility) · [What is left of simplicity?](#modular-reps) · [What is the Jacobson radical?](rings.md#radical) · [What does Schur's lemma say of a ring?](rings.md#semisimple) · [Why is there a subgroup of the full power of $p$?](#sylow)
3. **What does reduction modulo $p$ remember?** 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](#characters) · [What does a group become if one may also add?](#complete-reducibility) · [How are the projective modules sized?](#modular-reps) · [What is left of simplicity?](#modular-reps)
4. **When are there finitely many modules?** 1 atoms.
   - *Needs, traced:* [How are the projective modules sized?](#modular-reps) · [How does a submodule lie in a free module?](rings.md#pid-modules)
5. **How do the modules fall into blocks?** 0 atoms.
   - *Missing, definition:* Blocks of a group algebra and the defect group. The last step of the inquiry: how the modules are linked.
   - *Missing, statement:* Brauer's first main theorem. What the defect groups are for.

## Groups one can hold in the hand

A cabinet of specimens. Each reading is one group seen from every side the tree has offered.

<a id="small-specimens"></a>

### What can one group show?

It shows what in a figure belongs to its motions alone. If a transitive group of permutations is known only by its table, its automorphisms are what can be confused. Such an automorphism is a new naming of the points exactly if it carries the stabiliser of a point to the stabiliser of a point. The triangle comes back whole. The square comes back without the difference between corners and sides, and the pentagon without the difference between a side and a diagonal. The quaternion group comes from no figure in space at all.

*What belongs here.* A reading belongs if it takes one small group, or one family with a cyclic half, and asks what the table of the group knows about something that the group moves. Lists of all groups of an order belong to small groups. The solids and the groups of their turns belong to rotations and to the larger specimens. The groups of automorphisms for their own sake belong to the symmetries of a group.

1. **Can the triangle be found again in the table of its six motions?** 4 atoms.
   - *Answer:* Yes. The three elements of order two are the corners. Conjugation moves them just as the motions move the corners. Every automorphism of the group is a conjugation, so there is only one way to put the triangle back, up to the six motions themselves.
   - *Opening:* Someone writes down the multiplication table of the six motions of a triangle, calls the motions $p,q,r,u,v,w$ in an order of their own, and throws the triangle away. You get only the table. Where are the corners?
   - *Afterwards the reader can* find the corners of a triangle, and the motion each element makes, from a table of its group
   - *Afterwards the reader can* prove that every automorphism of $S_3$ is a conjugation
   - *Afterwards the reader can* explain why three elements of order two are not enough for this, with the group of a rectangle
   - *Needs* [What does an isomorphism keep?](#homs): A table with other names is an isomorphic group.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Conjugation is an action of a group on its own elements.
   - *Needs* [How is a permutation cut into cycles?](#cycles): Permutations of three things are written as cycles.
   - *Helped by* [What does the action on cosets forget?](#coset-actions): Why the action on three things gives a homomorphism to $S_3$.
   - *Leads to* [Which symmetry does the group of the square have that the square lacks?](#small-specimens): Is every figure found again so easily?
   - *Leads to* [If you know one root of a cubic equation, do you know the others?](fields.md#group-of-equation): The three roots of $x^3-2$ are permuted in all six ways by the symmetries of the field they generate. There the three subgroups of order two belong to the three fields $\mathbb Q(\alpha)$, one for each root $\alpha$. The main theorem of Galois theory carries this over.
   - *For the writer:* The page shows the proposition on corners only for $n=3$, where the mirror through a corner is $s_c$. The wrong turn is "three elements of order two, so they are the corners, so any exchange of the three is a motion". The rectangle has three elements of order two as well, and all six exchanges are automorphisms, but conjugation does nothing there. The argument breaks where one says that the inner automorphisms already give every exchange. Picture: a triangle in which each corner carries the name of the mirror through it.
2. **What do two mirrors make?** 6 atoms.
   - *Answer:* Always the group of a polygon. Two different elements of order two, in any group whatever, generate a copy of $D_n$, where $n$ is the order of their product. For $n=2$ this is the group of a rectangle. If the product has infinite order, they generate the group of the maps $x\mapsto\pm x+b$ of the whole numbers, an endless row of corners. Nothing else about the two elements matters.
   - *Opening:* Five cards lie in a row. One shuffle exchanges the first card with the second and the third with the fourth. The other exchanges the second with the third and the fourth with the fifth. Do the two in turn. After five shuffles the row is reversed, and after ten it is as at the beginning. Of the $120$ orders you will never see more than ten. Each shuffle undoes itself, like a mirror. Is there something here that has two mirrors?
   - *Afterwards the reader can* find the group generated by two elements of order two from the order of their product
   - *Afterwards the reader can* calculate in $D_n$ with a turn and a mirror, and say which reflections are conjugate
   - *Afterwards the reader can* decide which two mirrors of a regular $n$-gon generate the whole group
   - *Needs* [When do the powers of an element come back?](#order-of-element): The order of an element, and that powers depend only on the exponent modulo the order.
   - *Needs* [What does a set of elements generate?](#subgroups): What two elements generate.
   - *Needs* [Why do all the cosets of a subgroup have the same size?](#fibres): The turns are half of the group, and the reflections are the other coset.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Conjugate elements, and how large a class is.
   - *Helped by* [Can the triangle be found again in the table of its six motions?](#small-specimens): The case $n=3$.
   - *Helped by* [What does the twist of a semidirect product do?](#complements): The same group as a product with a twist.
   - *Leads to* [Must something that reverses every turn undo itself?](#small-specimens): Here the reversing element had order two. Must it?
   - *Leads to* [What does an orbit look like that never closes and never spreads out?](dynamics.md#circle): Two mirrors of the plane through one point, at the angle $\theta$, give a turn by $2\theta$. By the theorem of this page their group is finite exactly if $\theta$ is a rational part of a half turn. There one sees where a point goes under a turn that never closes.
   - *For the writer:* The step that a reader accepts too quickly is that the second mirror is no power of the turn. If the mirror $x$ were a power of the turn $r=xy$, it would commute with $r$ and also reverse it. Then $r^2=1$ and $x$ would be $1$ or $r$, and $x=xy$ gives $y=1$. The chosen proof treats a product of finite order. For infinite order every element is $r^i$ or $r^ix$ for exactly one $i$, and these multiply like the maps $x\mapsto\pm x+i$. A mirror is here any element of order two, so say at once why a shuffle deserves the name. The wrong turn is "any two mirrors of the hexagon give its whole group". It breaks where the product of the two is taken for the smallest turn. Close with x.grp.portrait.two-shuffles. Picture: a kaleidoscope whose sectors are named by words in the two mirrors.
3. **Which symmetry does the group of the square have that the square lacks?** 3 atoms.
   - *Answer:* One that exchanges corners and sides. The group of the square has eight automorphisms, and conjugation gives only four of them. The others exchange the mirrors through corners with the mirrors through the middles of sides. An eighth of a turn does this. It does not carry the square to itself, but it carries the group of the square to itself.
   - *Opening:* A square has two mirrors through corners and two through the middles of its sides. Nobody would confuse them. Now you get only the table of the eight motions. Which two of the four reflections are the ones in the diagonals?
   - *Afterwards the reader can* find all automorphisms of the group of the square, and say which are conjugations
   - *Afterwards the reader can* produce an automorphism by a motion from outside the group
   - *Afterwards the reader can* explain why $\mathrm{Aut}(G)\cong G$ does not make every automorphism inner
   - *Needs* [Can the triangle be found again in the table of its six motions?](#small-specimens): The same question for the triangle, with the answer that nothing is lost.
   - *Needs* [What do two mirrors make?](#small-specimens): The normal form of the elements, their classes, and the group of the octagon.
   - *Needs* [Why is a subgroup of index two normal?](#index): The group of the square has index two in the group of the octagon and is normal in it.
   - *Needs* [What does dividing out the kernel leave?](#homs): The automorphisms are the quotient of the group of the octagon by the half turn.
   - *Helped by* [Which symmetries does a group make by itself?](#aut): Inner automorphisms in general.
   - *Leads to* [Which symmetries of a group are only new names for the points?](#small-specimens): The four corners cannot show the eighth of a turn. Which automorphisms can be seen on the points?
   - *Leads to* [When do differences come from heights?](combinatorics.md#graph-means): Go once round the square. The four corners and the four sides alternate, like two colours. There one asks in general when what is written on the steps of a round trip comes from something written on the places.
   - *For the writer:* The wrong turn is a count. The group of automorphisms is again a copy of $D_4$, as for the triangle, so one concludes that conjugation gives all. It breaks at the half turn. Conjugation by the half turn is the identity, so the eight elements give only four automorphisms. Show first the bound of eight, from the possible images of a quarter turn and a reflection, since the proof with the octagon uses it. Picture: the square inside the octagon with the two kinds of mirrors in two colours, before and after the eighth of a turn.
4. **Which symmetries of a group are only new names for the points?** 1 atoms.
   - *Answer:* For a transitive group of permutations, exactly those that carry the stabiliser of a point to the stabiliser of a point. The new names are forced as soon as one point has its name. So whether a symmetry of the group can be seen depends on the points that the group moves. On the group itself every one can be seen.
   - *Opening:* Four people sit at the corners of a square table. Give them new names in any of the $24$ ways, and rewrite the eight motions of the table with the new names. For which of the $24$ ways do you get the same list of eight permutations, perhaps in another order? And does one of these ways exchange the two kinds of mirrors, as an eighth of a turn does?
   - *Afterwards the reader can* decide whether an automorphism is a relabelling by looking at one stabiliser
   - *Afterwards the reader can* find all relabellings that give the same automorphism
   - *Afterwards the reader can* find a set of points on which a given automorphism can be seen
   - *Needs* [Which symmetry does the group of the square have that the square lacks?](#small-specimens): The automorphism that exchanges the two kinds of mirrors.
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): A transitive action is known from one stabiliser. The proof here is that proof with an automorphism built in.
   - *Helped by* [When do two subgroups give the same action?](#coset-actions): The stabilisers of the points are the conjugates of one of them, so one may ask whether the image of a stabiliser is conjugate to it.
   - *Helped by* [What does Cayley's embedding look like among all permutations?](#coset-actions): The action of a group on itself, on which everything can be seen.
   - *Leads to* [Can the group of the pentagon tell the pentagon from the star?](#small-specimens): What do the relabellings of a pentagon look like?
   - *Leads to* [When is an automorphism conjugation by a permutation?](#outer-six): For the group of all permutations of $n$ points the theorem says that an automorphism is a conjugation exactly if it carries the stabiliser of a point to such a stabiliser. Only for $n=6$ is there one that does not.
   - *Leads to* [Why is there no preferred square root of minus one?](fields.md#places-for-a-field): The roots of an irreducible polynomial that has no double root are points on which the Galois group acts transitively, and there too the choice of one image decides which maps exist. This is alike and not the same theorem, since here a symmetry of the group is given first.
   - *For the writer:* This is the page with the theorem, and it has one statement. It speaks of groups of permutations, so of actions in which only the identity fixes every point. Say this once. Let the reader count the eight ways in a pause, and then find the condition on the square. The mirror through the corner $0$ keeps a corner in its place, and its image does not. The wrong turn is "an isomorphism keeps everything". It keeps everything that can be said with products, and having a fixed point cannot be said so. The proof is worth doing slowly, since well defined and one to one are the same chain of equivalences read in two directions. Then count relabellings by the points with the right stabiliser. For the square there are two for each visible automorphism, and $8=4\cdot2$. Close with x.grp.portrait.enough-points. In its part (b) the action is not transitive, so the theorem does not apply and the reader builds the relabelling by hand. A second problem is x.grp.portrait.left-and-right.
5. **Can the group of the pentagon tell the pentagon from the star?** 4 atoms.
   - *Answer:* No. The five-pointed star on the same corners is preserved by the same ten permutations of the corners, and multiplying the names of the corners by two carries one figure to the other. On $n$ corners the relabellings are the maps $x\mapsto ax+b$ with a unit $a$, and $\frac{\varphi(n)}2$ closed polygons share the group. Only for $n=3,4,6$ is there a single one. An endless row of corners keeps its neighbours, because among the whole numbers only $1$ and $-1$ are units.
   - *Opening:* Draw a pentagon and, on the same five corners, the star whose lines are the diagonals of the pentagon. Write down which permutations of the corners preserve the one figure and which preserve the other. Both lists have ten entries. Compare them. And yet a fifth of a turn takes one step along the pentagon and more than one along the star. Who notices?
   - *Afterwards the reader can* find all relabellings of a regular polygon, with proof
   - *Afterwards the reader can* count the stars with $n$ points that can be drawn in one line
   - *Afterwards the reader can* name what a group of permutations of points can say about pairs of points, and what not
   - *Needs* [Which symmetries of a group are only new names for the points?](#small-specimens): What a relabelling is, and when an automorphism is one.
   - *Needs* [What do two mirrors make?](#small-specimens): The group of a polygon, and that a reflection has order two.
   - *Needs* [When does a power return to 1?](numbers.md#division): The units modulo $n$ and their number $\varphi(n)$.
   - *Leads to* [What can a theory define without saying so?](logic.md#definable): The group does not only fail to name the neighbours at first sight. A relabelling keeps everything that can be said about corners with the group and changes the neighbours, so no sentence about the group can define them. Beth's theorem there says that this way of showing it never fails. What no formula defines in a theory differs in two models that agree in everything else.
   - *Leads to* [Which numbers deserve to be called whole?](numbers.md#whole-numbers): The same numbers $3,4,6$ return there. The cosine of the $n$-th part of a turn is a rational number only for $n=1,2,3,4,6$. Both follow from $\varphi(n)\le2$.
   - *Leads to* [For which $n$ are the units modulo $n$ cyclic?](#cyclic): The multipliers modulo $n$ form a group of their own. What does it look like?
   - *For the writer:* The wrong turn is "whoever knows all symmetries of a figure knows the figure". It breaks at the word figure. The group knows which pairs of corners can be carried to one another. For the pentagon these are two orbits of five pairs, and it cannot say which of them was drawn. The proof that teaches most is the one for relabellings. It looks at one element, the turn by one step, and asks where it can go. For the endless row the same proof has only two possible answers. The atom takes the number of automorphisms of $D_n$ from elsewhere. Get it on the page from the theorem before. For odd $n$ every element of order two is the mirror through a corner, so every automorphism carries stabilisers to stabilisers and is visible. For even $n$ the automorphisms that are visible keep the two classes of mirrors, and a turn by half a step exchanges the classes. So exactly half are visible. With the count of relabellings this gives $n\varphi(n)$ in both cases. In the theorem on stars show in full only which figures the turn allows. That their permutations are the same follows from the relabelling $x\mapsto dx$. Of the theorem on the endless row take only part (a), as a pause. The picture has pentagon and star, and the two figures for eight points. Do not mention the star with six points, which is the best part of the closing problem. Close with x.grp.portrait.how-many-stars.
6. **Is there a figure whose motions form the quaternion group?** 5 atoms.
   - *Answer:* Not in the plane and not in space. A vector that $-1$ reverses is carried by the group to four directions at right angles, so at least four dimensions are needed. In four dimensions there is a group of motions that is a copy of it, though we do not show a figure that has no other motions. Nor is there a small set of points. If no element other than $1$ leaves every point in its place, there are at least eight points, because every subgroup except the trivial one contains $-1$.
   - *Opening:* The group of the square has eight elements and moves four points. Now take the eight elements $\pm1,\pm i,\pm j,\pm k$ with $i^2=j^2=k^2=-1$ and $ij=k=-ji$. What do they move? There are three subgroups of order four, each with two cosets, so there are six cosets to move. Try them. What does $-1$ do?
   - *Afterwards the reader can* prove that the quaternion group moves at least eight points if every element except $1$ moves something
   - *Afterwards the reader can* prove that no body in space has exactly this group as its group of motions, reflections included
   - *Afterwards the reader can* tell the quaternion group from the group of the square by a count
   - *Needs* [What does the action on cosets forget?](#coset-actions): An action on cosets, and which elements do nothing in it.
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): The size of an orbit from the stabiliser.
   - *Needs* [What do two mirrors make?](#small-specimens): The group of the square, for comparison.
   - *Needs* [Which maps keep distances?](geometry.md#plane-motions): A map that keeps distances is a linear map that keeps lengths, followed by a shift.
   - *Needs* [What does positivity add?](linear.md#nearest): Lengths and right angles. That perpendicular vectors different from $0$ are independent is one line, which the page proves.
   - *Helped by* [Which groups can a figure in the plane have?](geometry.md#plane-motions): That a finite group of motions has a common fixed point. The page proves it again in three lines.
   - *Helped by* [How does one show that a normal subgroup has no complement?](#complements): The quaternion group is not put together from two smaller subgroups.
   - *Helped by* [Which symmetries of a group are only new names for the points?](#small-specimens): The question of how many points are needed was met there for automorphisms.
   - *Leads to* [Must something that reverses every turn undo itself?](#small-specimens): Is the quaternion group alone, or the first of a row?
   - *Leads to* [What do quaternions know about rotation?](physics.md#spin): The group cannot turn a body in space, but each of its elements gives a turn if one allows that $1$ and $-1$ give the same one. This is a theorem about all quaternions of length one.
   - *For the writer:* One idea twice. Take something that $-1$ moves and follow it round the group. A point that $-1$ moves has a trivial stabiliser and so eight images. A vector that $-1$ reverses goes to four directions at right angles. The two meet in the orbit of the vector $e_1$ in four dimensions, the eight points $\pm e_1,\dots,\pm e_4$. It is a figure on which the group acts without fixed points, although the figure has many more motions. Say this clearly, since the page does not show that some figure in four dimensions has exactly this group. The wrong turn is the action on six points in the opening. It breaks because $-1$ lies in all three subgroups, so it does nothing, and only four elements are left to see. The first half needs only points, the second only lengths. The proof with right angles uses one line of calculation for five of the six pairs and a second line for $iv$ and $jv$. The page does $v\perp iv$ and $iv\perp jv$, the reader the others. Write $\pm1,\pm i,\pm j,\pm k$ and show what $i$ and $j$ do to $e_1,\dots,e_4$. The complex matrices of the atom go into one margin note, since a matrix there contains the number $i$. The comparison with the group of the square is one line, one element of order two against five. Picture: the eight points as two rings of four, with the arrows of $i$ and $j$. This page asks where a group can act, where the pages before asked what is remembered of an action. Say so in its first lines. Close with x.grp.portrait.four-at-a-time.
7. **Must something that reverses every turn undo itself?** 4 atoms.
   - *Answer:* No, but almost. If the powers of $a$ are half of a group and $b$ reverses $a$, then $b^2$ is $1$ or the half turn, the power of $a$ of order two. In the first case the group is that of a polygon or of an endless row, and for $a$ of order one or two a group with two elements or that of a rectangle. In the second it is dicyclic, and the quaternion group is an example. One question about one element decides, and nothing else is left open.
   - *Opening:* By telephone someone describes a group. It has twelve elements. One of them, $a$, has order six, and another, $b$, reverses it, so $bab^{-1}=a^{-1}$. You say that it is the group of the hexagon. Are you sure? What would you ask?
   - *Afterwards the reader can* name a group with a reversed cyclic half from the order of one element
   - *Afterwards the reader can* find where the proof that $b^2=1$ breaks, and what remains of it
   - *Afterwards the reader can* decide between $D_6$, $\mathrm{Dic}_3$, $C_{12}$ and $C_6\times C_2$ from few data
   - *Needs* [What do two mirrors make?](#small-specimens): Two elements of order two generate the group of a polygon.
   - *Needs* [Is there a figure whose motions form the quaternion group?](#small-specimens): The first group in which the answer is the half turn.
   - *Needs* [Why is a subgroup of index two normal?](#index): A subgroup that is half of the group is normal, and squares lie in it.
   - *Needs* [When do the powers of an element come back?](#order-of-element): What $a^{2k}=1$ says about $k$.
   - *Helped by* [What are the groups of order up to fifteen?](#small-groups): The dicyclic group of order twelve among all groups of that order.
   - *Leads to* [Which groups have a given cyclic quotient and a given abelian kernel?](#cocycle): The one open question, what $b^2$ is, returns for every abelian normal subgroup with a finite cyclic quotient. For a given action the possible answers, up to the choice of $b$, form a group.
   - *Leads to* [What do quaternions know about rotation?](physics.md#spin): The turns of space that carry a regular polygon with $n$ corners to itself form the group $D_n$. Above them lie the $4n$ unit quaternions of $\mathrm{Dic}_n$. A half turn done twice is $-1$ there, and this is exactly the second answer.
   - *For the writer:* The wrong turn is "reversing twice changes nothing, so $b^2=1$". It breaks between doing nothing to $a$ and being $1$. The element $b^2$ is a power of $a$, so $b$ reverses it. But $b$ also commutes with its own square. So $b^2$ is its own inverse, and no more can be concluded. That is the whole proof, and the reader should find it. Show with the matrices that the second case occurs for every $n$. The powers of two, the generalised quaternion groups, get two sentences. Picture: two rings of points, $a^k$ and $a^kb$. The arrows of $b$ close after two steps in the one group and after four in the other. Close with x.grp.portrait.by-telephone.

<a id="larger-specimens"></a>

### What do the groups of the solids show?

Inside each solid sit a few things that its turns carry to one another. These are the four corners of the tetrahedron, the four diagonals of the cube and five triples of axes in the icosahedron. What the turns do to these few things is a complete description of the group. With it one can see what no formula promises. The twelve turns of the tetrahedron contain no group of six. The cube forgets a part of each turn if one looks only at its three axes. The turns of the icosahedron cannot be described more coarsely at all. Two groups of matrices go on from there. One covers the group of the cube twice and is no product. The other moves seven points and seven lines, each element fixes as many points as lines, and still the group can tell points from lines.

*What belongs here.* A reading belongs if it studies one group with twelve or more elements by a few things that the group moves. Groups with fewer elements belong to small specimens. Which finite groups of turns exist belongs to the inquiry on rotations, and mirrors have their own inquiry. All alternating groups together belong to one permutation makes all the others, and what the order $168$ alone proves belongs to orders of simple groups.

1. **Can one halve the group of the tetrahedron?** 6 atoms.
   - *Answer:* No. A half of a group contains the square of every element. Each of the eight turns by a third is a square, and eight is more than six. So the twelve turns have no subgroup of six elements, although $6$ divides $12$. There is a part of four elements that all turns keep, the three half turns with the identity, and it divides the group into three.
   - *Opening:* A regular tetrahedron has twelve turns. Choose six of them, such that one after another they always give one of the six again. For the twelve symmetries of a hexagon this is easy, since six of them are turns. Try it here, first with a half turn and a turn by a third.
   - *Afterwards the reader can* describe each turn of the tetrahedron by what it does to the corners
   - *Afterwards the reader can* show that a group has no subgroup of index two by looking at squares
   - *Afterwards the reader can* tell the two kinds of turns by a third apart, and say which motion exchanges them
   - *Needs* [How is a permutation cut into cycles?](#cycles): Permutations of four things and their cycles.
   - *Needs* [Why is a subgroup of index two normal?](#index): A subgroup of index two is normal and contains all squares.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): Conjugacy classes, and that a normal subgroup is a union of classes.
   - *Needs* [How do the cosets form a group?](#quotient-group): The cosets of a normal subgroup form a group.
   - *Leads to* [What does one lose by watching only the axes of a cube?](#larger-specimens): The corners of a cube are those of two tetrahedra. Each turn of the cube keeps both or exchanges them, so here a half exists.
   - *Leads to* [May one ask for the parts of several primes at once?](#solvable): A subgroup of order $4$ and subgroups of order $3$ exist here, but none of order $6$. For $4$ and $3$ the order and the index have no common divisor, and for $6$ and $2$ they do. In every soluble group subgroups of the first kind exist.
   - *Leads to* [Which symmetries of a group are only new names for the points?](#small-specimens): Every symmetry of the table of this group is a new naming of the four corners. A mirror gives the namings that no turn gives.
   - *For the writer:* Let the reader fail first. With one half turn and one turn by a third one gets all twelve. Then ask what a half of a group must contain. If $H$ is a half and $g$ is not in $H$, then the coset $gH$ is everything outside $H$, and $g^2$ is in $H$. A turn $r$ by a third is the square of $r^2$. This takes three lines and is the centre of the page. Give the list of subgroups as a picture, with the four axes through corners and the three through middles of edges. The three half turns with the identity form a group that every turn keeps, because a turn carries an axis through two middles to another such axis. The quotient has three elements, and one sees it as the way the three axes move round. Then the two kinds of turns by a third. Look at a corner from outside and turn anticlockwise. The four turns that one gets form one class, and their inverses the other. No turn of the solid carries one kind to the other, because the other end of the axis is no corner. A mirror does. For the cube the other end is a corner, and there all turns by a third are of one kind. The wrong turn is that a normal subgroup of a normal subgroup is normal. One half turn generates a normal subgroup of the group of four, and the turns by a third move its axis. Picture: the solid with its seven axes. Close with x.grp.zoo.alternating-group-a4.14, on what else the group can move.
2. **What does one lose by watching only the axes of a cube?** 5 atoms.
   - *Answer:* A factor of four. The $24$ turns of the cube are exactly the $24$ permutations of its four long diagonals. On the three axes through the middles of the faces they give all six permutations, each from four turns. The three half turns about these axes and the identity move no axis, and they form a normal subgroup. The six turns that keep one diagonal lose nothing.
   - *Opening:* Someone turns a cube while you look away. Before, you painted opposite faces alike, one pair red, one green and one blue. Now you look at the colours again. Do you know the turn? And if you had marked the four long diagonals in four colours?
   - *Afterwards the reader can* find the permutation of the diagonals and of the axes for each kind of turn
   - *Afterwards the reader can* see a subgroup as the turns that keep some part of the cube
   - *Afterwards the reader can* split the group into what the axes show and what they hide
   - *Needs* [Can one halve the group of the tetrahedron?](#larger-specimens): The even permutations of four things, and the group of four elements in it.
   - *Needs* [What does dividing out the kernel leave?](#homs): What a homomorphism forgets is its kernel.
   - *Needs* [Why are the fibres of an orbit map cosets?](#fibres): The number of places of a thing is the index of its stabiliser.
   - *Needs* [How large is a product of two subgroups?](#fibres): Two subgroups that meet only in the identity have as many products as pairs.
   - *Helped by* [How many necklaces, bracelets and coloured cubes are there?](#orbit-counting): The kinds of turns of the cube and their numbers.
   - *Leads to* [What does one root sign look like in the group?](fields.md#radicals): Four roots of an equation can be paired in three ways, just as four diagonals. The three numbers $x_1x_2+x_3x_4$ and so on are the roots of a cubic equation. So an equation of degree four can be solved after one of degree three.
   - *Leads to* [Can one watch less of an icosahedron and still see a group?](#larger-specimens): The cube lets one forget something and keep a smaller group. Does every solid?
   - *Leads to* [What does one room between the mirrors know of all the others?](#reflections): With mirrors the cube has $48$ symmetries. The map $x\mapsto-x$ keeps every diagonal, so with mirrors the four diagonals no longer tell everything.
   - *For the writer:* Start with the painted faces. The reader finds that after a half turn about the middle of a face all colours are as before. So the axes do not tell the turn. The four turns that hide are the kernel, and for each of the six arrangements of the colours there are four turns. Then prove that the diagonals tell everything. A turn that keeps all four diagonals sends each corner to itself or to the opposite one. Follow the proof in the atom, which shows that only the identity remains. Since $24=4!$, every permutation of the diagonals occurs. The link between the two is a small discovery. Four diagonals can be split into two pairs in three ways, and each way belongs to one axis. So the map from the permutations of four things to those of three things is seen on a solid. Show the list of the thirty subgroups with a picture beside each row. A quarter turn is a cycle of four diagonals. A half turn about the middle of an edge exchanges two diagonals, and a half turn about the middle of a face exchanges two pairs. So there are two kinds of half turns, six and three. The wrong turn is that all groups of four half turns are alike. The half turns about two edge axes at right angles and one face axis also form such a group with the identity, and it is not normal. Picture: the cube with painted faces, and with coloured diagonals. Close with x.grp.permutations.s4-and-a4.06.
3. **Can one watch less of an icosahedron and still see a group?** 6 atoms.
   - *Answer:* Only everything or nothing. Its sixty turns are the even permutations of five things, the triples of axes at right angles that are hidden in it. If a homomorphism sends one turn other than the identity to the identity, it sends all of them there. So whatever the turns move, they move faithfully or not at all. It also follows that no thirty turns form a group.
   - *Opening:* The icosahedron has thirty edges, and so fifteen axes through the middles of opposite edges. They can be sorted into five triples of axes at right angles, in exactly one way. Colour the triples with five colours. How many of the $120$ arrangements of the colours can be reached by turning, and does the arrangement tell the turn?
   - *Afterwards the reader can* describe each kind of turn as a permutation of five triples
   - *Afterwards the reader can* show by adding sizes of classes that a group has no normal subgroup
   - *Afterwards the reader can* say which orders of subgroups are missing and why
   - *Needs* [What does one lose by watching only the axes of a cube?](#larger-specimens): A solid is known by a few things inside it.
   - *Needs* [What does a group learn by conjugating itself?](#fixed-points): A normal subgroup is a union of conjugacy classes.
   - *Needs* [What is the sign of a permutation?](#cycles): Even permutations.
   - *Needs* [Is every transitive action an action on cosets?](#coset-actions): A subgroup of small index gives an action on few things.
   - *Helped by* [Why is there only one simple group of order sixty?](#no-simple-order): There one proves that every simple group with sixty elements is this one.
   - *Leads to* [Why does the fifth degree fail?](fields.md#radicals): An equation is solved step by step by forgetting parts of the group of its roots. Here nothing can be forgotten a part at a time, and this is why there is no formula with roots for the fifth degree.
   - *Leads to* [How do six points give six other points?](#outer-six): The icosahedron also has six axes through its corners. So the even permutations of five things also move six things, and any one of these can be carried to any other.
   - *Leads to* [What can be made of a single permutation if one may rename the points?](#alternating): The sum of the sizes works for five things. For six and more one needs an argument that does not depend on the numbers.
   - *For the writer:* Give the reader the coordinates $(0,\pm1,\pm\varphi)$ and so on. The edge between $(0,1,\varphi)$ and $(0,-1,\varphi)$ has its middle on a coordinate axis, so the three coordinate axes are one triple. The turns carry it to four others. The page shows this and quotes from the atom that the arrangement tells the turn. Then count. The classes have $1,15,20,12,12$ elements. A normal subgroup is a union of classes with the identity, and its order divides $60$. Let the reader try all sums. Put the same test for the tetrahedron beside it, where $1+3=4$ passes. The wrong turn is that all turns of order five are alike. A turn by a fifth and one by two fifths are not conjugate, since conjugate turns have the same angle. But an odd permutation of the five triples exchanges the two kinds. So the table of the group has a symmetry that no motion of space shows, not even a mirror. For the tetrahedron the additional symmetry was a mirror. Pause on this difference. For the missing orders use a group that has few places to go. If there were a subgroup of order $15$, $20$ or $30$, the group would move $4$, $3$ or $2$ things, and it would have to do so faithfully or not at all. Both are impossible. Mention at the end that with mirrors there are $120$ symmetries, but they are not the permutations of five things, because $x\mapsto-x$ commutes with all of them. Picture: the solid with one triple of axes and the cube that belongs to it. Close with x.grp.zoo.a5-and-s5.15.
4. **Can one choose one of two matrices for each turn of the cube?** 5 atoms.
   - *Answer:* Not so that products fit. The $48$ invertible $2\times2$ matrices over the field with three elements permute the four lines through zero in all $24$ ways, and $A$ and $-A$ give the same permutation. A cycle of the four lines comes only from matrices of order eight. So no choice from the pairs is a group, and the group of $48$ matrices is not the product of the group of the cube with a group of two elements.
   - *Opening:* In the plane over the field with three elements there are four lines through zero. The invertible matrices permute them, and each of the $24$ permutations comes from exactly two matrices, which differ by the sign. It looks as if there were the group of the cube and beside it a sign. Try to choose one matrix from each pair such that the chosen ones form a group.
   - *Afterwards the reader can* find the permutation of the four lines for a matrix, and the two matrices for a permutation
   - *Afterwards the reader can* show that a double covering is not a product by comparing orders of elements
   - *Afterwards the reader can* tell apart three groups with $24$ elements that all have to do with the tetrahedron or the cube
   - *Needs* [What does one lose by watching only the axes of a cube?](#larger-specimens): All permutations of four things, and the normal subgroup with four elements.
   - *Needs* [How much of a matrix can be read off from lines?](#gl): A matrix that keeps every line is a multiple of the identity.
   - *Needs* [How many invertible matrices are there?](#gl): There are $48$ invertible matrices.
   - *Needs* [Is there a figure whose motions form the quaternion group?](#small-specimens): The quaternion group and its only element of order two.
   - *Helped by* [Why does a rotation of space have two quaternions?](#rotations): The same question for all turns of space, with two quaternions for each turn.
   - *Leads to* [Why does a rotation of space have two quaternions?](#rotations): The $24$ quaternions over the turns of the tetrahedron form the same group as the $24$ matrices of determinant one. For the cube this fails. In its $48$ quaternions $-1$ is the only element of order two, while $13$ of our $48$ matrices have order two.
   - *Leads to* [Which groups are sharply transitive on triples?](#multiply): Matrices up to multiples move the lines of a plane. Any three lines can be carried to any three others in exactly one way, and with four lines this gives $4\cdot3\cdot2=24$.
   - *Leads to* [What does an action with a good stabiliser prove?](#simplicity): Over the field with three elements the matrices of determinant one, up to sign, are the group of the tetrahedron, and it has a normal subgroup. Over all larger fields nothing like this remains.
   - *For the writer:* Let the reader choose. It goes well for a cycle of three lines, where one of $A$, $-A$ has order three and the other order six. For an exchange of two lines both matrices have order two. The trouble starts with two pairs of lines. There $A^2=-I$, whichever of the two is taken. So the square of a chosen matrix would be the one that is not chosen for the identity. For a cycle of four lines $A^4=-I$. So one kind of permutation is enough to refute the product, and the page names the exact place. Then turn it into a positive statement. The six matrices with $A^2=-I$ and $\pm I$ form the quaternion group. It lies over the normal subgroup with four elements that the page on the cube found. The wrong turn in the opening is an old one. A group with a central subgroup $Z$ and the quotient $G/Z$ is not known from these two. Another wrong turn is that $24$ elements and four subgroups of order three give the group of the cube. The matrices of determinant one have both, but the map to permutations of the four subgroups has a kernel. Say without proof that the quaternions over the tetrahedron, taken modulo three, are our matrices, and show the one step that makes it plausible, namely that $\frac12$ becomes $-1$. Picture: the four lines in a square of nine points, and beside it the cube with its four diagonals. Close with x.grp.zoo.matrix-groups-over-small-fields.06.
5. **Can a group tell points from lines?** 2 atoms.
   - *Answer:* In the plane with seven points it can, but not by counting what its elements fix. Each of the $168$ symmetries keeps as many lines as points. Still the symmetries that keep one point keep no line. So the points and the lines are two different sets of seven things on which the same group acts. The map that sends a matrix to the transpose of its inverse exchanges the two.
   - *Opening:* Seven people form seven committees of three. Any two people sit together in exactly one committee, and any two committees share exactly one person. If the words person and committee are exchanged, the description stays true. Rename the people so that committees stay committees. Can you tell from the renamings alone which seven things are the people?
   - *Afterwards the reader can* find the $168$ symmetries of the plane with seven points
   - *Afterwards the reader can* show that each symmetry keeps as many lines as points
   - *Afterwards the reader can* decide whether two actions are the same by comparing stabilisers, and not only by counting fixed things
   - *Needs* [How many invertible matrices are there?](#gl): The $168$ invertible $3\times3$ matrices over the field with two elements.
   - *Needs* [When do two subgroups give the same action?](#coset-actions): Two transitive actions are the same exactly if their stabilisers are conjugate.
   - *Needs* [How do you count orbits when the stabilisers differ?](#orbit-counting): The number of orbits is the average number of fixed things.
   - *Needs* [What if points and equations change places?](geometry.md#projective): Points and lines of a plane may be exchanged.
   - *Helped by* [Why do two kinds of matrices give the same group of $168$ elements?](#no-simple-order): Another way to see this group, by $2\times2$ matrices over seven elements.
   - *Leads to* [Why do two kinds of matrices give the same group of $168$ elements?](#no-simple-order): The same $168$ symmetries also move eight things, the points of a line over the field with seven elements.
   - *Leads to* [How do six points give six other points?](#outer-six): For the permutations of six things something similar happens. The group also moves six other things, and an automorphism exchanges the two sets. But there the numbers of fixed things differ.
   - *Leads to* [How is a character table filled in?](#characters): The number of fixed things of each element is a character. Here two different actions have the same one, so the character of a permutation action does not determine the action.
   - *For the writer:* Let the reader write down the seven committees, and then find the hidden addition. The third member of a committee is the sum of the other two, if the people are the seven triples of zeros and ones that are not all zero. A renaming that keeps committees keeps this addition, so it is a matrix. This is the first theorem, and it turns a puzzle into $168$ matrices. The second half is the question. Count first. The points that $g$ keeps are the vectors with $gx=x$, and the lines that it keeps are those with the same property for the transpose. The two matrices $g-1$ and its transpose have the same rank, so there are equally many. By the average, the number of orbits of any subgroup on points equals that on lines. Now the wrong turn. Equal numbers for each element suggest that the two actions are the same up to a new naming. But take the $24$ symmetries that keep one point. On lines they have two orbits, the three lines through the point and the four others, so they keep no line. If the actions were the same, they would have to keep one. So the group has two families of seven subgroups with $24$ elements each, and each of these is the group of the cube. No element of the group carries one family to the other, and the transposed inverse does. Then answer the opening. From the renamings alone one sees two sets of seven, and nothing says which one is the people. Picture: the plane with seven points, and beside it the table of points against lines. Close with x.grp.zoo.matrix-groups-over-small-fields.13.

<a id="at-the-identity"></a>

### How much of a smooth group is visible at the identity?

1. **How does a group come out of its velocities?** 3 atoms.
   - *Needs, traced:* [How does a group of matrices become a vector space?](algebra.md#bracket) · [How is a linear law of change solved?](linear.md#exponential) · [What does an invertible derivative give?](analysis.md#implicit) · [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral)
2. **When are two groups the same near the identity and yet different?** 1 atoms.
   - *Missing, statement:* A homomorphism between the Lie algebras of two closed groups of matrices comes from a homomorphism of the groups if the first one is connected and simply connected. The covering of SO(3) by SU(2) shows why the hypothesis is needed.
3. **Which subgroups does the Lie algebra see?** 0 atoms.
   - *Missing, statement:* The connected Lie subgroups of a Lie group correspond to the subalgebras of its Lie algebra. Rests on the theorem of Frobenius on fields of planes.

<a id="compact-groups"></a>

### Why do compact groups behave like finite ones?

1. **How does one take the mean over infinitely many elements?** 2 atoms.
   - *Needs, traced:* [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces)
2. **What are the pure waves on a group?** 4 atoms.
   - *Needs, traced:* [How does one take the mean over infinitely many elements?](#compact-groups) · [Which operators are almost finite?](analysis.md#compact-operators) · [Can a function hide from all waves?](analysis.md#fourier-series) · [When must a sequence of functions have a convergent subsequence?](topology.md#function-spaces) · [What does Schur's lemma say of a ring?](rings.md#semisimple)
3. **Which representations has the group SU(2)?** 1 atoms.
   - *Needs, traced:* [How does a bent map move volume?](analysis.md#averages) · [How does one take the mean over infinitely many elements?](#compact-groups) · [What are the pure waves on a group?](#compact-groups) · [Can a function hide from all waves?](analysis.md#fourier-series) · [What does a determinant do to volume?](analysis.md#measure) · [Which complex operators have an orthonormal basis of eigenvectors?](linear.md#spectral)

<a id="maximal-tori"></a>

### What does a compact group look like from its largest torus?

1. **Why does every element turn about some axis?** 1 atoms.
   - *Needs, traced:* [What do commuting operators share?](linear.md#several)
   - *Missing, statement:* In a compact connected Lie group every element lies in a maximal torus, and all maximal tori are conjugate. The spectral theorem for unitary matrices is the first case.
2. **What does the torus remember of a representation?** 1 atoms.
   - *Needs, traced:* [Which mirrors can meet if whole numbers must stay whole?](#reflections)
   - *Missing, statement:* Weyl's integration formula for the unitary groups. It turns characters into symmetric functions.

<a id="polynomial-groups"></a>

### What do polynomial equations force on a group they define?

1. **Can every element be split into a semisimple and a unipotent part?** 0 atoms.
   - *Missing, statement:* The Jordan decomposition in a linear algebraic group over an algebraically closed field stays inside the group and is respected by homomorphisms. The first theorem that uses the equations and not only the matrices.
2. **Why has a connected solvable group a fixed point?** 1 atoms.
   - *Missing, statement:* Borel's fixed point theorem: a connected solvable linear algebraic group over an algebraically closed field has a fixed point on every nonempty projective variety on which it acts. It generalises the common eigenvector and gives the conjugacy of Borel subgroups.
