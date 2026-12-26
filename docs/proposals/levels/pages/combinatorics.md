<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Combinatorics

A loom: the threads are ways of counting, and the pattern is graphs, orders and chance.

## Counting

Without making a list.

<a id="counting-means"></a>

### What does it mean to count?

To match a set with an initial piece of the whole numbers. The last number used does not depend on the matching, and that needs a proof. From then on one hardly ever counts one by one. One matches the set with another one, cuts it into pieces, maps it to something simpler and adds the fibres, or counts one table by rows and by columns. If pieces overlap, one adds and subtracts in turn until each element has been counted once.

*What belongs here.* A reading belongs if it explains a way of finding a number of elements from maps between finite sets. Identities that are proved for their own sake, and sequences studied as a whole, belong to the inquiries that follow.

1. **When have two collections the same number of elements?** **Exists:** `dev.comb.tally.rules.same-number`. 3 atoms.
   - *Answer:* When they can be matched, element by element. A count matches a set with the numbers $1,\dots,n$, and two counts of the same finite set always end at the same $n$, because $n$ things do not fit into fewer places. Four rules follow: disjoint sets are added, a part of a finite set has fewer elements unless it is everything, a set is counted by the fibres of a map, and pairs are multiplied. For infinite sets the second rule is false.
   - *Opening:* A thousand players enter a tournament. Two play in each game, there is no draw, and the loser goes home. The tournament ends when one player is left. How many games are played?
   - *Afterwards the reader can* replace a count by a bijection, and say why the map is injective and why it is surjective
   - *Afterwards the reader can* prove that the number of elements does not depend on the order of counting
   - *Afterwards the reader can* count a set by the fibres of a map out of it
   - *Afterwards the reader can* match an infinite set with a proper part of itself, and say why no finite set can be matched like that
   - *Leads to* [In how many ways can one choose?](#counting-means): Fibres of equal size turn a sum into a product.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): Send each element of a finite group to its coset by a subgroup. The fibres are the cosets, and all have as many elements as the subgroup. So the order of the group is the order of the subgroup times the number of cosets.
   - *Leads to* [What does a product know of its factors?](categories.md#uniqueness): The numbers from 0 to 35 with their remainders by 4 and 9 stand for pairs. What makes something as good as a set of pairs?
   - *Leads to* [What does new information do to a chance?](probability.md#independence): If finitely many cases are equally likely, a probability is a quotient of two counts.
   - *For the writer:* Used from elsewhere: maps, composition, injective, surjective and bijective maps, and induction. Lane w1 defines them in the first words of sets; link that reading once it is on the base branch, and until then say each in half a line. The picture has the map from three points to four places with the values 2, 1, 3. The places 3 and 4 are exchanged, and then the last point and the last place are taken away. The counts of a set are a torsor under the permutations of the numbers; say it in one sentence and lead to the reading on torsors. For infinite sets use the whole numbers with $n\mapsto n+1$, which matches them with a proper part, and not the group in the second half of the witness. The proof of the second rule breaks at its first sentence, "by a count of $B$": an infinite set has none. Of the technique show only its first section.
2. **In how many ways can one choose?** **Exists:** `dev.comb.tally.multinomial.how-many-choices`. 4 atoms.
   - *Answer:* That depends on two questions: does the order matter, and may something be chosen twice? Words and arrangements are built letter by letter, and the numbers of possibilities are multiplied. If the order does not matter, one forgets it and divides by the size of the fibres. This is allowed only when all fibres have one size, so selections with repetition need another idea.
   - *Opening:* Four words of two letters can be written with $a$ and $b$. Now forget the order. Two letters can be ordered in $2$ ways, so there should be $\frac42=2$ selections with repetition. But there are three: two $a$, two $b$, or one of each.
   - *Afterwards the reader can* name the kind of choice in a question in words, and count it
   - *Afterwards the reader can* say when one may divide by the number of orders, and show what goes wrong otherwise
   - *Afterwards the reader can* count the words with prescribed letters in two ways
   - *Afterwards the reader can* expand a power of a sum of commuting elements
   - *Needs* [When have two collections the same number of elements?](#counting-means): The rule of fibres, which gives both the product and the division.
   - *Leads to* [What happens to objects when their series are multiplied?](#series-memory): Words and selections of every length are counted at once.
   - *Leads to* [How often is the winner ahead all the time?](#count-first): In how many orders can votes be counted so that the winner leads all the time? Not every question on words is answered letter by letter.
   - *Leads to* [How do indices multiply and intersect?](groups.md#index): If one forgets in two steps, and in each step all fibres have the same size, then these sizes are multiplied. For subgroups $K \le H \le G$ each coset of $H$ consists of $[H:K]$ cosets of $K$, so $[G:K] = [G:H]\,[H:K]$.
   - *Leads to* [How do you count orbits when the stabilisers differ?](groups.md#orbit-counting): Two scoops of two flavours give $4$ words but $3$ cups. Exchanging the places leaves $2$ words unchanged, doing nothing leaves $4$, and the mean is $3$. For a finite group acting on a finite set this mean is the number of orbits.
   - *For the writer:* Used from elsewhere: commuting elements of a ring; numbers are enough at a first reading. Show comb.count.binomial after the count of arrangements, on which its formula rests, and leave out its last two sentences, on elements of a field. In stars and bars the letters $n$ and $k$ are exchanged against the selections; say so. The technique of successive choices needs that the number of possibilities does not depend on the earlier choices; the pairs $i<j$ from $1,2,3$ show it. The page tells the problems x.comb.tally.letters and x.comb.tally.compositions in its own words, whose second part is solved by matching a set with itself. The picture is a table with two rows and two columns, order or not and repetition or not, with the case of two letters drawn in each field, and with threads from the words to the selections that show the sizes 1, 2, 1.
3. **What does one learn by counting the same thing twice?** **Exists:** `dev.comb.tally.double-count.two-ways`. 3 atoms.
   - *Answer:* That a statement about rows is a statement about columns. The marks in a table have one total, however one goes through them. So two averages belong together. If every row has at least $a$ marks and every column at most $b$, the numbers of rows and columns are bound to each other. And some column has at least the average. If there are more objects than boxes, this last remark is the pigeonhole principle.
   - *Opening:* At a ball every dance is danced by one of the 100 people who lead and one of the 100 who follow. Afterwards the leaders say that they danced with 7 different partners on average. The followers say 4. Nobody needs to be asked again: some of these answers are wrong.
   - *Afterwards the reader can* find the table behind a question, and say what a mark in it means
   - *Afterwards the reader can* compare the number of rows with the number of columns, from a bound for each
   - *Afterwards the reader can* show that something exists because it is reached on average
   - *Needs* [When have two collections the same number of elements?](#counting-means): The total is counted by the fibres of two maps.
   - *Needs* [In how many ways can one choose?](#counting-means): Binomial coefficients, for the identity in which subsets are sorted by what they take from one part.
   - *Leads to* [What is a graph, and when are two graphs the same?](#graph-means): In the table of points and lines each column has two marks.
   - *Leads to* [Why must six people contain three?](#ramsey): The pigeonhole principle, used again and again, forces order.
   - *Leads to* [What does an average guarantee?](#chance-exists): An average over a finite probability space proves that a thing exists. It is the same theorem with weights.
   - *For the writer:* Problems: x.comb.tally.divisors, and x.comb.ramsey.same-number-of-friends, where the boxes must first be made one fewer. Of Vandermonde's identity show only parts (a) and (b), and leave out the remark on polynomials. Its second part uses that choosing $i$ people is choosing the $n-i$ who stay out. For the pigeonhole principle the rows are the objects, with one mark each, and the columns are the boxes. Its part (b) is about infinite collections, where the rule of sum replaces the average: finitely many finite sets have a finite union. The picture is a table with three leaders and three followers, with the sums 2, 1, 3 at the rows, 3, 2, 1 at the columns, and 6 at the corner.
4. **How does one count what overlaps?** **Exists:** `dev.comb.tally.exactly.what-overlaps`. 4 atoms.
   - *Answer:* Add the sizes, subtract the common parts of pairs, add those of triples, and so on. An element that lies in $d$ of the sets is counted once in the end, because a set with $d\ge1$ elements has as many even subsets as odd ones. If one stops early, one knows on which side one errs. The same numbers also say how many elements lie in exactly $m$ of the sets.
   - *Opening:* Three sets have two elements each, and any two of them share exactly one. Draw each set as a line that joins two points. How large is the union? Three, says one person, and draws a triangle. Four, says another, and draws a star. Both are right, so the pairs do not tell everything.
   - *Afterwards the reader can* count the elements outside several sets, and check the formula on a single element
   - *Afterwards the reader can* bound a number by stopping early
   - *Afterwards the reader can* count the primes up to a bound from a few small ones
   - *Afterwards the reader can* recognise in a question the sets that overlap
   - *Needs* [What does one learn by counting the same thing twice?](#counting-means): Elements and sets of indices are the rows and columns of a table.
   - *Needs* [In how many ways can one choose?](#counting-means): The number of the sets of $j$ indices.
   - *Leads to* [Everybody reports a total. How does one get the single numbers back?](#orders-first): The alternating sum undoes a sum over subsets, and the same is true over any order in which each element has finitely many below it.
   - *Leads to* [What does the simplest sieve give?](numbers.md#sieves): The primes strike out their multiples. The bounds from stopping early carry over as they stand.
   - *For the writer:* The theorem counts what lies in none of the sets. For the union take $X$ to be the union itself, so that this number is $0$, and solve for $|X|$. Write the formula out for two sets before the general sum. Problem: x.comb.tally.primes. The other proof of inclusion and exclusion, by multiplying out, may follow as a tangent. Derangements are the hats: if $n$ people take a hat at random, all $n!$ ways are equally likely, and the chance $D_n/n!$ that nobody has the own one is 0.375 for four people and 0.3679 to four digits for ten and for ten thousand. The sum explains why it settles. That the limit is $1/e$ is a fact of analysis and only named. The picture shows the triangle and the star, and beside them the centre of the star with its weights $+3$, $-3$, $+1$.

<a id="series-memory"></a>

### What does a power series remember of a sequence?

Everything, since the sequence is its list of coefficients. What one gains is an algebra. Adding series puts two families without common objects together, multiplying them forms pairs, and $\frac1{1-A}$ belongs to sequences of any length. A recurrence becomes an equation that one can solve. If the objects live on a set with names, one divides by factorials, and then the product shares out the names.

*What belongs here.* A reading belongs if it translates between a way of building objects, a recurrence and an operation with formal power series, and uses it to count. How fast the coefficients grow, and series as functions of a number, belong to analysis. Partitions of numbers and the inversion of series belong to the inquiries that follow.

1. **What happens to objects when their series are multiplied?** **Exists:** `dev.comb.genfun.operations.series-multiply`. 3 atoms.
   - *Answer:* They are paired. The coefficient of $X^n$ in a product collects all ways to share the size $n$ between two parts. So putting disjoint families together, forming pairs and stringing objects of positive size together become adding, multiplying and taking an inverse. And a question on objects may be answered by factoring a polynomial.
   - *Opening:* Two dice carry the numbers 1, 2, 2, 3, 3, 4 and 1, 3, 4, 5, 6, 8. Throw both and add. Every sum from 2 to 12 is exactly as likely as with ordinary dice. How does one find such dice, and are there others with whole numbers from 1 upwards?
   - *Afterwards the reader can* write the series of a family of objects with sizes, and read numbers off a series
   - *Afterwards the reader can* translate union, pairs and finite sequences into sum, product and inverse, and check that no object has size zero
   - *Afterwards the reader can* invert a series coefficient by coefficient, and say when this fails
   - *Afterwards the reader can* turn a question on sums into a question on factors of a polynomial
   - *Needs* [When have two collections the same number of elements?](#counting-means): The rules of sum and product, applied to the objects of each size.
   - *Needs* [In how many ways can one choose?](#counting-means): Words and selections, which are the first examples.
   - *Leads to* [What does a recurrence know about its solutions?](#series-memory): Rows of coins give a series with a denominator, and a denominator is a recurrence.
   - *Leads to* [What does a diagram show?](#partitions): With coins of every value one pays with the parts of a partition, and the series is an infinite product.
   - *For the writer:* Used from elsewhere: a commutative ring, for which the whole numbers and the fractions are enough at a first reading, and polynomials with their factors. Read "degree $n$" as "the coefficient of $X^n$". Say in one line what irreducible means and that a polynomial with whole coefficients has only one factorisation, up to order and signs. In the definition of series the letter is a small $x$; write $X$ throughout. Begin with two short polynomials, $(X+X^2)(X+X^3)$, multiplied term by term beside the table of the four pairs, before the general rule. The words with two letters come twice, as $\sum2^nX^n$ and as sequences of two objects of size 1. The dice open the reading and close it. Problem: x.comb.genfun.change, whose second part is counted by the Fibonacci numbers; the next reading finds a formula for them. The picture is the table of the 36 pairs for the strange dice, with equal sums joined, beside bars of the heights 1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1. Without the condition that the numbers begin at 1, the numbers 0 to 5 and 2 to 7 would do as well; say so.
2. **What does a recurrence know about its solutions?** **Exists:** `dev.comb.genfun.solutions.recurrence-knows`. 2 atoms.
   - *Answer:* How many there are and how two of them differ. The first $r$ terms may be chosen freely, and they determine the rest. Two solutions of a recurrence with an added term $d_n$ differ by a solution of the recurrence without it. If the characteristic polynomial has $r$ different roots, every solution of the latter is a sum of multiples of geometric sequences. If a root other than $0$ is repeated, powers of $n$ come in, and the series shows why.
   - *Opening:* Take the golden ratio $\varphi=\frac{1+\sqrt5}2=1.618\ldots$ and divide $\varphi^{10}$ by $\sqrt5$. The result is $55.0036\ldots$ In the sequence 0, 1, 1, 2, 3, 5, 8, …, where each number is the sum of the two before, the place 10 has the number 55, counted from 0. Rounding gives the right number at every place. Why should whole numbers, made by adding, come from powers of an irrational number?
   - *Afterwards the reader can* say how many solutions a linear recurrence has, and name coordinates for them
   - *Afterwards the reader can* solve a recurrence with different roots from its initial values
   - *Afterwards the reader can* remove a constant right side by a well chosen solution
   - *Afterwards the reader can* recognise a repeated root, and say what the solutions are then
   - *Needs* [What happens to objects when their series are multiplied?](#series-memory): The inverse of a series, for the fraction that belongs to a recurrence.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): No solution of $a_n = 2a_{n-1} + 1$ is marked as zero, but any two differ by a solution of $h_n = 2h_{n-1}$. So the solutions are a torsor. Choose one of them as origin, and the $1$ is gone.
   - *Leads to* [What does an eigenvalue depend on?](linear.md#invariant): On the sequences with $a_n = a_{n-1} + a_{n-2}$, forgetting the first term is a linear map. Its eigenvectors are the geometric sequences, and their ratios solve $\lambda^2 = \lambda + 1$. So there are two eigenvalues over the real numbers and none over the rational ones.
   - *For the writer:* Used from elsewhere: a field, linear maps between spaces of finite dimension, and that an injective one between spaces of equal dimension is surjective. In small cases, $r=2$, one can solve the two equations by hand; do so for the Fibonacci numbers first. Say "torsor" only after the sentence on differences, and explain it there: a set on which a group acts so that exactly one element carries any given point to any other. In the theorem on fractions the polynomial $Q$ is the characteristic polynomial read backwards, so the $\lambda_i$ are its roots, provided that $c_r\ne0$. Take real or complex numbers for the field $K$. In the proof the rule of sums in Pascal's triangle is used once; say it. Putting a number for $X$ is allowed there after multiplying by the denominators, because then both sides are polynomials. Show it with $Q=(1-X)^2$ and the series $\sum(n+1)X^n$ before the general proof, whose third step needs partial fractions and dimension and may be folded. Problem: x.comb.genfun.push. The picture shows the plane of the two initial values $(a_0,a_1)$ for the recurrence of Fibonacci, with the two lines of geometric solutions in the directions $(1,\varphi)$ and $(1,\psi)$, and the point $(0,1)$ as $\frac1{\sqrt5}(1,\varphi)-\frac1{\sqrt5}(1,\psi)$.
3. **What changes when the objects have names?** **Exists:** `dev.comb.genfun.labelled.names-change`. 4 atoms.
   - *Answer:* The size $n$ is now a set of $n$ different elements, and a pair of objects must also share out the elements. There are $\binom nk$ ways to do this, and dividing the coefficients by $n!$ hides exactly these numbers in the product. The derivative adds one new element. In this way partitions into blocks and permutations are counted by short equations.
   - *Opening:* Write 1. Begin each new row with the last number of the row before, and let each further number be its left neighbour plus the number above that neighbour. The rows are 1, then 1 2, then 2 3 5, then 5 7 10 15; each row is longer by one. The numbers 1, 1, 2, 5, 15 count something: in how many ways can 0, 1, 2, 3, 4 people sit down at tables, if only the company matters? What have the additions to do with it?
   - *Afterwards the reader can* decide whether a question needs ordinary or exponential series
   - *Afterwards the reader can* translate sharing out a set, and adding one element, into product and derivative
   - *Afterwards the reader can* find the Bell numbers in three ways, by sorting, by the triangle and by the series
   - *Afterwards the reader can* pass between powers, rising products and falling products with the two kinds of Stirling numbers
   - *Needs* [What happens to objects when their series are multiplied?](#series-memory): Product and inverse of series, and what they count without names.
   - *Needs* [In how many ways can one choose?](#counting-means): Binomial coefficients count the ways to choose the first part.
   - *Needs* [How does one count what overlaps?](#counting-means): The number of surjective maps, by inclusion and exclusion.
   - *Leads to* [What is a species?](#generating): A kind of structure, together with the way it is carried along when names change, is a species. Sum, product and derivative are defined for the structures themselves.
   - *Leads to* [How is a series inverted?](#generating): Cutting a set into connected pieces is the exponential of a series, whatever the pieces are.
   - *For the writer:* Used from elsewhere: partitions of a set, cycles of a permutation, and the derivative of a series, which is taken term by term. Say what each is in half a line. Give $\exp(A)=\sum\frac{A^n}{n!}$, for a series without constant term, before the definition. Before the theorem count the ways to divide three named elements into a first and a second part, either of which may be empty, and compare with the product of two ordinary series, which gives 4 and not 8. In the statement on Stirling numbers part (a) uses inclusion and exclusion from the inquiry before this one; show parts (b) and (c) first. The series of the Bell numbers uses $\exp(\exp X-1)$; write out its terms up to $X^3$. Problem: x.comb.genfun.bell-triangle, the triangle of the opening, so the reading ends on the second half of its first question; say so there, and recall Pascal's rule as a hint. The picture shows the fifteen partitions of four people, sorted by how many people do not sit with the last one, with the sums $1+3+3\cdot2+5$ of the recursion below.
4. **Why do brackets, trees and polygons have the same numbers?** **Exists:** `dev.comb.paths.objects.same-cut`. 2 atoms.
   - *Answer:* Because each of them is cut in the same way into two smaller objects of its own kind. This gives one recursion with one beginning, and so one sequence. For the series it is a quadratic equation $C=1+XC^2$. The solution is found by completing a square, $1-2XC=\sqrt{1-4X}$, and the coefficients are $\frac1{n+1}\binom{2n}n$.
   - *Opening:* A product of four factors is computed in three multiplications, and these can be done in $3!=6$ orders. But there are only five ways to set the brackets. Which two orders give the same brackets? And what else is counted by 1, 2, 5, 14?
   - *Afterwards the reader can* find the cut that divides an object into two smaller ones, and prove that every pair arises exactly once
   - *Afterwards the reader can* turn such a cut into a recursion and into an equation for the series
   - *Afterwards the reader can* recognise the Catalan numbers in a new family of objects
   - *Afterwards the reader can* compare a proof by an equation with one by a bijection
   - *Needs* [What happens to objects when their series are multiplied?](#series-memory): A cut into a pair becomes a product of series.
   - *Leads to* [How often is the winner ahead all the time?](#count-first): The same numbers count paths that never go below zero, and the rotation argument answers finer questions.
   - *Leads to* [How is a series inverted?](#generating): Trees with any number of branches satisfy an equation of higher degree, and Lagrange's formula reads off its coefficients.
   - *For the writer:* The comparison also speaks of a third proof, by rotation; it needs the ballot theorem and belongs to the reading on words that never go below zero. Used from elsewhere: a binary tree, which the statement on the four families defines by the cut itself, and the binomial coefficients $\binom{1/2}k$ with their rule of addition. For them say only that they are defined by the falling product and that the identity of Vandermonde, a polynomial identity, still holds. A balanced sequence has $n$ pairs of brackets, while a bracketing of $n+1$ factors as usually written has fewer, since the outermost pair is left out; say this before the refuted claim. The letter $t$ in the proof is our $X$. Show the recursion first and compute 1, 1, 2, 5, 14 from it; then the equation; then the formula. Of the four families take trees and polygons, and name the noncrossing partitions as the ones among all partitions that can be drawn on a circle without crossing. Problem: x.comb.genfun.handshakes. The picture shows the five bracketings of four factors, with the five trees and the five triangulated pentagons, matched by the cut: four sides of the pentagon carry the letters $a$, $b$, $c$, $d$, and the triangle at the fifth side is the last multiplication.

<a id="count-first"></a>

### What can be counted without making a list?

What can be moved. A move of a finite set to itself is often easy to describe even if nobody could write the set down. If the move pairs objects of opposite sign, the pairs cancel, and only the exceptions have to be counted. If it turns sequences in a circle, every circle has a known share of good ones. And if only sums over parts are known, differences give the parts back.

*What belongs here.* A reading belongs if a number, or the existence of an object, is found by letting a map act on the objects themselves, or by undoing a sum. Plain matching, with nothing left over, and counting twice belong to the inquiry before this one. Products of series belong to the inquiries on series, and sums over subsets and over other orders belong to the inquiry on orders.

1. **What is left when objects cancel in pairs?** 2 atoms.
   - *Answer:* Join the objects in pairs whose partners have opposite signs. Then the count with signs is the count with signs of the objects that have no partner. If only one is left, the difference is $1$. So one can know the difference of two enormous numbers and know neither of them. One condition is easily forgotten. The way back from the partner has to lead to where one came from.
   - *Opening:* Write $1000$ as a sum of different positive whole numbers, where the order does not matter and the number $1000$ alone counts as a sum with one term. There are $8\,635\,565\,795\,744\,155\,161\,506$ ways. Some have an even number of terms and some an odd number. How many more are there of one kind than of the other? None. There are exactly as many of each. And for $1001$? There the even ones win, by a single one. Who can know this?
   - *Afterwards the reader can* build a map that changes a sign and undoes itself, and test both
   - *Afterwards the reader can* find the exceptions of such a map, and read a signed count off them
   - *Afterwards the reader can* decide whether a number is even or odd without finding it
   - *Afterwards the reader can* find for a given $n$ by how much the even sums of different terms win or lose
   - *Needs* [How does one count what overlaps?](#counting-means): The switch, which puts one element into a subset or takes it out. It is the first map of this kind.
   - *Needs* [When have two collections the same number of elements?](#counting-means): A finite set is counted by dividing it into parts.
   - *Leads to* [What does one find by knowing that a number is odd?](#count-first): What if one set carries two such maps?
   - *Leads to* [What does a diagram show?](#partitions): The same theorem, read as a product of series, becomes a recursion that finds the number of all partitions of $n$ from a few earlier numbers, $16$ of them for $n=100$.
   - *Leads to* [Why does the count not depend on the cutting?](topology.md#euler): Points, edges and faces are counted with signs too, and almost everything cancels. There a theorem on dimensions of vector spaces does the work and not a pairing, so the two are only alike.
   - *For the writer:* Begin with $n=8$ and let the reader write down the six sums. The switch of the earlier page, put $1$ in or take it out, changes the sum. The first repair is to give the $1$ to the largest term or to take it from there. It pairs everything for $8$, and for $7$ it leaves $4+3$, which is the surplus. Here is the wrong turn. The reader now believes that what the rule leaves over is the answer. For $9$ it leaves $5+4$ and $4+3+2$, with opposite signs, so this rule was only not good enough. Let the reader find the way from $4+3+2$ to $5+4$, and only then draw the sums as rows of dots and state the rule in general. The smallest row goes to the slope, or the slope below all rows. Of the theorem state only the second half, on the numbers of sums, with "sum of different terms" for "partition into different parts". The first half, with the product, is not used, and Step 1 of its proof is left out. The heart is Step 3 of the proof, the question when the move is impossible. The row and the slope have to share a dot, and the row has to be as long as the slope or longer by exactly one. The sum $5+4$ shares a dot and can still move. With $k$ rows only two sums cannot, those with the terms $k,\dots,2k-1$ and $k+1,\dots,2k$. For $k=26$ the first list is $26,27,\dots,51$ with the sum $1001$, and the opening is answered. That $1000$ is not of this kind is seen from $950=\frac{25\cdot76}2$, $1001$ and the neighbours $975=\frac{25\cdot78}2$ and $1027=\frac{26\cdot79}2$. The refuted claim comes after the rule and before its proof that it undoes itself, since this is the step that one forgets. The picture shows the dots with the last row and the slope in red, before and after the move, and beside it the two shapes with three rows that cannot move, with $12$ and $15$ dots. Close with x.comb.moves.mirror. For its solution the page needs the reflection of a diagram and that diagrams which are their own mirror image can be bent into different odd rows. Show the second with one drawing for $5+3+3+1+1$, which becomes $9+3+1$, and cite comb.partitions.diagrams (b).
2. **What does one find by knowing that a number is odd?** *(tangent)* 2 atoms.
   - *Answer:* That something exists, although nobody has shown it. If a finite set has an odd number of elements, every map of the set to itself that undoes itself leaves an element alone. To see that the number is odd one uses a second map of the same kind, of which one knows what it leaves alone. In this way every prime number that leaves the remainder $1$ after division by $4$ is a sum of two squares. Applying the two maps in turn leads from the one exception to the other.
   - *Opening:* Look for positive whole numbers with $x^2+4yz=13$. There are three solutions, $(1,1,3)$, $(1,3,1)$ and $(3,1,1)$. Exchange $y$ and $z$. The first two change places. Three is odd, so somebody has to stay, and it is $(3,1,1)$. There $y=z$, so $4yz$ is the square of $2y$, and $13=3^2+2^2$. For $7$ there are no solutions at all, and $7$ is not a sum of two squares. Now take $1\,000\,033$, a prime number. Nobody wants to list the solutions. But if we only knew that their number is odd, we would know that $1\,000\,033$ is a sum of two squares.
   - *Afterwards the reader can* prove with two pairings of one set that something exists
   - *Afterwards the reader can* walk from one exception to the other, and say why the walk cannot run in circles
   - *Afterwards the reader can* find the two squares for prime numbers like $29$ and $41$
   - *Afterwards the reader can* decide for which odd prime numbers $p$ some square leaves the remainder $p-1$
   - *Needs* [What is left when objects cancel in pairs?](#count-first): The number of elements and the number of exceptions are both even or both odd.
   - *Leads to* [When is a prime a sum of two squares?](numbers.md#sums-squares): The same theorem, asked for all numbers. Other proofs use a square root of $-1$ and explain which prime numbers are sums of two squares and in how many ways.
   - *Leads to* [What has Hex to do with fixed points?](topology.md#fixed-hex): In a triangle with three colours the rooms have at most two doors, and an odd number of doors on the border proves that some room has all three colours. A walk that enters from the border and never uses a door twice ends in such a room or leaves again, and one of these walks must end inside. The lemma on degrees in a graph is behind both.
   - *Leads to* [What if there are no two sides?](#matching-c): Lay two ways of pairing over each other and follow them in turn. In a graph this decides whether a matching can be made larger.
   - *For the writer:* The wrong turn is to look for a proof by counting the solutions. The map must do it. The second map is best drawn. A solution is a square of side $x$ with four rectangles of sides $y$ and $z$ around it, turned like the sails of a windmill. Cover the lines inside and keep the outline. It can be cut in one other way into a square and four such rectangles. In the second cutting the sails may turn the other way round. This happens for $17$ from $(3,2,1)$ to $(1,2,2)$, so allow both senses from the beginning. Show it for $13$ and $17$, let the reader find the second cutting, and only then give the formulas with three cases, which may be folded together with their check. The outline cannot be cut in another way exactly if the side $y$ of the rectangles is the whole side of the square, $x=y$. Then $p=x(x+4z)$, and a prime number allows only $x=1$. Here "prime" is spent, and here the remainder $1$ after division by $4$ is spent too, since $z=\frac{p-1}4$ has to be a whole number. For $21$ there are two such solutions, $(1,1,5)$ and $(3,3,1)$, because $21=3\cdot7$, and the argument ends there. That is the refuted claim. For $17$ the walk is $(1,1,4)$, $(1,4,1)$, $(3,1,2)$, $(3,2,1)$, $(1,2,2)$, and it is the picture, with the five windmills in a line, joined in turn by "exchange" and "cut again". Of ring.gauss.fermat only the direction from the remainder to the two squares is the point of the page. The other one is a line on remainders of squares. The proof of the walk has two cases that differ only in parity, so tell it as a path in a graph in which every point has at most two neighbours. Say that the walk is no fast method. Close with x.comb.moves.minus-one. There the number of elements is known at once, and the reader finds out what a pairing leaves alone. It needs inverses modulo a prime number, which are named as known.
3. **What do Fibonacci's numbers count?** *(tangent)* 3 atoms.
   - *Answer:* The ways to cover a strip with tiles of length $1$ and $2$. A strip can be cut, and this gives the rule $F_{m+n}=F_mF_{n+1}+F_{m-1}F_n$ and the greatest common divisors. Two strips can exchange their ends behind a common cut. Only one pair of strips has no common cut, and this pair is the $1$ by which $5\cdot13$ and $8\cdot8$ differ.
   - *Opening:* In the sequence $1,1,2,3,5,8,13,21,\dots$ each number is the sum of the two before. Take one of them, and multiply its two neighbours. For $5$ one gets $3\cdot8=24$ and not $25$. For $8$ one gets $5\cdot13=65$ and not $64$. For $13$ one gets $8\cdot21=168$ and not $169$. The result differs from the square always by $1$, once too little and once too much in turn. A formula can check this. But if these numbers count something, then the $1$ is a thing too. What are they the number of, and which thing is left over?
   - *Afterwards the reader can* prove an identity for these numbers by choosing a place to cut
   - *Afterwards the reader can* find the greatest common divisor of two of them from their numbers in the sequence
   - *Afterwards the reader can* write a number as a sum of Fibonacci numbers without neighbours, from $1,2,3,5,8,\dots$ on, and say why there is only one way
   - *Needs* [What is left when objects cancel in pairs?](#count-first): A map that undoes itself pairs everything except what it cannot move.
   - *Needs* [When have two collections the same number of elements?](#counting-means): A surjective map between finite sets of equal size is injective.
   - *Helped by* [What does a recurrence know about its solutions?](#series-memory): The same numbers as powers of the golden ratio.
   - *Leads to* [How many tableaux are there?](#tableaux): A covered strip is a path with steps $1$ and $2$, and a common cut is a common point. Exchanging the ends of two paths at a common point proves in general that a determinant counts families of paths that do not meet, with a sign for the order in which they arrive. The identity of the opening is a case with two paths.
   - *Leads to* [Which numbers can be reached from two?](numbers.md#division): The proof for the greatest common divisors of $F_m$ and $F_n$ carries out Euclid's algorithm on $m$ and $n$.
   - *For the writer:* The page may begin with the well known trick, a square with side $8$ cut into two triangles and two trapezia that seem to fill a rectangle with the sides $5$ and $13$. The slopes $\frac38$ and $\frac25$ are not equal, and along the diagonal there is a gap of area $1$. Then come the tiles. The reader finds $1,2,3,5,8$ ways for strips of the lengths $1$ to $5$. The wrong turn is to exchange the ends of two strips always. It works only behind a common cut. The second strip begins one place later than the first, and the only pair without a common cut has long tiles only. Prove (a) and (b) of the first statement by looking at the last tile and at one place, and use (b) for the greatest common divisors. For the sums without neighbours count both sides. The index $1$ is left out, since $F_1=F_2$. There are as many such sets of indices as numbers that their sums can reach, and every number is reached by always taking the largest that fits. So none is reached twice. The determinant proof of the identity goes into the margin. The picture shows two strips, shifted by one, with the last common cut in red, and below them the pair without one. Close with x.comb.count.no-neighbours if it was not used as a drill before the counting proof, and otherwise with the question for which $n$ the number $F_n$ is even.
4. **How often is the winner ahead all the time?** 3 atoms.
   - *Answer:* In an election with $a$ votes against $b$, where $a>b$, the share of the orders of counting in which the winner leads after every vote is $\frac{a-b}{a+b}$. Write the order in a circle. Of the $a+b$ places at which one can begin to count, exactly $a-b$ are good ones, from which the winner leads all the way round. So one does not have to know which orders are good.
   - *Opening:* An election ends $60$ to $40$. The votes are drawn from the box one after another. How likely is it that the winner is ahead from the first vote to the last? And in a village where it ends $6$ to $4$? Does a large number of votes make it safer? A tie on the way does not count as being ahead.
   - *Afterwards the reader can* count sequences by putting them in circles, and say why one counts places and not sequences
   - *Afterwards the reader can* find the good starting places of a given circle
   - *Afterwards the reader can* calculate the likelihood of leading all the time, also if one must have more than twice as many votes
   - *Afterwards the reader can* see the numbers of Catalan as a case of an election
   - *Needs* [What does one learn by counting the same thing twice?](#counting-means): Pairs of an order and a starting place are counted by rows and by columns.
   - *Needs* [In how many ways can one choose?](#counting-means): The number of orders with $a$ letters of one kind and $b$ of the other.
   - *Helped by* [Why do brackets, trees and polygons have the same numbers?](#series-memory): The numbers of Catalan, found there with an equation for a series.
   - *Leads to* [Two players end level. How long was one of them behind?](#count-first): With one more vote for the winner this gives the formula $\frac1{n+1}\binom{2n}n$ of Catalan, but the $n+1$ is only the result of a calculation. What are the $n+1$ things?
   - *Leads to* [How is a series inverted?](#generating): With steps $1,0,-1,-2,\dots$ the same rotation proves Lagrange's formula for the inverse of a series.
   - *Leads to* [How does turning a word round prove Cauchy's theorem?](groups.md#fixed-points): Words are turned there too, lists of elements of a group whose product is $1$. One counts the lists that no turn changes, and here the places at which a turn is good. The method is alike, the sets and the questions are not.
   - *For the writer:* Let the reader first try five votes, $3$ to $2$, where two of the ten orders are good. The wrong turn is to say that the orders fall into circles of $a+b$ with $a-b$ good ones on each. The example $AABAAB$ has only three different turns. The repair is to count pairs of an order and a place, and the table with orders as rows and places as columns is known from an earlier page. Prove the cycle lemma with the picture that repeats the walk without end in both directions. It comes from below, goes up to infinity, and the good places are those from which it never returns to the height it has there. Between two copies the walk rises by $a-b$, so each period has as many last visits as heights gained. The second step of the proof should be told with one lamp per height, and its last sentence on classes modulo $m$ in the words "one period". After the theorem comes the refuted claim, "never behind" in place of "always ahead". For one vote each the formula gives $0$, and the right answer is $\frac12$. The correct formula in its witness rests on a theorem about paths between walls. It is easier to put one vote for the winner in front, which is also the proof for Catalan's numbers. The picture is the walk of $AABAABA$ repeated three times, with a lamp at the last visit to each height. Close with x.comb.moves.twice-ahead, which uses the lemma for steps that go up by at most one, comb.paths.cycle (a). Its proof is the same, because a walk that goes up by at most one passes every height. Say this in a line before the problem.
5. **Two players end level. How long was one of them behind?** 3 atoms.
   - *Answer:* If each of them wins $n$ tosses, she can be behind during $0,2,4,\dots,2n$ of them, and all these $n+1$ times are equally likely. This is what the $n+1$ in the formula of Catalan's numbers counts. Among the sequences that end level the share of those that are never behind is $\frac1{n+1}$, because "never" is one of $n+1$ equally frequent cases.
   - *Opening:* Ann and Ben toss a coin twenty times, and they end level, ten to ten. Draw the score as a path. Ann is behind during a toss if this piece of the path lies below the line $0$. So the toss that takes her from $0$ to $-1$ counts, and also the one that brings her back. On average she is behind during ten of the twenty tosses. Which is more likely, that she was behind during exactly ten, or that she was never behind?
   - *Afterwards the reader can* explain the denominator $n+1$ of Catalan's numbers without a calculation
   - *Afterwards the reader can* divide the sequences that end level into groups of $n+1$, with each time once in each group
   - *Afterwards the reader can* count by groups of which exactly one member is good, for paths with peaks and for cars in a street
   - *Needs* [How often is the winner ahead all the time?](#count-first): Circles and starting places, and why different places can give the same sequence. Here this cannot happen.
   - *Needs* [In how many ways can one choose?](#counting-means): The number of ways to write a number as an ordered sum of $k$ positive numbers, for the paths with peaks.
   - *Leads to* [What does the last zero know?](probability.md#walks): If the game may end anywhere, the times are not equally likely. The extremes are the most frequent, $6$, $4$, $6$ of sixteen games with four tosses. That page finds a law of the same shape for the last moment at which a long game is level. The two questions are alike, and the proof of this page does not carry over.
   - *Leads to* [What do rings of beads know about prime numbers?](groups.md#fixed-points): There a ring of beads has a prime number of places, so a circle has as many members as places, or only one. Here the numbers $n+1$ and $n$ have no common divisor, so every circle has $2n+1$ members. The theorem on orbits and stabilisers gives both.
   - *For the writer:* Let the reader guess and write the guess down, and come back to it after the theorem. Then come the six paths with four tosses and the times $0,0,2,2,4,4$. The page on brackets and trees left a question open, whether one can put the sequences into sets of $n+1$ with one balanced sequence in each. Quote it here. The wrong turn is to turn the level sequences themselves. The turns of $++--$ have the times $0,2,4,2$ and those of $+-+-$ have $0,4$, so the groups have four and two members and are not fair. The walk comes back to its height, so no place is distinguished. The repair is one step up more. Then the walk rises by $1$ in each period, and one leaves out a step up in all $n+1$ possible ways. The circle $++-+-$ gives the times $0,4,2$ and the circle $+++--$ gives $0,2,4$. These are all six paths, each once, since putting a step up in front leads back to the circle. So no pairs have to be counted. This ending is the remark after the proof in the atom, and it is better for the page than the fourth step. The heart of the proof is the tilt. Measure heights from a line that rises by $1$ in one period. Then all heights in a period are different, and the height of the step that was left out has a rank among the steps up. The rank is the number of steps up below zero. The reader finds this if the picture is drawn before it is said. The picture is two periods of the walk of seven steps $++--+-+$ on the rising line. Its four steps up have the ranks $2,3,1,0$ from left to right, and beside it stand the four paths with $4,6,2,0$ steps below zero. Say the reason with numbers first. Within one period the line rises by less than $1$, so it decides between equal heights and changes no order of different ones. Ask where this fails in the election with $60$ to $40$. If the walk rises by more than $1$ in a period, the tilt over a part of a period can be more than $1$ and can change the order of two heights. For $BBAAAAA$ this happens, and for $AABAAB$ two tilted heights are even equal. Then comes part (b) of comb.paths.cycle, exactly one good start if the sum is $1$, whatever the steps. The tilt proves it in a line, since the good start is the lowest tilted place. So the proof in the atom, which uses the last minimum, is not needed. Use it for the paths with $k$ peaks, where whole mountains are turned and not single steps. The $k$ turns are different, because only one of them is good. Parts (a) and (c) of that statement are not for this page. The count of the paths with peaks may be folded. Close with x.comb.paths.parking, where the additional thing is a parking place and one turns the wishes.
6. **What comes after $1,2,4,8,16$?** 3 atoms.
   - *Answer:* That depends on how the numbers were put together, and a table of differences shows it. If the numbers count things that are put together from blocks, its left edge tells how many blocks of each size there are. For the regions between the chords of a circle the edge is $1,1,1,1,1$ and then only $0$, so the next number is $31$. Values and left edge determine each other, by sums with the same binomial coefficients, once without signs and once with them.
   - *Opening:* Mark points on a circle and join each to each by straight lines. Do it so that no three lines meet in one point inside. With $1,2,3,4,5$ points there are $1,2,4,8,16$ regions. How many are there with six? Say a number first, and then draw and count.
   - *Afterwards the reader can* make a table of differences, and put a sequence together again from its left edge
   - *Afterwards the reader can* add up squares, cubes and other polynomials
   - *Afterwards the reader can* find the numbers of permutations without a fixed point from a table of factorials
   - *Afterwards the reader can* say what one must know to be entitled to a next number
   - *Needs* [How does one count what overlaps?](#counting-means): The hats, whose number was found there by inclusion and exclusion.
   - *Needs* [In how many ways can one choose?](#counting-means): Binomial coefficients, and how the power of a sum is multiplied out.
   - *Leads to* [Everybody reports a total. How does one get the single numbers back?](#orders-first): The hats were sorted by a set of people, so the sum was really one over subsets. Such a sum can be undone over every order in which each element has only finitely many below it, and one theorem covers all.
   - *Leads to* [What does it take for a series of $p$-adic numbers to converge?](numbers.md#padic-analysis): If distances between numbers are measured by divisibility by $p$, then every continuous function on the $p$-adic integers with $p$-adic values is an infinite sum of multiples of binomial coefficients, and the multipliers are again the left edge of the table.
   - *Leads to* [Why are area and slope inverse to each other?](analysis.md#riemann-integral): Taking differences and adding up are to sequences what derivative and integral are to functions. The constant that one is free to choose is the first term.
   - *For the writer:* The wrong turn is that each new point doubles the number. Let the reader say why, and they will say that it cuts every region in two. This is true only for the second point. The third leaves one half as it is and cuts the other into three, and up to five points the errors balance. Then give the number by drawing one chord after another. A new chord with $c$ crossings makes $c+1$ new regions, so there are $1+\binom n2+\binom n4$. Two facts are used and should be said. A region is convex, and two chords that cross belong to four points. A reader who draws a regular hexagon gets $30$, because three chords meet in the middle. Now write the table of differences under $1,2,4,8,16,31,57$ and look at its left edge. The table begins with one point, so the place $0$ belongs to $n=1$. The theorem follows from one line and one remark. Moving a sequence by one place is the identity plus taking differences, $E=1+\Delta$, so $E^n$ and $\Delta^k$ are multiplied out by the binomial theorem, which the page on choices has for commuting elements of any ring. Before that show with $E^2=1+2\Delta+\Delta^2$ on the squares what a product of such maps means. The remark is that the multipliers are determined by the values, one after another. The hats need it. The second surprise is the table of the factorials $1,1,2,6,24,120$. Its left edge is $1,0,1,2,9,44$, the numbers of ways in which nobody gets their own hat. The reason is one sentence, all ways are sorted by the set of the people with a wrong hat. The formula is known, and new is only where the numbers stand. Part (c), the sums, turns squares and cubes into one line each. The picture is the table with its left edge in red, beside the circle with six points. Close with x.comb.moves.next-number, whose last part says that after $1,2,4,8,16$ any number may follow. It uses that a polynomial of degree at most $4$ with five zeros is $0$, which is named as known.

<a id="generating"></a>

### What does a whole sequence know as one function?

1. **What is a recursion as a function?** 5 atoms.
2. **How is a series inverted?** 3 atoms.
   - *Needs, traced:* [In how many ways can a network be reduced to a tree?](#graphs-first)
3. **What is a species?** 6 atoms.

<a id="partitions"></a>

### How do partitions count?

1. **What does a diagram show?** 5 atoms.
2. **What does a $q$ add to a binomial coefficient?** 4 atoms.
   - *Needs, traced:* [How many invertible matrices are there?](groups.md#gl)

<a id="tableaux"></a>

### Why do pairs of standard tableaux count permutations?

1. **How does a permutation become two tableaux?** 4 atoms.
2. **How many tableaux are there?** 3 atoms.
3. **What is a Schur polynomial?** 3 atoms.
   - *Needs, traced:* [Why are characters orthogonal?](groups.md#characters) · [How is a determinant computed cleverly?](linear.md#determinant) · [Where do the irreducible ones live?](groups.md#symmetric-reps) · [How many tableaux are there?](#tableaux)

<a id="tilings"></a>

### How many ways are there to tile a region?

1. **When is there none?** 4 atoms.
2. **How does a determinant count tilings?** 7 atoms.
   - *Needs, traced:* [How many tableaux are there?](#tableaux)
3. **How are two tilings joined?** 3 atoms.
   - *Needs, traced:* [How much must two subspaces share?](linear.md#dimension)

<a id="closed-forms"></a>

### When has a sum a closed form?

1. **How does a machine prove an identity?** 3 atoms.
   - *Needs, traced:* [How many solutions does a system of linear equations have?](linear.md#elimination) · [How can one see whether an infinite sum has a value?](analysis.md#series)
2. **Which are the classical sums?** 7 atoms.
   - *Needs, traced:* [What does one learn by counting the same thing twice?](#counting-means)

## Orders and inversion

What is comparable, and what is not.

<a id="orders-first"></a>

### What do the chains of an order know?

Here a chain is a way up, a finite list in which each element is larger than the one before. Three counts of chains answer three questions. Count all chains between two elements, those with an even number of steps against those with an odd number, and you can undo a sum over an element and everything below it, if only finitely much is below. Count the fewest chains that cover a finite order, and you know how many elements can stand side by side with none above another. Count the full chains through one element, and you know how much room it takes from the others.

*What belongs here.* A reading belongs if its subject is an order and the answer comes from its chains. Suprema and closures belong to the inquiry on two orders at once, and the pictures that are forbidden in a lattice to the one on lattices. Matchings, which prove one of the theorems a second time, have the next inquiry.

1. **Everybody reports a total. How does one get the single numbers back?** 3 atoms.
   - *Answer:* If each total is the sum over an element and the finitely many below it, the single numbers are found by adding the totals with certain integers as weights, some of them negative. The weights depend on the order alone. The weight of $y$ for $x$ is the number of chains from $y$ up to $x$ with an even number of steps minus the number of those with an odd number. For adding up is $1+N$, where $N$ takes the part that comes from strictly smaller elements, and it is undone by $1-N+N^2-\cdots$. The powers of $N$ count chains.
   - *Opening:* Three departments use one workshop. Each unit reports the hours of itself and of all units below it, each unit counted once. The reports are $20$ for the workshop, $40$, $50$ and $60$ for the departments and $140$ for the head office. How many hours did the head office work itself?
   - *Afterwards the reader can* find the single numbers from the totals in a small order
   - *Afterwards the reader can* calculate a weight in two ways, from an equation and from chains
   - *Afterwards the reader can* say why inclusion and exclusion has only the weights $1$ and $-1$, and why some other orders have other weights
   - *Afterwards the reader can* find an order with a given weight
   - *Needs* [How does one count what overlaps?](#counting-means): Inclusion and exclusion, and that a set with elements has as many even subsets as odd ones.
   - *Needs* [What happens to objects when their series are multiplied?](#series-memory): The power series $1+X+X^2+\cdots$ and $1-X$ have the product $1$.
   - *Helped by* [What comes after $1,2,4,8,16$?](#count-first): A sum over subsets, undone there with differences.
   - *Leads to* [Which totals does one really need?](#orders-first): Among the $49$ divisors of $1\,000\,000$ all but four have the weight $0$. Can one see which, without counting chains?
   - *Leads to* [Why does the count not depend on the cutting?](topology.md#euler): If $y$ is smaller than $x$, the chains strictly between them can be drawn as points, edges, triangles and so on. Points minus edges plus triangles and so on is an Euler characteristic, and the weight is this number minus $1$.
   - *Leads to* [Why are area and slope inverse to each other?](analysis.md#riemann-integral): On the numbers $0,1,2,\dots$ the sum of all earlier values is undone by the difference of two neighbours. For continuous functions of a real number integral and derivative play these parts.
   - *For the writer:* The first try is $140-40-50-60=-10$. The workshop was taken away three times and has to come back twice, so the answer is $30$. Now the wrong turn. The reader knows inclusion and exclusion and expects the signs to alternate from level to level, with the weight $1$ for the workshop. That gives $10$. Let them find that $k$ departments give the weight $k-1$, and that $1$ for $k=2$ is the case that they know from sets. The heart is the inverse of $1+N$. Write the sum as a table with rows and columns for the five units and do it once with numbers before it is done for every order. $N^k$ counts the chains with $k$ steps, and it vanishes between two given elements as soon as $k$ is large. Then the three cases, subsets, divisors and the numbers $0,1,2,\dots$, where the same calculation is the product of $1-X$ and $1+X+X^2+\cdots$. The proof for subsets with the switch may be left to the reader. Say also that the weights satisfy two systems of equations, one that begins at the lower element and one that begins at the upper one, because $1+N$ is undone from the left and from the right. The page on generating pairs uses the second one, because the weights of subgroups are easiest to find from above. The picture is the order of the five units, once with the totals and once with the weights $1,-1,-1,-1,2$, and beside it the one chain with one step and the three with two. Close with x.comb.chains.every-number.
2. **Which totals does one really need?** 2 atoms.
   - *Answer:* In a finite lattice, only those of $x$ itself and of the elements that are meets of elements directly below $x$. All others have the weight $0$. The weight of such a meet is the number of even sets of elements directly below $x$ that have this meet, minus the number of odd ones. So the weights are what is left of inclusion and exclusion after equal terms are collected.
   - *Opening:* For each divisor $n$ of $1\,000\,000$ somebody has added up a function $f$ over all divisors of $n$ and tells only the sum $F(n)$. There are $49$ such sums. To find $f(1\,000\,000)$ four of them are enough. Which four, and why are the other $45$ not needed?
   - *Afterwards the reader can* find totals that must have the weight $0$, without calculating
   - *Afterwards the reader can* find the weights for the divisors of a number
   - *Afterwards the reader can* collect the equal terms of inclusion and exclusion for sets with a common core
   - *Needs* [Everybody reports a total. How does one get the single numbers back?](#orders-first): The weight of an element in a sum over an order. The weights are determined, and they are a count of chains.
   - *Needs* [When does every set have a best bound?](algebra.md#two-orders): Largest lower bounds and smallest upper bounds. The page calls them meet and join.
   - *Leads to* [What does Möbius undo?](numbers.md#arithmetic-functions): For divisors the weight of $d$ for $n$ depends only on $\frac nd$. This function of one number is the classical function of Möbius.
   - *Leads to* [How likely is it that two elements generate the whole group?](#orders-first): The subgroups of a group form a lattice. What does a sum over subgroups count?
   - *For the writer:* Begin with $500\,000$ and $200\,000$. Every smaller divisor of $1\,000\,000$ divides one of them, so subtract both totals. What divides both, the divisors of $100\,000$, was taken away twice and comes back. So the four are found by inclusion and exclusion, and the first guess, that near elements count and far ones do not, is wrong. Both $250\,000$ and $100\,000$ are reached by two divisions by a prime, and their weights are $0$ and $1$. Then name what was used, elements directly below $x$, meets, and a finite lattice, and do the same for every $x$. The heart is one line of the proof. An element $z$ smaller than $x$ is counted with all sets of those elements directly below $x$ that are equal to $z$ or lie above it. There is at least one such element, so the switch cancels everything. The atom has the theorem at the top of a lattice. The elements up to $x$ form a lattice with $x$ at the top, and the weights in it are the same. Now collect. In the opening nothing has to be collected. In the workshop three pairs of departments and one set of three have the same meet, and $3-1=2$ is the weight of the page before. The refuted claim says that the weight of such a meet is never $0$. Turn its example upside down, so that it speaks about meets as the page does. There two sets cancel. The other version of the theorem, from the bottom with joins of atoms, is a remark. For divisors say the result in words, $(-1)^r$ if one divides by $r$ different primes, and $0$ if some prime is used twice. The product rule is a drill for two exponents, and its general proof is folded. The picture is the square of $7\times7$ divisors, grey except for four in one corner with $1,-1,-1,1$. Close with x.comb.chains.common-core.
3. **How few chains cover an order?** 3 atoms.
   - *Answer:* In a finite order, as few as the largest number of elements of which none lies above another. That one needs so many chains is clear, since each chain takes at most one of these elements. That so many are enough is the theorem of Dilworth. So a covering by chains and a set of incomparable elements of the same size prove for each other that nothing better exists.
   - *Opening:* Choose some of the numbers from $1$ to $100$ so that none of them divides another. The numbers from $51$ to $100$ show that $50$ are possible. Are $51$ possible? And what have the chains $1,2,4,8,\dots$ and $3,6,12,\dots$, in which each number is twice the one before, to do with it?
   - *Afterwards the reader can* prove that a covering by chains is best possible by showing incomparable elements
   - *Afterwards the reader can* divide a finite order into as few levels as possible
   - *Afterwards the reader can* find in a long list of numbers a long rising or falling part
   - *Afterwards the reader can* show for some graphs, such as a ring of five points, that they are not the graph of incomparable elements of an order
   - *Needs* [Everybody reports a total. How does one get the single numbers back?](#orders-first): Orders in which some elements are not comparable, and their chains.
   - *Needs* [What does one learn by counting the same thing twice?](#counting-means): If there are more objects than boxes, two are in one box.
   - *Needs* [How few colours keep neighbours apart?](#graph-means): Colours for the points of a graph, for the last part.
   - *Leads to* [What prevents a matching?](#matching-c): How does one find the chains? Write every element twice, on the left and on the right, and join $x$ on the left with $y$ on the right if $x<y$. A matching joins the elements to chains, and the larger it is, the fewer chains there are. So the theorem follows from one on matchings.
   - *Leads to* [How many points force a convex polygon?](#ramsey): An order with more than $rs$ elements has a chain with more than $r$ elements or more than $s$ incomparable ones. The theorem there on points in the plane is of the same kind.
   - *For the writer:* For the opening take the chains $m,2m,4m,\dots$ for the fifty odd numbers $m$. They cover all numbers up to $100$. Say at once that this is the question of the page. A few chains that cover everything are a reason why no large set of incomparable elements exists. Is there always such a reason? Then first the easy half, levels. The elements with nothing below them form a level, and one takes levels away until nothing is left. As many levels are needed as a longest chain has elements. The wrong turn is to do the same with chains, always taking a longest one. For $2,3,4,8,12,36$ and divisibility this takes $2,4,12,36$ and leaves $3$ and $8$ alone, three chains in all, while $2,4,8$ and $3,12,36$ are enough. The heart is the second step of the proof. Take a covering by as many chains as a largest set of incomparable elements has members, and mark in each chain the highest element that lies in some set of this size. The marked elements are incomparable themselves. Draw this for the six numbers after $36$ has been taken away. The chains $2,4,8$ and $3,12$ get their marks at $8$ and $12$, and $36$ lies above $12$, the top of its chain, so it can be put on it. Here the example hides a step. If a chain goes on above its mark, the new element is taken only with the part up to the mark. What is left has no set of the largest size any more, so one chain fewer covers it. Show this for four elements with $x<z$, $y<z$ and $x<a$ only, covered without $a$ by the chains $x,z$ and $y$. The last part reads the theorem as one on colours. Colours are chains, so the graph of incomparable elements needs no more colours than it has mutual neighbours, and a ring of five points can never be such a graph. The picture shows the six numbers twice, with the greedy chain and with the two good ones. Close with x.comb.order.monotone.
4. **How many sets are possible if none contains another?** 3 atoms.
   - *Answer:* As many as there are sets of middle size, and no more. Build the whole set up from nothing, one element after another. A set with $k$ of the $n$ elements lies on the fraction $1:\binom nk$ of all these ways up, and no way meets two of the sets. So the fractions add up to at most $1$, and the middle sizes have the smallest ones.
   - *Opening:* Write ten real numbers, each at least $1$, and put a plus or a minus in front of each. There are $1024$ choices of signs. If all ten numbers are $1$, the sum is $0$ in $252$ cases. Can you choose the ten numbers so that more than $252$ of the sums are $0$? Or so that more than $252$ of the sums differ from each other by less than $2$?
   - *Afterwards the reader can* bound a family of sets by the share that each takes of the ways up
   - *Afterwards the reader can* say which families reach the largest number
   - *Afterwards the reader can* find in a question on sums or divisors the sets of which none contains another
   - *Needs* [In how many ways can one choose?](#counting-means): Binomial coefficients and orders of a list.
   - *Needs* [What does one learn by counting the same thing twice?](#counting-means): Pairs of a way up and a set on it are counted in two ways.
   - *Helped by* [How few chains cover an order?](#orders-first): The number of incomparable elements is bounded by chains there too, by few that cover and not by all.
   - *Leads to* [Which families of sets avoid a pattern?](#algebra-counts): What if all sets have the same size, at most half of the whole, and every two of them must share an element? One can count there with the seats of a round table in place of the ways up.
   - *Leads to* [Does it depend on the dimension?](probability.md#walks): The number $252$ of $1024$ is also the chance that a walk with ten steps on a line ends where it began. For an even number $n$ of steps it falls like $1:\sqrt n$, and for an odd number it is $0$.
   - *For the writer:* Let the reader try the opening with other numbers first, and then turn to the sets. A choice of signs is the set of the plus signs. Every number is at least $1$, so a larger set gives a sum that is larger by at least $2$. So of the sets whose sums differ by less than $2$ none contains another. The atom also allows numbers up to $-1$, which only exchange the two signs. The question on sums has become one on sets. The wrong turn is to look for a family to which nothing can be added. Among the subsets of $\{1,2,3,4\}$ the two sets $\{1\}$ and $\{2,3,4\}$ are such a family, and six sets are possible. The count of ways up shows the price, since $\{1\}$ alone takes a quarter of all ways and a set with two elements only a sixth. State the inequality with the fractions as the real result, because it is stronger than the bound. Then ask which families have the largest number of sets. For them the fractions add up to exactly $1$, so no way up avoids the family, and for an odd number of elements one exchanges elements one at a time. The proof of this may be folded. The picture shows the sixteen subsets of four elements in rows of $1,4,6,4,1$ with one way up in red, and beside each row its fraction $1,\frac14,\frac16,\frac14,1$. The proof comb.order.sperner.proof-by-symmetric-chains covers all subsets with as many chains as there are sets of middle size. It fits in the margin, as the theorem of Dilworth made visible. Close with x.comb.chains.divisors.
5. **How likely is it that two elements generate the whole group?** *(bridge)* 2 atoms.
   - *Answer:* Each pair of elements generates exactly one subgroup. So the number $|H|^2$ of all pairs in $H$ is a sum over the subgroups of $H$, and this sum can be undone. For $A_5$ the chance is $\frac{19}{30}$. The same count says how many copies of $A_5$ two elements can generate together. It is $19$. The generating pairs are of $19$ kinds, if pairs that a symmetry of $A_5$ carries into each other are of one kind, and for a finite simple group that is not abelian the number of kinds is the number of copies.
   - *Opening:* Take two of the $60$ even permutations of five things at random, the same one twice being allowed. How likely is it that every one of the $60$ can be made from these two? The answer is a fraction, and its numerator comes back in another question. Lists of such permutations are multiplied place by place. How long may the lists be, if two of them are to be enough to make all others?
   - *Afterwards the reader can* find the chance that $k$ elements generate a small group from the list of its subgroups
   - *Afterwards the reader can* name subgroups that must have the weight $0$
   - *Afterwards the reader can* explain why a generating pair, copied into two factors, does not generate the product
   - *Afterwards the reader can* decide how many copies of a finite simple group that is not abelian two elements can generate, from the number of generating pairs and the number of symmetries of the group
   - *Needs* [Which totals does one really need?](#orders-first): A proper subgroup that is no intersection of maximal ones has the weight $0$.
   - *Needs* [What does a set of elements generate?](groups.md#subgroups): The subgroup generated by a set.
   - *Needs* [What does dividing out the kernel leave?](groups.md#homs): Two surjective maps with the same kernel differ by an automorphism.
   - *Needs* [Why has a cyclic group one subgroup for each divisor?](groups.md#cyclic): A cyclic group has one subgroup for each divisor of its order, for the drill.
   - *Needs* [What can be made of a single permutation if one may rename the points?](groups.md#alternating): $A_5$ is simple.
   - *Needs* [Why are the fibres of an orbit map cosets?](groups.md#fibres): If only the identity leaves a pair alone, its orbit is as large as the group.
   - *Needs* [Can one watch less of an icosahedron and still see a group?](groups.md#larger-specimens): The $120$ symmetries of the group $A_5$.
   - *Leads to* [Which subgroups does a product have besides the obvious ones?](groups.md#direct): If each of two columns generates the group and an automorphism carries one into the other, the two elements generate only its graph in these two factors. That page finds all subgroups of a product of two groups.
   - *Leads to* [What does Möbius undo?](numbers.md#arithmetic-functions): For a cyclic group and one element the weights are those of the divisors of its order, and the count gives the number of generators as a sum over these divisors.
   - *For the writer:* Begin with $S_3$ and count the pairs by the subgroup that they generate. There are $36$ pairs, and $1$, $3\cdot3$ and $8$ of them stay in smaller subgroups, so $18$ are left, one half. Undoing the sum is the same count from above. For $A_5$ show the nine kinds of subgroups with their orders, numbers and weights in a table, and let the reader find the weight of a subgroup of order $3$. Then the products. The wrong turn is to take a generating pair in each factor. The pairs $(x,x)$ and $(y,y)$ generate only the diagonal. Write the two generators as a table with two rows and read it by columns. Each column has to generate $A_5$, and no symmetry may carry one column into another. The heart is that this is enough. If the second factor depended on the first, a symmetry would carry one column into the other. If the third depended on the first two, take an element that is trivial at the first place and one that is trivial at the second. By the case of two factors their third places can be chosen freely. Their commutator is trivial at both, so it would be trivial at the third place too, and the group would be abelian. Tell this for two and three factors, and fold the general step. The number $19$ is in both places for a reason. Divide $\frac{2280}{3600}$ above and below by $120$, the number of symmetries. Then $\frac{2280}{120}=19$ stands above and $\frac{3600}{120}=30$ below. That nothing more cancels is luck. For the simple group with $168$ elements, which has $336$ symmetries, the same division gives $\frac{57}{84}=\frac{19}{28}$, and the number of copies is $57$. The picture is the table with nineteen columns and two rows. The drill after the first half is x.comb.chains.dials, parts (a) and (b). Close with x.comb.chains.two-letters, where three columns are different and still not independent.

<a id="matching-c"></a>

### When can everyone be matched?

1. **What prevents a matching?** 6 atoms.
2. **What if there are no two sides?** 7 atoms.
3. **How is a matching found by algebra?** 2 atoms.
   - *Needs, traced:* [When does a polynomial have a nonzero value?](#algebra-counts)
4. **When is nobody tempted to leave?** 3 atoms.
   - *Needs, traced:* [What is the best value of a linear function?](linear.md#inequalities) · [When does a chain settle?](linear.md#positive-matrices)

<a id="network"></a>

### How much can flow through a network?

1. **Why is the largest flow the smallest cut?** 5 atoms.
2. **How many smallest cuts are there?** 3 atoms.
   - *Needs, traced:* [How few lines hold everything together?](#graph-means)
3. **When is a flow cheapest?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What does equal dimension buy?](linear.md#dimension) · [Why does the count not depend on the cutting?](topology.md#euler) · [What certifies that there is none?](linear.md#inequalities)

<a id="matroids"></a>

### What do cycles in a graph share with dependent vectors?

1. **What is independence without vectors?** 5 atoms.
2. **When does greed succeed?** 2 atoms.
3. **What do two notions of independence share?** 7 atoms.
   - *Needs, traced:* [What is independence without vectors?](#matroids)

## Graphs

Points and lines, coloured, cut and drawn.

<a id="graph-means"></a>

### What is a graph?

A finite set with a relation that is symmetric and never holds between a point and itself. One draws points and lines, but only the relation counts. Everything else is asked about this relation: when two graphs are the same, where one can go, how few lines hold everything together, when one can walk along every line once, and how many colours keep neighbours apart. A graph is also a space, and then "connected" keeps its meaning.

*What belongs here.* A reading belongs if it explains a first property of finite graphs from walks and from maps between graphs. Counting the graphs of a kind, graphs in the plane, eigenvalues, and graphs with many edges belong to the inquiries that follow.

1. **What is a graph, and when are two graphs the same?** **Exists:** `dev.comb.graphs.maps.same-graph`. 2 atoms.
   - *Answer:* A graph says of any two points whether they are neighbours. For every question that does not mention the names of the points, two graphs are the same if a matching of their points respects neighbours and non-neighbours. To show that two graphs differ, one looks for a property that every such matching preserves. The numbers of lines at the points are one, and they are not enough. A graph with $n$ points can look like its complement exactly if $n$ or $n-1$ is divisible by 4.
   - *Opening:* Draw a pentagon, and in another colour its five diagonals. The diagonals form a star. Follow the star with a pencil: it is a closed line through all five points, so it is a pentagon again. For which numbers of points can a figure and its missing lines have the same shape?
   - *Afterwards the reader can* describe a graph as a relation, and pass to its complement
   - *Afterwards the reader can* prove that two graphs are isomorphic by a map, and that they are not by a property
   - *Afterwards the reader can* count edges by the ends at the points
   - *Afterwards the reader can* say why a bijective map that respects neighbours need not be an isomorphism
   - *Needs* [When have two collections the same number of elements?](#counting-means): Bijective maps and the rule of fibres.
   - *Needs* [What does one learn by counting the same thing twice?](#counting-means): The sum of the degrees counts the ends of all edges.
   - *Leads to* [When can one get from every point to every other?](#graph-means): The hexagon and the two triangles differ because in one of them one cannot go everywhere.
   - *Leads to* [Why must six people contain three?](#ramsey): A graph and its complement colour all pairs with two colours. Six points are enough to force a triangle in one of them.
   - *For the writer:* Used from elsewhere: relations and bijective maps. Of the definition of graphs show the first paragraph here, and walks, paths and cycles as far as the hexagon needs them; components and trees come in the two readings that follow. The same holds for the names: complete graph, path, cycle, clique and independent set now, forest and bipartite later. The lemma on the sum of degrees allows several edges between two points; say that our graphs are the case with at most one. Hide the sentence on the sum of the degrees in the first paragraph until the lemma has shown it. Before the hexagon say why a renaming preserves both properties: it sends walks to walks and triangles to triangles, and so does its inverse. There, "connected" means that a walk leads from each point to each other one. The exchanges in the last remark turn one graph into the other, which is another use of the word "connected". Problem: x.comb.walks.four-points. The picture shows the pentagon and its star, and beside them the four sets $A$, $B$, $C$, $D$ in a row, with cliques in the middle, and the arrows from $A$ to $B$ to $D$ to $C$ to $A$.
2. **When can one get from every point to every other?** **Exists:** `dev.comb.graphs.connected.every-point`. 3 atoms.
   - *Answer:* When nothing separates them. A graph is connected if walks lead everywhere. Equivalently, every division of its points is crossed by a line, or, every function that does not change along lines is constant. The last form carries over to spaces: the space made of the lines is connected exactly if the graph is.
   - *Opening:* Two white knights stand in the upper corners of a board with $3\times3$ cells, two black ones in the lower corners. A knight moves two cells straight and one sideways, to an empty cell. Can white and black change places? Trying moves on the board is confusing. Draw instead a line between any two cells that are one move apart, and pull the lines straight.
   - *Afterwards the reader can* turn a puzzle with moves into a graph, and find something that no move changes
   - *Afterwards the reader can* prove that a graph is connected in three ways, and that it is not by a division
   - *Afterwards the reader can* shorten a walk to a path, and measure distance
   - *Afterwards the reader can* if one knows open sets, say what the space of a graph is, and why an interval cannot be divided
   - *Needs* [What is a graph, and when are two graphs the same?](#graph-means): Graphs, their complements and maps between them.
   - *Leads to* [How few lines hold everything together?](#graph-means): Among the connected graphs with given points, the smallest ones are the trees.
   - *Leads to* [What do powers of the matrix count?](#spectra): How many walks of a given length there are is read off the powers of a matrix.
   - *For the writer:* Begin with the third paragraph of the definition of graphs, up to "exactly one component". The puzzle leads to the theorem in its last section: the positions form a second graph, and the order around the ring is a function that no move changes. Used from elsewhere: open sets of the real line; a set is open in $[0,1]$ if it is the part in $[0,1]$ of an open set of the line; continuous functions and the intermediate value theorem. Of the space of a graph show only its first paragraph up to the open sets; the graphs there may have several edges between two points and loops, ours have not. Our edges have no direction, so choose for each edge which end is its beginning. A reader who does not know spaces may skip the last theorem; say so. Equivalence relation in half a line. Problem: x.comb.walks.complement, whose last part needs the least number of edges of a connected graph; come back to it after the next reading, which proves it. The picture shows the board with the numbers and the ring beside it, with the four knights in their colours, and the cell 5 alone.
3. **How few lines hold everything together?** **Exists:** `dev.comb.graphs.trees.hold-together`. 2 atoms.
   - *Answer:* With $n$ points $n-1$ lines, and the graphs that achieve it are the trees. A line on a cycle is superfluous, and every other line is needed. So a tree is the least that connects, and at the same time the most that has no cycle. Between any two of its points there is exactly one path.
   - *Opening:* Butane, a gas in lighters, has 4 carbon atoms. A carbon atom has four bonds, a hydrogen atom one. The atoms can be arranged as a chain or with a branch. In both cases there are 10 hydrogen atoms. Why does the shape not matter?
   - *Afterwards the reader can* recognise a tree by any two of three properties
   - *Afterwards the reader can* decide whether an edge can be removed without cutting the graph
   - *Afterwards the reader can* find a spanning tree, and count how many edges are superfluous
   - *Afterwards the reader can* use the sum of the degrees together with the number of edges
   - *Needs* [When can one get from every point to every other?](#graph-means): Connected graphs, and shortening a walk to a path.
   - *Leads to* [How many trees are there on given points?](#graphs-first): How many trees are there with $n$ named points? The degrees tell the letters of a word, and only their order is left open.
   - *Leads to* [In how many ways can a network be reduced to a tree?](#graphs-first): How many spanning trees has a graph?
   - *Leads to* [What is independence without vectors?](#matroids): Sets of edges without a cycle behave like linearly independent vectors, and spanning trees like bases.
   - *For the writer:* The words component, tree, leaf, spanning tree and forest are shown again from the definitions of the first reading. In the theorem on trees $|E|$ is the number of edges. Show the second theorem first: its proof says why every walk can go round a line that lies on a cycle, and the first proof uses this in one word. Its third step, on two different paths, is the hardest; draw it. Say there that along a path only one new line is available at each point. That the degrees add up to $2n-2$ is the lemma of the first reading. Work out the first part of the problem in the text, for a molecule without rings: $2(k+h-1)=4k+h$, so $h=2k+2$. The problem x.comb.walks.alkanes then continues with rings. The picture shows the graph with seven points and the lines 12, 23, 31, 34, 45, 56, 64, 67, and beside it the spanning tree without 12 and 45, with the path 1, 3, 4, 6, 7 marked.
4. **When can one walk along every line exactly once?** **Exists:** `dev.comb.graphs.eulerian.every-line-once`. 2 atoms.
   - *Answer:* A walk that passes through a point uses two of its lines. So only the ends can have an odd number of them. This condition is also enough in a connected graph: with no odd point there is a closed walk, and with $2k\ge2$ odd points one needs exactly $k$ walks. To visit every point once is a different question, and no such simple test is known.
   - *Opening:* Draw the house of Santa Claus, a square with both diagonals and a roof, without lifting the pencil and without drawing a line twice. The crossing of the diagonals does not count as a point. Many children find a way. But nobody who began at the tip of the roof has ever succeeded. Why?
   - *Afterwards the reader can* decide from the degrees how many strokes a drawing needs, and where they begin and end
   - *Afterwards the reader can* construct a closed walk along every edge from a longest walk
   - *Afterwards the reader can* turn a question on bridges, tiles or strokes into a graph
   - *Afterwards the reader can* keep walks along every edge apart from cycles through every vertex
   - *Needs* [When can one get from every point to every other?](#graph-means): Walks and connected graphs.
   - *Needs* [What is a graph, and when are two graphs the same?](#graph-means): The number of points with an odd degree is even.
   - *Leads to* [How many friends must everybody have so that all can sit in one round?](#graphs-first): A condition on the degrees that forces a cycle through all points.
   - *For the writer:* The remark after the first proof is the case of two odd points and is contained in the second theorem; leave it out. In its third step a closed walk may be begun at any of its points; to find an unused line at a point of the walk, go from the walk to an unused line and stop at the first unused line on the way. In the house the degrees are 2 at the tip, 4 at the two upper corners and 3 at the two lower ones, so every way begins at one lower corner and ends at the other. Problem: x.comb.walks.dominoes. The picture shows the house with the degrees, and the town of Königsberg with a small point on each bridge, 4 and 7 points and 14 lines.
5. **How few colours keep neighbours apart?** **Exists:** `dev.comb.graphs.colouring.how-few-colours`. 3 atoms.
   - *Answer:* A colouring is a map to a complete graph that respects neighbours. So a colouring of $H$ gives one of $G$ as soon as $G$ is mapped to $H$, and mutual neighbours need different colours. Two colours suffice exactly if there is no odd cycle. Coloured one after another, with at most $D$ neighbours each, the points need at most $D+1$ colours. But many colours may be needed although there is no large clique.
   - *Opening:* Five committees share members as in a pentagon: each one with the next, the last with the first, and no others. Committees that share a member cannot meet at the same hour. No three committees exclude each other pairwise. Are two hours enough?
   - *Afterwards the reader can* translate a timetable into a colouring
   - *Afterwards the reader can* decide whether two colours suffice, and give a colouring or an odd cycle as proof
   - *Afterwards the reader can* bound the number of colours from below by a clique and from above by the degrees
   - *Afterwards the reader can* see a colouring as a map, and compose it with other maps
   - *Needs* [What is a graph, and when are two graphs the same?](#graph-means): Maps of graphs, complete graphs and cliques.
   - *Needs* [When can one get from every point to every other?](#graph-means): Components and walks, on which the colours alternate.
   - *Leads to* [Can a graph need many colours without a reason one can see?](#colouring): Graphs without triangles that need as many colours as one likes.
   - *Leads to* [What does the chromatic polynomial count?](#colouring): The number of colourings, as a function of the number of colours, is a polynomial.
   - *For the writer:* Say that a graph is bipartite if two colours suffice, where one colour may stay unused. The theorem of Brooks and the graphs of Mycielski are only named. In the second part of the greedy theorem read: if every independent set has at most $a$ points, then $a\,\chi(G)\ge n$. In the proof on two colours the closed walk of odd length gives an odd cycle by the second step. Say once that a map of graphs is what the atoms call a homomorphism. Problem: x.comb.walks.bad-order. The picture shows the pentagon with the colours 1, 2, 1, 2, 3, mapped to the triangle, with the fibres $\{1,3\}$, $\{2,4\}$ and $\{5\}$ over the corners.
6. **When do differences come from heights?** **Exists:** `dev.comb.heights.loops.which-sign-is-wrong`. 3 atoms.
   - *Answer:* Exactly when they add up to zero along every cycle. In a connected graph with $n$ points and $m$ lines it is enough to test $m-n+1$ round trips, one for each line outside a spanning tree, and fewer are never enough if there is more than one value. On a yard paved with stones the round trips about the single stones are enough, and if one stone is missing, a single value remains that no choice of heights removes.
   - *Opening:* Four flights of stairs run around a tower, and a sign on each says "4 steps up". Every corner can be built, and whoever walks around has climbed 16 steps and is back at the beginning. Which sign is wrong?
   - *Afterwards the reader can* decide whether given differences come from heights, and find the heights by walking
   - *Afterwards the reader can* find one wrong sign from round trips that overlap, and say when that is impossible
   - *Afterwards the reader can* choose the round trips that must be tested with a spanning tree, and say why fewer do not suffice
   - *Afterwards the reader can* see colourings with two colours, prices and times as heights with values in other groups
   - *Needs* [When can one get from every point to every other?](#graph-means): Walks, closed walks, and that a function with the same value at neighbours is constant on a connected graph.
   - *Needs* [How few lines hold everything together?](#graph-means): Spanning trees and the number of their edges.
   - *Helped by* [How few colours keep neighbours apart?](#graph-means): The theorem on odd cycles is the case of a group with two elements.
   - *Helped by* [What prevents a system from being solvable?](linear.md#elimination): Each edge of a graph says how much higher its end is than its beginning. To find heights is to solve one linear equation for each edge. If the signs along a round trip add up to $s \ne 0$, these equations add up to $0 = s$.
   - *Helped by* [What can one do with points when none of them is zero?](geometry.md#affine): If the differences on a connected graph come from heights, one may choose the height of one vertex, and all others follow. Without this choice only differences have a meaning, as for points of a line on which no origin is marked.
   - *Leads to* [What does a section fail by?](groups.md#cocycle): Choose an element above each element of a quotient group. If the normal subgroup is abelian, the errors $f(x,y)$ of products may come from a function $c$ of single elements, as signs $d(x,y)$ come from heights. Then a better choice removes them.
   - *Leads to* [How does one measure the angle along a path?](topology.md#loops-first): The angle along a path is a sum of small differences, and around a hole it need not return to its beginning.
   - *Leads to* [Where is surjectivity lost?](topology.md#sheaves): On a tower where all four signs say $4$ steps up, heights fit at every corner and not all around. In the same way a holomorphic function without zeros has a logarithm near each point, but perhaps none on the whole region.
   - *For the writer:* Asked for in issue 1582 as the first reading for the page of the day "right everywhere, wrong as a whole". The problem on mountain huts in the reading on trees proves the first theorem for closed walks and numbers. New here are cycles, any abelian group, the number of tests with its sharpness, and the hole. Values in a group that is not abelian are left to the assignment "Notes that must fit together". Problems: x.comb.heights.rates, x.comb.heights.camps, x.comb.heights.cube.

<a id="graphs-first"></a>

### What does one know of a graph from its degrees?

Someone tells for every point only how many neighbours it has. For trees this leaves open just the order of the letters in a word, so the trees can be counted. For other graphs it leaves open what one can change by exchanging two lines again and again. Degrees of at least half the number of points force a round trip through all points, if there are at least three. And a rule about pairs of points can force that one point is joined to all others or that all degrees are equal. In the second case arithmetic can show that there is no such graph.

*What belongs here.* A reading belongs if it starts from the numbers of neighbours, or if its first step is to find them. What a graph is, what a tree is, and walks along every line have their pages in the inquiry before this one. Colours, matchings and drawings on surfaces have inquiries of their own.

1. **Six people each say how many of the others they know. Can they all be telling the truth?** 4 atoms.
   - *Answer:* Put the numbers in order, the largest first. Let the first person know as many of the next ones as this number says, and lower the number of each of these by one. Cross the first person out, put the rest in order and begin again. The list belongs to a graph exactly if this can be done until nobody is left. It is allowed to choose the partners with the largest numbers, because of an exchange. If the first person knows $y$ and not $x$, and $x$ has at least as many friends as $y$, then $x$ has a friend other than $y$ whom $y$ does not know, and the two lines can be exchanged. By such exchanges one gets from any graph to any other in which everybody has the same number as before.
   - *Opening:* Six people say how many of the others they know. The answers are $4,4,4,4,1,1$. Knowing each other is mutual. The sum is even, as it must be, and nobody claims to know more than five others. Can all six be telling the truth? Try to draw it.
   - *Afterwards the reader can* decide for every list of numbers whether it belongs to a graph, and draw one
   - *Afterwards the reader can* find in a false list with an even sum some people who together need more than they and the others can offer
   - *Afterwards the reader can* change a graph into any other one with the same degree at each point, two lines at a time
   - *Afterwards the reader can* say when the degrees at the named points determine a graph
   - *Needs* [What is a graph, and when are two graphs the same?](#graph-means): Graphs and degrees, the even sum, and two different graphs with the same degrees.
   - *Leads to* [How many trees are there on given points?](#graphs-first): Can one count what a list leaves open? For trees one can.
   - *Leads to* [What does it look like backwards?](probability.md#chains): How does one draw a graph with given degrees at random? Exchange two lines chosen by chance, again and again, and count it as a step if the chosen exchange is impossible and nothing changes. Every such graph can be reached, by the theorem of this page. That all become equally likely in the long run is a question for that page.
   - *For the writer:* The wrong turn is that an even sum and no number too large are enough. Each of the four can know three of the four, so each needs somebody outside. That takes four lines, and the two others offer two. Then change little, to $4,4,3,3,1,1$, and draw it by crossing out, $3,2,2,1,0$, then $1,1,0,0$, then $0,0,0$. Why may the first person choose the largest ones? With $2,2,2,1,1$ one can go wrong. If one of the first three takes the two with $1$, then two people are left who need two each. Anybody may be crossed out first, but only with the largest partners is one sure not to go wrong. The heart is the exchange. Draw it as a square with corners $v,x,z,y$, two opposite sides black and the two others red. If $v$ knows $y$ and not $x$, and $x$ needs at least as many as $y$, then $x$ has a neighbour $z\ne y$ that is not a neighbour of $y$. That $z$ is neither $y$ nor $v$ is where a reader slips, above all if $x$ and $y$ know each other, so stop there. The two theorems after it are this one picture. The people $A$ to $F$ with $4,4,3,3,1,1$ have exactly two graphs, one with the lines $AE$, $BF$ and one with $AF$, $BE$, and one exchange leads from the first to the second. Then go back to the lie. The inequalities of Erdős and Gallai turn its reason into a test. This is a count of ends and has a short section of its own. Prove that they are needed, which is the opening again, and state that they are enough. The proof is in the atom and long. The page before this inquiry has a hexagon and two triangles with the same degrees, and they are one exchange apart. Close with x.comb.degrees.only-one, with the hint to ask when no exchange is possible.
2. **How many trees are there on given points?** 2 atoms.
   - *Answer:* With $n$ named points there are $n^{n-2}$. Take the smallest leaf away and write down its neighbour, again and again until two points are left. This gives a word with $n-2$ letters, and every word comes from exactly one tree. A point with $d$ neighbours stands in the word $d-1$ times. So the degrees tell which letters the word has, and only their order is left open.
   - *Opening:* Four towns are to be joined by three roads, so that one can get from each to each. There are $16$ plans, if the towns have names and two plans differ as soon as one road does. For five towns and four roads there are $125$, for six and five $1296$. That is $4\cdot4$, $5\cdot5\cdot5$ and $6\cdot6\cdot6\cdot6$. Draw the $16$ plans, and ask where two free choices among four towns could be hidden in a plan.
   - *Afterwards the reader can* turn a tree into a word and a word into a tree
   - *Afterwards the reader can* count the trees with given degrees
   - *Afterwards the reader can* find in how many trees a point is a leaf, or a given line occurs
   - *Needs* [How few lines hold everything together?](#graph-means): Trees, their number of lines, and that a tree has leaves.
   - *Needs* [In how many ways can one choose?](#counting-means): The number of words with given letters.
   - *Helped by* [Six people each say how many of the others they know. Can they all be telling the truth?](#graphs-first): For trees the list of degrees has a much simpler test.
   - *Leads to* [In how many ways can a network be reduced to a tree?](#graphs-first): What if not every road can be built? Then the degrees no longer tell enough.
   - *Leads to* [What is a species?](#generating): There are $n^n$ maps of $n$ points to themselves, and as many trees with a marked head and a marked tail, which may be the same point. Is there a rule that turns the one into the other and does not ask for names?
   - *For the writer:* The $16$ plans are $4$ stars and $12$ paths, and the $125$ are $5$ stars, $60$ paths and $60$ others. A power comes out of a sum of quite different numbers, and this asks for one description of all plans. The wrong turn is that the degrees at the named points already fix a tree. For three points they do, and for stars always. For four points with the degrees $2,2,1,1$ there are two trees, $3-1-2-4$ and $4-1-2-3$. There are also two orders of the letters $1$ and $2$. So one letter is needed for each leaf that is taken away until two points are left, namely the point where it was attached. Many readers will write down the leaf itself. Let them, and ask how often each town occurs then. Do the coding once by hand for a tree with seven points, and then backwards. Backwards is the hard half, and the question there is which leaf was taken first. It is the smallest number that is not in the word. The heart is this sentence, since it needs that the letters show the degrees. For the comparison one line on each other proof is enough. The one by Joyal turns a map into a tree with a head and a tail. The picture is the tree with seven points, its leaves numbered in the order in which they fall, with the word below. Problems for the way are x.comb.graphs.leaves, in which on average about $\frac1e$ of the points are leaves if $n$ is large. Close with x.comb.degrees.missing-line.
3. **In how many ways can a network be reduced to a tree?** 2 atoms.
   - *Answer:* Fix one point. In a tree each other point has exactly one first step towards it. So a spanning tree is a choice of one neighbour for every other point, and there are at most as many trees as the product of the degrees of the other points. Only the choices that run in a circle have to be taken away. How many these are depends on the circles in the network, which the degrees do not show. A determinant with the degrees of the other points on its diagonal counts what is left, since its terms cancel for every choice with a circle.
   - *Opening:* Two networks have six stations and nine lines each, and at every station three lines meet. In one of them there are three stations on each side of a river, and every line crosses it. The other consists of two triangles joined by three lines. How many lines can be closed so that everything still hangs together? Four, in both. In how many ways? In the first network in $81$ ways, in the second in $75$. The degrees are all the same. What makes the difference?
   - *Afterwards the reader can* turn a spanning tree into a choice of one neighbour for every other point, and back
   - *Afterwards the reader can* count the spanning trees of a small network, by a sum over circles or by a determinant
   - *Afterwards the reader can* say what the degrees do not know, for two networks with the same degrees
   - *Needs* [How few lines hold everything together?](#graph-means): Spanning trees.
   - *Needs* [How does one count what overlaps?](#counting-means): Inclusion and exclusion.
   - *Needs* [What is the sign of a permutation?](groups.md#cycles): A permutation splits into circles, and a circle of length $l$ is made of $l-1$ exchanges.
   - *Needs* [Why are all volumes multiples of one?](linear.md#determinant): A determinant is a sum over all permutations with signs.
   - *Helped by* [What is left when objects cancel in pairs?](#count-first): Terms with opposite signs cancel, and the terms that are left are the objects one wants.
   - *Leads to* [How well is a graph connected?](#spectra): Leave no point out. The whole matrix, with the degrees on the diagonal and $-1$ for every line, has the eigenvalue $0$. What does the next one tell?
   - *Leads to* [How is a determinant computed cleverly?](linear.md#determinant): The matrix is a product of a matrix with one column for each line and its transpose. So the theorem follows also from the formula of Cauchy and Binet.
   - *For the writer:* Let the reader close four lines so that everything still hangs together, and see that five lines without a circle are left. There are $126$ ways to close four of nine lines, and one can count the bad ones by hand. For a larger network this breaks down. So look for a description of the good ones. The first idea gives a wrong number. Fix a station, and let each of the five others choose one of its three lines. This gives $3^5=243$, more than $126$. It breaks as soon as two stations choose each other. The choices without a circle are exactly the trees, and that is the first theorem. Now take the choices with circles away, the triangle first, $2\cdot2-1=3$. Then comes the turning point of the page. If only stations that choose each other are forbidden, both networks leave $243-162+18=99$ choices. So far they look the same. The longer circles make the difference, $18$ choices by the river and $24$ with the two triangles. This is what the degrees do not know. The heart is that a determinant writes down this sum by itself. A term takes from the diagonal a choice of a neighbour and from the other places a set of circles. A circle of length $l$ brings $(-1)^{l-1}$ from the permutation and $(-1)^l$ from its entries, so one minus sign, whatever its length. For the second network put the sum and the terms of the determinant side by side, which is the shortest way to the theorem. The proof in the atom is the same count for any weights. Say once that a circle of choices may have length $2$, and that a longer cycle of the graph gives two circles, one for each direction. Two circles in one choice have no common point, because a point chooses only once. That the left out point does not matter follows, because both determinants count the same trees. The picture is the second network with five arrows, once with a circle of three in red and once as a tree. Close with the question for the complete network, where the determinant gives the formula of the page before in a few lines, as in comb.graphs.cayley.proof-by-a-determinant.
4. **How many friends must everybody have so that all can sit in one round?** 1 atoms.
   - *Answer:* Half of all people is enough. If there are at least three people and everybody knows at least half as many others as there are people, there is a round in which everybody knows both neighbours. It is found by turning. Seat the people in any order, and where two neighbours do not know each other, turn a part of the round so that this place disappears and no new bad place arises. With one friend less the round can be impossible.
   - *Opening:* Twenty guests come to dinner, and there is one round table. Each of them knows at least ten of the others. Can they sit so that everybody knows both neighbours? And can they always do so if each knows only nine?
   - *Afterwards the reader can* seat a party by turning parts of a round
   - *Afterwards the reader can* apply the conditions of Dirac and Ore, and say that nothing follows if they fail
   - *Afterwards the reader can* find a path through all points where there need not be a round
   - *Needs* [When can one walk along every line exactly once?](#graph-means): A round through every point is another question than a walk along every line.
   - *Leads to* [How much must a list of degrees say to force a round trip?](#graphs-first): It is enough that everybody has half. Must really everybody have so many, or is it enough for some?
   - *For the writer:* Nine is not enough. Two families of ten may know nobody in the other family. Then the wrong turn is to count all lines instead of the lines at each point. Nineteen people who all know each other and one who knows a single one of them make $172$ of the $190$ possible pairs, and there is no round. No share of all lines below one is enough, since the missing lines may all be at one person. So look at the lines at each person. The heart is the turn. Let $v_n$ and $v_1$ be neighbours in the round who do not know each other. If somewhere $v_1$ knows $v_{i+1}$ and $v_n$ knows $v_i$, turn the part from $v_1$ to $v_i$ in its place. Then $v_n$ sits beside $v_i$, and $v_1$ beside $v_{i+1}$. Such an $i$ exists, because there are only $n-1$ places and the two together have at least $n$ friends. Let the reader do it with eight people and one bad place before the count. Only the sum of two degrees is used, and only for two who do not know each other, and this is the theorem of Ore. So if there is one bad place between two people whose numbers have at least the sum $n$, one turn repairs it, and a line between two such people can be added without changing the answer. The next page needs this sentence. The proof is a method, with at most as many turns as there are bad places. For graphs in general no quick method is known that decides whether there is a round. The picture is the round before and after, with the turned part in red. Close with x.comb.degrees.in-a-row.
5. **How much must a list of degrees say to force a round trip?** *(tangent)* 2 atoms.
   - *Answer:* Order the degrees from small to large. A few points with few neighbours do no harm, if enough other points have very many. The exact test of Chvátal is this. Let there be at least three points. If for some $i\ge1$ below half of $n$ there are $i$ points with at most $i$ neighbours, then there must be more than $i$ points with at least $n-i$. Every graph whose list passes has a round trip. A list that fails proves nothing, since $2,2,2,2,2$ fails and belongs only to a round. But the test cannot be weakened, because for each list that fails some graph with degrees at least as large has no round.
   - *Opening:* Five people know $2,2,2,3,3$ of the others. Draw two different graphs for this, one with a round through all five and one without. Now five people know $2,2,3,3,4$. Draw this, and you will find a round, although two of them know fewer than half of the five. Must there be one? Which of the numbers matter?
   - *Afterwards the reader can* apply the test to a list
   - *Afterwards the reader can* build for a list that fails a graph without a round whose degrees are at least as large
   - *Afterwards the reader can* see the theorem of Dirac as the case in which there is nothing to test
   - *Needs* [How many friends must everybody have so that all can sit in one round?](#graphs-first): The turn, and that a missing line between two points whose degrees have at least the sum $n$ can be added without changing the answer.
   - *Helped by* [Six people each say how many of the others they know. Can they all be telling the truth?](#graphs-first): Which lists occur at all.
   - *For the writer:* Begin with the graph that has no round, since it explains the test. Take $i$ points away from a round, and at most $i$ pieces are left. So a graph has no round if $i$ points hold together $i+1$ pieces. Make everything else as large as possible, with $i$ points that are joined to all, $i$ single points, and one piece in which all are joined. Its degrees are the staircase that a list must exceed somewhere. For $n=5$ and $i=2$ it is $2,2,2,4,4$. The wrong turn is that a list which fails belongs to a graph without a round. The list $2,2,2,2,2$ fails and belongs only to a round. What is true speaks of lists that are at least as large at every place. The theorem of Dirac is the case in which no $i$ has to be tested. The heart of the proof is to add lines as long as there is no round, and then to choose the missing line whose ends have the most neighbours. Everybody who is not joined to one end has few neighbours, and there are too many such people. It uses the turn in the form of the older proof, comb.graphs.ore.proof, where one line is missing. Show that as a remark after the method. The picture is the staircase for $n=9$ and $i=3$, with the graph beside it. Close by letting the reader find the list with the fewest lines that passes for six points although at least two of them have only two neighbours. It is $2,2,2,4,4,4$, with nine lines.
6. **If any two people have exactly one common friend, does somebody know everybody?** 2 atoms.
   - *Answer:* Yes, in every finite group. Otherwise all would have the same number $d\ge3$ of friends, and there would be $d(d-1)+1$ people. Now count walks along friendships that return after $p$ steps, where $p$ is a prime number that divides $d-1$. They can be turned, so their number is divisible by $p$. But a direct count leaves the remainder $1$.
   - *Opening:* Anna comes with two couples, and she knows all four. Any two of the five have exactly one common friend. Try to find another group of this kind in which nobody knows everybody. If everybody had three friends, there would have to be seven people, namely one person, the three friends, and one more friend for each of these. Why can seven people not have three friends each?
   - *Afterwards the reader can* show that a rule about pairs forces all degrees to be equal, unless somebody knows everybody
   - *Afterwards the reader can* count walks that return, by a recursion
   - *Afterwards the reader can* find a remainder by turning walks of prime length
   - *Afterwards the reader can* say where it is used that the group is finite
   - *Needs* [What is a graph, and when are two graphs the same?](#graph-means): The sum of all degrees is even.
   - *Needs* [When have two collections the same number of elements?](#counting-means): Two sets are compared by a one to one map.
   - *Helped by* [How does turning a word round prove Cauchy's theorem?](groups.md#fixed-points): Words of prime length are turned there to find elements in a finite group, in the sense of algebra.
   - *Leads to* [Everybody has $d$ friends, friends of a person are never friends of each other, and nobody shares two friends with anybody. How few people are possible?](#graphs-first): What if everybody has the same number of friends, friends have no common friend, and all others exactly one? There counting is not enough.
   - *Leads to* [How does turning a word round prove Cauchy's theorem?](groups.md#fixed-points): The group of the turns acts on walks here and on words there, and the same congruence is used. There it finds an element, and here it forbids a graph.
   - *Leads to* [When does a plane made only of points and lines have coordinates?](geometry.md#projective): The sets of friends would be the lines of a finite plane. Such planes exist for many $d$, but none of them can come from a friendship.
   - *For the writer:* Seven people with three friends each would have $21$ ends of lines, an odd number. So the first lemma on graphs settles $d=3$. For $d=4$ there would be $26$ lines, and each would lie in exactly one triangle, but $26$ is not divisible by $3$. For $d=6$ both tests pass, with $93$ lines and $31$ triangles. Here the wrong turn ends, that each case dies by a small count of its own. Now look back. A line is a walk that returns after two steps, and a triangle one that returns after three. The numbers $2$ and $3$ divide $d-1$ for $d=3$ and $d=4$. For $d=6$ the next try is $5$, and there are $7626$ walks that return after five steps, one more than a multiple of $5$. So the first lemma on graphs was the case $p=2$ of the general proof, and this should come as a surprise at the end. Before it comes the lemma that all have equally many friends. Match the friends of two strangers. Then show where finiteness is used, with a group of infinitely many people that grows by one new friend for each pair without a common one. The picture is the windmill of Anna and the couples, and beside it a walk of length five drawn as a ring with its five beginnings. Close with x.comb.degrees.twelve-friends.
7. **Everybody has $d$ friends, friends of a person are never friends of each other, and nobody shares two friends with anybody. How few people are possible?** *(tangent)* 1 atoms.
   - *Answer:* For $d\ge2$ at least $d^2+1$. This can be reached for $2$, $3$ and $7$ friends, and perhaps for $57$, and for no other number. That is a statement on eigenvalues. If the bound is reached, any two people who are not friends have exactly one common friend. This says what the square of the matrix of friendships is. So there are only three eigenvalues, and they must occur a whole number of times.
   - *Opening:* Everybody in a group has three friends. No two friends of a person know each other, and two people never have two common friends. Begin at one person and draw friends and friends of friends. How many people are there at least? Can you join them so that nobody else is needed? Then try it with four friends each.
   - *Afterwards the reader can* find by a tree a lower bound for the number of points, if there are no circles of three or four
   - *Afterwards the reader can* turn a rule on common neighbours into an equation for a matrix
   - *Afterwards the reader can* exclude a graph because an eigenvalue would occur a number of times that is not whole
   - *Needs* [If any two people have exactly one common friend, does somebody know everybody?](#graphs-first): Counting settled every case there. Here it settles some and not all.
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): A real symmetric matrix has an orthonormal basis of eigenvectors.
   - *Leads to* [What do powers of the matrix count?](#spectra): The powers of the matrix count walks. So the eigenvalues know the number of returning walks of every length at once, and the trace is only the first of these numbers.
   - *For the writer:* The tree gives $1+3+6=10$, and joining the six last people in the right way gives the graph of Petersen. For four friends one needs $17$ people. Count circles of five. In a graph that reaches the bound each line lies in $(d-1)^2$ of them, so there are $\frac{d(d^2+1)(d-1)^2}{10}$. For $d=4$ this is not a whole number. The wrong turn is to hope that such counts settle all cases. For $d=5$ the number is $208$ and for $d=6$ it is $555$, and still there is no such graph. Say why a matrix should know anything about friends. Write a table with $1$ for friends and $0$ for others. Its square counts common friends. So the rule of the page is an equation, and the heart is $A^2+A-(d-1)I=J$. Do $d=5$ in full. The eigenvalues other than $5$ are $\frac{-1\pm\sqrt{17}}2$. Since $\sqrt{17}$ is not rational and the trace is $0$, both must occur equally often. But there are $25$ of them. Then the general case. If $\sqrt{4d-3}$ is not rational, both occur equally often, and $d=2$. Otherwise it is a whole number that divides $15$. Say openly that this does not find the smallest number for four friends. It is $19$. The page can show that $17$ and $18$ are not enough, and that is a problem for the reader. That $19$ is enough is known and only quoted. Show the graph with fifty points by its rule modulo $5$, and let the reader check that there is no circle of four. For $57$ friends and $3250$ people the question was still open in October 2026. Check this again before the page is published. The picture is the tree for three friends, closed up to the graph of Petersen. Close with x.comb.degrees.four-friends.

<a id="colouring"></a>

### How many colours does a graph need?

1. **What do greedy colours cost?** 6 atoms.
2. **Can a graph need many colours without a reason one can see?** 4 atoms.
   - *Needs, traced:* [What does a variance promise?](probability.md#averages-settle) · [What do greedy colours cost?](#colouring) · [What do combinatorial coverings of a sphere prove?](topology.md#degree)
3. **What does the chromatic polynomial count?** 4 atoms.
   - *Needs, traced:* [How few lines hold everything together?](#graph-means)

<a id="minors"></a>

### What does it mean that one graph is inside another?

1. **What is a minor?** 3 atoms.
   - *Needs, traced:* [How few lines hold everything together?](#graph-means) · [Which are the only obstacles?](#planar)
2. **How much is a graph like a tree?** 8 atoms.
   - *Needs, traced:* [What is a minor?](#minors) · [Which orders have no infinite bad sequence?](logic.md#strength)

<a id="planar"></a>

### When can a graph be drawn without crossings?

1. **What does Euler's formula forbid?** 4 atoms.
   - *Needs, traced:* [What is the sign of a permutation?](groups.md#cycles) · [What does a closed curve do to the plane?](topology.md#fixed-hex)
2. **Which are the only obstacles?** 6 atoms.
   - *Needs, traced:* [What does Euler's formula forbid?](#planar)

<a id="spectra"></a>

### What do the eigenvalues of a graph know?

1. **What do powers of the matrix count?** 5 atoms.
   - *Needs, traced:* [How does an extremal principle find an eigenvalue?](linear.md#perturb)
2. **How well is a graph connected?** 7 atoms.
3. **What does electricity know about spanning trees?** 4 atoms.
   - *Needs, traced:* [How few lines hold everything together?](#graph-means) · [How well is a graph connected?](#spectra)

## How much disorder is possible?

Large structures contain small orderly ones.

<a id="ramsey"></a>

### How much disorder is possible?

1. **Why must six people contain three?** 6 atoms.
2. **What happens in infinite sets?** 3 atoms.
   - *Needs, traced:* [Why must six people contain three?](#ramsey)
3. **Which patterns survive every colouring?** 4 atoms.
   - *Needs, traced:* [Why must six people contain three?](#ramsey)
4. **How many points force a convex polygon?** 5 atoms.

<a id="turan"></a>

### How many edges can a graph have before a given piece must appear?

1. **When does a triangle appear?** 5 atoms.
2. **What about other pieces?** 3 atoms.
3. **What does every large graph look like from afar?** 3 atoms.

<a id="chance-exists"></a>

### How can chance prove that a thing exists?

1. **What does an average guarantee?** 7 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence)
2. **What if bad events hardly depend on each other?** 3 atoms.
3. **What else can chance be made to do?** 4 atoms.
   - *Needs, traced:* [What does a variance promise?](probability.md#averages-settle) · [Why may expectations always be added?](probability.md#independence) · [How is the critical point found?](probability.md#thresholds)

<a id="algebra-counts"></a>

### When does algebra bound a combinatorial quantity?

1. **Why do clubs need members?** 6 atoms.
2. **When does a polynomial have a nonzero value?** 5 atoms.
3. **Which families of sets avoid a pattern?** *(tangent)* 4 atoms.

## Perfectly even arrangements

Designs, codes, squares.

<a id="designs"></a>

### Which arrangements are perfectly even?

1. **When may a design exist?** 5 atoms.
2. **What are orthogonal squares?** 3 atoms.
   - *Needs, traced:* [What prevents a matching?](#matching-c) · [What is a point at infinity?](geometry.md#projective)
3. **What do matrices of signs give?** 2 atoms.
4. **Which designs are the exceptions?** *(tangent)* 3 atoms.
   - *Needs, traced:* [When may a design exist?](#designs)

<a id="games"></a>

### Who wins?

1. **When has a game a winner before it begins?** 3 atoms.
2. **Why is every impartial game a heap?** 3 atoms.
   - *Needs, traced:* [Strike out the squares. Which number is the hundredth that is left?](categories.md#adjoint-order)
3. **What does an invariant forbid?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What is the sign of a permutation?](groups.md#cycles)

<a id="together-c"></a>

### How do many people decide?

1. **Can votes be added up fairly?** 4 atoms.
2. **What is a stable bargain?** 6 atoms.
3. **What makes honesty pay?** *(tangent)* 4 atoms.
   - *Needs, traced:* [What does a variance promise?](probability.md#averages-settle) · [May one integrate in either order?](analysis.md#limit-integral)
