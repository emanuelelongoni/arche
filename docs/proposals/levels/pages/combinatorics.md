<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Combinatorics

A loom: the threads are ways of counting, and the pattern is graphs, orders and chance.

## Counting

Without making a list.

<a id="counting-means"></a>

### What does it mean to count?

To match a set with an initial piece of the whole numbers. The last number used does not depend on the matching, and that needs a proof. From then on one hardly ever counts one by one. One matches the set with another one, cuts it into pieces, maps it to something simpler and adds the fibres, or counts one table by rows and by columns. If pieces overlap, one adds and subtracts in turn until each element has been counted once.

*What belongs here.* A reading belongs if it explains a way of finding a number of elements from maps between finite sets. Identities that are proved for their own sake, and sequences studied as a whole, belong to the inquiries that follow.

1. **When have two collections the same number of elements?** 2 atoms.
   - *Answer:* When they can be matched, element by element. A count matches a set with the numbers $1,\dots,n$, and two counts of the same finite set always end at the same $n$, because $n$ things do not fit into fewer places. Four rules follow: disjoint sets are added, a part of a finite set has fewer elements unless it is everything, a set is counted by the fibres of a map, and pairs are multiplied. For infinite sets the second rule is false.
   - *Opening:* A thousand players enter a tournament. Two play in each game, there is no draw, and the loser goes home. The tournament ends when one player is left. How many games are played?
   - *Afterwards the reader can* replace a count by a bijection, and say why the map is injective and why it is surjective
   - *Afterwards the reader can* prove that the number of elements does not depend on the order of counting
   - *Afterwards the reader can* count a set by the fibres of a map out of it
   - *Afterwards the reader can* match an infinite set with a proper part of itself, and say why no finite set can be matched like that
   - *Leads to* [In how many ways can one choose?](#counting-means): Fibres of equal size turn a sum into a product.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): The same rule of fibres, and now a group makes them equal. The theorem carries over word for word.
   - *Leads to* [What does new information do to a chance?](probability.md#independence): If finitely many cases are equally likely, a probability is a quotient of two counts.
   - *For the writer:* Used from elsewhere: maps, composition, injective, surjective and bijective maps, and induction. Lane w1 defines them in the first words of sets; link that reading once it is on the base branch, and until then say each in half a line. The picture has the map from three points to four places with the values 2, 1, 3. The places 3 and 4 are exchanged, and then the last point and the last place are taken away. The counts of a set are a torsor under the permutations of the numbers; say it in one sentence and lead to the reading on torsors. For infinite sets use the whole numbers with $n\mapsto n+1$, which matches them with a proper part, and not the group in the second half of the witness. The proof of the second rule breaks at its first sentence, "by a count of $B$": an infinite set has none. Of the technique show only its first section.
2. **In how many ways can one choose?** 4 atoms.
   - *Answer:* That depends on two questions: does the order matter, and may something be chosen twice? Words and arrangements are built letter by letter, and the numbers of possibilities are multiplied. If the order does not matter, one forgets it and divides by the size of the fibres. This is allowed only when all fibres have one size, so selections with repetition need another idea.
   - *Opening:* Four words of two letters can be written with $a$ and $b$. Now forget the order. Two letters can be ordered in $2$ ways, so there should be $\frac42=2$ selections with repetition. But there are three: two $a$, two $b$, or one of each.
   - *Afterwards the reader can* name the kind of choice in a question in words, and count it
   - *Afterwards the reader can* say when one may divide by the number of orders, and show what goes wrong otherwise
   - *Afterwards the reader can* count the words with prescribed letters in two ways
   - *Afterwards the reader can* expand a power of a sum of commuting elements
   - *Needs* [When have two collections the same number of elements?](#counting-means): The rule of fibres, which gives both the product and the division.
   - *Leads to* [How do two counts of one thing prove something?](#count-first): Identities between these numbers, each proved by counting one set twice.
   - *Leads to* [How do you count orbits when the stabilisers differ?](groups.md#orbit-counting): When a group confuses things and the fibres differ in size, one takes the mean number of fixed points. The theorem repairs the failed division.
   - *For the writer:* Used from elsewhere: commuting elements of a ring; numbers are enough at a first reading. Show comb.count.binomial after the count of arrangements, on which its formula rests, and leave out its last two sentences, on elements of a field. In stars and bars the letters $n$ and $k$ are exchanged against the selections; say so. The technique of successive choices needs that the number of possibilities does not depend on the earlier choices; the pairs $i<j$ from $1,2,3$ show it. Problems: x.comb.tally.letters, and x.comb.tally.compositions, whose second part is solved by matching a set with itself. The picture is a table with two rows and two columns, order or not and repetition or not, with the case of two letters drawn in each field, and with threads from the words to the selections that show the sizes 1, 2, 1.
3. **What does one learn by counting the same thing twice?** 3 atoms.
   - *Answer:* That a statement about rows is a statement about columns. The marks in a table have one total, however one goes through them. So two averages belong together. If every row has at least $a$ marks and every column at most $b$, the numbers of rows and columns are bound to each other. And some column has at least the average. If there are more objects than boxes, this last remark is the pigeonhole principle.
   - *Opening:* At a ball every dance is danced by one of the 100 people who lead and one of the 100 who follow. Afterwards the leaders say that they danced with 7 different partners on average. The followers say 4. Nobody needs to be asked again: some of these answers are wrong.
   - *Afterwards the reader can* find the table behind a question, and say what a mark in it means
   - *Afterwards the reader can* compare the number of rows with the number of columns, from a bound for each
   - *Afterwards the reader can* show that something exists because it is reached on average
   - *Needs* [When have two collections the same number of elements?](#counting-means): The total is counted by the fibres of two maps.
   - *Needs* [In how many ways can one choose?](#counting-means): Binomial coefficients, for the identity in which subsets are sorted by what they take from one part.
   - *Leads to* [Why must six people contain three?](#ramsey): The pigeonhole principle, used again and again, forces order.
   - *Leads to* [What does an average guarantee?](#chance-exists): An average over a finite probability space proves that a thing exists. It is the same theorem with weights.
   - *For the writer:* Problems: x.comb.tally.divisors, and x.comb.ramsey.same-number-of-friends, where the boxes must first be made one fewer. Of Vandermonde's identity show only parts (a) and (b), and leave out the remark on polynomials. Its second part uses that choosing $i$ people is choosing the $n-i$ who stay out. For the pigeonhole principle the rows are the objects, with one mark each, and the columns are the boxes. Its part (b) is about infinite collections, where the rule of sum replaces the average: finitely many finite sets have a finite union. The picture is a table with three leaders and three followers, with the sums 2, 1, 3 at the rows, 3, 2, 1 at the columns, and 6 at the corner.
4. **How does one count what overlaps?** 4 atoms.
   - *Answer:* Add the sizes, subtract the common parts of pairs, add those of triples, and so on. An element that lies in $d$ of the sets is counted once in the end, because a set with $d\ge1$ elements has as many even subsets as odd ones. If one stops early, one knows on which side one errs. The same numbers also say how many elements lie in exactly $m$ of the sets.
   - *Opening:* Three sets have two elements each, and any two of them share exactly one. Draw each set as a line that joins two points. How large is the union? Three, says one person, and draws a triangle. Four, says another, and draws a star. Both are right, so the pairs do not tell everything.
   - *Afterwards the reader can* count the elements outside several sets, and check the formula on a single element
   - *Afterwards the reader can* bound a number by stopping early
   - *Afterwards the reader can* count the primes up to a bound from a few small ones
   - *Afterwards the reader can* recognise in a question the sets that overlap
   - *Needs* [What does one learn by counting the same thing twice?](#counting-means): Elements and sets of indices are the rows and columns of a table.
   - *Needs* [In how many ways can one choose?](#counting-means): The number of the sets of $j$ indices.
   - *Leads to* [What does inclusion and exclusion undo?](#count-first): The alternating sum undoes a sum over subsets, and the same is true over any order in which each element has finitely many below it.
   - *Leads to* [What does the simplest sieve give?](numbers.md#sieves): The primes strike out their multiples. The bounds from stopping early carry over as they stand.
   - *For the writer:* The theorem counts what lies in none of the sets. For the union take $X$ to be the union itself, so that this number is $0$, and solve for $|X|$. Write the formula out for two sets before the general sum. Problem: x.comb.tally.primes. The other proof of inclusion and exclusion, by multiplying out, may follow as a tangent. Derangements are the hats: if $n$ people take a hat at random, all $n!$ ways are equally likely, and the chance $D_n/n!$ that nobody has the own one is 0.375 for four people and 0.3679 to four digits for ten and for ten thousand. The sum explains why it settles. That the limit is $1/e$ is a fact of analysis and only named. The picture shows the triangle and the star, and beside them the centre of the star with its weights $+3$, $-3$, $+1$.

<a id="count-first"></a>

### What can be counted without making a list?

1. **How do two counts of one thing prove something?** 7 atoms.
2. **What do words that never go below zero count?** 6 atoms.
3. **What does inclusion and exclusion undo?** 5 atoms.
4. **What do Fibonacci's numbers count?** *(tangent)* 3 atoms.

<a id="generating"></a>

### What does a whole sequence know as one function?

1. **What is a recursion as a function?** 5 atoms.
2. **How is a series inverted?** 3 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first)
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
   - *Needs, traced:* [How is one basis exchanged for another?](linear.md#dimension)

<a id="closed-forms"></a>

### When has a sum a closed form?

1. **How does a machine prove an identity?** 3 atoms.
   - *Needs, traced:* [How many solutions does a system of linear equations have?](linear.md#elimination) · [Which tests decide?](analysis.md#series)
2. **Which are the classical sums?** 7 atoms.
   - *Needs, traced:* [What does one learn by counting the same thing twice?](#counting-means)

## Orders and inversion

What is comparable, and what is not.

<a id="orders-first"></a>

### How can a sum over an order be undone?

1. **What is the Möbius function of an order?** 3 atoms.
   - *Needs, traced:* [Why does the count not depend on the cutting?](topology.md#euler)
2. **How wide is an order?** 4 atoms.
   - *Needs, traced:* [What does one learn by counting the same thing twice?](#counting-means)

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
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first)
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

<a id="graphs-first"></a>

### What does one know of a graph from its degrees?

1. **What makes a graph a tree?** 4 atoms.
2. **Can one walk along every edge, or through every point?** 3 atoms.
   - *Needs, traced:* [What is a minor?](#minors)
3. **How many friends must one have?** 3 atoms.
   - *Needs, traced:* [Why has a symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral)

<a id="colouring"></a>

### How many colours does a graph need?

1. **What do greedy colours cost?** 6 atoms.
2. **Can a graph need many colours without a reason one can see?** 4 atoms.
   - *Needs, traced:* [What do greedy colours cost?](#colouring) · [What do combinatorial coverings of a sphere prove?](topology.md#degree) · [Why may expectations always be added?](probability.md#independence)
3. **What does the chromatic polynomial count?** 4 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first)

<a id="minors"></a>

### What does it mean that one graph is inside another?

1. **What is a minor?** 3 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first) · [Which are the only obstacles?](#planar)
2. **How much is a graph like a tree?** 8 atoms.
   - *Needs, traced:* [What is a minor?](#minors) · [Which orders have no infinite bad sequence?](logic.md#strength)

<a id="planar"></a>

### When can a graph be drawn without crossings?

1. **What does Euler's formula forbid?** 4 atoms.
   - *Needs, traced:* [What is the sign?](groups.md#cycles) · [What does a closed curve do to the plane?](topology.md#fixed-hex)
2. **Which are the only obstacles?** 6 atoms.
   - *Needs, traced:* [What does Euler's formula forbid?](#planar)

<a id="spectra"></a>

### What do the eigenvalues of a graph know?

1. **What do powers of the matrix count?** 5 atoms.
   - *Needs, traced:* [How does an extremal principle find an eigenvalue?](linear.md#perturb)
2. **How well is a graph connected?** 7 atoms.
3. **What does electricity know about spanning trees?** 4 atoms.
   - *Needs, traced:* [What makes a graph a tree?](#graphs-first) · [How well is a graph connected?](#spectra)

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
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence) · [How is the critical point found?](probability.md#thresholds)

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
   - *Needs, traced:* [Do they come near every place?](numbers.md#spread)
3. **What does an invariant forbid?** *(tangent)* 3 atoms.
   - *Needs, traced:* [What is the sign?](groups.md#cycles)

<a id="together-c"></a>

### How do many people decide?

1. **Can votes be added up fairly?** 4 atoms.
2. **What is a stable bargain?** 6 atoms.
3. **What makes honesty pay?** *(tangent)* 4 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence) · [May one integrate in either order?](analysis.md#limit-integral)
