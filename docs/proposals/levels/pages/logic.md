<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Logic and sets

A grove beside a ladder: what can be said, what can be proved, what can be computed, and how large things are.

## First words

Sets, maps, numbers, sentences and proofs, from the first definition. The only prerequisite is school mathematics.

<a id="maps"></a>

### What can be said with sets and maps alone?

A map between sets with elements can be undone afterwards if it never gives a value twice, and beforehand if it misses nothing. What it forgets is an equivalence relation, and every equivalence relation is what some map forgets. A map into a product is one map to each factor, and a map out of a disjoint union is one map from each part. To choose one element from every set of a family is to undo a surjective map, and for infinitely many sets this needs an axiom, unless a rule makes the choice.

*What belongs here.* A reading belongs if it speaks of sets and maps and of nothing else: no order, no operation, no distance. Counting is used only for finite sets. How large infinite sets are belongs to the inquiry on sizes, and what else follows from the axiom of choice to the inquiry on choice.

1. **When can a map be undone?** **Exists:** `dev.set.maps.composite.the-way-back`. 3 atoms.
   - *Answer:* Undoing afterwards means to return from $f(x)$ to $x$. It is possible exactly if no value is taken twice, apart from one case with an empty set. Undoing beforehand means to find, for every $y$, some $x$ with $f(x) = y$. It is possible exactly if every $y$ is a value. If both can be done, the two ways agree, and $f$ matches the elements of two sets one to one.
   - *Opening:* Double a whole number, then halve the result. You are back where you began. Now begin with halving. Half of $1$ is not a whole number, so say that halving rounds down. Then $1$ becomes $0$, and doubling gives $0$. Could a cleverer rule for the odd numbers repair this?
   - *Afterwards the reader can* decide whether a map is injective, surjective or bijective, and say how the answer depends on the target
   - *Afterwards the reader can* find all left inverses or all right inverses of a map between small sets, and count them without a list
   - *Afterwards the reader can* conclude from a composite what is known about its first factor and about its last
   - *Leads to* [What does a map forget?](#maps): A map that repeats a value cannot be undone. The next question is what exactly has been lost.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The maps of a set to itself that can be undone form a group. A theorem carries across: a left and a right inverse agree by the same three-term computation.
   - *Leads to* [What fits into a list?](#sizes): Two sets have the same size if a bijection joins them, also when they are infinite.
   - *For the writer:* Begin with the words element, subset, union and intersection, as plain agreements, and with the signs $\sum$ and $\prod$ for a sum and a product of finitely many numbers. The picture is two columns of points with arrows: injective means that no two arrows meet, surjective that every point on the right is met. The definitions are for counting solutions of $f(x) = y$: at most one, at least one, exactly one. Say that $g \circ f$ means first $f$. The rule for the empty set needs a sentence: a map must give one value to each element of its source, and if there are no elements, nothing has to be given. Put each false claim and its counterexample next to the theorem that it touches, not at the end. The proof that a surjective map has a right inverse chooses an element over every $y$. Say openly that this is a choice and that the reading on choice comes back to it. Problems to use: `x.set.maps.both-composites` after the statement on composites, and `x.set.maps.count-inverses` at the end. The tempting argument against the empty set breaks where the remaining elements must be sent somewhere.
2. **What does a map do to the subsets of a set?** **Exists:** `dev.set.maps.there-and-back.questions-at-a-distance`. 3 atoms.
   - *Answer:* It carries them forwards and backwards. Backwards is the better direction: preimages respect unions, intersections and complements, because to take a preimage is to compose a yes-or-no question with the map. Images respect unions, and intersections only for injective maps. The two directions answer each other: $f(A)$ lies in $B$ exactly if $A$ lies in $f^{-1}(B)$.
   - *Opening:* Square the whole numbers from $-3$ to $-1$, and those from $1$ to $3$. The two sets have no number in common, and their squares are the same. Now go backwards. Take two sets of squares with no number in common, and collect all the numbers whose squares lie in the first set, and in the second. Can one number turn up twice?
   - *Afterwards the reader can* compute images and preimages, and say which of the two respects a given operation on sets
   - *Afterwards the reader can* decide by a preimage whether an image lies in a given set
   - *Afterwards the reader can* turn a statement about subsets into one about maps to $\{0, 1\}$
   - *Needs* [When can a map be undone?](#maps): Injective and surjective maps are the cases in which going there and back changes nothing.
   - *Leads to* [What do maps to two points say?](topology.md#opens): In topology a map is continuous if preimages of open sets are open. A theorem carries across: open sets are the continuous maps to a space with two points.
   - *Leads to* [Which subgroups does a quotient have?](groups.md#homs): For the map from a group $G$ to its quotient $G/N$, image and preimage match the subgroups of $G/N$ with those subgroups of $G$ that contain $N$. Any other subgroup $H$ comes back larger, as $HN$.
   - *For the writer:* Answer the question of the opening: one number has one square, so disjoint sets have disjoint preimages. The picture is one column of points above another, with a subset shaded on one side and what corresponds to it on the other. The definition of image and preimage closes with a part on groups, which is left out here. Families of subsets are lists of subsets, finite or not, and the word is defined two readings later, so take two or three subsets first. Problem to use: `x.set.maps.preimage-sets`. The symbol $f^{-1}(B)$ does not say that $f$ can be undone. Say so before it is first used. The three proofs are short and of one kind: take one element and ask where it lies. Prove preimages by composing with the characteristic function as well, since this shows why they behave so well. The equivalence of $f(A) \subseteq B$ and $A \subseteq f^{-1}(B)$ is the first case of a pattern that returns for subgroups, for fields and for closed sets, two directions that reverse or keep inclusions and answer each other. Name the pattern and promise nothing more. The tempting proof that $f(A \cap A') = f(A) \cap f(A')$ breaks where one value is supposed to come from one element.
3. **What does a map forget?** **Exists:** `dev.set.maps.quotient.what-a-map-forgets`. 7 atoms.
   - *Answer:* It forgets the difference between elements with the same value. This sorts the source into classes, and any way of sorting a set into classes arises from a map. If the classes are made into the elements of a new set, the map becomes injective on them. So every map is a sorting, then a matching, then an inclusion. A rule on classes that is stated with representatives is a map exactly if the representative does not matter.
   - *Opening:* Take a fraction and add its numerator to its denominator. From $\frac12$ one gets $3$. From $\frac24$ one gets $6$. But $\frac12$ and $\frac24$ are the same number. What went wrong, and which rules for fractions are safe?
   - *Afterwards the reader can* check that a relation is an equivalence relation, or name the law that fails
   - *Afterwards the reader can* pass between an equivalence relation, its classes and a map that has them as fibres
   - *Afterwards the reader can* decide whether a rule on classes is well defined, and repair it if it is not
   - *Afterwards the reader can* find the equivalence relation that a few given pairs generate
   - *Needs* [When can a map be undone?](#maps): The map from the classes to the image is a bijection.
   - *Needs* [What does a map do to the subsets of a set?](#maps): The classes are the preimages of single elements.
   - *Leads to* [When do blocks multiply?](groups.md#quotient-group): If the classes of a group are to be multiplied by means of representatives, the result must not depend on the representatives. The sortings that pass this test are exactly those into the cosets of a subgroup whose left cosets are also its right cosets.
   - *Leads to* [How do gluing and matching work with spaces?](topology.md#gluing-spaces): A circle is an interval whose ends are declared the same. A theorem carries across: a continuous map out of the glued space is a continuous map with equal values at the glued points.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): The cosets of a subgroup are classes of the same size, and counting becomes division.
   - *For the writer:* Three descriptions of one thing: a relation, a cutting into pieces, a map. Show them side by side for the five partitions of a set with three elements. Two ideas are met here for the first time and should be named. The first is the quotient: declare some elements the same and go on as if they were. The second is the universal property: what matters about $X/{\sim}$ is not that its elements are sets, but which maps leave it. The statement on schemes shows this, since any two sets that do the work are matched in one way only. A scheme is for that freedom: remainders, or points on a clock, may stand for the classes. The remainders are the running example, and they assume nothing beyond division with remainder. Of the example with three elements leave out the part on groups. Return to the fractions at the end: the rule that sends $\frac ab$ to $\frac{a+b}{b}$ is safe, because it adds $1$ to the number. The argument that a symmetric and transitive relation is reflexive breaks at its first step, where an element is supposed to be related to something. Problem to use: `x.set.maps.two-quotients`. Its last part needs that $am + bn = 1$ has a solution when $m$ and $n$ have no common divisor greater than $1$. The fact is taken from arithmetic, so state it.
4. **How is a map known by its parts?** **Exists:** `dev.set.maps.by-parts.known-in-pieces`. 4 atoms.
   - *Answer:* In three ways. A map into a product is one map to each factor. A map out of a disjoint union is one map from each part. And maps on overlapping pieces come from one map exactly if they agree on the overlaps. The first two are the same statement with all arrows turned round. Moreover a map of two variables is a map whose values are maps.
   - *Opening:* One newspaper prints the temperatures in the north of a country, another those in the south, and the places in a strip in the middle appear in both. When can the two lists be joined to one list for the whole country, and could two different lists for the country have led to the same two pages?
   - *Afterwards the reader can* describe all maps into a product and all maps out of a disjoint union, also for an empty family
   - *Afterwards the reader can* read a map $E \to I$ as a family of sets, and a family as a map
   - *Afterwards the reader can* decide whether maps on pieces fit together, and which properties may be checked on the pieces
   - *Needs* [When can a map be undone?](#maps): Bijections between sets of maps say that two descriptions are the same.
   - *Needs* [What does a map do to the subsets of a set?](#maps): The members of the family are the preimages of single indices.
   - *Helped by* [What does a map forget?](#maps): Gluing can also be read as a map out of a set of classes.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): The property that describes a product by the maps into it describes it completely. This is a theorem for every kind of object, not only for sets.
   - *Leads to* [Which properties can be checked near each point?](topology.md#sheaves): On open pieces, continuous and differentiable functions can be glued like maps, and bounded functions cannot. The statement for sets is the model of the definition of a sheaf.
   - *Leads to* [What do maps to two points say?](topology.md#opens): A map of two variables is known if one variable at a time is held fixed. Openness is not known in this way. A set in the plane may meet every vertical and every horizontal line in an open set without being open.
   - *For the writer:* Three ideas should be named here. The universal property was met in the last reading and returns twice. Duality: turn every arrow round and a product becomes a disjoint union. From places to the whole: what is known on pieces and agrees on overlaps is known everywhere. The picture for families is a set $E$ drawn above a line $I$, with a column above each point. A section picks one point in each column. Do the empty family with care, because it is where the two statements look least alike: an empty product has one element, an empty disjoint union none. The argument that injectivity can be checked on pieces breaks for two points in different pieces, since no piece sees both. That a map of two variables is a map to a set of maps is best seen in a table: a table is a list of rows, and each row is a list. It is used whenever one variable is held fixed, first when a group acts on a set. Problem to use: `x.set.maps.constant-on-pieces`. Constancy too is checked on two points at once, and the problem shows what hangs together must mean for it to be checked on pieces.
5. **What does a choice function give?** **Exists:** `dev.set.maps.choice.hats-in-a-line`. 2 atoms.
   - *Answer:* It gives one element from every set of a family. For finitely many sets it can always be found, one step after the other. For infinitely many sets a rule may do it. If there is no rule, that a choice function exists is an axiom. The same axiom says that every surjective map can be undone beforehand, and that one representative can be taken from every class.
   - *Opening:* From infinitely many pairs of shoes, take one shoe of each pair. Say "the left one" and you are done. Now do it with infinitely many pairs of socks.
   - *Afterwards the reader can* say whether an argument uses the axiom of choice, finitely many choices, or a rule
   - *Afterwards the reader can* pass between a choice function, a right inverse and a set of representatives
   - *Afterwards the reader can* find the place where an induction over finite cases says nothing about the infinite one
   - *Needs* [When can a map be undone?](#maps): A right inverse of a surjective map is a choice of one element over every value.
   - *Needs* [What does a map forget?](#maps): A set of representatives takes one element from each class.
   - *Needs* [How is a map known by its parts?](#maps): An element of a product is a choice, and a section is the same thing.
   - *Leads to* [In how many forms does choice appear?](#choice): From the same axiom follows that every set can be put in an order in which each non-empty subset has a least element.
   - *Leads to* [Which theorems of other fields are choice in disguise?](#choice): That every vector space has a basis, and that a product of compact spaces is compact, are theorems equivalent to the axiom.
   - *Leads to* [What does one gain by choosing a point in every coset?](groups.md#fibres): With one representative from each coset, an element of a group becomes a pair of a representative and an element of the subgroup.
   - *For the writer:* This reading returns to the first one and to the gap left there. Leave out the parts on groups in the definition of a transversal and in the example of choices by a rule. Problem to use: `x.set.maps.pairs-of-socks`. Say that the other axioms for sets only state which sets there are, such as unions, sets of subsets and images, and that a proof "without choice" uses those. That the axiom cannot be proved from the others is quoted, not proved. The induction in the false claim is sound for every finite number of factors. It breaks at the words "and so on": the infinite product is not one of the cases that were reached. For the picture take the columns above a line from the reading before, and a line that crosses every column once. Say that most readers have already used the axiom without noticing, in the proof that a surjective map has a right inverse.

<a id="numbers"></a>

### How are the numbers made?

From counting. There is a first element, every element has a successor, different elements have different successors, the first is no successor, and a set that contains the first and with each element its successor contains all. This describes the natural numbers completely, up to the names of the elements, and sums, products and order are defined from it. Integers are differences, written as pairs of natural numbers, and rational numbers are quotients, written as pairs of integers. In both cases pairs with the same value are declared equal. A real number is made from a sequence of fractions whose members come together, and two such sequences give the same number if their difference tends to zero. Each step repairs something that could not be done before, and the last one closes the gaps in the line.

*What belongs here.* A reading belongs if it makes a number system or shows what a proof by induction may do. What the integers have to say about divisibility belongs to the numbers, and what follows from the absence of gaps to the inquiry on the line.

1. **What are the natural numbers, if all we know is what comes next?** **Exists:** `dev.set.numbers.recursion.postman`. 3 atoms.
   - *Answer:* There is a first element, every element has a successor, different elements have different successors, the first is no successor, and a set that contains the first and with each element its successor contains all. These few postulates fix the natural numbers up to the names of the elements. They also allow to define a sequence by its first value and a rule for the next. This is less obvious than it looks: on a circle, induction holds and such a definition can contradict itself.
   - *Opening:* Put $1\cdot2\cdot3\cdots n$ into words without the three dots. You will say "multiply on, one number after the other". Is this a definition, and for which $n$ have you finished?
   - *Afterwards the reader can* check the postulates for a set with a first element and a successor, and name the one that fails
   - *Afterwards the reader can* define a sequence by recursion, and say why the definition is allowed
   - *Afterwards the reader can* explain in what sense there is only one system of natural numbers
   - *Needs* [When can a map be undone?](#maps): The postulates speak of an injective map that misses an element.
   - *Helped by* [What does a map do to the subsets of a set?](#maps): Induction is a statement about subsets that a map sends into themselves.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): To every set with a first element and a rule for the next there is exactly one map from the numbers that respects both. This fixes the numbers up to names, as the maps into a product fix the product up to one isomorphism.
   - *Leads to* [What fits into a list?](#sizes): A set that matches a proper part of itself is infinite. There the sizes of such sets are compared.
   - *For the writer:* The picture is a row of points with arrows, then the three pictures in which one postulate fails: a circle, a path that runs into a circle, a row with a stray point. The postulates are for getting rid of the three dots. Follow the proof of the recursion theorem on the factorial: collect the pairs that must belong to it. State with the uniqueness theorem the idea of structure up to renaming, which the whole library uses. The axiom of infinity is named and not discussed. The tempting argument in the false claim proves that every number gets a value. It breaks at the word "one": it does not prove that no number gets two.
2. **Why is $m + n = n + m$?** **Exists:** `dev.set.numbers.laws.same-step`. 1 atoms.
   - *Answer:* Because of induction. Adding $n$ means to count on $n$ times, and multiplying by $n$ means to add $n$ times. From these two definitions follow all the rules one learns at school, the order included. But the pattern does not go on by itself: for powers the two numbers may not be exchanged.
   - *Opening:* Three bags with five apples and five bags with three apples hold the same number. Two to the power five and five to the power two are not the same. Why does the rule stop?
   - *Afterwards the reader can* define an operation on natural numbers by recursion and compute with it
   - *Afterwards the reader can* prove a law of arithmetic by induction, and choose the number on which the induction runs
   - *Afterwards the reader can* find where an analogy between two recursions breaks
   - *Needs* [What are the natural numbers, if all we know is what comes next?](#numbers): Sum and product are defined by recursion.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The proof of $k^{m+n}=k^m\cdot k^n$ uses only that brackets may be moved and that $1$ changes nothing. These are two of the three laws of a group, so it holds there too. The third law says that every element can be undone.
   - *For the writer:* The sign $\cdot$ is left out where nothing can be mistaken. Do not go through all laws at the same pace. Prove the two for sums in full, with a picture of two rows of points for each, then the distributive law with a rectangle, and give the rest as a list with the number on which one inducts. The gain is not certainty about $2 + 2 = 4$. It is that all rules come from two lines, and that one sees which rules do not. Let the reader prove $k^{m+n} = k^m k^n$. In the false claim the replacement of signs breaks at the first case of the induction, $0^n$ against $n^0$.
3. **What can a proof by induction use?** **Exists:** `dev.set.numbers.least.nobody-in-the-middle`. 1 atoms.
   - *Answer:* Everything that has been proved for smaller numbers. This stronger form follows from the ordinary one, and two other facts follow from it: every nonempty set of natural numbers has a least element, and nobody can go down for ever. Whatever form is used, the step must be right for every number, the small ones too.
   - *Opening:* Take any two people: they have the same birthday. Proof: one person alone has the same birthday as himself or herself. If it is true for groups of $n$, take a group of $n + 1$. The first $n$ agree, the last $n$ agree, and the ones in the middle belong to both. Where is the mistake?
   - *Afterwards the reader can* choose between ordinary induction, strong induction, a least element and descent
   - *Afterwards the reader can* find out how many first cases an induction needs
   - *Afterwards the reader can* find the step at which a wrong proof by induction fails
   - *Needs* [Why is $m + n = n + m$?](#numbers): The proofs use that nothing lies between $n$ and $n + 1$.
   - *Leads to* [In how many forms does choice appear?](#choice): Sets other than the natural numbers can be ordered so that every nonempty part has a least element. Strong induction and the argument with a least counterexample work on every such set. The step from $n$ to $n+1$ alone does not: it never gets beyond the finite numbers.
   - *Leads to* [What does a choice function give?](#maps): A least element is a choice that needs no axiom.
   - *Leads to* [Why does one generator for every ideal make factorisation unique?](rings.md#unique-factorisation): To find a prime divisor one goes down from divisor to divisor, and must stop. For polynomials with rational exponents that are not negative one need not stop: $X = X^{1/2}X^{1/2}$, and so on for ever. That page finds a condition under which every descent ends.
   - *For the writer:* The problem `x.set.numbers.stamps` carries the reading: do the first part together with the statement on strong induction, and let the reader find what is missing in part (c). Show each of the three forms on one example, that every number greater than $1$ is divisible by a prime. The false claim in the text is about numbers, and the birthdays are the same argument. Return to the birthdays when the mistake is found. It breaks at the step from one to two, where nobody is in the middle.
4. **What is a negative number, and what is a fraction?** **Exists:** `dev.set.numbers.pairs.minus-times-minus`. 2 atoms.
   - *Answer:* A class of pairs. The pair $(2, 5)$ stands for the difference $2 - 5$, and $(3, 6)$ for the same one. Fractions are made in the same way from pairs of integers. The rules of calculation are chosen so that the old laws stay true, and what has to be proved is that they do not depend on the pair. The rational numbers are the smallest ordered field: every field with an order that fits its sums and products contains exactly one copy of them.
   - *Opening:* Why is minus times minus plus? Nobody can show you minus two apples, let alone multiply them. But if $-1$ is only a name for "$0 - 1$, or $1 - 2$, or $2 - 3$", the answer is a calculation with the numbers that you count with.
   - *Afterwards the reader can* calculate with integers and fractions as classes of pairs
   - *Afterwards the reader can* check that a rule for pairs gives a rule for numbers, and find rules that do not
   - *Afterwards the reader can* say why a denominator must not be zero, at the place in the proof where it matters
   - *Needs* [Why is $m + n = n + m$?](#numbers): The proofs cancel equal terms in sums of natural numbers.
   - *Needs* [What does a map forget?](#maps): Integers and rational numbers are classes, and the rules must be well defined.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): Among the natural numbers adding $1$ cannot be undone. The integers are made from pairs of natural numbers so that every number has a negative. With addition they satisfy all the laws of a group.
   - *For the writer:* One idea does both constructions: write down the question as a pair, and declare two questions equal if they should have the same answer. The picture is the grid of pairs $(m, n)$, where the integers are the diagonals, and the grid of pairs $(a, b)$ with $b \neq 0$, with $b$ drawn to the right and $a$ upwards, where all pairs on one line through the origin are one rational number. The laws of a ring and of a field are for proving a rule once and using it everywhere. Prove from them that $x \cdot 0 = 0$ and $(-x)(-y) = xy$. Give the check for sums of integers in full, the check for products as a computation to follow with a pencil, and leave the rest as routine. Problem to use: `x.set.numbers.wrong-sum`. Zero is no denominator for two reasons. If all pairs are allowed, transitivity fails at $(0, 0)$, where the proof cancels the middle denominator. If only $(0, 0)$ is left out, the sum of $(1, 0)$ with itself is $(0, 0)$.
5. **What is missing between the fractions, and how is it added?** **Exists:** `dev.set.numbers.reals.three-dots`. 4 atoms.
   - *Answer:* Some sequences of fractions come closer and closer together and approach no fraction. Take all sequences of fractions whose members come together, also those that approach a fraction, and let two of them be the same number if their difference tends to zero. Then the gaps are filled and no new ones appear. The result is an ordered field in which every nonempty set with an upper bound has a least one.
   - *Opening:* Is $0.999\ldots$ equal to $1$, or a little less? Most people have an opinion. Before one can decide, one has to say what the three dots stand for, and that means to say what a real number is.
   - *Afterwards the reader can* show that a set of rational numbers has no least upper bound among the rational numbers
   - *Afterwards the reader can* decide whether two sequences of fractions define the same real number
   - *Afterwards the reader can* calculate with real numbers through sequences, and say why one may divide
   - *Needs* [What is a negative number, and what is a fraction?](#numbers): The members of the sequences are rational numbers, and the laws of an ordered field are the same.
   - *Needs* [What does a map forget?](#maps): A real number is a class of sequences of fractions. Two of them are related if their differences tend to $0$. Sums and products are defined with representatives, so one has to show that the result does not depend on them.
   - *Needs* [What can a proof by induction use?](#numbers): For an integer $k \ge 1$, to find a fraction with denominator $k$ that is not above a given real number and at most $\frac1k$ away from it, take the first integer above $k$ times that number and divide the integer before it by $k$. The first one is a least element, once an integer below them all is known and one counts from there.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): There one repeats a step that shrinks all distances by one factor $q<1$, and the places visited form a list that settles. Among the fractions the walk $2,\tfrac32,\tfrac53,\tfrac85,\dots$ closes in on a hole. In a complete space there is always a point to arrive at.
   - *For the writer:* The order of the page: $\sqrt2$, which is approached by fractions and is none; the set of fractions without a least upper bound, and what a least upper bound is for, namely to turn "approached from below" into a number; the construction; the answer to the opening; and only then the proofs. Speak of an ordered field first and of the real numbers when they have been made. The proof has two main points. A Cauchy sequence that is not a null sequence stays, from some member on, at least a fixed distance away from zero, so one can take reciprocals from there on. And a sequence of real numbers can be followed by a sequence of fractions, so the process need not be repeated. That four descriptions of completeness agree has a long proof. The construction needs the part from (d) to (a), which halves an interval again and again. Show it, and put the rest at the end. An interval is closed if its ends belong to it, and intervals are nested if each lies in the one before. The argument for $0.999\ldots < 1$ breaks where it passes from all members to the limit.
6. **What must one remember about the real numbers?** **Exists:** `dev.set.numbers.unique.three-books`. 3 atoms.
   - *Answer:* Only that they are an ordered field in which every nonempty set with an upper bound has a least one. From this follow the square roots, the fact that no number is larger than all natural numbers, and the decimals. And two systems with this property differ only in the names of their elements. So one may forget how they were made.
   - *Opening:* One book makes the real numbers from sequences of fractions, another cuts the line of fractions into two parts, a third writes infinite decimals. Do the three books speak of the same numbers? How could one ever check?
   - *Afterwards the reader can* prove that a number exists by describing the set of numbers below it
   - *Afterwards the reader can* say which properties of the real numbers may be used without knowing how they were made
   - *Afterwards the reader can* find the numbers with two decimal expansions
   - *Needs* [What is missing between the fractions, and how is it added?](#numbers): There is a complete ordered field.
   - *Needs* [What is a negative number, and what is a fraction?](#numbers): Every ordered field contains the rational numbers.
   - *Helped by* [What are the natural numbers, if all we know is what comes next?](#numbers): There the same was shown for the natural numbers.
   - *Leads to* [What is missing between the fractions?](analysis.md#line-gaps): Two more things follow from the one line about least upper bounds. A rising sequence of real numbers with an upper bound converges, and intervals $[a_n, b_n]$ with $a_n \le b_n$, each of which contains the next, have a common point. So both hold in all three books.
   - *Leads to* [If finitely many demands can always be met, can all of them be met at once?](#compactness): There a structure is built that satisfies every sentence about single numbers that is true of $0,1,2,\dots$, and yet has an element above all of these. Our one line leaves no such freedom, because it speaks of sets of numbers.
   - *For the writer:* Mention the cuts of the fractions into two parts and the infinite decimals as two other ways to make the numbers, and say that the uniqueness theorem settles the question of the opening. For the square root of a, the picture is a square that is a little too small or a little too large. In the uniqueness proof a real number is known from the fractions below it. Square roots are needed at its end, to see that a one-to-one map from all the numbers onto all the numbers that respects sums and products also respects the order, since the positive numbers are exactly the squares of the numbers other than zero. This is an idea that returns: what looks like an additional structure may be hidden in the calculation. Problem to use: `x.set.numbers.two-decimals`.

<a id="quarter-turns"></a>

### What is a number whose square is $-1$?

A quarter turn. Multiplying by $-1$ turns the number line half round, so a number that does half of this must leave the line. The numbers $a+bi$ are the points of the plane, and to multiply by one of them is to turn the plane and to stretch it. So lengths are multiplied and angles are added. With them every number other than $0$ has exactly $n$ roots of order $n$, and for $n\ge3$ they stand at the corners of a regular polygon. What is lost is the order: no number of the plane can be called positive in a way that fits the products.

*What belongs here.* A reading belongs if it makes the complex numbers, or shows what their arithmetic does in the plane, with school geometry alone. The exponential function and the measure of an angle belong with growing. That every polynomial has a root needs a limit and belongs to analysis, and whole complex numbers belong with gaussian.

1. **What is a number that turns the plane?** **Exists:** `dev.set.complex.field.two-quarter-turns`. 2 atoms.
   - *Answer:* A point $a+bi$ of the plane, where $i$ stands for the quarter turn. To multiply by it means to take $a$ times an arrow and add $b$ times the arrow turned by a right angle. Two such instructions, one after the other, are one again, and this is the product. All laws of calculation hold, one can divide by everything except $0$, and lengths are multiplied. Only the order is lost.
   - *Opening:* Multiply every number on the line by $-1$. The line is turned half round about $0$. Do it twice and nothing has happened. Is there a number that does half of this, so that done twice it gives the half turn? On the line there is none, because no square is negative. But nobody has said that one must stay on the line.
   - *Afterwards the reader can* add, multiply and divide complex numbers
   - *Afterwards the reader can* say what multiplying by $a+bi$ does to an arrow, without a formula
   - *Afterwards the reader can* explain why the rule for the product is forced
   - *Afterwards the reader can* find the mistake in a calculation with roots of negative numbers
   - *Needs* [What is a negative number, and what is a fraction?](#numbers): New numbers are made from pairs of old ones, and the rules for them have to be checked.
   - *Helped by* [What is missing between the fractions, and how is it added?](#numbers): The numbers on the line are the real numbers.
   - *Helped by* [When can a map be undone?](#maps): Two instructions one after the other are a composite, and composites need no brackets.
   - *Leads to* [Why do angles add when numbers are multiplied?](#quarter-turns): Multiplying by a number turns the plane. By which angle, and what happens to the angles if one multiplies twice?
   - *Leads to* [What does it mean that a ring acts?](rings.md#ring-actions): Pairs multiplied place by place obey nearly all laws too, but two of them that are not zero can have the product zero.
   - *Leads to* [What commutes with a matrix?](groups.md#gl): The complex numbers are the tables that do not mind whether a quarter turn comes before or after them.
   - *For the writer:* Begin with the half turn and do not write $\sqrt{-1}$ before the end. The fork is the product of pairs. Place by place looks natural and fails, since $(1,0)$ and $(0,1)$ have the product $0$. The good way is to read $a+bi$ as an instruction, "$a$ times the arrow and $b$ times the turned arrow". Then the brackets may be moved because instructions are carried out one after the other, and the order does not matter because all of them are made from the one quarter turn. This replaces the usual page of calculation. The division comes from $(a+bi)(a-bi)=a^2+b^2$. The last part asks what was lost. An order that fits the products makes every square of a number other than $0$ positive, also $i^2=-1$. End with the false rule $\sqrt a\sqrt b=\sqrt{ab}$, which proves $-1=1$.
2. **Why do angles add when numbers are multiplied?** **Exists:** `dev.set.complex.turn.three-squares`. 2 atoms.
   - *Answer:* Because the point $zw$ lies in the cross made of the arrow $z$ and its quarter turn exactly as $w$ lies in the cross made of $1$ and $i$. So to go from $1$ to $w$ and to go from $z$ to $zw$ is the same turn and the same stretching. The formulas for the cosine and the sine of a sum say the same in coordinates.
   - *Opening:* Three equal squares stand side by side. From the lower left corner one draws the diagonal of the first square, of the first two together, and of all three. Each line makes an angle with the ground. How large are the three angles together? One can measure, and one can multiply three numbers.
   - *Afterwards the reader can* read a product from a drawing, and a sum of angles from a product
   - *Afterwards the reader can* find the formulas for the cosine and the sine of a sum again when they are forgotten
   - *Afterwards the reader can* describe a turn about any point by a formula, and find what two turns make together
   - *Afterwards the reader can* prove a statement on squares or turns in the plane by calculating with points
   - *Needs* [What is a number that turns the plane?](#quarter-turns): The product as an instruction for arrows, and that lengths are multiplied.
   - *Helped by* [Which maps keep distances?](geometry.md#plane-motions): Multiplying by a number of length $1$ keeps all distances.
   - *Leads to* [Which numbers come back to $1$?](#quarter-turns): If a number is multiplied by itself again and again, its angle is added again and again. When is one back at the start?
   - *Leads to* [Why are tables multiplied in this strange way?](linear.md#tables): The turns are tables of four numbers. Their product gives the addition formulas once more.
   - *Leads to* [If one turns again and again by the angle of $a+bi$, does one ever look in the first direction again?](rings.md#gaussian): Points with whole coordinates have angles too. Which of them add up to whole turns?
   - *For the writer:* The three squares are the thread. $(1+i)(2+i)(3+i)=10i$, so the sum is a right angle, once one has seen that it is less than a whole turn. Prove the main fact with the picture of the turned cross and not with the addition formulas, which are then a consequence. Angles are the angles of school here. That one can measure them without a drawing is shown in growing. Angles are only known up to whole turns, and the page must say so before it adds three of them. Then the plane as a place for proofs: a turn about the point $c$ is $z\mapsto c+u(z-c)$. The gallows of triangle/why-strange-triangles-come-out drop out of this formula in one line, and that page is linked for the reason. The tool is squared paper with arrows whose angles are added, where the product decides exactly what a protractor cannot. Close with Machin’s formula as x.set.complex.machin.
3. **Which numbers come back to $1$?** **Exists:** `dev.set.complex.roots.five-steps-home`. 1 atoms.
   - *Answer:* Those of length $1$ whose angle is a fraction of a whole turn. The solutions of $z^n=1$ are the $n$ corners of a regular polygon, their sum is $0$ for $n\ge2$, and every number other than $0$ has $n$ roots of order $n$, which form such a polygon too. So every quadratic equation has solutions, and even real solutions of a cubic equation may have to be fetched from outside the line.
   - *Opening:* Walk one step, turn left by a fifth of a whole turn, walk one step, and so on. After five steps you are home. Turn by two fifths each time and you are home after five steps again, but on another way. Turn by $53.13010\ldots$ degrees, the angle of $3+4i$. Will you ever be home?
   - *Afterwards the reader can* find all $n$-th roots of a number and draw them
   - *Afterwards the reader can* say how many steps a turn by $\frac kn$ of a whole turn needs until it returns
   - *Afterwards the reader can* explain why the corners of a regular polygon round $0$ have the sum $0$
   - *Afterwards the reader can* find the exact cosine of a fifth of a turn
   - *Afterwards the reader can* solve a quadratic equation with complex coefficients
   - *Needs* [Why do angles add when numbers are multiplied?](#quarter-turns): Angles add and lengths are multiplied.
   - *Helped by* [Which counts betray a cyclic group?](groups.md#cyclic): A turn returns after as many steps as its order says.
   - *Leads to* [Why is an imaginary power a turn?](analysis.md#growing): The corners of the polygon with $n$ corners are the powers $e^{2\pi ik/n}$. What has growth to do with turning?
   - *Leads to* [If one turns again and again by the angle of $a+bi$, does one ever look in the first direction again?](rings.md#gaussian): There it is decided for every number with whole coordinates whether its direction ever returns.
   - *Leads to* [How does one make any polygon regular?](geometry.md#triangle): Every polygon is a sum of regular ones.
   - *Leads to* [Which lengths are out of reach?](fields.md#constructible): The pentagon can be drawn since its cosine needs only a square root.
   - *For the writer:* The walk and the polygon round $0$ are two pictures of one thing, because the sums of the powers are the corners of the walk. The sum is $0$ since a fifth of a turn leaves the whole star as it is, and the only point that a turn leaves in its place is $0$. For $3+4i$ use the short argument that its powers leave the remainders $3$ and $4$ modulo $5$, so no power is $5^n$. The number of steps for $\frac kn$ is $\frac n{\gcd(k,n)}$. The golden ratio comes from $x=\zeta+\zeta^4$ with $x^2+x-1=0$. The last part is Bombelli's equation $x^3=15x+4$, x.set.complex.bombelli, with the three cube roots of $2+11i$. A second problem is the product of the lines from one corner of the polygon to the others, x.set.complex.chords. This is the historical reason why these numbers were taken seriously.

<a id="sentences"></a>

### What is a sentence, and when is it true?

A sentence is built from fixed symbols by fixed rules, and it says nothing until a structure gives the symbols a meaning. Then its truth is defined through the truth of its parts, where "every" and "some" range over all elements of the structure. The same sentence may be true in one structure and false in another. What two structures with the same shape have in common, every sentence shares. And a proof is a chain of lines, made by rules, in which the last line is true in every structure in which the assumptions are true.

*What belongs here.* A reading belongs if it says what formulas, truth or proofs are, or what follows directly from these definitions. That every sentence without a counterexample has a proof belongs to the inquiry on truth and provability, and what can be built from the finiteness of proofs to the one on compactness.

1. **What do "and", "or", "if" and "not" mean?** **Exists:** `dev.logic.sentences.values.four-cards`. 1 atoms.
   - *Answer:* Each is a table. The value of a combined statement depends only on the values of its parts. An implication is false only if its first part is true and its second false, and so it is not the same as its converse. For every table with at least one input "and", "or" and "not" are enough to express it, and even a single sign is.
   - *Opening:* Four cards lie on the table: E, K, 4, 7. Each has a letter on one side and a number on the other. Someone says "if there is a vowel on one side, there is an even number on the other". Which cards must be turned to check this?
   - *Afterwards the reader can* compute the value of a formula, and show by a table that two formulas are equivalent
   - *Afterwards the reader can* deny an implication, and tell it from its converse
   - *Afterwards the reader can* find a formula for a given table with at least one input
   - *Helped by* [What does a map do to the subsets of a set?](#maps): A statement about the elements of a set is a map to the set with the two truth values.
   - *Leads to* [Which few rules of proof are enough?](#truth): Take formulas that are built from letters with "if" and "not". A table tells whether such a formula is true in every row. The surprising theorem is that three axiom schemes and one rule produce exactly the formulas that are.
   - *Leads to* [Do its values determine a polynomial?](rings.md#polynomial-choices): Read $1$ and $0$ as numbers modulo $2$. Then the proof by halves writes every table as a polynomial, $pA_1 + (1-p)A_0$. There the same step shows that over any finite field every function is a polynomial, and why this fails over an infinite one.
   - *For the writer:* Return to the cards after the table for "if": only E and 7 can refute the claim, since only a true first part with a false second part does. The definition of "if" is for saying "for every n: if … then" with one meaning in all cases. Name the laws of De Morgan for the denial of "and" and "or", and let the reader check them by tables. Problem to use: `x.logic.sentences.one-sign`. The tempting step from an implication to its converse breaks in the row where the first part is false and the second true. There the implication holds and its converse does not.
2. **When is a sentence true?** **Exists:** `dev.logic.sentences.truth.square-is-two`. 2 atoms.
   - *Answer:* When the structure in which it is read makes it true. A language fixes the symbols, terms name elements, and formulas are statements about them. A structure gives the symbols a meaning, and truth is defined along the way in which the formula is built. It depends only on the variables that are free. A term may be put in place of a variable, if none of its variables gets caught.
   - *Opening:* "There is a number whose square is two." True or false? It is the wrong question, and saying why takes the whole page.
   - *Afterwards the reader can* read a formula, and tell its free variables from its bound ones
   - *Afterwards the reader can* decide whether a sentence is true in a given structure by following the definition
   - *Afterwards the reader can* put a term in place of a variable without a capture, and say why the result states about the value of the term what the formula stated about the variable
   - *Needs* [What do "and", "or", "if" and "not" mean?](#sentences): Formulas are combined with the same signs, by the same tables.
   - *Needs* [What can a proof by induction use?](#numbers): A formula is built from simpler ones in finitely many steps. A claim about all formulas is proved by strong induction on the number of steps. For each formula one may use that the claim holds for its parts.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The laws of a group are three sentences, and a group is a structure in which they are true.
   - *For the writer:* Draw one formula as a tree, with the terms at the leaves, and find its truth in a small finite structure, with the values of the variables noted at each node. In an infinite structure the definition is the same, but "every" asks about infinitely many elements, and one needs an argument. The signs $+$ in a formula and $+$ on the real numbers are different things: one is a mark on paper, the other a map. Say this once, clearly. The definition of truth looks as if it said nothing, since "and" is explained by "and". What it gives is that sentences become objects about which one can prove theorems. The two theorems have proofs of the same kind. Show the first in full and of the second only the step in which the condition is used. The integral with a caught variable is an example of the same accident that readers have met.
3. **What changes if "every" and "some" change places?** **Exists:** `dev.logic.sentences.quantifiers.always-awake`. 1 atoms.
   - *Answer:* Everything. "For each there is one" lets the second thing depend on the first, so it gives a map. "There is one for all" gives a map that is constant. Only the step from the second to the first is allowed. A denial exchanges every "every" with a "some" and moves inwards.
   - *Opening:* Every person has a mother. There is a mother of every person. Two sentences with nearly the same words. Now compare "the distance may be chosen for each point" with "one distance must serve for all points". In this form the confusion lasted for decades in the nineteenth century.
   - *Afterwards the reader can* deny a sentence with several quantifiers without thinking about its meaning
   - *Afterwards the reader can* find the map that a sentence of the form "for every there is" gives
   - *Afterwards the reader can* write properties of an order as sentences
   - *Needs* [When is a sentence true?](#sentences): The meaning of the two quantifiers is defined there.
   - *Needs* [What does a choice function give?](#maps): Choosing one element for each of infinitely many others is the axiom of choice.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): If one factor $q<1$ shortens the distances of all pairs of points, repeating the step leads to a fixed point in every nonempty complete space. If each pair only has its own factor, there may be none, as $x+\frac1x$ for $x\ge1$ shows.
   - *For the writer:* Problem to use: `x.logic.sentences.orders`, whose sentences return in the next reading. The picture for the two sentences is a table of zeros and ones: in every column there is a one, or there is a row that has only ones. The false claim breaks where the map $g$ is taken to be constant. Continuity is defined in the text of the example, and nothing more about it is needed here.
4. **What can a language say about the elements of a structure?** **Exists:** `dev.logic.sentences.symmetry.which-hand`. 2 atoms.
   - *Answer:* Nothing that a symmetry destroys. If a bijection respects the symbols, it respects the truth of every formula. So a set that some symmetry moves has no definition. The converse is false: the ordered natural numbers have no symmetry but the identity, and yet more subsets than there are formulas.
   - *Opening:* You talk by telephone with someone who knows the complex numbers only by their sums and products. Try to explain to them which of the two square roots of $-1$ you call $i$.
   - *Afterwards the reader can* show that two structures are not isomorphic by one sentence
   - *Afterwards the reader can* define a set by a formula, or show by a symmetry that no formula defines it
   - *Afterwards the reader can* explain why there are sets that no formula defines, even without any symmetry
   - *Needs* [When is a sentence true?](#sentences): Truth in a structure is what the symmetry respects.
   - *Needs* [What changes if "every" and "some" change places?](#sentences): The defining formulas use several quantifiers.
   - *Helped by* [When can a map be undone?](#maps): A symmetry is a bijection of the structure with itself.
   - *Leads to* [What does an isomorphism keep?](groups.md#homs): Isomorphic groups satisfy the same sentences. The theorem carries across without change.
   - *Leads to* [If finitely many demands can always be met, can all of them be met at once?](#compactness): The converse fails. There are structures with the same true sentences as the natural numbers that are not isomorphic to them.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): A point that a symmetry moves cannot be singled out by a description. Shifts move every integer, so the order alone does not name a zero. Take a group with more than one element and remember only how it moves its own elements. Then no element can be singled out as the origin.
   - *For the writer:* Answer the telephone question with complex conjugation. The complex numbers may be used here as pairs of real numbers with the usual product. If the reader has not met them, take the ordered integers and ask for the number $0$. This is one of the ideas that return everywhere: the symmetries of a structure and what can be said in it determine each other as far as they can. In the false claim the counting argument is the one by which Cantor showed that there are more sets of numbers than numbers. The theorem on four squares is quoted.
5. **What is a proof?** **Exists:** `dev.logic.sentences.rules.every-number-is-zero`. 1 atoms.
   - *Answer:* A finite chain of lines, each justified by a rule. An assumption and a line $t = t$ need no earlier lines, and every other line comes from earlier ones. For "and", "or", "if", "every" and "some" there are rules to prove a statement with the sign and rules to use one. There are also rules for equations, and the proof by contradiction. They are the steps that everybody makes in proofs. Each line says what follows from the assumptions that are open there. The rules keep a guarantee: in every structure, and for all values of the free variables for which the open assumptions are true, the line is true. So one structure in which a sentence fails shows that it has no proof without assumptions.
   - *Opening:* Assume that $x$ is zero. Then $x$ is zero. As $x$ was arbitrary, every number is zero. Which word is wrong?
   - *Afterwards the reader can* write a short derivation, and say in words what each step does
   - *Afterwards the reader can* name the condition on variables that a wrong proof violates
   - *Afterwards the reader can* show that a sentence cannot be derived, by giving a structure
   - *Needs* [When is a sentence true?](#sentences): The rules for quantifiers insert terms, and soundness speaks of truth in structures.
   - *Needs* [What changes if "every" and "some" change places?](#sentences): The example derives one order of the quantifiers from the other.
   - *Leads to* [Which few rules of proof are enough?](#truth): Are there enough rules? For formulas built from letters with "if" and "not" the inquiry on truth proves that whatever is true in every row of its table can be derived.
   - *Leads to* [Can a world be made out of words?](#truth): Gödel's completeness theorem is about sentences with quantifiers. In a countable language a sentence that is true in every model of a set of sentences can be derived from this set.
   - *Leads to* [How does one show that an equation does not follow?](algebra.md#laws): What is derived from some sentences is true in all their models, and the page reports the converse without proof. If all the sentences are equations, the converse is proved there in a few lines. Two terms count as the same if their equality can be derived from the laws. The terms, taken in this way, form a world in which exactly the derivable equations are true.
   - *For the writer:* Put each rule beside the sentence that one writes in a proof: "assume", "let x be arbitrary", "there is such an x, call it c", "we distinguish two cases". The rules are for checking a proof without understanding it, and for proving theorems about all proofs. The opening is the false claim. It breaks at "arbitrary": something had been assumed about $x$. The completeness theorem is stated and not proved. Problem to use: `x.logic.sentences.derivable`. Its third sentence is a famous one: in every room with somebody in it there is a person such that, if this person wears a hat, everybody does.

<a id="proof-objects"></a>

### What is a proof, when it is itself an object?

An element of a type. A statement is read as the type of its proofs. A proof of "and" is a pair, a proof of "or" names a side, and a proof of "if" is a function. "For every" becomes a function whose values lie in changing types, and "there is" a pair that contains the example. An equation is a type too, and it may have more than one element. So one may ask of two proofs whether they are equal.

*What belongs here.* A reading belongs if it explains a kind of type or what its elements prove. That typed computations end, and what this says about proofs, belongs to the inquiry on proofs and programs, and spaces read as types to topology.

1. **What does a proof of "and", "or" and "if" consist of?** **Exists:** `dev.logic.objects.evidence.name-the-numbers`. 2 atoms.
   - *Answer:* Of parts that can be used. From a pair one takes its members, from a proof of an alternative the side and its proof, and a function is applied. With this reading the rules of proof become rules for making and using terms. One classical rule has no term: there is no term that proves "p or not p" for every statement p without assumptions. An order with a third value between false and true shows this.
   - *Opening:* There are irrational numbers $a$ and $b$ for which $a^b$ is rational. Look at $c=\sqrt2^{\sqrt2}$. If $c$ is rational, we are done. If not, $c^{\sqrt2}=2$ is rational, and we are done as well. Now name the two numbers.
   - *Afterwards the reader can* write a proof of a formula as a term, and say what formula a given term proves
   - *Afterwards the reader can* compute with pairs, choices of a side and functions
   - *Afterwards the reader can* show with values in a Heyting algebra that a formula has no proof without the excluded middle
   - *Needs* [What is a proof?](#sentences): The rules of proof for the signs are read here as rules for terms.
   - *Needs* [How is a map known by its parts?](#maps): Pairs and disjoint unions of sets have the same rules.
   - *Leads to* [What does an intuitionistic proof give?](#cut): There the values are replaced by states of knowledge that grow, and it is proved that if there is an intuitionistic proof of an alternative without assumptions, there is one of one of its two sides.
   - *Leads to* [When must a computation end?](#proofs-programs): If a proof is a program, does it stop? For simple types it always does.
   - *Leads to* [What is left of distance when only the open sets are kept?](topology.md#opens): The open sets of any space can serve as values of statements. "And" is the intersection, "or" is the union, and "if $U$, then $V$" is the largest open set whose intersection with $U$ lies in $V$. It is a union of open sets.
   - *For the writer:* The proof in the opening is correct and names no numbers. This is the use of the excluded middle that the reading is about. Return to it after the theorem, whose text has two numbers that do the same. Put the table of rules beside the rules of `logic.sentences.rules`. The definition of Heyting algebras is for one purpose here: to show that something has no proof. The three values are enough for two of the formulas, but the third is true in them, so the open sets of the real line are used for it. A finite order with more values would do as well. The words partial order, greatest lower bound and least upper bound are explained in one line each; lane w2 defines them in general. Of the proof of completeness show the first step in full and of the second only the line about "if". The tempting claim is that a formula which is true for every choice of the two classical values, true and false, has a proof by these rules. It is refuted by the third value; `logic.lambda.false-classical` says the same with states of knowledge. Problem to use: `x.logic.typed.which`.
2. **How does one prove something for every x, and what does it mean to have an example?** **Exists:** `dev.logic.objects.dependent.each-its-own`. 1 atoms.
   - *Answer:* By a function that gives for each x its own kind of answer: a proof of the statement about x. So the type of its value depends on the argument. An example is a pair: the thing, and a proof that it does what is asked. From a proof that every x has a y one can then simply read off a function that chooses y.
   - *Opening:* A function is asked for the birthday of a person and answers with a date. Another is asked for a natural number $n$ and answers with a list of exactly $n$ names. In which set do its answers lie?
   - *Afterwards the reader can* read a type with products and sums over types as a sentence with quantifiers
   - *Afterwards the reader can* write down the functions that prove simple laws for "every" and "some"
   - *Afterwards the reader can* say why the axiom of choice becomes provable here, and which assumption has become stronger
   - *Needs* [What does a proof of "and", "or" and "if" consist of?](#proof-objects): Pairs and functions with fixed types come first.
   - *Needs* [What changes if "every" and "some" change places?](#sentences): The laws for the quantifiers are proved there for truth in a structure.
   - *Needs* [How is a map known by its parts?](#maps): A family of types is read like a family of sets.
   - *Helped by* [What does a choice function give?](#maps): There a choice needs an axiom, and here the examples are part of what is given.
   - *Leads to* [What does a proof checker check?](#proofs-programs): These rules, with a few more, are what the program checks that has checked the proofs of this library.
   - *Leads to* [Can every detour be removed?](#cut): Take a first-order language without equality that has at least one constant. Let a closed sentence "there is an $x$ with $A(x)$" have an intuitionistic proof without assumptions. A theorem there says that then there is a closed term $t$ for which $A(t)$ has such a proof.
   - *Leads to* [How many coordinates may an open set restrict?](topology.md#gluing-spaces): The machine that must answer after finitely many members can only sort sequences by sets that are open in the product. The set "a $1$ somewhere" is open, and "noughts only" is not. So no such machine tells them apart.
   - *For the writer:* The definition answers the opening: each answer lies in its own set, and the pairs of a number and its list form one set for all. Say that a proof for every number is a function on the numbers, and that induction is the rule for such functions. That a proof of "not all" gives no example is the point at which this logic and the classical one differ.
3. **In how many ways can two things be equal?** **Exists:** `dev.logic.objects.identity.finger-on-the-corner`. 2 atoms.
   - *Answer:* There is one rule for equations: what holds for x, x and the trivial proof holds for all x and y and all proofs that they are equal. From it follow symmetry, transitivity and the replacement of equals by equals. It does not follow that two proofs of the same equation are equal. In the reading by groupoids the proofs of $x = x$ can form any group.
   - *Opening:* Put a finger on one corner of a square sheet of paper. Turn the sheet by a quarter: it lies where it lay before. Leave it alone: it lies where it lay before. Is this the same fact both times? Your finger says no.
   - *Afterwards the reader can* prove a law for equations with the rule J, by naming the type C and the element d
   - *Afterwards the reader can* carry an element along a proof of equality, and say why this may depend on the proof
   - *Afterwards the reader can* explain why the rule does not show that every proof of a = a is the trivial one
   - *Needs* [How does one prove something for every x, and what does it mean to have an example?](#proof-objects): The rule for equations is a function with values in changing types.
   - *Needs* [What do adding, shuffling and turning have in common?](groups.md#group-laws): If proofs of an equation are read as arrows that can be composed and undone, the proofs that one thing equals itself form a group. The four turns that bring a square sheet back to its place are four such proofs.
   - *Leads to* [Why do loops form a group?](topology.md#loops-first): Proofs of $a=a$ can be joined and turned round like closed paths at $a$. Brackets do not matter, and a proof followed by its reverse equals the proof that does nothing. Loops in a space obey the same laws up to deformation.
   - *For the writer:* The sheet of paper is the example after the theorem on groupoids: the proofs that the place is the same are the four turns, and the transport of a corner depends on the turn. The groupoid has its first name here, and lane w3 treats it among the categories. Of the example with addition show the three parts in this order: equality, addition, choice. The false claim breaks at a precise place: the type C cannot be written down. Show this first, and the loop afterwards. In the proof of the laws do one case in full, the inverse, and say that the others have the same form. Problem to use: `x.logic.typed.pairs`.
4. **Which types can be given by saying how their elements are made?** **Exists:** `dev.logic.objects.constructors.a-world-of-points`. 2 atoms.
   - *Answer:* Those whose constructors do not ask for functions out of the type that is just being made. Then recursion and induction are one rule, which is read off from the constructors. That different constructors give different elements is not part of the rule. It can be proved if there is a type whose elements are types, and without one it cannot be proved.
   - *Opening:* With the rules for functions, pairs, equations and numbers you can define addition and prove that $0+n=n$. Try to prove that $0\ne1$. You will not succeed, and one can see why.
   - *Afterwards the reader can* write down the rule for using a type from the list of its constructors
   - *Afterwards the reader can* separate two constructors by a family that is full for one and empty for the other
   - *Afterwards the reader can* recognise a forbidden constructor and derive the contradiction from it
   - *Needs* [In how many ways can two things be equal?](#proof-objects): The transport carries an element from the full type to the empty one.
   - *Needs* [What are the natural numbers, if all we know is what comes next?](#numbers): A natural number is made in two ways, as $0$ or as the number after $n$. Induction and recursion ask for one answer for each way of making. Every type that is given by such constructors has a rule of this form.
   - *Leads to* [Which orders have no infinite bad sequence?](#strength): Make a tree from a label and a finite list of smaller trees, with finitely many labels in all. In every infinite sequence of such trees an earlier one can be embedded in a later one.
   - *Leads to* [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory): Each tree is a leaf, or a fork with two trees, in one way only. Read as a count this is an equation, $C = 1 + X C^2$, where $X$ marks a fork. Its solution counts the trees with $n$ forks.
   - *For the writer:* Answer the opening with the reading in which every type is empty or a point. All rules hold there, and zero and one are the same. Compare it with the circle in `numbers/counting-on`, on which induction holds as well. Then show what a universe adds. The first definition collects all rules, and here only the type of small types in it is new. The definition of inductive types is for having one rule instead of a new one for every type. The example with lists shows why the transport is needed in ordinary programs. Problem to use: `x.logic.typed.two`, whose second part surprises even people who write programs.
5. **Is there a type of all types?** **Exists:** `dev.logic.objects.universes.bound-into-itself`. 1 atoms.
   - *Answer:* No. If there were one, one could build a tree that has every tree as a branch, and so itself. But no tree is one of its own branches, as an induction shows. One therefore works with a sequence of universes, each an element of the next.
   - *Opening:* A catalogue may list catalogues, and among them itself: one only has to print its own title. A tree is built from its branches. Can a tree be one of its own branches?
   - *Afterwards the reader can* say what a universe is for, and write a family of types as a function
   - *Afterwards the reader can* prove by induction that no tree is its own branch
   - *Afterwards the reader can* explain why the types that speak about all types of a universe lie in the next one
   - *Needs* [Which types can be given by saying how their elements are made?](#proof-objects): The type of trees is given by its constructor.
   - *Leads to* [Can a world be made out of words?](#truth): A reading of the rules in sets shows that they are free of contradiction, if there are large enough sets. What a model shows, and what it needs, is the subject there. The two situations are only alike.
   - *For the writer:* This is Russell's paradox in the form of Mirimanoff: the set of all well-founded sets. Compare with Cantor's theorem that no set is as large as the set of its subsets. The reader needs both answers to the opening: a list of names may contain its own name, but a tree cannot be built before its branches. Girard's theorem is quoted.
6. **What if equivalent types were equal?** **Exists:** `dev.logic.objects.univalence.strokes-and-digits`. 1 atoms.
   - *Answer:* Then whatever is proved of one could be carried to the other by a function. The axiom of univalence says that the proofs of an equality between types are exactly the equivalences. It forces equations with several proofs, since the type with two elements can be exchanged with itself. In the reading by sets the axiom is false.
   - *Opening:* You prove something about the natural numbers written with strokes. A friend uses the binary system. Does your proof hold for them? Of course, you will say. Which theorem says so, and what is left for the friend to prove?
   - *Afterwards the reader can* state the axiom of univalence, and say what the function in it does to the trivial proof
   - *Afterwards the reader can* carry an operation from one type to an equivalent one
   - *Afterwards the reader can* show that the axiom and the rule "all proofs of an equation are equal" exclude each other
   - *Needs* [Is there a type of all types?](#proof-objects): An equality between types is an equation in a universe.
   - *Needs* [In how many ways can two things be equal?](#proof-objects): Everything follows from transport and the rule for equations.
   - *Helped by* [What can a language say about the elements of a structure?](#sentences): There it is proved that isomorphic structures satisfy the same sentences.
   - *Leads to* [What does an isomorphism keep?](groups.md#homs): An isomorphism of groups keeps whatever can be said in terms of the multiplication. If equivalent types are equal, as the axiom of univalence demands, one proof covers all such statements, because an isomorphism then gives an equation along which they are carried.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): Between two products of the same factors there is exactly one isomorphism that respects the projections. For types in a univalent universe it gives an equation between the two products, and along this equation the projections of one are carried to those of the other.
   - *For the writer:* Say clearly what is a definition, what is an axiom and what is a theorem. The definition of univalence costs nothing, the axiom is an addition to the rules, and it is a theorem of Voevodsky, which is quoted, that it can be added without a contradiction, if set theory with large enough sets has none. The witness ends with a groupoid that illustrates the axiom: sets of numbers with the bijections as equalities. This collection is too small to be closed under function types, so it is no universe in the sense of the rules. Say so. It continues the groupoids of the reading on equality. The proof assistant that checked this library does not have the axiom, and in it any two proofs of an equation are equal.

## Languages and structures

What a sentence can and cannot see.

<a id="truth"></a>

### Why does everything that is true in every structure have a proof?

Because a list of sentences that does not contradict itself has a model, and the model can be made of names. So if a sentence has no proof, its denial is true somewhere. Truth here means truth in every model of the axioms, not truth for the numbers and not truth in all finite cases. If the axioms have only one countable model and no finite one, each question about them has an answer. If a machine can recognise the axioms, it can find every proof, but as long as it finds none one does not know in general whether to go on waiting.

*What belongs here.* A reading belongs if it asks whether a proof or a counterexample exists. What a proof is comes before, in *Sentences*. What one can build because proofs are finite is the subject of *compactness*. Which questions no machine can decide comes with the one diagonal argument.

1. **Which few rules of proof are enough?** 2 atoms.
   - *Answer:* For sentences made with "if" and "not", three axioms and one rule. The table of a sentence that is true in all its rows can be turned into a derivation, row by row. None of these three axioms can be left out, though other choices are possible. The two that speak of "if" alone do not give every law about "if".
   - *Opening:* Look at "if (if (if p, then q), then p), then p". The table has four rows, and the sentence is true in all of them. Now prove it. You may assume "if (if p, then q), then p", and you want p. The only rules are that you may assume something, and that from "if A, then B" and A you get B.
   - *Afterwards the reader can* derive "if p, then p" from the axioms
   - *Afterwards the reader can* turn a table without a false row into a derivation
   - *Afterwards the reader can* show with a table of three values that something cannot be derived
   - *Needs* [What do "and", "or", "if" and "not" mean?](#sentences): Tables for "if" and "not".
   - *Needs* [What is a proof?](#sentences): What a derivation is, and that derivable sentences are true.
   - *Helped by* [What does a proof of "and", "or" and "if" consist of?](#proof-objects): There "p or not p" gets no proof without the rule of contradiction, and again three values show it.
   - *Leads to* [Can a world be made out of words?](#truth): With "every" and "some" there is no table with finitely many rows. What takes its place?
   - *Leads to* [When must a computation end?](#proofs-programs): The first two axioms are the types of two programs, and the rule is applying a program to an input.
   - *For the writer:* The wrong turn is that a law about "if" must follow from the axioms about "if". The three values refute it. The proof that teaches most melts two rows into one. Do it with the sentence of the opening, four rows, then two, then one. The picture is this tournament of rows. Say once that these axioms are derivable by the rules of *Sentences*, so that those rules are enough for "if" and "not" too. Close with x.logic.truth.three-axioms.
2. **Can a world be made out of words?** 3 atoms.
   - *Answer:* Yes, if the words do not contradict each other. Give a name to everything that is said to exist, answer every open question without causing a contradiction, and take the names as inhabitants, where names that the list calls equal count as one. Then a sentence is true in this world exactly if it can be derived from the completed list.
   - *Opening:* Three things are known about a land. Nobody is taller than themselves. If A is taller than B and B is taller than C, then A is taller than C. And for everybody there is somebody taller. You may know such a land. But suppose that you had only the three sentences. Whom could you find in it?
   - *Afterwards the reader can* say which of two obstacles prevents the given names from being a world
   - *Afterwards the reader can* build by hand a world for a short list of sentences
   - *Afterwards the reader can* explain why the completed list is not unique, and give a list for which the worlds differ too
   - *Needs* [When is a sentence true?](#sentences): Structures, and when a sentence is true in one.
   - *Needs* [What is a proof?](#sentences): The rules for "every", "some" and "equal", and that derivable sentences are true.
   - *Needs* [What fits into a list?](#sizes): Finite sequences of signs from a list can be put in a list, and so can the sentences of a countable language.
   - *Helped by* [What is the freest algebra with given laws?](algebra.md#laws): A world of expressions for equations, where neither obstacle occurs.
   - *Leads to* [If something cannot be proved, must it be false somewhere?](#truth): What does this say about sentences that have no proof?
   - *Leads to* [What is the largest group that obeys given relations?](groups.md#presentations): There a group is made of words up to the equations that can be derived. Equations promise nobody without a name and never one of two things without saying which. So the words with only the derivable equations are already a model.
   - *Leads to* [In how many forms does choice appear?](#choice): If the symbols of a language cannot be listed, one needs more names, and Zorn's lemma gives the answers.
   - *For the writer:* The reader will say that the natural numbers live there. Answer that this is a world brought along, and that a recipe is wanted for lists for which nobody has one in mind. Structures are not empty here. The wrong turn is to take the names at hand and to let hold what can be derived. Call somebody c. Somebody is taller than c, and nobody with a name is. Then add "of two different people one is taller" and a second name d. Of c taller, d taller, and c equal to d the list demands one and gives none. Each failure is one half of the repair. Say why a name comes with an "if". It names somebody only if there is such a one. The proof that teaches most is the induction for the world of names. At each step ask which half is used. The picture shows the land of the opening being built. After the first name comes a taller one, then one taller than that, and beside them stands a second name. The three sentences do not say how it compares with the first. Close with x.logic.truth.rules-only.
3. **If something cannot be proved, must it be false somewhere?** 1 atoms.
   - *Answer:* Yes. What is true in every model of the axioms can be derived from them, and what cannot be derived is false in some model. But it need not be false in the model that one had in mind, nor in a finite one.
   - *Opening:* Every number is even or odd. Try to prove it from the rules for calculating alone, that is, from the laws for adding, multiplying and comparing whole numbers from 0 on, and from the rule that nothing lies between 0 and 1. Induction is not among them.
   - *Afterwards the reader can* show that a sentence is not derivable by finding a world where it is false
   - *Afterwards the reader can* tell "true for the numbers", "true in all finite models" and "true in all models" apart
   - *Afterwards the reader can* explain why every sentence without a derivation has a counterexample
   - *Needs* [Can a world be made out of words?](#truth): A list of sentences without a contradiction has a model.
   - *Needs* [What is a proof?](#sentences): Derivable sentences are true in every structure.
   - *Leads to* [How does one show that an equation does not follow?](algebra.md#laws): For equations one single algebra refutes all equations that do not follow, and the derivations need only replacing equals by equals.
   - *Leads to* [What can a theory of arithmetic not prove?](#one-argument): One can add more true axioms. As long as a machine can recognise them, some true sentence about numbers still has no derivation. Its denial is then true in some other world.
   - *Leads to* [How can counting in finite sets prove something about the complex numbers?](#compactness): A theorem about the complex numbers is proved there with finite fields. For each number of variables and each degree it is one sentence, and this sentence is true in every algebraically closed field. So by completeness it can be derived from their axioms.
   - *For the writer:* The wrong turn is "it is true, and everything true has a proof". It stops at the word true. The rules have other models beside the numbers, and what the rules lack is induction. The proof that teaches most has four lines and turns "it has no proof" into "its denial causes no contradiction". The picture has two columns, sentences with a derivation and sentences with a counterexample. Soundness says that no sentence stands in both, and completeness that each stands in one. Close with x.logic.truth.root-of-two.
4. **Can a few axioms answer every question?** 2 atoms.
   - *Answer:* Sometimes. If the axioms have no finite model and all their countable models are isomorphic, every sentence or its negation can be derived. This is so for dense orders without ends. So the rational and the real numbers agree on every sentence about their order.
   - *Opening:* Is there a sentence that is true for the real numbers and false for the rational ones? You may use "less than", "equal", "and", "or", "not", "if", and "every number" and "some number". Nothing else.
   - *Afterwards the reader can* prove that a list of axioms decides every sentence
   - *Afterwards the reader can* carry a sentence about order from the rational numbers to the real ones
   - *Afterwards the reader can* say what a sentence about elements cannot express
   - *Needs* [If something cannot be proved, must it be false somewhere?](#truth): A sentence that cannot be derived is false in some model.
   - *Needs* [Can a world be made out of words?](#truth): A list without a contradiction has a finite or countable model.
   - *Needs* [What can a language say about the elements of a structure?](#sentences): Isomorphic structures have the same true sentences.
   - *Needs* [What fits into a list?](#sizes): The rational numbers can be listed.
   - *Needs* [What is always larger?](#sizes): The real numbers cannot be listed.
   - *Helped by* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): What it means that the line has no gaps.
   - *Leads to* [If every truth has a proof, can a machine find out what is true?](#truth): If each question has an answer, can it be found by searching?
   - *Leads to* [How does one go back and forth?](#categorical): Cantor's theorem is proved there in the way that works for many other structures.
   - *Leads to* [Can sentences tell the size of a world?](#compactness): Infinite models can be made larger, and uncountable ones smaller, without changing what is true in them. So for axioms without finite models one uncountable size with only one model can do the same work.
   - *For the writer:* The wrong turn is the sentence "every non-empty set with an upper bound has a least one". It stops at "every set", since the sentences here speak of elements only. The proof that teaches most says that an open question would give two worlds, and they are the same world. The picture shows two roads from the axioms, one to a world with the sentence and one to a world without it, and an isomorphism between their ends. Close with x.logic.truth.dense-ends.
5. **If every truth has a proof, can a machine find out what is true?** *(bridge)* 1 atoms.
   - *Answer:* If it can recognise the axioms, it finds each proof by listing all of them. If there is none, the search may go on for ever, and a search through all finite structures need not help, since there may be only infinite counterexamples. If such axioms decide everything, a search always ends. It also ends for sentences without the equality sign that speak only of properties of single things.
   - *Opening:* Two machines work on one sentence. The first writes down all proofs, one after another, and stops if it finds one of the sentence. The second goes through all finite structures and stops if the sentence is false in one of them. Can it happen that neither ever stops?
   - *Afterwards the reader can* say what it gives that a set can be listed, and what it does not give
   - *Afterwards the reader can* find a sentence for which both machines run for ever
   - *Afterwards the reader can* name kinds of sentences for which a search surely ends
   - *Needs* [If something cannot be proved, must it be false somewhere?](#truth): A sentence without a derivation is false in some model.
   - *Needs* [Can a few axioms answer every question?](#truth): Axioms that decide every sentence.
   - *Needs* [Can a world be made out of words?](#truth): The land in which everybody has somebody taller.
   - *Needs* [What can a language say about the elements of a structure?](#sentences): Isomorphic structures have the same true sentences. The closing problem uses the proof.
   - *Needs* [What can be built from adding and subtracting one?](computation.md#little-machine): What a program can compute.
   - *Leads to* [Can a machine find out whether a conclusion follows?](#one-argument): That these two machines fail does not show that every machine fails. There this is proved, by a translation from a question about words that no program answers for all words.
   - *Leads to* [What does a proof checker check?](#proofs-programs): A machine can check a proof line by line. Finding one is another matter.
   - Joins: [How little must a machine be able to do in order to compute everything?](computation.md#little-machine)
   - *For the writer:* Say how a machine goes through all finite structures. For finitely many symbols there are only finitely many structures on the set {1, …, n}, and every structure with n elements is isomorphic to one of them. Say also in one line each what it means that a program lists a set and that it decides one. Programs work on words here, which can be numbered. The wrong turn is "either there is a proof or there is a counterexample, so one of the machines will stop". The first half is the completeness theorem. The second machine sees finite structures only, and the land of the second page has no finite likeness. The proof that teaches most is the double search, which ends though nobody knows when. The picture shows the sentences as a field. Two regions grow from its sides as the machines run, and a strip between them is never reached. Say that this page does not show that no machine can do better. Close with x.logic.truth.one-place.

<a id="compactness"></a>

### What does the finiteness of proofs force on infinite structures?

Demands that never clash in finite number do not clash at all, because a clash would have a proof, and a proof is finite. So there are structures that nobody had asked for, with numbers beyond all numbers. For the same reason there are things that no list of sentences can say. One can let infinitely many structures vote on what is true, and then the complex numbers turn out to be the result of a vote among fields in which one can count.

*What belongs here.* A reading belongs if a structure is found, or excluded, because every finite part of a list of sentences has a model, or because a structure can be replaced by a smaller or larger one with the same true sentences. That a consistent list has a model is proved before, in *truth*. What many elements at once can look like, and which theories have one model of a given size, comes in *categorical*. How one calculates with infinitely small numbers belongs to *nonstandard*.

1. **If finitely many demands can always be met, can all of them be met at once?** 4 atoms.
   - *Answer:* Yes, if the demands are sentences and one does not insist on a particular structure. A contradiction would be a proof, and a proof uses only finitely many of the demands. So there is a structure in which every true sentence about the natural numbers is still true, and in which some number is larger than 1, 2, 3 and so on.
   - *Opening:* Is there a number greater than 0 that is divisible by 1, 2, 3 and so on up to 10? Yes, for example 2520. Up to 100 there is one too, and up to every bound. Is there one for all? Not among the numbers we know, since n is not divisible by n + 1. But suppose somebody claims to live in another world of numbers, in which every sentence that is true for ours is true too, and to have one there. By which sentence could you refute them?
   - *Afterwards the reader can* write demands on an unknown element as sentences with a new constant
   - *Afterwards the reader can* prove that a finite part of a list has a model, and conclude for the whole list
   - *Afterwards the reader can* replace "infinitely many numbers" by "one new number", and back
   - *Needs* [Can a world be made out of words?](#truth): A list of sentences of a countable language without a contradiction has a finite or countable model.
   - *Needs* [If something cannot be proved, must it be false somewhere?](#truth): What is true in all models of such a list has a derivation from it.
   - *Needs* [What can a language say about the elements of a structure?](#sentences): What a formula can say about the elements of a structure.
   - *Needs* [Has a square more points than its side?](#sizes): There are as many sets of natural numbers as real numbers. The closing problem uses it.
   - *Needs* [Are two copies of an infinite set more than one?](#sizes): An infinite set is as large as its square. The closing problem uses it.
   - *Helped by* [What can a proof by induction use?](#numbers): Every nonempty set of natural numbers has a least element. The wrong turn uses it.
   - *Leads to* [What can not be said, even with infinitely many sentences?](#compactness): Larger relatives appear although nobody wants them. What can then not be said at all?
   - *Leads to* [When can a group be ordered so that multiplying respects the order?](#compactness): Here the structure is new. When can one read an answer about the old one out of it?
   - *Leads to* [How does one calculate with them?](#nonstandard): The same step with the real numbers gives numbers that are larger than 0 and smaller than every fraction 1/n.
   - *Leads to* [How does one go back and forth?](#categorical): The countable worlds beyond the numbers all look the same if one sees only their order.
   - *For the writer:* The wrong turn goes down from the new number, c, c - 1, c - 2 and so on, and says that a nonempty set of numbers without a least element is impossible. It is impossible for sets that a formula describes. So no formula describes the old numbers, and this is part (b) of logic.models.nonstandard. The proof that teaches most is the one for "infinitely many", since the reader carries a sentence there and back. The picture is a ray, then a fog, then lines without ends, with an arrow that goes down for ever and never reaches the ray. The proofs of the older atom quote the theorem for languages of any size. Here logic.compact.countable is enough, and it gives the countable model in one step. Say once that "model" and "structure in which the list is true" mean the same. Close with x.logic.compact.which-primes, which the opening prepares.
2. **What can not be said, even with infinitely many sentences?** 1 atoms.
   - *Answer:* That a set is finite, that a graph is connected, that a group is simple. In each case larger and larger examples would have a common relative in which the property is lost. If a property and its opposite can both be said by lists, then one sentence says it.
   - *Opening:* "There are at least 1000 things" is one sentence, though a long one, with 1000 variables. "There are infinitely many things" is a list of such sentences. Now find a list of sentences that is true exactly if there are only finitely many things. The list may be infinite. Take five minutes.
   - *Afterwards the reader can* prove that no list of sentences describes a given property
   - *Afterwards the reader can* decide whether one sentence, a list, or a list for the opposite describes a property
   - *Afterwards the reader can* find the sentence that two lists for a property and its opposite make possible
   - *Needs* [If finitely many demands can always be met, can all of them be met at once?](#compactness): The compactness theorem for countable languages, with new constants.
   - *Needs* [When can one get from every point to every other?](combinatorics.md#graph-means): Paths in graphs, and what it means that a graph is connected.
   - *Needs* [What can be made of a single permutation if one may rename the points?](groups.md#alternating): The even permutations of at least five things form a simple group. In these groups one sees how "simple" escapes every list.
   - *Leads to* [Can infinitely many structures vote on what is true?](#compactness): Is there a way to a new structure that does not go through proofs?
   - *Leads to* [Can sentences tell the size of a world?](#compactness): Finite sizes can be told apart. What about the infinite ones?
   - *Leads to* [Is the compactness of logic the compactness of a space?](#compactness): Two lists, one for a property and one for its opposite, give one sentence. There one sees this as a picture.
   - *Leads to* [Which properties of finite graphs have a probability of zero or one?](#definable): What sentences say about large finite graphs.
   - *For the writer:* The wrong turn is to deny the list for "infinite". The denial is an "or" with infinitely many parts, and that is neither a sentence nor a list. The proof that teaches most is the one for logic.compact.one-sentence. It turns a contradiction into a sentence. For uncountable languages it uses the theorem of the next page. Then show the simple groups, where the number of factors grows and the reader sees what gets lost. The picture is a row of longer and longer paths with marked ends, and below it a graph in two pieces. x.logic.models.connected is the exercise in the middle, and x.logic.compact.four-kinds closes the page. Say there in one line what the characteristic of a field is.
3. **Can infinitely many structures vote on what is true?** 3 atoms.
   - *Answer:* Yes, if the winning sets of voters form an ultrafilter. If the rules for "and" and "not" are to hold for every set of voters, they force this. Then the result of the vote is a structure, and a sentence is true in it exactly if a winning set of voters calls it true. The compactness theorem follows, for languages of any size and without a word about derivations.
   - *Opening:* Three fields vote, the integers modulo 5, 7 and 17. Is -1 a square? Yes, no, yes. Is 2 a square? No, yes, yes. Both motions are carried by two votes to one. Now the motion "both are squares". No, no, yes. It is rejected. A sentence is to win if the set of the voters who call it true is a winning set. What is wrong with majorities, and is there a way of voting for which this never happens?
   - *Afterwards the reader can* derive the rules for winning sets from the rules for "and" and "not"
   - *Afterwards the reader can* tell which sentences every vote of the fields with p elements decides in the same way, if no finite set wins
   - *Afterwards the reader can* choose a vote that decides another sentence as one wishes
   - *Afterwards the reader can* prove the compactness theorem with the finite parts of a list as voters
   - *Needs* [What if a filter decides about every set?](topology.md#convergence): Ultrafilters, and that there are some that contain given sets.
   - *Needs* [If finitely many demands can always be met, can all of them be met at once?](#compactness): The compactness theorem for countable languages.
   - *Needs* [Which remainders are squares?](numbers.md#reciprocity): When -1 is a square modulo a prime.
   - *Needs* [Do the primes that end in 7 ever stop?](numbers.md#primes-first): Infinitely many primes leave a given remainder, if it has no common divisor with the modulus.
   - *Leads to* [How can counting in finite sets prove something about the complex numbers?](#compactness): Which well-known field is the result of such a vote?
   - *Leads to* [How does one calculate with them?](#nonstandard): If the voters are numbered by the natural numbers, all are the field of the real numbers, and no finite set wins, the result contains numbers beyond all real ones.
   - *Leads to* [Can votes be added up fairly?](combinatorics.md#together-c): Between at least three alternatives let a rule turn the rankings of the voters into one ranking, respect unanimous wishes, and compare two alternatives without looking at the others. Then the groups that get their way satisfy the rules of this page. So with finitely many voters there is a dictator.
   - *For the writer:* The wrong turn after the majority is to demand that all agree. Then the result is a product of rings, in which (1,0,0) times (0,1,0) is 0, and "not" fails. The proof that teaches most is the step "there is" for logic.models.los. Each voter names a witness of its own, and the family of these is one element. The picture is a table with the primes above, the sentences at the side and one more column with the result. Say in one line what the characteristic of a field is. Let the reader find the dictator before the word ultrafilter falls. That every class modulo p is a sum of two squares, and that the nonzero classes form a cyclic group, are quoted in one line each, and so is Dirichlet's theorem on primes. Close with x.logic.compact.roots-of-unity.
4. **When can a group be ordered so that multiplying respects the order?** *(bridge)* 3 atoms.
   - *Answer:* When for any finitely many elements other than 1 one can call one of each pair g and 1/g positive, so that no product of positive ones and their conjugates is 1. So the question is decided by finite pieces. This works because each element has only two possibilities. If an element had infinitely many, all finite pieces could be good and the whole bad.
   - *Opening:* The integers are ordered, and adding the same number on both sides changes nothing in "less than". Now take two moves of an endless sheet of paper. The move b is one step to the right. The move a exchanges left and right and then goes one step up. Repeat them and combine them as you like. No combined move ever brings everything back, however often it is repeated, unless it does nothing at all. Which moves would you call positive?
   - *Afterwards the reader can* recognise, by finitely many values and by conditions on finitely many places, that a question reduces to finite pieces
   - *Afterwards the reader can* show that a group can be ordered by looking at finitely many elements at a time
   - *Afterwards the reader can* find in a group the reason why it has no order
   - *Needs* [Can infinitely many structures vote on what is true?](#compactness): The compactness theorem for languages of any size.
   - *Needs* [If finitely many demands can always be met, can all of them be met at once?](#compactness): How one uses new constants.
   - *Needs* [What do adding, shuffling and turning have in common?](groups.md#group-laws): What a group is.
   - *Needs* [Can every order be made from rankings, and how many does it take?](#order-laws): Total orders.
   - *Helped by* [If any finitely many wishes can be granted, can all?](topology.md#compact): The same theorem on finite choices, there as a theorem on a compact space of attempts.
   - *Leads to* [Everybody has a list of candidates. When can all choose at once, each a different one?](combinatorics.md#matching-c): Infinitely many people find different partners as soon as any finitely many of them do, if each of them has only finitely many candidates.
   - Joins: [What do the laws of a group already force?](groups.md#group-laws)
   - *For the writer:* The wrong turn is to order a part first, looking only at products and conjugates inside the part, and then to go on. In commutative groups without elements of finite order this works, and the reader should try it there first. In the triples of logic.compact.false-extend an element outside the part takes a positive element to a negative one. So the test must allow conjugates by all elements of the group, and one asks for all signs at once. Define conjugates and finite order in the margin. The proof that teaches most is the last step for logic.compact.signs, where the wish "no product is 1" turns out to contain all laws of an order. The picture is the sheet, with an arrow b that the move a turns round. Close with x.logic.compact.commuting-powers.
5. **Can sentences tell the size of a world?** 3 atoms.
   - *Answer:* For a countable language they can tell each finite size, and none of the infinite ones. Every infinite structure for a countable language has a countable part that agrees with it on all sentences, and larger relatives of every size. So no list describes the real numbers. If a list in a countable language has models but no finite one, and all its models of one uncountable size are isomorphic, then it decides every sentence.
   - *Opening:* There is a list of real numbers such that the numbers in the list satisfy exactly the same sentences about adding, multiplying and comparing as all real numbers do. But the real numbers fit on no list. Which sentence about numbers says so?
   - *Afterwards the reader can* build a countable part that agrees with the whole, round after round
   - *Afterwards the reader can* tell a part that is only isomorphic to the whole from one that agrees with it on its elements
   - *Afterwards the reader can* prove with one uncountable size that a list of axioms decides every sentence
   - *Needs* [Can infinitely many structures vote on what is true?](#compactness): The compactness theorem for languages of any size.
   - *Needs* [Can a few axioms answer every question?](#truth): If all countable models are isomorphic and there is no finite one, every sentence is decided.
   - *Needs* [What can not be said, even with infinitely many sentences?](#compactness): What a simple group is, and that no list of sentences describes these groups.
   - *Needs* [What can a language say about the elements of a structure?](#sentences): Isomorphic structures have the same true sentences.
   - *Needs* [What fits into a list?](#sizes): Finite sequences from a list can be listed.
   - *Needs* [Are two copies of an infinite set more than one?](#sizes): An infinite set is as large as its square.
   - *Needs* [Why is there always a basis?](linear.md#basis): Every vector space has a basis.
   - *Helped by* [Which closures come from operations?](algebra.md#two-orders): Closing a set under operations.
   - *Leads to* [When does one uncountable size decide all the others?](#categorical): If all models of one uncountable size are the same, is this so for the other uncountable sizes?
   - *Leads to* [How can counting in finite sets prove something about the complex numbers?](#compactness): The complex numbers are known, as a field, by their size and by what sentences say.
   - *For the writer:* The answer to the opening is that "uncountable" speaks of maps from the numbers to the real numbers, and the sentences here speak of numbers only. The wrong turn is to close the part once. New elements bring new questions, so countably many rounds are needed. The proof that teaches most is part (a) of logic.models.lowenheim-skolem, where "there is" is treated like an operation. The simple groups follow as a surprise, since an earlier page showed that no list says "simple". In the proof of logic.models.vaught leave out the example with graphs. The picture is a thread through the line that gets denser with each round. Close with x.logic.compact.rationals-and-reals.
6. **How can counting in finite sets prove something about the complex numbers?** *(bridge)* 2 atoms.
   - *Answer:* The complex numbers are the result of a vote among fields in which every finite set of elements lies in a finite field. A sentence that holds in almost all of these holds for the complex numbers too. A map of a finite set to itself that never takes a value twice takes every value. So the same is true for polynomial maps from complex space to itself.
   - *Opening:* On the rational numbers x³ never takes a value twice, and it misses 2. On the real numbers it misses nothing. Now take ten polynomials in ten complex unknowns, and let somebody guarantee that different points go to different points. A point is a list of ten complex numbers. Can a point be missed? Guess first. The proof solves no equation. It counts, although there is nothing finite in sight.
   - *Afterwards the reader can* write a claim about all polynomials of bounded degree as one sentence
   - *Afterwards the reader can* prove it in a field that is a union of finite fields by counting
   - *Afterwards the reader can* name a sentence that shows that the rational numbers are not the result of such a vote
   - *Needs* [Can infinitely many structures vote on what is true?](#compactness): A sentence is true in the result exactly if a winning set of voters calls it true.
   - *Needs* [What do all algebraically closed fields have in common?](fields.md#transcendence): An algebraically closed field of characteristic 0 with the size of the line is the field of the complex numbers.
   - *Needs* [Is there a field where nothing is missing?](fields.md#adjoin): Every field has an algebraic closure.
   - *Needs* [Which finite field lies in which?](fields.md#finite-fields): Finitely many algebraic elements over the field with p elements lie in a finite field.
   - *Needs* [Has a square more points than its side?](#sizes): There are as many sequences of zeros and ones, and as many sequences of natural numbers, as real numbers.
   - *Needs* [How are two injections turned into a bijection?](#sizes): Two injective maps, one each way, give a bijection.
   - *Needs* [What fits into a list?](#sizes): The polynomials over a finite field can be listed.
   - *Leads to* [Is the compactness of logic the compactness of a space?](#compactness): In which sense do the primes tend to characteristic 0?
   - *Leads to* [Can a field be made from finitely many numbers?](rings.md#nullstellensatz): Equations without a common solution have a certificate for this. Another proof of the theorem of this page reduces such certificates to finite fields.
   - Joins: [How many free parameters does a field have?](fields.md#transcendence)
   - *For the writer:* The first wrong turn is to look for a finite set of complex numbers that the map takes to itself. The map z + 1 has none except the empty one. The second is to let the fields with p elements vote. There the claim wins, but "some quadratic polynomial has no root" wins too, so the result is not the field of the complex numbers. This is why each voter is a union of finite fields. Write the claim first for ax + b, then for all n and d. In the last step of logic.models.ax.proof use the vote, part (b) of logic.compact.complex-vote. A map in two unknowns to look at is (x, y + x²). The proof that teaches most has three moves, a finite set, a union, a vote. The picture is a tower of finite fields for each prime, side by side, and the complex plane as the result, without its distances. Say that the isomorphism is found with the axiom of choice and knows nothing of distances. For the rational numbers the method fails, since the claim for one unknown and degree 3 is true in every voter and false for them. Close with x.logic.compact.involution, in which only the counting changes.
7. **Is the compactness of logic the compactness of a space?** *(bridge)* 1 atoms.
   - *Answer:* Yes, word for word. A point is what is true in a structure, so structures with the same true sentences are one point. Lists of sentences are the closed sets, single sentences are the sets that are open and closed, and the theorem says that the space is compact. That a product of finite spaces is compact is not enough by itself, since a row of answers may respect "and" and "not" and still belong to no structure.
   - *Opening:* Take a language with no signs except "equal". What can its sentences tell apart? Only the sizes 1, 2, 3 and so on, and "infinite". Draw a point for each. Where does the last point lie? Every sentence that is true for infinite sets is true for all finite sets that are large enough.
   - *Afterwards the reader can* translate "follows from", "one sentence" and "a list" into inclusions, open sets and closed sets
   - *Afterwards the reader can* draw this space for a simple language
   - *Afterwards the reader can* say which kind of compactness an argument uses
   - *Needs* [Is there one margin for all points?](topology.md#compact): The definition of a compact space.
   - *Needs* [What does it cost that every product of compact spaces is compact?](topology.md#compact): Products of compact spaces are compact.
   - *Needs* [Can infinitely many structures vote on what is true?](#compactness): The compactness theorem for languages of any size.
   - *Needs* [What can not be said, even with infinitely many sentences?](#compactness): If a list describes a property and another list describes its opposite, one sentence describes it.
   - *Needs* [Can a few axioms answer every question?](#truth): All infinite sets agree on every sentence that uses only the equality sign.
   - *Needs* [What do all algebraically closed fields have in common?](fields.md#transcendence): Two algebraically closed fields with the same characteristic have the same true sentences.
   - *Leads to* [What is a type?](#categorical): With formulas about several elements instead of sentences one gets a space for each number of elements.
   - *Leads to* [Which primes touch a given set of primes?](rings.md#spectrum): The points 0, 2, 3, 5 and so on are also the prime ideals of the integers, with fewer open sets.
   - *Leads to* [What is a point if there are no smallest pieces?](algebra.md#lattices): Every Boolean algebra has such a space of points.
   - Joins: [What does compactness let one do?](topology.md#compact)
   - *For the writer:* The wrong turn is "every row that respects 'and' and 'not' is a point, so the theorem on products is the whole proof". The row that denies every sentence that begins with a quantifier refutes the first half. One needs more, for instance names for everything that is said to exist. The proof that teaches most is part (a), because it is a translation and nothing more. The picture shows 1, 2, 3 and so on running into the point "infinite", and below it 2, 3, 5, 7 and so on running into 0. Close with x.logic.compact.which-sizes.

<a id="categorical"></a>

### When does a theory have just one model of a given size?

1. **How does one go back and forth?** 5 atoms.
2. **What is a type?** 4 atoms.
   - *Needs, traced:* [Can sentences tell the size of a world?](#compactness) · [Can infinitely many structures vote on what is true?](#compactness) · [What is a point if there are no smallest pieces?](algebra.md#lattices)
3. **Which theories have one countable model?** 2 atoms.
   - *Needs, traced:* [What is a type?](#categorical) · [Can sentences tell the size of a world?](#compactness) · [What can a language say about the elements of a structure?](#sentences) · [What fits into a list?](#sizes)
4. **What cannot be told apart?** *(tangent)* 1 atoms.
   - *Needs, traced:* [Can infinitely many structures vote on what is true?](#compactness) · [Does an infinite crowd contain infinitely many people of one kind?](combinatorics.md#ramsey)
5. **When does one uncountable size decide all the others?** 2 atoms.
   - *Needs, traced:* [Can sentences tell the size of a world?](#compactness) · [What fits into a list?](#sizes)

<a id="definable"></a>

### What can be defined once the language is fixed?

1. **Which properties of finite graphs have a probability of zero or one?** 2 atoms.
   - *Needs, traced:* [Can sentences tell the size of a world?](#compactness) · [Can infinitely many structures vote on what is true?](#compactness) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [Can a few axioms answer every question?](#truth)
2. **What can a theory define without saying so?** 2 atoms.
   - *Needs, traced:* [Can infinitely many structures vote on what is true?](#compactness) · [Can every detour be removed?](#cut)
3. **What can be defined with addition, multiplication and order?** 4 atoms.
   - *Needs, traced:* [What prevents an order?](fields.md#ordered) · [Which statements about real numbers can be decided?](#real-algebra)

<a id="real-algebra"></a>

### When does an order rule out wild sets?

1. **Which statements about real numbers can be decided?** 3 atoms.
   - *Needs, traced:* [What prevents an order?](fields.md#ordered)
2. **What certifies that inequalities have no solution?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice) · [What certifies that there is none?](linear.md#inequalities) · [What prevents an order?](fields.md#ordered) · [What is special about the real numbers among all fields?](fields.md#ordered) · [Which statements about real numbers can be decided?](#real-algebra)
3. **What can finitely many inequalities draw?** 1 atoms.
   - *Needs, traced:* [What prevents an order?](fields.md#ordered) · [Which statements about real numbers can be decided?](#real-algebra)

<a id="modal"></a>

### What does a box know about other worlds?

1. **What is true in all frames?** 4 atoms.
2. **What does the box say of provability?** 3 atoms.
   - *Needs, traced:* [What is true in all frames?](#modal)
3. **What does the box say of space?** *(bridge)* 3 atoms.
   - *Needs, traced:* [What does an intuitionistic proof give?](#cut) · [What is true in all frames?](#modal)

<a id="nonstandard"></a>

### What would infinitesimals be?

1. **How does one calculate with them?** 3 atoms.
   - *Needs, traced:* [Can infinitely many structures vote on what is true?](#compactness) · [What replaces sequences when sequences are not enough?](topology.md#opens)
2. **How does counting give measure?** 2 atoms.
   - *Needs, traced:* [How few sets decide a measure?](analysis.md#measure) · [What is length for a complicated set?](analysis.md#measure) · [How does one calculate with them?](#nonstandard)

## What a proof contains

Proofs as objects.

<a id="cut"></a>

### What does a proof contain besides its theorem?

1. **Can every detour be removed?** 3 atoms.
   - *Needs, traced:* [Can infinitely many structures vote on what is true?](#compactness)
2. **What does an intuitionistic proof give?** 4 atoms.
   - *Needs, traced:* [In how many ways can one choose?](combinatorics.md#counting-means) · [How many rounds does it take if some things must wait for others?](#order-laws)

<a id="proofs-programs"></a>

### In what sense is a proof a program?

1. **What does a term compute?** 4 atoms.
2. **When must a computation end?** 4 atoms.
   - *Needs, traced:* [Can one see from its growth that a function is missing from a list?](#one-argument) · [What does a term compute?](#proofs-programs)
3. **What does a proof checker check?** 3 atoms.

<a id="strength"></a>

### How is the strength of a theory measured?

1. **Which processes end for a reason that arithmetic cannot give?** 9 atoms.
   - *Needs, traced:* [What comes after infinitely many steps?](#ordinals)
2. **Which orders have no infinite bad sequence?** 5 atoms.

## What can be computed at all

Programs, and the sets out of their reach.

<a id="one-argument"></a>

### What one argument do Cantor, Russell, Gödel and Turing share?

They let a table meet its own diagonal, after every entry of the diagonal has been changed by a rule. If the changed diagonal is a row, the rule leaves the entry at the crossing as it is. So if the rule leaves nothing as it is, the changed diagonal is missing from the table. And if one can show that it is a row, one gets an entry that the rule does not change. For programs and for sentences this is one that speaks of itself. The line is short. The work is to find out which of the two cases one is in.

*What belongs here.* A reading belongs if its main step is a table that meets its own diagonal, or a program or a sentence that is applied to itself, or if it follows at once from such a step. One bridge is an exception. It carries the diagonal by a translation from words to sentences, because it answers a question that *truth* leaves open. That no program decides whether programs stop, and how this spreads by translation, is told before, in *no-procedure*. Which categories carry the argument belongs to *functions-objects*, and the laws of the word "provable" on their own belong to *modal*.

1. **When is something missing from every table?** 2 atoms.
   - *Answer:* Go down the diagonal and change every entry by a rule. If the result is a row, then the entry at the crossing is one that the rule leaves as it is. So a rule that changes every entry gives something that is no row. This one line is the core of theorems of Cantor, Russell and Turing. Nothing is used about the length of the table.
   - *Opening:* Write a square table of digits, five by five. One of the rows must be made from the diagonal. Under each column put the last digit of 2x + 3, where x is the digit of the diagonal in that column. When you have managed it, tell me nothing but that. I name the digit where this row crosses the diagonal. It is 7, for everybody. Now try the same with 9 − x.
   - *Afterwards the reader can* find the table, the rule and the crossing in a diagonal argument
   - *Afterwards the reader can* say why a changed diagonal is a row, or why it cannot be one
   - *Afterwards the reader can* find the place where a false diagonal argument breaks
   - *Needs* [What is always larger?](#sizes): Cantor's theorem, that no set matches its set of subsets.
   - *Needs* [Can one know in advance whether a program will stop?](computation.md#no-procedure): The halting problem.
   - *Leads to* [What does a program not know about programs?](#one-argument): Something is missing here, and nobody says what it is good for. For programs one can compute what is missing.
   - *Leads to* [Can a program use its own number?](#one-argument): What if the changed diagonal is a row after all?
   - *Leads to* [Why does one diagonal argument prove so much?](categories.md#functions-objects): The same argument with arrows, and the places in mathematics where it can be used.
   - *Leads to* [Which collections are too large to be sets?](categories.md#size): Russell's argument shows that some descriptions do not give a set.
   - *For the writer:* Two wrong turns. The first is that the changed diagonal is always missing. It breaks at the digit 7. The second is that a digit that does not change is enough to find the row. The refuted claim has a table with only zeros and a rule that keeps only the 2. The proof that teaches most is the first step of cat.transpose.diagonal-scheme.proof, where a single entry is used. Put Cantor, Russell and Turing side by side with table, rule and reason, from logic.self.five-names, and keep the last two names of that atom for the later pages. Introduce Russell before his name is used: he asked in 1901 for the set of all sets that are not elements of themselves. Of cat.size.russell only the first two parts are needed. The picture is the square with the diagonal in one colour, a row in another one, and the cell that has both. Close with x.logic.self.digits, whose last part is a famous proof that seems to prove too much. Its first two parts can be done by trying all ten digits, and the calculation with common divisors comes afterwards.
2. **What does a program not know about programs?** 2 atoms.
   - *Answer:* From every program that says "this one never stops" and is never wrong one can compute a program that never stops on its own number, and about which it does not say so. One can teach it this one answer, and then one computes the next one. Whether such a tester is honest is itself something that waiting cannot confirm in every case.
   - *Opening:* You buy a tester. It is a program itself. Give it the number of a program, and it answers "never stops", or it says something else, or nothing. Here "never stops" means that the program does not stop if it is given its own number. The seller guarantees that "never stops" is always true. Without trying it out you send back one number and write that this program never stops, and that the tester does not say so. How can you know something about programs that the tester does not?
   - *Afterwards the reader can* describe the blind spot of a given tester as a program
   - *Afterwards the reader can* repair the tester once, and say why repairs do not come to an end
   - *Afterwards the reader can* say what is assumed when somebody claims to know more than a machine
   - *Needs* [When is something missing from every table?](#one-argument): The diagonal argument with its table and its rule.
   - *Needs* [How can one machine do the work of all machines?](computation.md#no-procedure): The list of all programs, and inputs built into programs.
   - *Needs* [What can one find out by waiting?](computation.md#no-procedure): What a program can list. The complement of the set of programs that stop on their own number cannot be listed.
   - *Needs* [Can one read off from a program what it does?](computation.md#no-procedure): Rice's theorem, for the closing problem.
   - *Leads to* [What can a theory of arithmetic not prove?](#one-argument): A theory is a tester too. A proof that a program never stops is its answer.
   - *Leads to* [Is there a question for which waiting confirms neither answer?](computation.md#no-procedure): Scanners that find every harmful program and call no safe one harmful, and why none of them recognises all safe ones.
   - *Leads to* [What does an oracle add?](#degrees): What if the tester may ask somebody who knows which programs stop?
   - *For the writer:* The wrong turn is to add the missing answer and to think that the tester is now complete. The repaired tester is honest again and has a new blind spot. Then comes a more tempting one, that we are cleverer than every machine. We know the answer only because we were told that the tester is honest. The proof that teaches most is the second step of logic.self.blind-spot.proof. It is Gödel's proof before any arithmetic. The next page changes the names and adds one step, because a theory is not known to be honest. If the program did stop, arithmetic would prove that it does, and the theory would contradict itself. Compare with logic.diagonal.halting, where the tester has to answer always. The picture is a field of all programs. The programs that never stop on their own number are shaded, the tester lights up a part of the shaded region, and one marked point outside the light can always be computed. Close with x.logic.self.honest-testers.
3. **What can a theory of arithmetic not prove?** 4 atoms.
   - *Answer:* Some true sentence of the form "at every time". The theory proves it for time 0, for time 1 and for each single time, and it does not prove the whole. This holds for every theory without contradiction that contains arithmetic and whose theorems a program can list. So new axioms do not end it. In every such theory some question stays open.
   - *Opening:* A sentence says of a certain program that it is still running at time 0, at time 1, at time 2 and so on for ever. Arithmetic proves that it is running at time 0. It proves this for time 1, for time 2, and for every single time you name. The sentence is true. And arithmetic does not prove it. The program can be written down. What does it do?
   - *Afterwards the reader can* describe the program that waits for a proof about itself
   - *Afterwards the reader can* say for each conclusion which assumptions about the theory it uses
   - *Afterwards the reader can* explain why the completeness theorem and the incompleteness theorem agree
   - *Needs* [What does a program not know about programs?](#one-argument): The blind spot of an honest tester.
   - *Needs* [What can one find out by waiting?](computation.md#no-procedure): What a program can list is the domain of a computable partial function.
   - *Needs* [Can a program that sometimes gives no answer be completed?](computation.md#no-procedure): The programs with the answer 0 and those with the answer 1 cannot be separated.
   - *Needs* [If every truth has a proof, can a machine find out what is true?](#truth): A program that can list the axioms can list all that follows from them.
   - *Needs* [If something cannot be proved, must it be false somewhere?](#truth): What is true in all models of a theory has a proof.
   - *Needs* [What can a language say about the elements of a structure?](#sentences): Isomorphic structures have the same true sentences, for the closing problem.
   - *Needs* [Can a world be made out of words?](#truth): A theory without a contradiction has a model.
   - *Leads to* [Can a theory prove that it makes no mistake?](#one-argument): What does a theory say about its own proofs?
   - *Leads to* [Which sets of numbers can one equation describe?](#undecidable-math): Instead of a program one can take an equation. For each theory of this kind some polynomial equation has no solution in whole numbers, and the theory does not prove it.
   - *Leads to* [Which processes end for a reason that arithmetic cannot give?](#strength): There one finds truths that arithmetic does not prove and that nobody has made for this purpose.
   - *For the writer:* Three wrong turns, all worth a pause. Every case has a proof, so take all these proofs together. But a proof is finite. Then, take the sentence as a new axiom. If all axioms are true, the new theory has a sentence of its own. Then, Gödel had proved that every truth has a proof. That was about truth in all models. The refuted claim shows a world in which the program does stop, at a time that is none of our numbers. The proof that teaches most is that of logic.self.case-by-case. It is the blind spot once more, and logic.diagonal.incompleteness is told in one paragraph as a form for any language, for theories that prove only true sentences. Introduce the theory by its axioms and by three small theorems. True equations between numbers can be proved, below n there are only the numbers from 0 to n-1, and every number is below n, equal to n or above n. Say also that it has a symbol for each function that is built by such recursions, so also for the clock of all programs. From logic.diagonal.fixed-point only part (a) is needed here, that true equations between numbers can be proved, and the page says why. If all theorems are true, the sentence itself stays open. Without this assumption the theorem of Rosser gives another sentence. The page states it, and its proof is a task for the reader with hints. The first hint is the question which answer comes first, and the second is logic.self.small-numbers. The picture is a row of lamps for the times 0, 1, 2 and so on, each with its small proof, and behind the dots a world with more times. Close with x.logic.self.which-assumption.
4. **Can a program use its own number?** 4 atoms.
   - *Answer:* Yes. For every change of programs that can be computed there is a program whose function is not changed. So the first line of a program may be "let e be my own number". Such a program can print itself, or do the opposite of what is said about it.
   - *Opening:* Write down in ordinary words an instruction such that whoever follows it writes down exactly this instruction. "Write down this sentence" does not count, for one has to look at the sheet to see which sentence is meant. If the instruction contains the text that is to be written, it seems to be longer than itself. Is there such an instruction? And is there a program that begins by finding out its own number?
   - *Afterwards the reader can* write a program that uses its own number
   - *Afterwards the reader can* prove that no program can decide something, by a program that does the opposite of what is said about it
   - *Afterwards the reader can* write an instruction in ordinary words that reproduces itself
   - *Needs* [When is something missing from every table?](#one-argument): What follows if the changed diagonal is a row.
   - *Needs* [How can one machine do the work of all machines?](computation.md#no-procedure): The list of all programs, and inputs built into programs.
   - *Needs* [Can one read off from a program what it does?](computation.md#no-procedure): Rice's theorem with a proof by translation.
   - *Leads to* [Can a theory prove that it makes no mistake?](#one-argument): Sentences can speak about themselves in the same way.
   - *Leads to* [Can one see from its growth that a function is missing from a list?](#one-argument): A program that looks up a bound for its own value and exceeds it.
   - *Leads to* [What does a term compute?](#proofs-programs): In a calculus where everything is a function, each function has a value that it does not change, by the same construction.
   - *For the writer:* The first wrong turn is that a program that contains its own text must be longer than itself. It need not contain the text. It contains a recipe that is used twice, once as an order and once as material. The second one is to read φ with the number f(e) as if f(e) were e. For f(e) = e + 1 this never happens, and only the functions agree. The proof that teaches most is the second step of logic.diagonal.recursion-theorem.proof. Read it as the table of the first page, where two entries now count as the same if they are programs for the same function. This is logic.self.scheme-up-to. The changed diagonal can be computed, so it is a row. The picture is this table with the arrow from the diagonal to the row and with the crossing as a loop. Then the recipe in ordinary words. After the proof comes the surprise of logic.self.neighbours. In every list of all programs, whoever has made it, infinitely many neighbours compute the same function, if one program can run all programs of the list and a program can build inputs into them. Tell that Friedberg found a list without repetitions, and that one cannot build inputs into its programs. Close with x.logic.self.own-number.
5. **Can a theory prove that it makes no mistake?** 5 atoms.
   - *Answer:* Only for sentences that it proves anyway. Let a theory contain arithmetic, let a program recognise its axioms, and let "has a proof" be written in the usual way. If the theory proves "if A has a proof, then A", then it proves A. Take a contradiction for A. If the theory proves that it is free of contradiction, then it is not. So a proof of this kind from inside would be a bad sign. And "is true" cannot even be said in the language.
   - *Opening:* Three sentences about numbers. In them "proof" means a proof from the axioms of arithmetic. The first says "I have no proof". The second says "I have a proof". The third says "I have no proof with fewer than a billion signs". Which of them are true, and which have a proof? Write down your guess for all three before you go on.
   - *Afterwards the reader can* make a sentence that says something given about its own proofs
   - *Afterwards the reader can* find out with Löb's theorem whether such a sentence has a proof
   - *Afterwards the reader can* explain why "provable" can be said in the language of a theory and "true" cannot
   - *Needs* [What can a theory of arithmetic not prove?](#one-argument): Theories of arithmetic, and that they prove true equations between numbers.
   - *Needs* [Can a program use its own number?](#one-argument): A program that uses its own number, and the table in which two entries need only be the same for our purpose.
   - *Leads to* [What does the box say of provability?](#modal): The laws that "provable" obeys, collected in a small logic of their own. There sentences like the first two are solved by calculation.
   - *Leads to* [Which processes end for a reason that arithmetic cannot give?](#strength): That arithmetic is free of contradiction can be proved, with an induction along a longer line than that of the numbers.
   - *For the writer:* The wrong turn is to call "if A has a proof, then A" harmless, since what is proved is true. We may say this of arithmetic. Arithmetic may say it only of what it proves anyway. Then read "has a proof" as "is true". If "is true" could be said with its usual laws, the same proof would prove everything, as in the joke "if this sentence is true, the moon is made of cheese". So put the proofs of logic.self.no-truth-predicate and logic.modal.loeb side by side, line by line, with the one step that has to be earned. From logic.modal.loeb use parts (a) and (c). Of logic.diagonal.second-incompleteness show the first two conditions, and tell the third as "arithmetic proves that it can check each of its own computations". Say plainly that the proof of this is long and that the library has it. That truth cannot be said in the language, the theorem of Tarski, follows from logic.self.no-truth-predicate in two lines. The words "in the usual way" in the answer matter. The end of logic.diagonal.second-incompleteness has another formula, true of the same sentences, for which arithmetic does prove that no contradiction has a proof. For the third sentence of the opening the atom counts numbers of proofs in place of signs. For signs the same argument works, if all symbols and variables are written with finitely many signs. Then there are only finitely many texts with fewer than a billion signs. The picture has two columns, "true" and "has a proof". Close with x.logic.self.slander, a theory without contradiction that says it has one. For its part (b) a sketch is enough.
6. **Can a machine find out whether a conclusion follows?** *(bridge)* 1 atoms.
   - *Answer:* Not every time. If the conclusion follows from the assumptions, there is a proof, and a machine that writes all proofs finds it. If it does not follow, the machine may search for ever. No machine answers in all cases, not even for sentences about finitely many functions and one relation. For one can hide in such sentences the questions about words that no program answers for all words.
   - *Opening:* Somebody gives you ten assumptions and a conclusion, all written with "every", "some", "and", "or", "not" and "if". No knowledge about the world is needed. The question is only whether the conclusion follows. In 1928 Hilbert and Ackermann asked for a procedure that answers every question of this kind. What would you do first, and when would you give up?
   - *Afterwards the reader can* translate a question about rewriting words into a question whether a sentence is true everywhere
   - *Afterwards the reader can* prove that something does not follow by a structure made of words
   - *Afterwards the reader can* say which of the four questions "true everywhere, true somewhere, true in a finite structure, false somewhere" waiting can confirm
   - *Needs* [If something cannot be proved, must it be false somewhere?](#truth): What is true in all structures has a derivation.
   - *Needs* [If every truth has a proof, can a machine find out what is true?](#truth): A machine that writes all derivations, and what it leaves open.
   - *Needs* [What can a finite list of words hide?](#undecidable-math): Finitely many rules for words for which no program decides what can be reached.
   - *Needs* [How does one unsolvable question make others?](computation.md#no-procedure): An unsolvable question makes others by a translation.
   - *Needs* [What can one find out by waiting?](computation.md#no-procedure): If waiting confirms the yes and the no, the question can be decided.
   - *Leads to* [What can a theory of arithmetic not prove?](#one-argument): There a single theory leaves a question open. Here each question has an answer, and no program gives all of them.
   - *Leads to* [What can be defined with addition, multiplication and order?](#definable): For some languages and structures a machine does find out everything.
   - Joins: [Why does everything that is true in every structure have a proof?](#truth) · [Which ordinary mathematical questions admit no procedure?](#undecidable-math)
   - *For the writer:* The wrong turn is that every truth has a proof, so a machine finds it. It does, if there is one. Nobody tells it when to stop. A second one is to look for a counterexample at the same time. If counterexamples were always finite, both searches together would settle everything. So the theorem also shows that some sentences are false only in infinite structures. The proof that teaches most is the third step of logic.self.church.proof. The world in which nothing holds that need not hold is made of the words themselves. This page has no new table. The diagonal is hidden in the question about words, which inherits it from the halting problem by a translation, and the page says so. The picture is a word as a tower of functions above one point, and a rule as an arrow between two towers of any height. The names are Church and Turing, both in 1936. Close with x.logic.self.has-a-model.
7. **Can one see from its growth that a function is missing from a list?** *(tangent)* 2 atoms.
   - *Answer:* Sometimes. Ackermann's function grows faster than everything that a fixed number of loops with known lengths can produce, and yet a program computes it. Take the largest value that the programs up to the number n reach on the input 0. Whatever bound a program computes, this value is larger for infinitely many n.
   - *Opening:* 1, 6, 21, 107, 47 176 870. A Turing machine reads and writes signs on a long tape, one cell at a time, and a table tells it what to do next. The numbers say how many steps such a machine with two signs and a table for 1, 2, 3, 4, 5 states can make at most, if it begins with an empty tape and stops at all. The fifth number was proved in 2024. What do you expect of the sixth? And could a program compute the whole sequence?
   - *Afterwards the reader can* compare a function made with loops with a level of Ackermann's function
   - *Afterwards the reader can* turn a bound that can be computed into a contradiction
   - *Afterwards the reader can* tell growth beyond one class of functions from growth beyond all programs
   - *Needs* [Can a program use its own number?](#one-argument): A program may use its own number.
   - *Needs* [How can one machine do the work of all machines?](computation.md#no-procedure): The clock of a program.
   - *Needs* [Can one know in advance whether a program will stop?](computation.md#no-procedure): No program decides which programs stop.
   - *Needs* [Why must a program be allowed to run for ever?](computation.md#little-machine): If a program can run a list of programs that always stop, then the list misses a function that a program computes and that always has a value.
   - *Leads to* [Which processes end for a reason that arithmetic cannot give?](#strength): Arithmetic cannot prove of every program that always stops that it does, and one sees this by growth.
   - *Leads to* [Can one know in advance whether a program will stop?](computation.md#no-procedure): A time after which one may give up would be a bound of this kind.
   - *For the writer:* The wrong turn is that what grows so fast cannot be computed. A(4, 2) has 19 729 digits, and A is computed by three lines. Ackermann's proof is no diagonal argument until its last step, where the level is set equal to the number. Show composition and one recursion, and leave the first step to the reader. The proof that teaches most is that of the busy beaver. Whoever knows a bound allows a program to look it up. The numbers of the opening count steps and states, and the atom counts values and numbers of programs. Say that only the idea is the same. The value for 5 states is quoted. That the value for 6 states is not known was checked in 2026 and should be checked again. The picture has curves on a scale that has to be changed twice. Close with x.logic.self.bound-decides, a second proof in which no program knows itself.
8. **Are truths without a proof rare?** *(tangent)* 2 atoms.
   - *Answer:* No. Nearly every long row of zeros and ones has no short description. But take a theory with true theorems that a program can list. For it there is a number such that it proves of no row that its shortest description is longer than this number. Yet this is true of all rows except finitely many.
   - *Opening:* Fix a language for programs in which each program is itself a row of zeros and ones. Toss a coin 1010 times and write down what comes. With a chance of more than 99.8 percent there is no program with at most 1000 signs that prints your row. Now prove it for your row. What could such a proof look like?
   - *Afterwards the reader can* count how many words have a short description
   - *Afterwards the reader can* turn a search for a proof into a description that is too short
   - *Afterwards the reader can* explain why something can hold for nearly all cases and be provable for none
   - *Needs* [What can a theory of arithmetic not prove?](#one-argument): Theories whose theorems are true and can be listed.
   - *Needs* [How can one machine do the work of all machines?](computation.md#no-procedure): One program that runs all programs.
   - *Needs* [When are cases equally likely?](probability.md#chance-means): Chance as a part of equally likely cases.
   - *Leads to* [What makes a single sequence random?](#degrees): There one asks which endless sequences deserve to be called random. The definition there uses tests that a program can list, in place of this length.
   - *For the writer:* The wrong turn is to prove it by counting. Counting shows that there are many such rows, and it does not say of a single one that it is one of them. The proof that teaches most begins with a sentence of Berry, "the first number that cannot be named with fewer than a hundred signs". This becomes a program that looks for a proof. The bound in the theorem belongs to the theory and to the way of describing, and not to the row. A stronger theory can have a larger one. For your theory 1000 may lie below the bound, and then the page has no objection to a proof for your row. The picture shows all rows of one length as grains, a few light ones with short names, and a sieve that catches none of the others. Close with x.logic.self.coins.

<a id="degrees"></a>

### When is one unsolvable problem harder than another?

1. **What does an oracle add?** 4 atoms.
2. **Are there problems that do not help each other?** 3 atoms.
   - *Needs, traced:* [What does an oracle add?](#degrees) · [Can a program that sometimes gives no answer be completed?](computation.md#no-procedure) · [What can one find out by waiting?](computation.md#no-procedure) · [Does an infinite crowd contain infinitely many people of one kind?](combinatorics.md#ramsey)
3. **What makes a single sequence random?** 2 atoms.
   - *Needs, traced:* [Are there problems that do not help each other?](#degrees) · [How can one machine do the work of all machines?](computation.md#no-procedure)

<a id="undecidable-math"></a>

### Which ordinary mathematical questions admit no procedure?

1. **Which sets of numbers can one equation describe?** 3 atoms.
   - *Needs, traced:* [Why can the smallest solution of $x^2-dy^2=1$ be so large?](numbers.md#continued) · [What can one find out by waiting?](computation.md#no-procedure) · [What does a program not know about programs?](#one-argument) · [What does a binomial coefficient know about primes?](numbers.md#primes-first)
2. **What can a finite list of words hide?** 4 atoms.
   - *Needs, traced:* [What can one find out by waiting?](computation.md#no-procedure) · [Which sets of numbers can one equation describe?](#undecidable-math)

## Infinite sets

How large, in what order, and at what price.

<a id="sizes"></a>

### When do two infinite sets have the same size?

When their elements can be matched, and for this it is enough that each of the two sets fits into the other. Whatever can be named by finite words in a finite alphabet fits into one list. The points of a line do not, but those of a plane, all sequences of numbers and all continuous functions are no more than the points of a line. The set of all subsets of a set is always larger, so there is no largest size. Endless sequences may enlarge an infinite set or not. With the axiom of choice, one more element, a second copy and pairs never do.

*What belongs here.* A reading belongs if it compares sets by maps between them and by nothing else. That a set can match a part of itself, and what a map can be, come before, in *The numbers* and *Sets and maps*. What it costs to choose and lines that are longer than every list have inquiries of their own. So has the question which sets of real numbers have one of the sizes that one hopes for.

1. **What fits into a list?** **Exists:** `dev.set.match.next-fraction.no-fraction-twice`. 4 atoms.
   - *Answer:* Whatever can be given names, that is, finite words in a finite alphabet, different words for different things. So pairs and finite sequences of natural numbers, and all the members of countably many lists, fit into one list. The positive fractions do too, although no fraction has a next larger one, and one short formula leads from each to the next in the list.
   - *Opening:* Take $1$ and repeat one step, calculating with fractions. From $x$ go to $\frac1{2\lfloor x\rfloor+1-x}$, where $\lfloor x\rfloor$ is the whole part of $x$. You get $1,\frac12,2,\frac13,\frac32,\frac23,3,\frac14,\frac43,\frac35,\ldots$ If you go on for ever, will every positive fraction appear? Does one appear twice? You cannot wait and see.
   - *Afterwards the reader can* show that a set is countable by giving names to its elements
   - *Afterwards the reader can* find the place of a fraction in the list, and the fraction before it
   - *Afterwards the reader can* say where a proof about countably many countable sets makes infinitely many choices, and when a rule avoids them
   - *Needs* [When can a map be undone?](#maps): Injective and surjective maps, and that a bijection is both.
   - *Needs* [What are the natural numbers, if all we know is what comes next?](#numbers): Definition by recursion, and that the natural numbers match a part of themselves.
   - *Needs* [What must one remember about the real numbers?](#numbers): Between any two real numbers there is a fraction, for the last problem.
   - *Helped by* [Which numbers can be reached from two?](numbers.md#division): The way back to the root of the tree is Euclid's algorithm, done by subtraction.
   - *Helped by* [What does a choice function give?](#maps): Infinitely many choices without a rule need an axiom.
   - *Leads to* [What is always larger?](#sizes): Are there things that cannot be listed, whatever names one invents?
   - *Leads to* [Which numbers can be reached from two?](numbers.md#division): The way from a fraction back to $1$ subtracts the smaller number from the larger one again and again. This is Euclid's algorithm. A division with remainder does several of these steps at once.
   - *Leads to* [Why must a program be allowed to run for ever?](computation.md#little-machine): Programs are texts, so they can be numbered. There one asks what this list can miss.
   - *For the writer:* The wrong turn is to write the whole numbers first and then the halves. It breaks at $\frac12$, which has infinitely many numbers before it and so no place. A list gives every element a finite place. Then show the table of all pairs walked through by diagonals, which works but meets $\frac12$ and $\frac24$. The proof that teaches most is that of set.size.calkin-wilf. It starts from an arbitrary fraction and walks back, and so it shows that a list is complete although nobody can see the end. The picture is the tree with four rows, the binary number of each entry, and a thread running along the rows. The place of $\frac{22}7$ is $519$. A pocket calculator that rounds leaves the list at the sixteenth term or before, since the whole part jumps at whole numbers, and every row ends with one. This makes a good remark in the margin. Say where the formula comes from. It is the way from one entry of a row in the tree to its right neighbour. The proof of set.size.countable-union uses powers of $2$ and $3$, which needs that numbers factor in one way; the walk by diagonals does not. Close with x.set.size.figure-eights, up to the remark that disjoint circles can be uncountably many, which waits for the next page.
2. **What is always larger?** **Exists:** `dev.set.match.missing-set.never-on-the-list`. 3 atoms.
   - *Answer:* The set of all subsets. If a subset is attached to each element of a set, then the elements that do not lie in their own subset form a subset that is attached to none. For the natural numbers this says that no list contains all sequences of zeros and ones, and so none contains all real numbers. As it holds for every set, there is no largest one.
   - *Opening:* A game with a pencil. In each of six rounds I write a row of six signs, each $0$ or $1$, and then you write one more sign of a single row of your own. I win if your row is one of mine at the end. Play it twice and you will see how never to lose. Now let the rows and the game have no end. In each round I write a whole endless row, whichever I like. Will all possible rows be on my list one day?
   - *Afterwards the reader can* find a subset or a sequence that a given list has missed
   - *Afterwards the reader can* decide whether a given diagonal argument is complete
   - *Afterwards the reader can* prove that things of some kind exist by counting those of the other kind
   - *Needs* [What fits into a list?](#sizes): Lists, also called countable sets, and that the union of two countable sets is countable.
   - *Needs* [What must one remember about the real numbers?](#numbers): Decimals name real numbers, and some numbers have two names.
   - *Needs* [What does a map do to the subsets of a set?](#maps): A subset is a map to a set with two elements.
   - *Needs* [Do its values determine a polynomial?](rings.md#polynomial-choices): A polynomial that is not zero has only finitely many roots.
   - *Helped by* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): Another proof that the line is not countable, by the lengths of intervals.
   - *Leads to* [How are two injections turned into a bijection?](#sizes): Smaller and larger are defined by maps in one direction. Do two maps in opposite directions give a matching?
   - *Leads to* [Why must a program be allowed to run for ever?](computation.md#little-machine): The same diagonal, with the word computable kept all the way. A list of programs that all stop is not complete, if it can be run.
   - *Leads to* [Which collections are too large to be sets?](categories.md#size): If there were a set of all sets, all its subsets would be among its elements. So there is none. Attach to each set $x$ that is one of its subsets this subset, and to any other the empty set. Then no subset is missed, against part (a) of the theorem.
   - *For the writer:* Begin with the finite table and let the reader find the strategy. The first wrong turn is to read the rows as binary numbers. The new row is new, but the number need not be, since $0.0111\ldots=\frac12=0.1000\ldots$ (set.match.false-binary-flip). Reading them as decimals repairs it. The second is to put the missing row into the list. Then the new list misses another one, and all rows found in this way still form a list. The proof that teaches most is that of set.match.missing-set for an arbitrary set. There is no table and no list any more, only an element and its own subset. The picture is the table with its diagonal marked, and beside it another choice of one place in each row that uses no column twice. The transcendental numbers show what counting can prove. Only a few lines are needed. Do not say that most real numbers have no description. Correct is that for each fixed way to read texts as numbers some number has no text. Do not say either that the argument names no transcendental number: applied to a definite list of the algebraic numbers, the diagonal gives a definite one. Close with x.set.match.row-game, whose part (b) shows how much it matters who sees what when.
3. **How are two injections turned into a bijection?** **Exists:** `dev.set.match.two-parts.disc-and-square`. 2 atoms.
   - *Answer:* By cutting. Each of the two sets is divided into two parts, so that one map matches the first parts and the other map, read backwards, matches the second ones. So the bijection is as good on each part as the given maps are. It need not respect an order or a sum, because these join elements of different parts.
   - *Opening:* Sometimes one set fits into a second one, and the second fits into the first. Must the two then match? Try it with figures. A disc fits into a square, and a smaller square fits into the disc. Can one cut the disc and the square into two parts each, so that each part of the disc is a copy of one part of the square, perhaps on another scale? The parts may be as ragged as you like. But only two each, although one figure has corners and the other has none.
   - *Afterwards the reader can* show that two sets have the same size without writing down a matching
   - *Afterwards the reader can* find the two parts for two given maps
   - *Afterwards the reader can* say why the theorem fails for ordered sets and for groups
   - *Needs* [What fits into a list?](#sizes): What it means that sets have the same size.
   - *Needs* [What does a map do to the subsets of a set?](#maps): Images of unions of sets.
   - *Helped by* [When can a map be undone as well as possible?](algebra.md#two-orders): Maps that respect the order between subsets. In the margin one can see the cut as a set that such a map leaves fixed.
   - *Leads to* [Has a square more points than its side?](#sizes): The theorem makes such comparisons easy. Now one can compare the line with the plane.
   - *Leads to* [How can a ball be cut into two balls?](groups.md#amenable): If the two given maps move finitely many pieces by motions, so does the bijection. This is Banach's form of the theorem, and with it one passes from one ball to every bounded body with an interior point.
   - *Leads to* [What may be counted as nothing?](categories.md#factorise): The two groups of the counterexample have chains of subgroups of every length. In an abelian category, objects of finite length that embed into each other in both directions are isomorphic, because a length can be counted.
   - *For the writer:* Let the reader make the bijection. Try to use $g$ backwards wherever possible and $f$ elsewhere. No element of $Y$ is missed, but $x$ and $g(f(x))$ clash if $x$ is not a value of $g$. With $f(n)=g(n)=n+1$ on the natural numbers $0$ and $2$ both go to $1$. So $2$ must use $f$, then $4$, and so on, and after these repairs nothing is wrong. This is the proof of set.match.two-parts. Then the disc. The proof of set.size.schroeder-bernstein by lines of ancestors is the same cut, except that the lines which never end go to the other map. On them both maps work. The centre of the disc is such a line, and it makes a good pause. This proof gets one picture, three kinds of chains. For the opening draw the disc and the square with ever smaller copies inside, in two colours. One colour does not move, the other is shrunk once. Say that shrinking is allowed here. Without it the question is another one and much harder, even for equal areas. The refuted claim comes at the end. The maps between $(0,1)$ and $[0,1]$ respect the order on each part, and an inequality between elements of different parts is not under control. Of the groups in the witness say only one sentence with a link. Close with x.set.match.two-bodies, and say there that a similarity takes lines to lines.
4. **Has a square more points than its side?** **Exists:** `dev.set.size.continuum.weaving-two-decimals`. 3 atoms.
   - *Answer:* No. Space has no more points either, and there are no more sequences of real numbers and no more continuous functions than real numbers. Each of these things is known from countably many yes-or-no answers, so it can be coded by a set of natural numbers. Such sets are as many as the real numbers. All functions from the line to itself are more.
   - *Opening:* A point of a square needs two numbers, a point of its side needs one. So the square seems to have far more points. Now weave two decimals into one. From $\frac13=0.3333\ldots$ and $\frac17=0.1428\ldots$ make $0.31343238\ldots$ Can both numbers be read off again? Cantor wrote to Dedekind in 1877 about a result of this kind "I see it, but I do not believe it".
   - *Afterwards the reader can* decide for sets made of numbers, sequences and functions whether they have the size of the line
   - *Afterwards the reader can* find where a given way of coding is not injective or not onto, and repair it with two injective maps
   - *Afterwards the reader can* explain why a square is not a line although it has as many points
   - *Needs* [How are two injections turned into a bijection?](#sizes): Two injective maps are enough.
   - *Needs* [What is always larger?](#sizes): There are more subsets than elements.
   - *Needs* [What must one remember about the real numbers?](#numbers): Two decimals for one number, and fractions between any two real numbers.
   - *Needs* [What can be said with distances alone?](analysis.md#nearness): What it means that a function is continuous.
   - *Needs* [Why is no value skipped?](analysis.md#continuity): A continuous function on an interval takes every value between two of its values.
   - *Leads to* [How many infinite sets of natural numbers can have almost nothing in common?](#sizes): Sets of natural numbers are as many as real numbers. How far can so many of them keep out of each other's way?
   - *Leads to* [Why is a cube not a square?](topology.md#dimension-top): Nearness tells the line from the plane, as this page shows for injective maps to the line. For cubes of other dimensions the same is true and takes a new tool.
   - *Leads to* [Do they have the size one hopes for?](#real-sets): Is there a set of real numbers that is larger than every list and smaller than the line? The sets that one can describe by open sets and countable operations are never of this kind.
   - *For the writer:* Weaving looks like a matching and is none. First, $\frac12$ has two decimals, so forbid those that end in nines. Then $\frac1{11}=0.0909\ldots$ comes from no pair, since the second member would be $0.999\ldots$ One can go on patching. The page before makes this needless, since weaving is injective and so is $x\mapsto(x,0)$. Do it for numbers $x$ with $0\le x<1$. Two injective maps put the ends back. The proof that teaches most is the third step of set.size.continuum.proof. The continuous functions look far too many, and one fact on nearness makes them few. If the word continuous is dropped, they are too many at once. ana.cont.changing-places gives the other half of the answer, that no continuous function from a square to the line is injective. Show parts (a) to (c), and leave the tripod for a drill. top.compact.peano-curve is only quoted: a continuous curve can pass through every point of a square, and it must then meet some points more than once. The picture is a square and a segment, with four small squares sent to scattered pieces of the segment. Close with x.set.match.how-many.
5. **How many infinite sets of natural numbers can have almost nothing in common?** *(tangent)* **Exists:** `dev.set.size.almost-disjoint.room-for-one-more-club`. 1 atoms.
   - *Answer:* If no two of them may have a common member, only as many as fit into a list. If any two may have finitely many common members, there can be as many as real numbers. If of any two one must contain the other, there can again be as many as real numbers.
   - *Opening:* People found clubs. Each club has infinitely many of the numbers $0,1,2,\ldots$ as members, and any two clubs have only finitely many members in common. If the first two clubs are the even and the odd numbers, no third club is possible. Now suppose that infinitely many clubs have been founded, one after the other, and that somebody has printed the list. Can it be that again no further club is possible?
   - *Afterwards the reader can* carry a question on sets of natural numbers to another countable set with a better shape
   - *Afterwards the reader can* find the word that fails in a proof that some family of sets is countable
   - *Afterwards the reader can* construct a new club from any list of infinitely many
   - *Needs* [What fits into a list?](#sizes): Fractions and finite words are as good as natural numbers.
   - *Needs* [Has a square more points than its side?](#sizes): The set of all subsets of a countable set has the size of the line.
   - *Helped by* [In how many forms does choice appear?](#choice): Zorn's lemma, for the last part of the closing problem.
   - *Leads to* [What does Martin's axiom decide?](#forcing): Such a family is used there to code many sets by single sets of natural numbers.
   - *Leads to* [What is the Cantor space?](topology.md#recognise): The endless branches of the tree of words are the points of a space. There it is known by its shape.
   - *For the writer:* The wrong turn is the proof that a chain of sets is countable, because each larger set contains a new number. It breaks where each set is given a number that is new in the next one, since there need be no next one. The sets of fractions below $x$, one for each real number $x$, form a chain in which no set has a next one. Where each set but the last has a next one, the proof is right. The proof that teaches most is that by branches. The tree of the first page returns, now with its endless branches, and two branches that have parted never meet again. Everything is given by a rule. The proof by approximation chooses a sequence for each number, which a rule could do. The picture is the tree with two branches in colour. Close with x.set.match.one-more-club. Its first part surprises, since even numbers and odd numbers leave no room for a third club. For its last part the reader is told that a maximal family exists by Zorn's lemma, which *In how many forms does choice appear?* explains.
6. **When do endless sequences make a set larger?** **Exists:** `dev.set.size.konig-sum.tower-of-sets`. 1 atoms.
   - *Answer:* For the natural numbers they do, for the real numbers they do not, and beyond every size there are sets of both kinds. One reason is König's inequality. If each of many sets is smaller than its partner, then all these sets together are smaller than the product of the partners. So a set that is made of countably many smaller ones has more sequences than elements.
   - *Opening:* There are more sequences of natural numbers than natural numbers. But there are only as many sequences of real numbers as real numbers. Which of the two is the rule? One guesses that the natural numbers are the exception, since they are the smallest infinite set, and that a set as large as the line has room enough for its own sequences. Is that so?
   - *Afterwards the reader can* prove that some set is not a union of countably many smaller ones
   - *Afterwards the reader can* find a set, larger than a given one, that has more sequences than elements, and another one that has not
   - *Afterwards the reader can* recognise the diagonal argument when a place belongs to a whole set of rows
   - *Needs* [What fits into a list?](#sizes): The pairs of natural numbers form a list, for the closing problem.
   - *Needs* [What is always larger?](#sizes): The diagonal, which returns with one place for each set.
   - *Needs* [How are two injections turned into a bijection?](#sizes): Two injective maps are enough.
   - *Needs* [Has a square more points than its side?](#sizes): The sequences of real numbers are as many as the real numbers.
   - *Needs* [What does a choice function give?](#maps): A choice from every set of a family, and a surjective map can be undone beforehand.
   - *Leads to* [Is there a line that is too long for every list, or for any given set?](#ordinals): Is there a next larger size after a given one? The lines that are too long for a set give an answer.
   - *Leads to* [Are two copies of an infinite set more than one?](#sizes): Sequences can enlarge a set. Can pairs?
   - *For the writer:* The wrong turn is the guess in the opening. The tower of set.match.eg-tower refutes it. Begun with the natural numbers it is larger than the line, and begun with any other set it is larger than that set. Show König's proof first with two or three sets drawn as columns, the part of each column that is reached shaded, and one point marked in each column that is not reached. With one-element sets $\{0\}$ as the parts and $\{0,1\}$ as the partners the sum is a copy of the index set, the product is the set of its subsets, and the proof is the diagonal of the second page. Two small steps must be said aloud. A surjective map from $X_i$ to $Y_i$ would give an injective map back, by a choice, and then the two would have the same size by the page on two injections. The line is not a union of countably many smaller sets. It does not say whether there is a size between the natural numbers and the line. Do not claim the converse. Close with x.set.match.calm.
7. **Are two copies of an infinite set more than one?** **Exists:** `dev.set.size.square.blind-to-the-plane`. 3 atoms.
   - *Answer:* No, if one may choose. An infinite set is not enlarged by one more element, by a second copy, by pairs or by finite subsets. For a set that one can code by numbers this is a trick with digits. For an arbitrary set one matches a part with its own pairs and lets the part grow until it cannot grow any more.
   - *Opening:* Somebody knows the points of the plane only by their sums. They may ask what $p+q$ is, as often as they like, but they do not see the plane. Can they find out that it is not the line?
   - *Afterwards the reader can* compare unions, products and sets of finite words made from infinite sets
   - *Afterwards the reader can* prove that something exists by letting a partial solution grow as far as possible
   - *Afterwards the reader can* say which further structure tells the plane from the line, although sums do not
   - *Needs* [How are two injections turned into a bijection?](#sizes): Two injective maps are enough.
   - *Needs* [What is always larger?](#sizes): The real numbers do not fit into a list, so a basis of the line over the fractions is infinite.
   - *Needs* [In how many forms does choice appear?](#choice): Zorn's lemma, and that of two sets one always fits into the other.
   - *Needs* [Why is there always a basis?](linear.md#basis): Every vector space has a basis, also the line as a space over the rational numbers.
   - *Needs* [What may a linear map do on a basis?](linear.md#basis): A linear map is given by its values on a basis.
   - *Needs* [What does a set of elements generate?](groups.md#subgroups): What it means that elements generate a group, for the last problem.
   - *Helped by* [What does equal dimension buy?](linear.md#dimension): Spaces over one field with bases of the same size are isomorphic.
   - *Leads to* [What do all algebraically closed fields have in common?](fields.md#transcendence): One uncountable size and the characteristic together determine an algebraically closed field. The proof counts a basis, as here, but one for polynomial relations.
   - *Leads to* [In how many forms does choice appear?](#choice): Seen from here, that page gains one more form of the axiom of choice, that every infinite set matches its own pairs. This is a theorem of Tarski, quoted without proof.
   - *For the writer:* The way from the opening to the theorem has to be drawn. Allow only multiples by rational numbers. Then line and plane are vector spaces, the line has a basis $B$, and the plane has two copies of $B$ as a basis. About $B$ one knows only that it is infinite. So the question of the title has to be answered for a set that nobody can see. The wrong turn is to weave as with decimals, or to walk through the table of pairs by diagonals. The elements of $B$ are real numbers and have digits, but the number woven from two of them need not lie in $B$. And a walk through a table is a list, while $B$ need not fit into one. The new idea is to match a part and to continue as long as possible. In set.size.square.proof one may replace a map by its set of pairs, so that Zorn's lemma is needed only for sets under inclusion. Pause at the question if the maximal part is the whole set. It need not be, but it has the same size. The picture is a square with an L-shaped border that is filled by three pieces. At the end say that no bijection between line and plane that respects sums is continuous. From the plane to the line no injective map at all is, by ana.cont.changing-places, because two points of the plane can change places without meeting, and two points of the line cannot. From the line to the plane a continuous map that respects sums is $t\mapsto tv$, and its image is at most a line. Without the axiom of choice one can prove neither the statements for all infinite sets nor that line and plane match with their sums, and the page says where it is used. Say in step 4 of set.size.square.proof that one fixed bijection serves for all powers, since the atom leaves this out. Close with x.set.match.generators.

<a id="choice"></a>

### What does it cost to choose?

Nothing, if a rule does it. A rule may use everything that is there, but no names that were not given. For an endless walk without a rule for the next step one pays with an axiom, and for choosing from any family of sets with a stronger one. That every set can be well-ordered, Zorn's lemma, that of two sets one fits into the other, and that every connected graph has a spanning tree all have this higher price. What one buys are objects that exist and that nobody can show, such as sets of numbers without a length.

*What belongs here.* A reading belongs if its subject is what a choice needs or what it gives. What a choice function is comes before, in *Sets and maps*. The names of the steps of a long climb are the ordinals, which have their own inquiry. What the axiom costs in topology is told where compact spaces are.

1. **If one can choose from every pair, can one choose from every set of three or four?** **Exists:** `dev.set.choice.fair-rule.rock-paper-scissors`. 2 atoms.
   - *Answer:* From every four, yes. Six pairs cannot share their votes equally among four things, and so the votes make a difference. For three things the votes can form a circle, and then no rule that is fair to all can name one of them. Such a rule exists for one, two or four things and for no other finite number.
   - *Opening:* Two people decide by a coin, once and for all, for every two things in the world, which one of them is to be taken. Now I must take one thing out of every set of four things, without tossing again and without using names. You must do the same with every set of three. Whose task is harder?
   - *Afterwards the reader can* decide whether a proposed rule uses names that were not given
   - *Afterwards the reader can* show with a symmetry that no fair rule exists
   - *Afterwards the reader can* pass from choices for sets of one size to choices for sets of another size
   - *Needs* [What does a choice function give?](#maps): Choice functions, pairs of shoes and pairs of socks, and that finitely many choices need no axiom.
   - *Helped by* [What can a language say about the elements of a structure?](#sentences): What a symmetry moves cannot be described. There this is said for sentences, here for rules.
   - *Helped by* [How does turning a word round prove Cauchy's theorem?](groups.md#fixed-points): Symmetries whose order is a prime number, as in the closing problem.
   - *Leads to* [If one can always take one more step, can one walk for ever?](#choice): Here all choices are made at once. What if each depends on the one before?
   - *Leads to* [When are cases equally likely?](probability.md#chance-means): Symmetry decides there which chances are equal. Here it decides what cannot be named.
   - *For the writer:* The wrong turn is a knockout. On rock, paper and scissors its winner depends on who plays first, and for infinitely many sets the order of play would again have to be chosen. The proof that teaches most is the count of six votes for four things. For three things draw the circle and turn it. The picture shows both, with the votes written at the points. Say clearly that the theorem on fair rules is not a proof that choices from triples cannot be had from choices from pairs. That is proved in *How can one show that a choice cannot be made?* Close with x.set.choice.six.
2. **If one can always take one more step, can one walk for ever?** 2 atoms.
   - *For the writer:* The wrong turn is a knockout. On rock, paper and scissors its winner depends on who plays first, and for infinitely many sets the order of play would again have to be chosen. The proof that teaches most is the count of six votes for four things. For three things draw the circle and turn it. The picture shows both, with the votes written at the points. Say clearly that the theorem on fair rules is not a proof that choices from triples cannot be had from choices from pairs. That is a quoted theorem. Close with x.set.choice.six.
2. **If one can always take one more step, can one walk for ever?** **Exists:** `dev.set.choice.dependent.town-without-dead-ends`. 2 atoms.
   - *Answer:* Induction gives walks of every length, and nothing more. That there is one endless walk is an axiom, called dependent choice. It follows from the axiom of choice. If a rule names the next step, no axiom is needed. For endless lists of choices that do not depend on each other a still weaker axiom is enough.
   - *Opening:* A town with infinitely many squares and one-way streets. From every square at least one street leads on. You can walk for ever, of course. Now write the walk down as a map that gives a square for each of the numbers $0,1,2,\ldots$
   - *Afterwards the reader can* say whether an argument needs a rule, countable choice or dependent choice
   - *Afterwards the reader can* replace choices that depend on each other by independent ones
   - *Afterwards the reader can* find a rule for choosing from closed or from open sets of real numbers
   - *Needs* [What does a choice function give?](#maps): The axiom of choice, and that finitely many choices need no axiom.
   - *Needs* [What are the natural numbers, if all we know is what comes next?](#numbers): A rule for the next step defines a sequence.
   - *Needs* [What fits into a list?](#sizes): The rational numbers can be listed.
   - *Needs* [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness): Closed sets of real numbers, for the closing problem.
   - *Needs* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): A bounded set of real numbers that is not empty has a greatest lower bound, for the same problem.
   - *Leads to* [How does one go on after infinitely many steps?](#choice): An endless walk has infinitely many steps. What comes after all of them?
   - *Leads to* [What can a proof by induction use?](#numbers): No descending sequence of natural numbers is endless. That for all partial orders this is the same as a minimal element in every non-empty part needs dependent choice.
   - *For the writer:* The wrong turn is to let the length of the walk go to infinity. Show the point with one branch of each finite length. Walks of every length begin there, and none is endless. This town has dead ends, so it only shows that the argument fails. Without dead ends no such example can be shown, since that there is an endless walk is just what the axiom says. The proof that teaches most is that of set.choice.list-inside. Usually one takes one element after another out of an infinite set. If one chooses whole lists instead, all choices are independent, and countable choice is enough. The picture is the tree of branches beside a street plan. That neither axiom gives the next stronger one is quoted. Close with x.set.choice.streets.
3. **How does one go on after infinitely many steps?** **Exists:** `dev.set.choice.climb.four-numbers-at-most`. 4 atoms.
   - *Answer:* With a rule that looks at the set of everything collected so far, and not at the last step. Two people who follow the same rule never part. So everything that can be reached forms one well-ordered set, and the climb ends only where the rule names something that is there already. If the rule comes from a choice function and always names something new, nothing is left over at the end.
   - *Opening:* Write one of the numbers $1,2,3$ beside each of the eight subsets of $\{1,2,3\}$. I find two sets, one inside the other, with the same number, and this number lies in the larger set and not in the smaller one. I look at four of your numbers at most. If I had to name the sets beforehand, I should need all eight.
   - *Afterwards the reader can* follow a rule past a limit, and say where the climb ends
   - *Afterwards the reader can* find two sets with the same name, for a given way of naming subsets by elements
   - *Afterwards the reader can* prove that a set can be well-ordered from a choice function on its subsets
   - *Needs* [If one can always take one more step, can one walk for ever?](#choice): A rule for the next step makes choices unnecessary.
   - *Needs* [What does a choice function give?](#maps): A choice function on the non-empty subsets of a set.
   - *Needs* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): Least upper bounds, for the closing problem.
   - *Needs* [What can a proof by induction use?](#numbers): Every non-empty set of natural numbers has a least element, and what a proof can do with this.
   - *Helped by* [What is always larger?](#sizes): That no set matches its set of subsets, by a diagonal.
   - *Leads to* [In how many forms does choice appear?](#choice): Here the rule takes anything that is left. What if it may take only something larger?
   - *Leads to* [What comes after infinitely many steps?](#ordinals): The stages of all climbs have common names.
   - *Leads to* [What is always larger?](#sizes): The same theorem of Cantor by a diagonal. The climb needs more steps and points to two sets.
   - *For the writer:* Play the opening. If $\varnothing$ has the number $2$, ask for $\{2\}$, and so on, always adding the number that was named. After at most four answers a number comes that is there already, and the set before it was added is the smaller of the two. Then ask the same for sets of real numbers. The wrong turn is that one is finished after the steps $0,1,2,\ldots$ In set.choice.eg-past-the-end the rule goes on calmly with the odd numbers. So "the element after" has to be replaced by "the element after a set". The proof that teaches most is the first step of set.choice.climb.proof, which shows that two climbs with one rule agree until one of them ends. Before the union of all climbs ask whether longer and longer well-ordered sets always have a well-ordered union. The witness of the refuted claim says no, since new elements may come in below. Take only the witness, because the claim itself speaks of another proof. Say in one line what a total order is and what the union of many sets is. At the end the rule comes from a choice function, and the whole set gets well-ordered in three lines. The picture shows two climbs as rows of points, equal up to a cut. Close with x.set.choice.small-steps.
4. **In how many forms does choice appear?** **Exists:** `dev.set.choice.one-function.two-heaps`. 4 atoms.
   - *Answer:* In very many. That every set can be well-ordered, that an order in which every chain is bounded has a maximal element, and that of two sets one always fits into the other are three theorems that sound different. Each follows from the axiom of choice, and the axiom follows from each. The first two come from the same climb, once with a rule that takes anything that is left and once with a rule that goes upwards.
   - *Opening:* Two heaps of stones. Take one stone from each, again and again, until a heap is empty. So of two heaps one always fits into the other. Is this true for any two sets?
   - *Afterwards the reader can* use Zorn's lemma in its three steps, that the order is not empty, that chains are bounded, and what a maximal element gives
   - *Afterwards the reader can* say which form of the axiom suits an argument
   - *Afterwards the reader can* prove the axiom of choice from another statement about all sets
   - *Needs* [How does one go on after infinitely many steps?](#choice): The climb and where it ends.
   - *Needs* [What fits into a list?](#sizes): Sets are compared by injective maps.
   - *Needs* [What is always larger?](#sizes): The real numbers do not fit into a list, for the refuted claim.
   - *Needs* [When does every set have a best bound?](algebra.md#two-orders): Partial orders and upper bounds.
   - *Leads to* [Is there a line that is too long for every list, or for any given set?](#ordinals): For every set there is a well-ordered set that does not fit into it. The step from comparing sets to well-orderings quotes this, and there it is proved.
   - *Leads to* [Can every set be made into a group?](groups.md#group-laws): One more form, that every non-empty set can be made into a group.
   - *Leads to* [Why is there always a basis?](linear.md#basis): Zorn's lemma is used there for families of vectors. Here it gets its proof.
   - *Leads to* [What does choice make that nobody can show?](#choice): The orders and maximal elements exist. Can anybody show one?
   - *For the writer:* The heaps lead to matchings of parts of the two sets, each larger than the one before. What is needed is a matching that cannot be continued, and this is what Zorn's lemma gives. The first attempt to prove it climbs $x_0<x_1<x_2<\cdots$, takes an upper bound and calls it maximal. In the interval from $0$ to $1$ the numbers $\frac12-\frac1{n+3}$ have the bound $\frac12$, and it is not maximal. One has to go on, and the page before says how. The proof that teaches most is that of set.choice.one-function. Recall the climb in two lines and do not prove it again. The climb can end only at a chain that has nothing above it. The refuted claim shows that bounds for sequences are not enough, since the climb may be longer than every sequence. Then the circle, from the axiom to Zorn's lemma, from there to the comparison of two sets, then to well-orderings and back by taking least elements. The picture is this circle, with one word at each arrow, and one of them is marked as quoted. The circle in the atom on the equivalents is another one. Close with x.grp.order.zorn-equivalents.14.
5. **Which theorems of other fields are choice in disguise?** *(bridge)* **Exists:** `dev.set.choice.spanning-tree.railway`. 3 atoms.
   - *Answer:* That every connected graph has a spanning tree gives back the whole axiom of choice, and so does the theorem that every product of compact spaces is compact. Baire's theorem on complete spaces gives back exactly dependent choice. To see it one builds an object of which every solution contains the choices.
   - *Opening:* A railway joins many towns with the capital. Each town has several stations, and every station has a line to its town and a line to the capital. Keep some of the lines, so that no round trip is left and every place can still be reached. Look at what is left, and each town has chosen a station.
   - *Afterwards the reader can* prove the axiom of choice from a theorem that says that something exists
   - *Afterwards the reader can* keep apart that a theorem was proved with choice and that it needs choice
   - *Afterwards the reader can* find the choice in a proof that treats infinitely many separate parts at once
   - *Needs* [In how many forms does choice appear?](#choice): Zorn's lemma.
   - *Needs* [If one can always take one more step, can one walk for ever?](#choice): Dependent choice.
   - *Needs* [If one can choose from every pair, can one choose from every set of three or four?](#choice): Choices from pairs give choices from sets of four, for the closing problem.
   - *Needs* [How few lines hold everything together?](combinatorics.md#graph-means): Spanning trees of finite graphs.
   - *Needs* [How few colours keep neighbours apart?](combinatorics.md#graph-means): Which graphs can be coloured with two colours, for the closing problem.
   - *Needs* [Can countably many thin sets fill the plane?](topology.md#baire): Baire's theorem. It is proved here once more in a few lines.
   - *Helped by* [What does it cost that every product of compact spaces is compact?](topology.md#compact): The same for compact spaces, told in full.
   - *Leads to* [What does it cost that every product of compact spaces is compact?](topology.md#compact): There one point is added to every set, and compactness carries the choices from finitely many places to all.
   - *Leads to* [Can one find a thing by showing that most things are like it?](topology.md#baire): Baire's theorem proves that things exist. For all complete spaces together its price is dependent choice. Where a countable set is dense, as in the space of continuous functions on an interval, a rule finds the balls and nothing has to be paid.
   - *Leads to* [What do two notions of independence share?](combinatorics.md#matroids): Among finitely many edges the sets without a cycle, and among finitely many vectors the independent sets, obey the same rules. A spanning tree and a basis are sets of this kind that cannot be enlarged.
   - *For the writer:* The wrong turn is to conclude from a proof that uses Zorn's lemma that the theorem needs it. A maximal subgroup of a finitely generated group is usually found with Zorn's lemma, and no choice is needed there (grp.order.finitely-generated-maximal-subgroup-in-zf). One way to see that a theorem needs choice is to prove the axiom, or a weaker one, from it. The other way, a model of set theory in which the theorem fails, is told in *How can one show that a choice cannot be made?* The proof that teaches most is the railway, Step 1 of set.choice.spanning-tree.proof. Then Baire's theorem in the space of all sequences of squares of a town. A sequence that lies in all the dense open sets need not be a walk, but it contains one. The picture is the railway with three towns, before and after. For compact spaces say one sentence and link. Close with x.set.choice.two-colours, which returns to the pairs of the first page.
6. **What does choice make that nobody can show?** 2 atoms.
   - *For the writer:* The wrong turn is to conclude from a proof that uses Zorn's lemma that the theorem needs it. A maximal subgroup of a finitely generated group is usually found with Zorn's lemma, and no choice is needed there (grp.order.finitely-generated-maximal-subgroup-in-zf). One way to see that a theorem needs choice is to prove the axiom, or a weaker one, from it. The other way, a model of set theory in which the theorem fails, is only quoted here. The proof that teaches most is the railway, Step 1 of set.choice.spanning-tree.proof. Then Baire's theorem in the space of all sequences of squares of a town. A sequence that lies in all the dense open sets need not be a walk, but it contains one. The picture is the railway with three towns, before and after. For compact spaces say one sentence and link. Close with x.set.choice.two-colours, which returns to the pairs of the first page.
6. **What does choice make that nobody can show?** **Exists:** `dev.set.choice.socks-of-numbers.which-is-the-left-sock`. 2 atoms.
   - *Answer:* For instance sets of numbers that have no length. One gets such a set by taking one number from each class of numbers with rational differences. It is enough to choose from certain pairs, the class of $x$ and the class of $-x$ for each irrational $x$. Whoever takes one class from each of these pairs has made a set without a length.
   - *Opening:* Add all rational numbers to $\sqrt2$, and add them to $-\sqrt2$. This gives two sets, and each is the mirror image of the other. Both come into every interval. Do the same with every irrational number in place of $\sqrt2$. Which of the two sets is the left sock?
   - *Afterwards the reader can* prove from its symmetries that a set has no length
   - *Afterwards the reader can* decide whether a proposed rule for such pairs is one
   - *Afterwards the reader can* keep apart that no rule is known, that no rule gives a set with a length, and that a statement cannot be proved without an axiom
   - *Needs* [If one can choose from every pair, can one choose from every set of three or four?](#choice): Choosing from pairs, and what a fair rule may use.
   - *Needs* [What does a map forget?](#maps): Classes and sets of representatives.
   - *Needs* [What is length for a complicated set?](analysis.md#measure): Borel sets and their lengths.
   - *Needs* [Which sets have no length?](analysis.md#measure): That a set of positive length almost fills some interval.
   - *Needs* [What fits into a list?](#sizes): The rational numbers can be listed.
   - *Needs* [How can something happen that has the chance zero?](probability.md#chance-means): The chances for an endless row of coins, for the closing problem.
   - *Leads to* [How can a ball be cut into two balls?](groups.md#amenable): Representatives of the orbits of a group of rotations cut a ball into finitely many pieces that form two balls.
   - *For the writer:* For the pair of $\sqrt2$ alone there is an answer, the class that contains $\sqrt2$. The question is for a rule for all pairs. The wrong turn is to take the class of the positive one of $x$ and $-x$. Each class contains positive and negative numbers. With $\mathbb Z$ in place of $\mathbb Q$ there is a rule. Each class has one number from $0$ to $1$ without $1$, and of the two classes take the one whose number is smaller than $\frac12$. The example shows why this does not carry over, since every interval meets each class of $\mathbb Q$ again and again. Then Vitali's set, in short if the reader has met it where lengths are defined. The proof that teaches most is that with the socks. A set and its mirror image cannot both have more than half of an interval. The picture shows an interval with the set dark in it, and its mirror image pushed over it. That the usual axioms with dependent choice do not give a set without a length is a quoted theorem of Solovay, and he assumes that a stronger list of axioms is consistent. Close with x.set.choice.infinite-switch.
7. **Can the past tell what happens now, if there is no law at all?** *(tangent)* **Exists:** `dev.set.choice.prediction.lamp-without-a-law`. 3 atoms.
   - *Answer:* Almost always, in a strange sense. With a well-ordering of all possible histories somebody who knows the past can name the present and is wrong at only countably many real moments, whatever the history is. The moments of error form a well-ordered set, and no method can promise more if there are at least two colours. But nobody can carry out this one.
   - *Opening:* At each point of time, on the whole line of real numbers, a lamp has a colour. There is no rule, and the colours may jump as they like. You have seen all of the past and must name the colour now, by a method fixed before. At how many points of time can you be right?
   - *Afterwards the reader can* use a well-ordering to replace many choices by the first element of a set
   - *Afterwards the reader can* prove that a set of moments is well-ordered by mapping it upwards into a well-ordered set
   - *Afterwards the reader can* keep apart what holds for each history at almost all moments and what holds at each moment for almost all histories
   - *Needs* [How does one go on after infinitely many steps?](#choice): Every set can be well-ordered, and what this means.
   - *Needs* [What fits into a list?](#sizes): A set is countable if its elements get different rational numbers.
   - *Helped by* [What does a choice function give?](#maps): The hats in a line, where each sees all who stand ahead. The closing problem gives a second proof of this.
   - *Leads to* [Is there a line that is too long for every list, or for any given set?](#ordinals): The well-ordered sets of real numbers are countable. Is there any well-ordered set that is not?
   - *Leads to* [How can something happen that has the chance zero?](probability.md#chance-means): With fair coins as colours a single guess, if it has a chance at all, is right with chance one half, and yet the errors are few. This is no contradiction, but some set of cases has no chance at all.
   - *For the writer:* The wrong turn is to look for a law or for some continuity. Nothing of this kind is given. Then test the question with the moments $0,1,2,\ldots$, where every method can be made wrong at every moment. On the line things are different, because the errors are well-ordered. After each error, except a last one, comes an interval without any. The proof that teaches most is that of set.choice.prediction. Believe the first history that fits, and each error forces a history that comes later in the list. The picture has three histories above one another, each following the true one a little longer. Say who proved it, Hardin and Taylor in 2008. Close with x.set.choice.forecast, whose last part lets the forecaster look ahead.
8. **How can one show that a choice cannot be made?** **Exists:** `dev.set.choice.symmetry.finitely-many-names`. 6 atoms.
   - *Answer:* One does not look at the ways to choose. One finds something that every description leaves alone and that a choice would not leave alone. A set that can be described with finitely many names is not changed when two socks without a name are exchanged. The sets of this kind form a world in which all the other axioms hold and no function takes one sock from every pair.
   - *Opening:* There is an endless row of pairs of socks. Describe a set of socks on the telephone, with names for finitely many of them. While you speak, somebody exchanges the two socks of a pair without a name, and neither of you notices it. Which sets can be described?
   - *Afterwards the reader can* find a symmetry that moves a set, and leaves alone everything that has a name
   - *Afterwards the reader can* say why a proof is impossible if the axioms hold in a world and the claim does not
   - *Afterwards the reader can* decide by divisibility from which families of finite sets one can choose
   - *Needs* [If one can choose from every pair, can one choose from every set of three or four?](#choice): Choices from pairs give choices from sets of four, and what a fair rule may use.
   - *Needs* [In how many forms does choice appear?](#choice): What the axiom of choice says, and bases of vector spaces.
   - *Needs* [What does a choice function give?](#maps): The hats in a line, and classes of sequences that differ at finitely many places.
   - *Leads to* [How does a condition decide a formula?](#forcing): How new sequences are added to a universe, and why a finite piece of them already decides what is true there.
   - *For the writer:* The wrong turn is to ask only that the set itself is symmetric. The set of all ways to choose is symmetric, and its elements are not. Then sets of three among the pairs, where somebody is always left alone. Say clearly that the theorem on fair rules is not such a proof, and that this one is. At the end keep apart a world and a proof: without a contradiction in the other axioms there is none after the claim is denied. Close with x.set.choice.additive-overlook.

<a id="order-laws"></a>

### What can be said when things are only compared?

Often a whole number, and often that something must happen. If everything that is ready can be done at once, the longest chain says how many rounds a finite work needs. Every order is what some rankings agree on, and the least number of rankings is its dimension. In some orders one cannot go on for ever naming things that are neither equal to nor above anything named before. And a rule that respects a complete order leaves something as it is.

*What belongs here.* A reading belongs if "below" does the work in it, even where hours or places are given besides. Best bounds and closures come before, in *Two orders that answer each other*, and are used here. How many chains cover an order is told in *Orders first*. Orders of words and trees come with the strength of theories.

1. **How many rounds does it take if some things must wait for others?** 3 atoms.
   - *Answer:* As many as the longest chain has members, if everything that is ready can be done at once. Give each thing the number of members of the longest chain that ends with it. Things with equal numbers never wait for each other. Fewer rounds are impossible, since the members of a chain need different ones.
   - *Opening:* Divide the numbers from 1 to 100 into groups so that in no group one number divides another. How many groups do you need? Think of the groups as rounds, in which a number has to wait for its divisors.
   - *Afterwards the reader can* find the least number of rounds for a finite order, and prove that fewer are not enough
   - *Afterwards the reader can* draw a finite order with as few lines as possible
   - *Afterwards the reader can* say which jobs must not be late
   - *Needs* [What does one have to name before one can speak of a part?](algebra.md#structures): What a partial order is.
   - *Needs* [What can a proof by induction use?](#numbers): Every non-empty set of natural numbers has a least member.
   - *Leads to* [Can one more worker make the work last longer?](#order-laws): What if only three things can be done at once?
   - *Leads to* [How few chains cover an order?](combinatorics.md#orders-first): Exchange the words chain and antichain. The sentence remains true for finite orders, but the proof given here does not carry over.
   - *For the writer:* The wrong turn is to take the largest group first. For the numbers 2, 3, 4, 5, 14, 30 it gives three groups where two are enough. The proof that teaches most is that heights rise along the order. The picture shows the numbers to 100 on seven floors, with the staircase 1, 2, 4, up to 64. Close with x.set.order.no-slack.
2. **Can one more worker make the work last longer?** *(tangent)* 1 atoms.
   - *Answer:* Yes, if everybody takes the next job from a fixed list. But no plan in which nobody waits without need lasts twice as long as the best one.
   - *Opening:* Nine jobs stand on a list, some long and some short, and some must wait for others. Whoever is free takes the first job on the list that may begin. Three workers need twelve hours. A fourth one comes, just as good as the others, and with the same list the work takes fifteen.
   - *Afterwards the reader can* follow a list of jobs and draw the plan
   - *Afterwards the reader can* find the chain that is to blame for the idle hours
   - *Afterwards the reader can* bound the length of a plan from below in two ways
   - *Needs* [How many rounds does it take if some things must wait for others?](#order-laws): The longest chain, and that a finite order has minimal elements.
   - *Leads to* [Why is the largest flow the smallest cut?](combinatorics.md#network): Here two simple bounds hold for every plan, and the best plan need not reach them. There a simple bound is always reached.
   - *For the writer:* Let the reader draw both plans as bars on squared paper, four rows and fifteen columns, before anything is said. The wrong turn is the sentence "more help cannot do harm". The proof that teaches most goes back from the last job and asks whom it waited for. Close with x.set.order.last-job.
3. **Can every order be made from rankings, and how many does it take?** 3 atoms.
   - *Answer:* Every order is exactly what all its rankings agree on. Often a few are enough. For a finite order two are enough exactly if it can be drawn in the plane with "at least as far right and at least as high". The subsets of a set with $n\ge1$ elements need $n$ rankings.
   - *Opening:* Put the numbers 2, 3, 6, 10, 15 as points on a sheet of paper. The point of a multiple must lie at least as far right and at least as high as the point of its divisor, and for two numbers of which none divides the other this must not happen. That can be done. Now add the 5.
   - *Afterwards the reader can* complete an order to a ranking without running into a circle
   - *Afterwards the reader can* draw an order in the plane, or show by three crossed pairs, where there are such, that it cannot be done
   - *Afterwards the reader can* find the dimension of the divisors of a number
   - *Needs* [How many rounds does it take if some things must wait for others?](#order-laws): Partial orders, chains and their pictures.
   - *Needs* [In how many forms does choice appear?](#choice): Zorn's lemma, for infinite sets only.
   - *Needs* [Why can a number not be factored in two ways?](numbers.md#division): The divisors of a number are read from the exponents of its prime factors.
   - *Leads to* [Can votes be added up fairly?](combinatorics.md#together-c): To follow the voters only where all agree always gives an order, but seldom a ranking. What does it cost to demand a ranking?
   - *Leads to* [Must it end if nobody may name anything equal to or above what was named before?](#order-laws): For which infinite orders has every ranking a first element in each part that is not empty?
   - *For the writer:* The wrong turn is to decide freely for each incomparable pair. Then 10 before 3 and 15 before 2 give a circle, and the same circle is the proof that teaches most, since it says why no ranking can turn two of the pairs round. The picture shows the three pairs 2 and 15, 3 and 10, 5 and 6 as crossed threads. Name one open question. Has every finite order that is not a chain two elements such that the one comes before the other in at least a third and at most two thirds of all rankings? Kislitsyn asked this in 1968. Do finite orders completely before the infinite ones, which can be folded away. Say that three crossed pairs are a reason and not the only one. Close with x.set.order.light.
4. **Must it end if nobody may name anything equal to or above what was named before?** 3 atoms.
   - *Answer:* Exactly if there is neither an endless descent nor an infinite set of incomparable things. These are also the orders all of whose rankings are well-orders. Pairs of natural numbers have this property, and so have triples and longer lists. That it ends does not mean that anyone can say when.
   - *Opening:* We take turns in naming whole numbers with no prime factors but 2 and 3, and no number may be a multiple of an earlier one. You begin with 6. Must it end? Can you say beforehand when?
   - *Afterwards the reader can* decide whether the game with a given order must end
   - *Afterwards the reader can* find the finitely many minimal members of a set of pairs of numbers
   - *Afterwards the reader can* tell "it ends" from "I know when"
   - *Needs* [Can every order be made from rankings, and how many does it take?](#order-laws): Every order has a ranking.
   - *Needs* [How does one go on after infinitely many steps?](#choice): What a well-order is.
   - *Needs* [If one can always take one more step, can one walk for ever?](#choice): Endless walks need dependent choice.
   - *Needs* [What can a proof by induction use?](#numbers): No descending sequence of natural numbers is endless.
   - *Leads to* [Can infinitely many equations say more than finitely many?](rings.md#noetherian): There every ideal is generated by finitely many polynomials. For ideals generated by monomials this is Dickson's lemma.
   - *Leads to* [What is division by several polynomials?](rings.md#groebner): The orders of monomials used there are rankings of divisibility, and so they are well-orders.
   - *Leads to* [Which orders have no infinite bad sequence?](#strength): Words and trees in place of pairs of numbers.
   - *Leads to* [When has a game a winner before it begins?](combinatorics.md#games): If two players see everything and one of them must win in the end, one of them can force it. The usual proof counts backwards from a bound for the number of moves. Here there is no bound.
   - *For the writer:* The wrong turn is to look for one number that gets smaller with every move. After the 6 there is no number of moves that remain, since the next player may say $2^{1000}$. A pair of numbers does go down, as with the bag of red and blue sweets in *The numbers*, but with ten prime factors nobody wants to find the right list. The proof that teaches most is that of Dickson's lemma by sequences. One keeps a part of the sequence whose first exponents never fall, and then a part of this part whose second exponents never fall. The picture is the quarter plane, from which each move cuts away all that lies to the right of a point and above it. For practice, the numbers $2^a3^b$ from 100 on that are multiples of no other one are 108, 128, 144, 162, 192, 243. Close with x.set.order.poisoned.
5. **What must a rule leave unchanged if it respects an order?** 2 atoms.
   - *Answer:* At least one thing, if every set of things has a least upper bound. There are a smallest and a largest thing that the rule does not change. The largest one is the least upper bound of everything that the rule raises or keeps. Neither continuity nor a distance is needed.
   - *Opening:* A hundred people. The square is empty. The first person goes there in any case, the second as soon as at least one other is there, the third as soon as there are two, and so on. All hundred come. Now the second one wants to see two others before going. How many come? And who would leave if all hundred were there?
   - *Afterwards the reader can* find the smallest and the largest state at rest for a rule on subsets
   - *Afterwards the reader can* say when repeating a rule is enough, and when it is not
   - *Afterwards the reader can* recognise a definition of the form "the smallest set such that" as a fixed point
   - *Needs* [When does every set have a best bound?](algebra.md#two-orders): Orders in which every set has a least upper bound.
   - *Needs* [When is there a smallest closed set around every set?](algebra.md#two-orders): The smallest closed set around a set.
   - *Helped by* [When does repeating a step lead to a solution?](analysis.md#contraction): Another reason for fixed points, from distances.
   - *Leads to* [How are two injections turned into a bijection?](#sizes): The bijection made from two injections comes from a set that a rule leaves unchanged.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): There a map that shortens all distances by a common factor below 1, in a complete space that is not empty, has just one fixed point. Here there can be many, and no distance is needed.
   - *For the writer:* Say early that the rule makes a set of people out of a set of people, and that these sets are compared by inclusion. Use the theorem on repetition for finite sets of people only, where no word on chains is needed. The wrong turn is to begin with nobody, to repeat, and to take what comes out. For finitely many people this is right. With infinitely many people Zoe, who waits for infinitely many others, never comes in any round. The proof that teaches most has four lines, and at each inequality one should ask which hypothesis it uses. The picture is the unit square with an increasing curve that has jumps. Quote the theorem of Davis from 1955. If every order-preserving map of a lattice to itself has a fixed point, the lattice is complete. Close with x.set.order.two-rules.

<a id="ordinals"></a>

### How does one count beyond the finite?

One names a step by everything that comes before it. Then there is a first step after all finite ones, and one after that, and one never runs out of names. The numbers made in this way can be added and written with digits, but one may no longer change the order of a sum. Some lines are too long for every list. On the shortest of these, whatever loses something at every stop and gains only what fits into a list must be empty again and again. And much that is true for lists goes wrong.

*What belongs here.* A reading belongs if something is counted, built or shown along a well-ordered line that may go on after infinitely many steps. How one well-orders a set with a choice comes before, in *choice*. The size of a set, without any order, belongs to *sizes*. Processes that end although arithmetic cannot prove it come in *strength*, and sets of real numbers that behave well in *real-sets*.

1. **What comes after infinitely many steps?** 3 atoms.
   - *Answer:* The step that has all finite steps before it. An ordinal is the set of all ordinals before it, so 0 is the empty set and ω is {0, 1, 2, …}. Every well-ordered line can be numbered in exactly one way by the ordinals before some ordinal. And a rule that looks at everything before determines one function along the whole line.
   - *Opening:* Take the numbers 0, 1, 1/2, 1/3 and so on. A point is isolated if some interval around it contains no other point of the set. Erase all isolated points at once. Only 0 is left, and in the second round it goes too. If one adds to the set all sums 1/m + 1/n, it takes three rounds. There is a set of which one point is still left after all finite rounds, and it goes in the round after these. How many rounds does this set take?
   - *Afterwards the reader can* decide whether a set of ordinals is an ordinal, and find the least upper bound of a set of ordinals
   - *Afterwards the reader can* define something by recursion, with a rule for the next step and a rule for a limit
   - *Afterwards the reader can* give each position of a game that always ends an ordinal that becomes smaller with every move
   - *Needs* [How does one go on after infinitely many steps?](#choice): Well-ordered sets, and that two people who go on by the same rule never part.
   - *Needs* [What can a proof by induction use?](#numbers): A proof by a least counterexample.
   - *Leads to* [Is one more in front the same as one more at the end?](#ordinals): One more after infinitely many is different from one more in front.
   - *Leads to* [How many rounds does it take until nothing more is erased?](#ordinals): Which sets need how many rounds, and does it ever take too long for a list?
   - *Leads to* [Which types can be given by saying how their elements are made?](#proof-objects): Induction and recursion for other things than numbers.
   - *Leads to* [Which universe holds nothing that it need not hold?](#forcing): The sets of a model are replaced one after another by what lies below them, in the same way as here the members of a line.
   - *For the writer:* The wrong turn is to say "infinitely many rounds" and to add that infinity plus one is infinity. After ω rounds the point is there, and after ω + 1 rounds it is gone. So the two need different names. The proof that teaches most is the last step of logic.sets.ordinals.proof, where each member of a line is replaced by the set of what has been put in place of the members before it. The picture shows the set of the opening in four states, one below the other. At the side the rounds are strokes that crowd together, with one stroke behind them. Say what the next ordinal and a limit are from logic.sets.arithmetic, and leave sums for the next page. In the closing problem x.logic.ordinals.rank write ω + n for the n-th ordinal after ω and ω·2 for the first one after all of these.
2. **Is one more in front the same as one more at the end?** 1 atoms.
   - *Answer:* No. To add means to put one line behind the other. One person in front of an endless queue changes nothing, and one person behind it is a new last one. Two ordinals other than 0 give the same sum in both orders exactly if both are finite multiples of one ordinal.
   - *Opening:* A queue has a first person, a second one, and so on without end. One more person comes. If they are let in at the front, everybody moves by one place, and the queue looks as before. If they go to the end, there is somebody with infinitely many people in front of them. Now take two queues, each with one more person at the end, and put one behind the other. Is this as long as two endless queues and then two more people at the very end?
   - *Afterwards the reader can* compute sums and finite multiples of short ordinals
   - *Afterwards the reader can* find what is left if one ordinal is taken away from the front of another
   - *Afterwards the reader can* decide whether two ordinals give the same sum in both orders
   - *Needs* [What comes after infinitely many steps?](#ordinals): Every well-ordered line has an ordinal as its length.
   - *Leads to* [How does one write a number that is infinite?](#ordinals): Who disappears in a sum depends on the largest power of ω. This gives digits.
   - *Leads to* [Which equations can two words satisfy?](groups.md#free): Two words commute exactly if both are powers of one word. For words without inverses the proof given here works letter by letter.
   - *For the writer:* The wrong turn is to calculate as usual, (ω + 1)·2 = ω·2 + 2. It breaks at the seam, and the result is ω·2 + 1. At the seam the last person of the first queue becomes the first of an endless one, since 1 + ω = ω. Give sum and product first as queues and then by the recursion. Give the powers by the recursion only and show ω² as ω queues, since the next page needs them. The proof that teaches most is the one for logic.ordinals.commuting. It takes the shorter one away from the front again and again, as in Euclid's algorithm, and it ends because nobody can go down for ever among ordinals. The picture shows queues as rows of strokes that crowd together, with one more stroke once on the left and once on the right. Close with x.logic.ordinals.swallow.
3. **How does one write a number that is infinite?** 3 atoms.
   - *Answer:* With digits, as in base ten, but in base ω. Every ordinal above 0 is in exactly one way a finite sum of powers of ω with falling exponents, each with a positive whole factor. One compares two of them from the front. This goes well until an ordinal comes that is its own exponent, and even that one is countable.
   - *Opening:* You have one gold coin and pay one coin in each move. For a gold coin the bank gives you as many silver coins as it likes, a million or a billion. For a silver coin it gives you as many copper coins as it likes, and for a copper coin nothing. Can this go on for ever? Can you name a number of moves before you begin that is surely enough? And how do you write down how rich you are?
   - *Afterwards the reader can* write an ordinal in base ω, and compare two of them
   - *Afterwards the reader can* find an ordinal that becomes smaller with each move of a game
   - *Afterwards the reader can* explain why a game can always end although no bound for its length can be given at the start
   - *Needs* [Is one more in front the same as one more at the end?](#ordinals): Sums, products and powers of ordinals, and that one more in front of an endless queue disappears.
   - *Needs* [What comes after infinitely many steps?](#ordinals): There is no endless descent among ordinals.
   - *Needs* [What fits into a list?](#sizes): A union of countably many countable sets is countable. So even the largest ordinal of this page is.
   - *Leads to* [Which processes end for a reason that arithmetic cannot give?](#strength): There the exponents have exponents of their own, and the processes end for a reason that arithmetic cannot give.
   - *Leads to* [Is there a line that is too long for every list, or for any given set?](#ordinals): Everything written here is still countable. How does one leave the countable?
   - *For the writer:* The wrong turn is to conclude from "it always ends" that there is a largest number of moves. As long as a gold or a silver coin is there, the next exchange can be larger than every bound named before. The proof that teaches most is the existence of the normal form. Take the largest power that fits, then the largest factor, and the rest is smaller. The picture is a staircase of purses with silver and copper. Each move goes down by one copper coin, or one step to the left and then up as far as the bank likes. Gold would be one more dimension. The powers here are not sets of all functions. The refuted claim shows 2^ω = ω. State aloud that ω^β is countable for countable β. If the page gets too long, tell part (c) of logic.ordinals.epsilon without proof. Put x.logic.sets.closed-under-sums in the middle and close with x.logic.ordinals.five-sums, for which one has to look at the largest powers.
4. **Is there a line that is too long for every list, or for any given set?** 5 atoms.
   - *Answer:* Yes, for every set. Put the lengths of all lines that can be made from its members into one line. If this line fitted into the set, it would be as long as a proper beginning of itself. For lists it is ω₁, the line of all countable ordinals. Exactly the lines before ω₁ can be placed among the real numbers.
   - *Opening:* Put the natural numbers in a new order. First all odd numbers, then all even ones. Or first the odd numbers, then their doubles, then the doubles of these and so on, and 0 at the very end. The same numbers can be put in a line of length ω·2, of length ω² + 1, and in many longer ones. Is there an infinite well-ordered line that you can reach in no such way?
   - *Afterwards the reader can* put the natural numbers in an order of a given length
   - *Afterwards the reader can* tell whether an argument by next steps and limits can leave the countable ordinals
   - *Afterwards the reader can* find the next larger size after a given one
   - *Needs* [What comes after infinitely many steps?](#ordinals): Ordinals, their order and recursion.
   - *Needs* [Can the past tell what happens now, if there is no law at all?](#choice): A well-ordered set of real numbers is countable.
   - *Needs* [How does one go on after infinitely many steps?](#choice): Every set can be well-ordered. That the new line is larger than the set, and that no size lies between, need this. That it does not fit into the set does not.
   - *Needs* [What fits into a list?](#sizes): Which sets are countable.
   - *Helped by* [What is always larger?](#sizes): A larger set by a diagonal. Here one gets a longer line.
   - *Leads to* [What is different if a line is too long for every list?](#ordinals): What is different on such a line?
   - *Leads to* [How many rounds does it take until nothing more is erased?](#ordinals): The lines that fit among the real numbers show how long a process on real numbers can take.
   - *Leads to* [Can the plane be nearly white along every vertical line and nearly black along every horizontal one?](#ordinals): Is ω₁ as large as the set of real numbers?
   - *Leads to* [What can sequences see?](topology.md#convergence): Put one point behind ω₁. It is close to the countable ordinals, and no sequence of them comes near it.
   - *For the writer:* The wrong turn is to go on step by step, ω, ω·2, ω², ω^ω, and to hope that the lines get too long at some time. Each step, and each limit of a sequence of steps, leads from countable lengths to a countable one. One has to take all of them at once. Of logic.sets.omega-one use only part (a), whose proof is the first step. The proof that teaches most is the one of Hartogs' theorem. Its three facts on well-ordered sets come from logic.sets.ordinals, logic.ordinals.no-shrink and set.choice.well-order. Say in one line what happens if one takes all ordinals at once. They do not form a set, since that set would be an ordinal and a member of itself. The picture shows several orders of the natural numbers as rows, and each row is one stroke in a last row, which is not among them. Close with x.logic.ordinals.growth, where a line of length ω₁ is found among sequences of numbers.
5. **How many rounds does it take until nothing more is erased?** *(bridge)* 3 atoms.
   - *Answer:* For every set of real numbers finitely or countably many. Every erased point gets an interval with rational ends as a receipt, and there are only countably many receipts. And no countable number is too large. For each countable ordinal α some closed bounded set still has a point after α rounds and is empty after the next one. If a set is closed, so is what is left in the end.
   - *Opening:* Go back to a set of real numbers and erase all isolated points, round after round, and go on after infinitely many rounds with what every round has left. An interval never loses a point. Other sets are gone after two rounds, or after ω + 1. Could a set lose points for so long that no list can hold the rounds? And does every number of rounds that a list can hold occur?
   - *Afterwards the reader can* find what is left of a given set after a given number of rounds
   - *Afterwards the reader can* prove with receipts that something can happen only countably often
   - *Afterwards the reader can* build, for a given countable ordinal, a closed bounded set that is empty exactly one round after it
   - *Needs* [What comes after infinitely many steps?](#ordinals): The rounds of erasing, also after infinitely many.
   - *Needs* [Is there a line that is too long for every list, or for any given set?](#ordinals): There are uncountably many countable ordinals, and each countable line can be placed among the real numbers so that limits go to limits.
   - *Needs* [How does one write a number that is infinite?](#ordinals): The last exponent in base ω, for the second look at the end of the page.
   - *Needs* [What fits into a list?](#sizes): The pairs of rational numbers fit into a list.
   - *Needs* [In how many ways can one say that the line has no gaps?](analysis.md#line-gaps): Finitely many of the open sets that cover a closed bounded interval are enough. The closing problem uses it.
   - *Leads to* [Do they have the size one hopes for?](#real-sets): A closed set without isolated points is empty or as large as the whole line. So no closed set has a size between a list and the line.
   - Joins: [Which sets of real numbers behave well, and why?](#real-sets)
   - *For the writer:* The wrong turn is that each round takes infinitely many points and that there are not enough of them. The second round of the set 0, 1, 1/2, 1/3, … erases only one. What counts is that every round before the end erases at least one point, and that no two points have the same receipt. This is the proof that teaches most. For the other half use the copies, which continue the set of the first page. Then look a second time. In a line of ordinals the last exponent says how long somebody stays. That such a line placed among the numbers gives a second proof is told in one sentence (logic.ordinals.every-number.proof). Say what a closed set of real numbers is, and why it contains the limits of its sequences. Say what "the number of rounds" means, namely the first α after which the next round changes nothing. For a limit α put the sets for smaller ordinals side by side, as in part (b) of the closing problem. If nothing is to be left, such a closed set cannot be bounded. That Cantor counted such rounds when he studied trigonometric series, before he had ordinals, may be told in a line and is quoted. The picture shows the ordinals up to ω² as strokes with the last exponent as their height, and 0 with the height 0, and each round takes the lowest storey away. Close with x.logic.ordinals.not-at-a-limit.
6. **What is different if a line is too long for every list?** 4 atoms.
   - *Answer:* Nobody can stay for ever. Let a train have one stop for each countable ordinal. If at each stop somebody gets off as long as anybody is there, and at most countably many new people get on, then the train arrives empty again and again, and nobody is on it at the end. For the same reason, if each countable ordinal above 0 names a smaller one, then uncountably many of them name the same.
   - *Opening:* A train starts empty. At each stop one passenger gets off, if there is anybody, and then a whole list of new people gets on, as many as there are natural numbers. With stops 1, 2, 3 and so on the train can get fuller and fuller, and Anna, who got on at the first stop, may never get off. Nobody gets on a second time. Now let there be a stop for every countable ordinal. At the stop ω everybody is on the train who got on before and has not got off, and so on. Who is on the train after all stops?
   - *Afterwards the reader can* find a stage at which everything begun earlier has come to its end
   - *Afterwards the reader can* prove that a function to smaller ordinals has one value uncountably often
   - *Afterwards the reader can* tell which of these arguments fail for a countable line
   - *Needs* [Is there a line that is too long for every list, or for any given set?](#ordinals): The line ω₁, and that countably many of its members have an upper bound in it.
   - *Needs* [What fits into a list?](#sizes): A union of countably many countable sets is countable.
   - *Leads to* [Must a very large set contain a large part of one colour?](#ordinals): Here uncountably many must name the same. Must there also be an uncountable set of one colour?
   - *Leads to* [Is there one margin for all points?](topology.md#compact): In the space of all countable ordinals every sequence has a limit point, and yet the open beginnings cover it and no finite number of them does.
   - *For the writer:* The wrong turn is to follow Anna alone and to say that nobody forces her to get off. One has to look for a stop by which all who ever get off, of those who got on before it, have got off. The proof that teaches most climbs to such a stop, ω times, and takes the limit. The same climb proves the parts (b) and (c) of logic.sets.omega-one. The stops at which the train arrives empty are the first example of a closed unbounded set, and this gives the words a motive. Then comes Fodor's theorem. It contains the train. Let each stop where the train does not arrive empty name the stop where somebody who gets off there got on. If these stops met every closed unbounded set, uncountably many people would have got on at one stop. That the set of stops must be large in this sense, and not only uncountable, is shown by δ + 1, which names δ. The refuted claim comes directly after the train and shows that a countable line has an end one can run to. The picture is a line of stops with arcs from the stop where somebody gets on to the stop where they get off, and one stop under which no arc passes. The theorem of Ulam is stated only. Close with x.logic.sets.eventually-constant.
7. **Can the plane be nearly white along every vertical line and nearly black along every horizontal one?** *(tangent)* 2 atoms.
   - *Answer:* If "nearly" means up to finitely many points, no. If it means up to countably many points, exactly if no size lies between those of the natural and the real numbers. The usual axioms, if they are consistent, neither prove nor refute this. So a question about a picture remains without an answer.
   - *Opening:* Take the points with whole coordinates x and y from 0 on, and colour (x, y) black if y ≤ x, and white otherwise. Each vertical line has only finitely many black points, and each horizontal one only finitely many white ones. Now colour the whole plane so that each vertical line has only countably many black points and each horizontal one only countably many white ones. Is that possible? The answer is neither yes nor no.
   - *Afterwards the reader can* translate a statement on sizes into one on points and lines
   - *Afterwards the reader can* prove that the plane has no colouring with finitely many exceptions on each line
   - *Afterwards the reader can* say where an argument by areas uses that the sets have an area
   - *Needs* [Is there a line that is too long for every list, or for any given set?](#ordinals): The size of ω₁, and that it is the next one after the size of a list.
   - *Needs* [How does one go on after infinitely many steps?](#choice): The real numbers can be well-ordered.
   - *Needs* [What fits into a list?](#sizes): A union of countably many countable sets is countable.
   - *Needs* [Are two copies of an infinite set more than one?](#sizes): Every infinite set is as large as its square and contains a list. So a union of ω₁ many countable sets is not larger than ω₁.
   - *Leads to* [How does a condition decide a formula?](#forcing): Why the axioms do not prove that there is no size between.
   - *Leads to* [Which universe holds nothing that it need not hold?](#forcing): Why they do not refute it.
   - *Leads to* [May one integrate in either order?](analysis.md#limit-integral): If there is such a colouring, integrating in the two orders gives different results, and the black set has no area.
   - *For the writer:* The wrong turn is an argument by areas. In a square of side 1 the black part would have the area 0 if one looks along the vertical lines, and the area 1 if one looks along the horizontal ones. This proves only that the part has no area. The proof that teaches most is the second step of logic.sets.sierpinski-plane.proof. Uncountably many vertical lines, as few as possible, already have black points at every height. That the axioms decide nothing is quoted, from Gödel in 1938 and Cohen in 1963. The theorem on entire functions is stated for those who know them, as the same question in another place. The picture is the staircase for whole numbers, and next to it the same staircase with both sides ordered like ω₁. Close with x.logic.ordinals.finite-in-the-plane, which needs no hypothesis.
8. **Must a very large set contain a large part of one colour?** *(tangent)* 3 atoms.
   - *Answer:* Not as large as one expects. If the pairs from an infinite set get two colours, some infinite part has all its pairs in one colour. In the set of real numbers there need not be an uncountable part. Only for sets larger than the set of real numbers it is forced, and then even with countably many colours.
   - *Opening:* Take all endless rows of zeros and ones, and join any two of them by a thread. The number of the first place where the two rows differ is the colour of the thread. No three rows are joined by threads of one colour, because at each place there are only two signs. So the colours fit into a list, there are as many rows as real numbers, and there is not even a triangle of one colour. With how many rows would there have to be one?
   - *Afterwards the reader can* make a colouring of pairs from two orders of one set
   - *Afterwards the reader can* prove that a given colouring has no large part of one colour
   - *Afterwards the reader can* say which size of a set forces an uncountable part of one colour
   - *Needs* [Does an infinite crowd contain infinitely many people of one kind?](combinatorics.md#ramsey): The theorem for infinite sets and finitely many colours.
   - *Needs* [Is there a line that is too long for every list, or for any given set?](#ordinals): Well-ordered lines among the real numbers are countable.
   - *Needs* [What comes after infinitely many steps?](#ordinals): Recursion along ω₁.
   - *Needs* [How does one go on after infinitely many steps?](#choice): The real numbers can be well-ordered.
   - *Needs* [Has a square more points than its side?](#sizes): There are only as many sequences of real numbers as real numbers, and so only as many countable parts.
   - *Needs* [Are two copies of an infinite set more than one?](#sizes): An infinite set is as large as its square.
   - *Leads to* [How many rounds does it take if some things must wait for others?](#order-laws): If the colour of a pair says whether the two are comparable, sets of one colour are chains and antichains.
   - *For the writer:* The wrong turn is to continue the proof for lists. Choose a point, keep a large part that has one colour with it, choose the next point there, and so on. After ω steps nothing may be left. The proof that teaches most is Sierpiński's in a few lines, where a pair is red if two orders agree on it. For the theorem of Erdős and Rado somebody outside is watched, and one chooses inside again and again somebody who looks like them. State logic.sets.aronszajn without its proof, as a second example of a statement on lists that fails one size higher. It is a tree with countable levels and no branch through all of them. The picture has the same points in two columns in two orders, with lines between equal points, and pairs whose lines cross are blue.

<a id="real-sets"></a>

### Which sets of real numbers behave well, and why?

1. **How are Borel sets made?** 4 atoms.
   - *Needs, traced:* [Can countably many thin sets fill the plane?](topology.md#baire) · [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness) · [Is there a line that is too long for every list, or for any given set?](#ordinals)
2. **Do they have the size one hopes for?** 4 atoms.
   - *Needs, traced:* [What does it cost that every product of compact spaces is compact?](topology.md#compact) · [What is length for a complicated set?](analysis.md#measure) · [What if points come closer and closer, and there is nothing where they should meet?](analysis.md#nearness) · [When are there enough opens to tell points apart?](topology.md#opens) · [How are Borel sets made?](#real-sets) · [How are two injections turned into a bijection?](#sizes) · [What fits into a list?](#sizes) · [Has a square more points than its side?](#sizes)
3. **What do infinite games decide?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice)

<a id="forcing"></a>

### How can a new set be added to a universe?

1. **What do dense sets ask of a filter?** 4 atoms.
   - *Needs, traced:* [What does choice make that nobody can show?](#choice) · [Is a limit of solvable problems solvable?](topology.md#compact) · [Can a space be found again in its ring of functions?](rings.md#ideal-points) · [What is missing between the fractions?](analysis.md#line-gaps) · [Is there a line that is too long for every list, or for any given set?](#ordinals) · [What fits into a list?](#sizes) · [Can a few axioms answer every question?](#truth)
2. **What does Martin's axiom decide?** 4 atoms.
   - *Needs, traced:* [What does choice make that nobody can show?](#choice) · [How does a condition decide a formula?](#forcing) · [What do dense sets ask of a filter?](#forcing) · [What is length for a complicated set?](analysis.md#measure)
3. **How does a condition decide a formula?** 6 atoms.
   - *Needs, traced:* [What do dense sets ask of a filter?](#forcing)
4. **Which universe holds nothing that it need not hold?** 2 atoms.
   - *Needs, traced:* [Can sentences tell the size of a world?](#compactness) · [Are two copies of an infinite set more than one?](#sizes)
