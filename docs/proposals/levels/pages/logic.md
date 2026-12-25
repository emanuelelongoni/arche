<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Logic and sets

A grove beside a ladder: what can be said, what can be proved, what can be computed, and how large things are.

## First words

Sets, maps, numbers, sentences and proofs, from the first definition. The only prerequisite is school mathematics.

<a id="maps"></a>

### What can be said with sets and maps alone?

A map between sets with elements can be undone afterwards if it never gives a value twice, and beforehand if it misses nothing. What it forgets is an equivalence relation, and every equivalence relation is what some map forgets. A map into a product is one map to each factor, and a map out of a disjoint union is one map from each part. To choose one element from every set of a family is to undo a surjective map, and for infinitely many sets this needs an axiom, unless a rule makes the choice.

*What belongs here.* A reading belongs if it speaks of sets and maps and of nothing else: no order, no operation, no distance. Counting is used only for finite sets. How large infinite sets are belongs to the inquiry on sizes, and what else follows from the axiom of choice to the inquiry on choice.

1. **When can a map be undone?** 3 atoms.
   - *Answer:* Undoing afterwards means to return from $f(x)$ to $x$. It is possible exactly if no value is taken twice, apart from one case with an empty set. Undoing beforehand means to find, for every $y$, some $x$ with $f(x) = y$. It is possible exactly if every $y$ is a value. If both can be done, the two ways agree, and $f$ matches the elements of two sets one to one.
   - *Opening:* Double a whole number, then halve the result. You are back where you began. Now begin with halving. Half of $1$ is not a whole number, so say that halving rounds down. Then $1$ becomes $0$, and doubling gives $0$. Could a cleverer rule for the odd numbers repair this?
   - *Afterwards the reader can* decide whether a map is injective, surjective or bijective, and say how the answer depends on the target
   - *Afterwards the reader can* find all left inverses or all right inverses of a map between small sets, and count them without a list
   - *Afterwards the reader can* conclude from a composite what is known about its first factor and about its last
   - *Leads to* [What does a map forget?](#maps): A map that repeats a value cannot be undone. The next question is what exactly has been lost.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The maps of a set to itself that can be undone form a group. A theorem carries across: a left and a right inverse agree by the same three-term computation.
   - *Leads to* [What fits into a list?](#sizes): Two sets have the same size if a bijection joins them, also when they are infinite.
   - *For the writer:* Begin with the words element, subset, union and intersection, as plain agreements, and with the signs $\sum$ and $\prod$ for a sum and a product of finitely many numbers. The picture is two columns of points with arrows: injective means that no two arrows meet, surjective that every point on the right is met. The definitions are for counting solutions of $f(x) = y$: at most one, at least one, exactly one. Say that $g \circ f$ means first $f$. The rule for the empty set needs a sentence: a map must give one value to each element of its source, and if there are no elements, nothing has to be given. Put each false claim and its counterexample next to the theorem that it touches, not at the end. The proof that a surjective map has a right inverse chooses an element over every $y$. Say openly that this is a choice and that the reading on choice comes back to it. Problems to use: `x.set.maps.both-composites` after the statement on composites, and `x.set.maps.count-inverses` at the end. The tempting argument against the empty set breaks where the remaining elements must be sent somewhere.
2. **What does a map do to the subsets of a set?** 3 atoms.
   - *Answer:* It carries them forwards and backwards. Backwards is the better direction: preimages respect unions, intersections and complements, because to take a preimage is to compose a yes-or-no question with the map. Images respect unions, and intersections only for injective maps. The two directions answer each other: $f(A)$ lies in $B$ exactly if $A$ lies in $f^{-1}(B)$.
   - *Opening:* Square the whole numbers from $-3$ to $-1$, and those from $1$ to $3$. The two sets have no number in common, and their squares are the same. Now go backwards. Take two sets of squares with no number in common, and collect all the numbers whose squares lie in the first set, and in the second. Can one number turn up twice?
   - *Afterwards the reader can* compute images and preimages, and say which of the two respects a given operation on sets
   - *Afterwards the reader can* decide by a preimage whether an image lies in a given set
   - *Afterwards the reader can* turn a statement about subsets into one about maps to $\{0, 1\}$
   - *Needs* [When can a map be undone?](#maps): Injective and surjective maps are the cases in which going there and back changes nothing.
   - *Leads to* [What do maps to two points say?](topology.md#opens): In topology a map is continuous if preimages of open sets are open. A theorem carries across: open sets are the continuous maps to a space with two points.
   - *Leads to* [Which subgroups does a quotient have?](groups.md#homs): Groups have the same two directions between their subgroups.
   - *For the writer:* Answer the question of the opening: one number has one square, so disjoint sets have disjoint preimages. The picture is one column of points above another, with a subset shaded on one side and what corresponds to it on the other. The definition of image and preimage closes with a part on groups, which is left out here. Families of subsets are lists of subsets, finite or not, and the word is defined two readings later, so take two or three subsets first. Problem to use: `x.set.maps.preimage-sets`. The symbol $f^{-1}(B)$ does not say that $f$ can be undone. Say so before it is first used. The three proofs are short and of one kind: take one element and ask where it lies. Prove preimages by composing with the characteristic function as well, since this shows why they behave so well. The equivalence of $f(A) \subseteq B$ and $A \subseteq f^{-1}(B)$ is the first case of a pattern that returns for subgroups, for fields and for closed sets, two directions that reverse or keep inclusions and answer each other. Name the pattern and promise nothing more. The tempting proof that $f(A \cap A') = f(A) \cap f(A')$ breaks where one value is supposed to come from one element.
3. **What does a map forget?** 7 atoms.
   - *Answer:* It forgets the difference between elements with the same value. This sorts the source into classes, and any way of sorting a set into classes arises from a map. If the classes are made into the elements of a new set, the map becomes injective on them. So every map is a sorting, then a matching, then an inclusion. A rule on classes that is stated with representatives is a map exactly if the representative does not matter.
   - *Opening:* Take a fraction and add its numerator to its denominator. From $\frac12$ one gets $3$. From $\frac24$ one gets $6$. But $\frac12$ and $\frac24$ are the same number. What went wrong, and which rules for fractions are safe?
   - *Afterwards the reader can* check that a relation is an equivalence relation, or name the law that fails
   - *Afterwards the reader can* pass between an equivalence relation, its classes and a map that has them as fibres
   - *Afterwards the reader can* decide whether a rule on classes is well defined, and repair it if it is not
   - *Afterwards the reader can* find the equivalence relation that a few given pairs generate
   - *Needs* [When can a map be undone?](#maps): The map from the classes to the image is a bijection.
   - *Needs* [What does a map do to the subsets of a set?](#maps): The classes are the preimages of single elements.
   - *Leads to* [When do blocks multiply?](groups.md#quotient-group): If the set is a group, one asks which sortings allow the classes to be multiplied. The theorem on well defined maps carries across and gives the answer.
   - *Leads to* [How do gluing and matching work with spaces?](topology.md#gluing-spaces): A circle is an interval whose ends are declared the same. A theorem carries across: a map out of the glued space is a map that does not see the gluing.
   - *Leads to* [Why do all the cosets of a subgroup have the same size?](groups.md#fibres): There the classes all have the same size, and counting becomes division.
   - *For the writer:* Three descriptions of one thing: a relation, a cutting into pieces, a map. Show them side by side for the five partitions of a set with three elements. Two ideas are met here for the first time and should be named. The first is the quotient: declare some elements the same and go on as if they were. The second is the universal property: what matters about $X/{\sim}$ is not that its elements are sets, but which maps leave it. The statement on schemes shows this, since any two sets that do the work are matched in one way only. A scheme is for that freedom: remainders, or points on a clock, may stand for the classes. The remainders are the running example, and they assume nothing beyond division with remainder. Of the example with three elements leave out the part on groups. Return to the fractions at the end: the rule that sends $\frac ab$ to $\frac{a+b}{b}$ is safe, because it adds $1$ to the number. The argument that a symmetric and transitive relation is reflexive breaks at its first step, where an element is supposed to be related to something. Problem to use: `x.set.maps.two-quotients`. Its last part needs that $am + bn = 1$ has a solution when $m$ and $n$ have no common divisor greater than $1$. The fact is taken from arithmetic, so state it.
4. **How is a map known by its parts?** 4 atoms.
   - *Answer:* In three ways. A map into a product is one map to each factor. A map out of a disjoint union is one map from each part. And maps on overlapping pieces come from one map exactly if they agree on the overlaps. The first two are the same statement with all arrows turned round. Moreover a map of two variables is a map whose values are maps.
   - *Opening:* One newspaper prints the temperatures in the north of a country, another those in the south, and the places in a strip in the middle appear in both. When can the two lists be joined to one list for the whole country, and could two different lists for the country have led to the same two pages?
   - *Afterwards the reader can* describe all maps into a product and all maps out of a disjoint union, also for an empty family
   - *Afterwards the reader can* read a map $E \to I$ as a family of sets, and a family as a map
   - *Afterwards the reader can* decide whether maps on pieces fit together, and which properties may be checked on the pieces
   - *Needs* [When can a map be undone?](#maps): Bijections between sets of maps say that two descriptions are the same.
   - *Needs* [What does a map do to the subsets of a set?](#maps): The members of the family are the preimages of single indices.
   - *Helped by* [What does a map forget?](#maps): Gluing can also be read as a map out of a set of classes.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): The property that describes a product by the maps into it describes it completely. This is a theorem for every kind of object, not only for sets.
   - *Leads to* [What is a sheaf?](topology.md#sheaves): Continuous, differentiable and holomorphic functions can be glued like maps, and bounded functions cannot. The statement for sets is the model of the definition of a sheaf.
   - *Leads to* [What do maps to two points say?](topology.md#opens): Products and disjoint unions of spaces are found by asking for the same two properties.
   - *For the writer:* Three ideas should be named here. The universal property was met in the last reading and returns twice. Duality: turn every arrow round and a product becomes a disjoint union. From places to the whole: what is known on pieces and agrees on overlaps is known everywhere. The picture for families is a set $E$ drawn above a line $I$, with a column above each point. A section picks one point in each column. Do the empty family with care, because it is where the two statements look least alike: an empty product has one element, an empty disjoint union none. The argument that injectivity can be checked on pieces breaks for two points in different pieces, since no piece sees both. That a map of two variables is a map to a set of maps is best seen in a table: a table is a list of rows, and each row is a list. It is used whenever one variable is held fixed, first when a group acts on a set. Problem to use: `x.set.maps.constant-on-pieces`. Constancy too is checked on two points at once, and the problem shows what hangs together must mean for it to be checked on pieces.
5. **What does a choice function give?** 2 atoms.
   - *Answer:* It gives one element from every set of a family. For finitely many sets it can always be found, one step after the other. For infinitely many sets a rule may do it. If there is no rule, that a choice function exists is an axiom. The same axiom says that every surjective map can be undone beforehand, and that one representative can be taken from every class.
   - *Opening:* From infinitely many pairs of shoes, take one shoe of each pair. Say "the left one" and you are done. Now do it with infinitely many pairs of socks.
   - *Afterwards the reader can* say whether an argument uses the axiom of choice, finitely many choices, or a rule
   - *Afterwards the reader can* pass between a choice function, a right inverse and a set of representatives
   - *Afterwards the reader can* find the place where an induction over finite cases says nothing about the infinite one
   - *Needs* [When can a map be undone?](#maps): A right inverse of a surjective map is a choice of one element over every value.
   - *Needs* [What does a map forget?](#maps): A set of representatives takes one element from each class.
   - *Needs* [How is a map known by its parts?](#maps): An element of a product is a choice, and a section is the same thing.
   - *Leads to* [In how many forms does choice appear?](#choice): The same axiom orders every set and gives largest elements.
   - *Leads to* [Which theorems of other fields are choice in disguise?](#choice): That every vector space has a basis, and that a product of compact spaces is compact, are theorems equivalent to the axiom.
   - *Leads to* [What does one gain by choosing a point in every coset?](groups.md#fibres): One representative from each coset turns a group into pairs.
   - *For the writer:* This reading returns to the first one and to the gap left there. Leave out the parts on groups in the definition of a transversal and in the example of choices by a rule. Problem to use: `x.set.maps.pairs-of-socks`. Say that the other axioms for sets only state which sets there are, such as unions, sets of subsets and images, and that a proof "without choice" uses those. That the axiom cannot be proved from the others is quoted, not proved. The induction in the false claim is sound for every finite number of factors. It breaks at the words "and so on": the infinite product is not one of the cases that were reached. For the picture take the columns above a line from the reading before, and a line that crosses every column once. Say that most readers have already used the axiom without noticing, in the proof that a surjective map has a right inverse.

<a id="numbers"></a>

### How are the numbers made?

From counting. A first element, a next one for each, and no way back: this describes the natural numbers completely, and sums, products and order are defined from it. Integers are differences, written as pairs of natural numbers, and rational numbers are quotients, written as pairs of integers. In both cases pairs with the same value are declared equal. A real number is what a sequence of fractions approaches when its members come together, and sequences that approach the same are declared equal. Each step repairs something that could not be done before, and the last one closes the gaps in the line.

*What belongs here.* A reading belongs if it makes a number system or shows what a proof by induction may do. What the integers have to say about divisibility belongs to the numbers, and what follows from the absence of gaps to the inquiry on the line.

1. **What are the natural numbers, if all we know is what comes next?** 3 atoms.
   - *Answer:* A first element, a successor for each element, no return and nothing left over. These few postulates fix the natural numbers up to the names of the elements. They also allow to define a sequence by its first value and a rule for the next. This is less obvious than it looks: on a circle, induction holds and such a definition can contradict itself.
   - *Opening:* Put $1\cdot2\cdot3\cdots n$ into words without the three dots. You will say "multiply on, one number after the other". Is this a definition, and for which $n$ have you finished?
   - *Afterwards the reader can* check the postulates for a set with a first element and a successor, and name the one that fails
   - *Afterwards the reader can* define a sequence by recursion, and say why the definition is allowed
   - *Afterwards the reader can* explain in what sense there is only one system of natural numbers
   - *Needs* [When can a map be undone?](#maps): The postulates speak of an injective map that misses an element.
   - *Helped by* [What does a map do to the subsets of a set?](#maps): Induction is a statement about subsets that a map sends into themselves.
   - *Leads to* [How does one calculate with products that nobody has built?](categories.md#uniqueness): The numbers are the sequence that maps to every other sequence in exactly one way. A theorem carries across: whatever is described in this manner is unique up to names.
   - *Leads to* [What fits into a list?](#sizes): A set that matches a proper part of itself is infinite. There the sizes of such sets are compared.
   - *For the writer:* The picture is a row of points with arrows, then the three pictures in which one postulate fails: a circle, a path that runs into a circle, a row with a stray point. The postulates are for getting rid of the three dots. Follow the proof of the recursion theorem on the factorial: collect the pairs that must belong to it. State with the uniqueness theorem the idea of structure up to renaming, which the whole library uses. The axiom of infinity is named and not discussed. The tempting argument in the false claim proves that every number gets a value. It breaks at the word "one": it does not prove that no number gets two.
2. **Why is $m + n = n + m$?** 1 atoms.
   - *Answer:* Because of induction. Adding $n$ means to count on $n$ times, and multiplying by $n$ means to add $n$ times. From these two definitions follow all the rules one learns at school, the order included. But the pattern does not go on by itself: for powers the two numbers may not be exchanged.
   - *Opening:* Three bags with five apples and five bags with three apples hold the same number. Two to the power five and five to the power two are not the same. Why does the rule stop?
   - *Afterwards the reader can* define an operation on natural numbers by recursion and compute with it
   - *Afterwards the reader can* prove a law of arithmetic by induction, and choose the number on which the induction runs
   - *Afterwards the reader can* find where an analogy between two recursions breaks
   - *Needs* [What are the natural numbers, if all we know is what comes next?](#numbers): Sum and product are defined by recursion.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The laws of brackets and of the element that changes nothing are kept when numbers are replaced by other things that can be combined.
   - *For the writer:* The sign $\cdot$ is left out where nothing can be mistaken. Do not go through all laws at the same pace. Prove the two for sums in full, with a picture of two rows of points for each, then the distributive law with a rectangle, and give the rest as a list with the number on which one inducts. The gain is not certainty about $2 + 2 = 4$. It is that all rules come from two lines, and that one sees which rules do not. Let the reader prove $k^{m+n} = k^m k^n$. In the false claim the replacement of signs breaks at the first case of the induction, $0^n$ against $n^0$.
3. **What can a proof by induction use?** 1 atoms.
   - *Answer:* Everything that has been proved for smaller numbers. This stronger form follows from the ordinary one, and two other facts follow from it: every nonempty set of natural numbers has a least element, and nobody can go down for ever. Whatever form is used, the step must be right for every number, the small ones too.
   - *Opening:* Take any two people: they have the same birthday. Proof: one person alone has the same birthday as himself or herself. If it is true for groups of $n$, take a group of $n + 1$. The first $n$ agree, the last $n$ agree, and the ones in the middle belong to both. Where is the mistake?
   - *Afterwards the reader can* choose between ordinary induction, strong induction, a least element and descent
   - *Afterwards the reader can* find out how many first cases an induction needs
   - *Afterwards the reader can* find the step at which a wrong proof by induction fails
   - *Needs* [Why is $m + n = n + m$?](#numbers): The proofs use that nothing lies between $n$ and $n + 1$.
   - *Leads to* [In how many forms does choice appear?](#choice): Sets other than the natural numbers can be ordered so that every nonempty part has a least element. Then the same proofs work beyond the finite numbers.
   - *Leads to* [What does a choice function give?](#maps): A least element is a choice that needs no axiom.
   - *For the writer:* The problem `x.set.numbers.stamps` carries the reading: do the first part together with the statement on strong induction, and let the reader find what is missing in part (c). Show each of the three forms on one example, that every number greater than $1$ is divisible by a prime. The false claim in the text is about numbers, and the birthdays are the same argument. Return to the birthdays when the mistake is found. It breaks at the step from one to two, where nobody is in the middle.
4. **What is a negative number, and what is a fraction?** 2 atoms.
   - *Answer:* A class of pairs. The pair $(2, 5)$ stands for the difference $2 - 5$, and $(3, 6)$ for the same one. Fractions are made in the same way from pairs of integers. The rules of calculation are chosen so that the old laws stay true, and what has to be proved is that they do not depend on the pair. The rational numbers are the smallest number system in which one can add, subtract, multiply, divide and compare.
   - *Opening:* Why is minus times minus plus? Nobody can show you minus two apples, let alone multiply them. But if $-1$ is only a name for "$0 - 1$, or $1 - 2$, or $2 - 3$", the answer is a calculation with the numbers that you count with.
   - *Afterwards the reader can* calculate with integers and fractions as classes of pairs
   - *Afterwards the reader can* check that a rule for pairs gives a rule for numbers, and find rules that do not
   - *Afterwards the reader can* say why a denominator must not be zero, at the place in the proof where it matters
   - *Needs* [Why is $m + n = n + m$?](#numbers): The proofs cancel equal terms in sums of natural numbers.
   - *Needs* [What does a map forget?](#maps): Integers and rational numbers are classes, and the rules must be well defined.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The integers under addition are the first group, made by adding what was missing.
   - *For the writer:* One idea does both constructions: write down the question as a pair, and declare two questions equal if they should have the same answer. The picture is the grid of pairs $(m, n)$, where the integers are the diagonals, and the grid of pairs $(a, b)$, where the rational numbers are the lines through the origin, without the horizontal one. The laws of a ring and of a field are for proving a rule once and using it everywhere. Prove from them that $x \cdot 0 = 0$ and $(-x)(-y) = xy$. Give the check for sums of integers in full, the check for products as a computation to follow with a pencil, and leave the rest as routine. Problem to use: `x.set.numbers.wrong-sum`. That zero may be a denominator is refuted where the proof of transitivity cancels the middle denominator.
5. **What is missing between the fractions, and how is it added?** 4 atoms.
   - *Answer:* Some sequences of fractions come closer and closer together and approach no fraction. If every such sequence is declared to be a number, and sequences that approach each other the same number, then the gaps are filled and no new ones appear. The result is an ordered field in which every nonempty set with an upper bound has a least one.
   - *Opening:* Is $0.999\ldots$ equal to $1$, or a little less? Most people have an opinion. Before one can decide, one has to say what the three dots stand for, and that means to say what a real number is.
   - *Afterwards the reader can* show that a set of rational numbers has no least upper bound among the rational numbers
   - *Afterwards the reader can* decide whether two sequences of fractions define the same real number
   - *Afterwards the reader can* calculate with real numbers through sequences, and say why one may divide
   - *Needs* [What is a negative number, and what is a fraction?](#numbers): The members of the sequences are rational numbers, and the laws of an ordered field are the same.
   - *Needs* [What does a map forget?](#maps): A real number is a class.
   - *Needs* [What can a proof by induction use?](#numbers): The nearest fraction with a given denominator is found by a least element.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): The same completion works for any set with a distance, and in a complete space one can find solutions as limits.
   - *For the writer:* The order of the page: $\sqrt2$, which is approached by fractions and is none; the set of fractions without a least upper bound, and what a least upper bound is for, namely to turn "approached from below" into a number; the construction; the answer to the opening; and only then the proofs. Speak of an ordered field first and of the real numbers when they have been made. The proof has two main points. A Cauchy sequence that is not a null sequence stays away from zero, so one can divide. And a sequence of real numbers can be followed by a sequence of fractions, so the process need not be repeated. That four descriptions of completeness agree has a long proof. The construction needs the part from (d) to (a), which halves an interval again and again. Show it, and put the rest at the end. An interval is closed if its ends belong to it, and intervals are nested if each lies in the one before. The argument for $0.999\ldots < 1$ breaks where it passes from all members to the limit.
6. **What must one remember about the real numbers?** 3 atoms.
   - *Answer:* Only that they are an ordered field in which every nonempty set with an upper bound has a least one. From this follow the square roots, the fact that no number is larger than all natural numbers, and the decimals. And two systems with this property differ only in the names of their elements. So one may forget how they were made.
   - *Opening:* One book makes the real numbers from sequences of fractions, another cuts the line of fractions into two parts, a third writes infinite decimals. Do the three books speak of the same numbers? How could one ever check?
   - *Afterwards the reader can* prove that a number exists by describing the set of numbers below it
   - *Afterwards the reader can* say which properties of the real numbers may be used without knowing how they were made
   - *Afterwards the reader can* find the numbers with two decimal expansions
   - *Needs* [What is missing between the fractions, and how is it added?](#numbers): There is a complete ordered field.
   - *Needs* [What is a negative number, and what is a fraction?](#numbers): Every ordered field contains the rational numbers.
   - *Helped by* [What are the natural numbers, if all we know is what comes next?](#numbers): There the same was shown for the natural numbers.
   - *Leads to* [What is missing between the fractions?](analysis.md#line-gaps): What else follows from the absence of gaps, for intervals, sequences and coverings.
   - *Leads to* [What is compactness, and what does it build?](#compactness): There are ordered fields with numbers larger than all natural numbers. They satisfy the laws of calculation, and some bounded sets in them have no least upper bound.
   - *For the writer:* Mention the cuts of the fractions into two parts and the infinite decimals as two other ways to make the numbers, and say that the uniqueness theorem settles the question of the opening. For the square root of a, the picture is a square that is a little too small or a little too large. In the uniqueness proof a real number is known from the fractions below it. Square roots are needed at its end, to see that a map that respects sums and products also respects the order, since the positive numbers are the squares of the others. This is an idea that returns: what looks like an additional structure may be hidden in the calculation. Problem to use: `x.set.numbers.two-decimals`.

<a id="sentences"></a>

### What is a sentence, and when is it true?

A sentence is built from fixed symbols by fixed rules, and it says nothing until a structure gives the symbols a meaning. Then its truth can be computed from the truth of its parts. The same sentence may be true in one structure and false in another. What two structures with the same shape have in common, every sentence shares. And a proof is a chain of rules that lead from true sentences to true ones, whatever the structure is.

*What belongs here.* A reading belongs if it says what formulas, truth or proofs are, or what follows directly from these definitions. That every sentence without a counterexample has a proof belongs to the inquiry on truth and provability, and what can be built from the finiteness of proofs to the one on compactness.

1. **What do "and", "or", "if" and "not" mean?** 1 atoms.
   - *Answer:* Each is a table. The value of a combined statement depends only on the values of its parts. An implication is false only if its first part is true and its second false, and so it is not the same as its converse. Whatever table one writes down, "and", "or" and "not" are enough to express it, and even a single sign is.
   - *Opening:* Four cards lie on the table: E, K, 4, 7. Each has a letter on one side and a number on the other. Someone says "if there is a vowel on one side, there is an even number on the other". Which cards must be turned to check this?
   - *Afterwards the reader can* compute the value of a formula, and show by a table that two formulas are equivalent
   - *Afterwards the reader can* deny an implication, and tell it from its converse
   - *Afterwards the reader can* find a formula for a given table
   - *Helped by* [What does a map do to the subsets of a set?](#maps): A statement about the elements of a set is a map to the set with the two truth values.
   - *Leads to* [What are the rules of proof?](#truth): For formulas without quantifiers a table decides what is true. The surprising theorem is that a few axioms and one rule produce exactly these formulas.
   - *For the writer:* Return to the cards after the table for "if": only E and 7 can refute the claim, since only a true first part with a false second part does. The definition of "if" is for saying "for every n: if … then" with one meaning in all cases. Name the laws of De Morgan for the denial of "and" and "or", and let the reader check them by tables. Problem to use: `x.logic.sentences.one-sign`. The tempting step from an implication to its converse breaks in the row where the first part is false. That this is the most frequent error in proofs may be said.
2. **When is a sentence true?** 2 atoms.
   - *Answer:* When the structure in which it is read makes it true. A language fixes the symbols, terms name elements, and formulas are statements about them. A structure gives the symbols a meaning, and truth is defined along the way in which the formula is built. It depends only on the variables that are free. A term may be put in place of a variable, if none of its variables gets caught.
   - *Opening:* "There is a number whose square is two." True or false? It is the wrong question, and saying why takes the whole page.
   - *Afterwards the reader can* read a formula, and tell its free variables from its bound ones
   - *Afterwards the reader can* decide whether a sentence is true in a given structure by following the definition
   - *Afterwards the reader can* insert a term into a formula without changing what is said
   - *Needs* [What do "and", "or", "if" and "not" mean?](#sentences): Formulas are combined with the same signs, by the same tables.
   - *Needs* [What can a proof by induction use?](#numbers): Proofs about all formulas are strong inductions on the number of steps.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The laws of a group are three sentences, and a group is a structure in which they are true.
   - *For the writer:* Draw one formula as a tree, with the terms at the leaves, and compute its truth from the leaves to the root. The signs $+$ in a formula and $+$ on the real numbers are different things: one is a mark on paper, the other a map. Say this once, clearly. The definition of truth looks as if it said nothing, since "and" is explained by "and". What it gives is that sentences become objects about which one can prove theorems. The two theorems have proofs of the same kind. Show the first in full and of the second only the step in which the condition is used. The integral with a caught variable is an example of the same accident that readers have met.
3. **What changes if "every" and "some" change places?** 1 atoms.
   - *Answer:* Everything. "For each there is one" lets the second thing depend on the first, so it gives a map. "There is one for all" gives a map that is constant. Only the step from the second to the first is allowed. A denial exchanges every "every" with a "some" and moves inwards.
   - *Opening:* Every person has a mother. There is a mother of every person. Two sentences with nearly the same words. Now compare "the distance may be chosen for each point" with "one distance must serve for all points". In this form the confusion lasted for decades in the nineteenth century.
   - *Afterwards the reader can* deny a sentence with several quantifiers without thinking about its meaning
   - *Afterwards the reader can* find the map that a sentence of the form "for every there is" gives
   - *Afterwards the reader can* write properties of an order as sentences
   - *Needs* [When is a sentence true?](#sentences): The meaning of the two quantifiers is defined there.
   - *Needs* [What does a choice function give?](#maps): Choosing one element for each of infinitely many others is the axiom of choice.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): Uniform statements are what makes limits behave. There a single factor less than one serves for all points.
   - *For the writer:* Problem to use: `x.logic.sentences.orders`, whose sentences return in the next reading. The picture for the two sentences is a table of zeros and ones: in every column there is a one, or there is a row that has only ones. The false claim breaks where the map $g$ is taken to be constant. Continuity is defined in the text of the example, and nothing more about it is needed here.
4. **What can a language say about the elements of a structure?** 2 atoms.
   - *Answer:* Nothing that a symmetry destroys. If a bijection respects the symbols, it respects the truth of every formula. So a set that some symmetry moves has no definition. The converse is false: the ordered natural numbers have no symmetry but the identity, and yet more subsets than there are formulas.
   - *Opening:* You talk by telephone with someone who knows the complex numbers only by their sums and products. Try to explain to them which of the two square roots of $-1$ you call $i$.
   - *Afterwards the reader can* show that two structures are not isomorphic by one sentence
   - *Afterwards the reader can* define a set by a formula, or show by a symmetry that no formula defines it
   - *Afterwards the reader can* explain why there are sets that no formula defines, even without any symmetry
   - *Needs* [When is a sentence true?](#sentences): Truth in a structure is what the symmetry respects.
   - *Needs* [What changes if "every" and "some" change places?](#sentences): The defining formulas use several quantifiers.
   - *Helped by* [When can a map be undone?](#maps): A symmetry is a bijection of the structure with itself.
   - *Leads to* [What does an isomorphism keep?](groups.md#homs): Isomorphic groups satisfy the same sentences. The theorem carries across without change.
   - *Leads to* [What is compactness, and what does it build?](#compactness): The converse fails. There are structures with the same true sentences as the natural numbers that are not isomorphic to them.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): A point that no symmetry can move is special, and where a symmetry moves every point none is. The affine line has no origin for the same reason as the ordered integers have no zero.
   - *For the writer:* Answer the telephone question with complex conjugation. The complex numbers may be used here as pairs of real numbers with the usual product. If the reader has not met them, take the ordered integers and ask for the number $0$. This is one of the ideas that return everywhere: the symmetries of a structure and what can be said in it determine each other as far as they can. In the false claim the counting argument is the one by which Cantor showed that there are more sets of numbers than numbers. The theorem on four squares is quoted.
5. **What is a proof?** 1 atoms.
   - *Answer:* A finite chain of lines, each obtained from earlier ones by a rule. For each sign there are rules to prove a statement with it and rules to use one, and there is the proof by contradiction. They are the steps that everybody makes in proofs. Each leads from true lines to true lines in every structure. So one structure in which a sentence fails shows that it has no proof.
   - *Opening:* Assume that $x$ is zero. Then $x$ is zero. As $x$ was arbitrary, every number is zero. Which word is wrong?
   - *Afterwards the reader can* write a short derivation, and say in words what each step does
   - *Afterwards the reader can* name the condition on variables that a wrong proof violates
   - *Afterwards the reader can* show that a sentence cannot be derived, by giving a structure
   - *Needs* [When is a sentence true?](#sentences): The rules for quantifiers insert terms, and soundness speaks of truth in structures.
   - *Needs* [What changes if "every" and "some" change places?](#sentences): The example derives one order of the quantifiers from the other.
   - *Leads to* [What are the rules of proof?](#truth): Are there enough rules? For formulas without quantifiers the inquiry on truth proves that whatever is true in all cases can be derived.
   - *Leads to* [Why does a consistent theory have a model?](#truth): The same for sentences with quantifiers is Gödel's completeness theorem.
   - *For the writer:* Put each rule beside the sentence that one writes in a proof: "assume", "let x be arbitrary", "there is such an x, call it c", "we distinguish two cases". The rules are for checking a proof without understanding it, and for proving theorems about all proofs. The opening is the false claim. It breaks at "arbitrary": something had been assumed about $x$. The completeness theorem is stated and not proved. Problem to use: `x.logic.sentences.derivable`. Its third sentence is a famous one: in every room with somebody in it there is a person such that, if this person wears a hat, everybody does.

## Languages and structures

What a sentence can and cannot see.

<a id="truth"></a>

### Why does everything that is true in every structure have a proof?

1. **What are the rules of proof?** 2 atoms.
2. **Why does a consistent theory have a model?** 3 atoms.
   - *Needs, traced:* [How does one go back and forth?](#categorical) · [In how many forms does choice appear?](#choice) · [How large can models be?](#compactness) · [What are the rules of proof?](#truth)

<a id="compactness"></a>

### What does the finiteness of proofs force on infinite structures?

1. **What is compactness, and what does it build?** 4 atoms.
   - *Needs, traced:* [Is there a normal form over every field?](linear.md#canonical) · [Is the compactness of logic the compactness of spaces?](#compactness) · [How does an ultraproduct prove it again?](#compactness)
2. **How does an ultraproduct prove it again?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice) · [Is the compactness of logic the compactness of spaces?](#compactness)
3. **How large can models be?** 1 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness) · [How are two injections turned into a bijection?](#sizes)
4. **Why do injective polynomial maps hit everything?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin) · [In how many forms does choice appear?](#choice) · [What is compactness, and what does it build?](#compactness) · [How are two injections turned into a bijection?](#sizes) · [Why does a consistent theory have a model?](#truth)
   - Joins: [How many free parameters does a field have?](fields.md#transcendence)
5. **Is the compactness of logic the compactness of spaces?** *(bridge)* 8 atoms.
   - Joins: [What does compactness let one do?](topology.md#compact) · [What is left of distance when only the open sets are kept?](topology.md#opens) · [How much disorder is possible?](combinatorics.md#ramsey) · [When can everyone be matched?](combinatorics.md#matching-c) · [What does an infinite extension know that its finite parts do not?](fields.md#infinite-galois)

<a id="categorical"></a>

### When does a theory have just one model of a given size?

1. **How does one go back and forth?** 5 atoms.
2. **What is a type?** 4 atoms.
   - *Needs, traced:* [How large can models be?](#compactness) · [What is compactness, and what does it build?](#compactness) · [Which lattices come from Boolean spaces?](algebra.md#lattices)
3. **Which theories have one countable model?** 2 atoms.
   - *Needs, traced:* [What is a type?](#categorical) · [How large can models be?](#compactness)
4. **What cannot be told apart?** *(tangent)* 1 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness) · [What happens in infinite sets?](combinatorics.md#ramsey)
5. **When does one uncountable size decide all the others?** 2 atoms.
   - *Needs, traced:* [How large can models be?](#compactness) · [What fits into a list?](#sizes)

<a id="definable"></a>

### What can be defined once the language is fixed?

1. **Which properties of finite graphs have a probability of zero or one?** 2 atoms.
   - *Needs, traced:* [How does one go back and forth?](#categorical) · [What is compactness, and what does it build?](#compactness) · [How close is almost everywhere to everywhere?](analysis.md#limit-integral) · [Why does a consistent theory have a model?](#truth)
2. **What can a theory define without saying so?** 2 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness) · [Can every detour be removed?](#cut)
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
   - *Needs, traced:* [How does an ultraproduct prove it again?](#compactness)
2. **How does counting give measure?** 2 atoms.
   - *Needs, traced:* [What is length for a complicated set?](analysis.md#measure) · [How does one calculate with them?](#nonstandard)

## What a proof contains

Proofs as objects.

<a id="cut"></a>

### What does a proof contain besides its theorem?

1. **Can every detour be removed?** 3 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness)
2. **What does an intuitionistic proof give?** 4 atoms.

<a id="proofs-programs"></a>

### In what sense is a proof a program?

1. **What does a term compute?** 4 atoms.
2. **When must a computation end?** 4 atoms.
   - *Needs, traced:* [Can a program use its own number?](#one-argument) · [What does a term compute?](#proofs-programs)
3. **What does a proof checker check?** 3 atoms.

<a id="strength"></a>

### How is the strength of a theory measured?

1. **Which processes end for a reason that arithmetic cannot give?** 9 atoms.
2. **Which orders have no infinite bad sequence?** 5 atoms.

## What can be computed at all

Programs, and the sets out of their reach.

<a id="one-argument"></a>

### What one argument do Cantor, Russell, Gödel and Turing share?

1. **What does a program not know about programs?** 5 atoms.
2. **Can a program use its own number?** 4 atoms.
   - *Needs, traced:* [What does a program not know about programs?](#one-argument)
3. **What can a theory of arithmetic not prove about itself?** 6 atoms.
   - *Needs, traced:* [What does a program not know about programs?](#one-argument)

<a id="degrees"></a>

### When is one unsolvable problem harder than another?

1. **What does an oracle add?** 4 atoms.
2. **Are there problems that do not help each other?** 3 atoms.
   - *Needs, traced:* [What does an oracle add?](#degrees) · [What does a program not know about programs?](#one-argument) · [What happens in infinite sets?](combinatorics.md#ramsey)
3. **What makes a single sequence random?** 2 atoms.
   - *Needs, traced:* [Are there problems that do not help each other?](#degrees) · [What does a program not know about programs?](#one-argument)

<a id="undecidable-math"></a>

### Which ordinary mathematical questions admit no procedure?

1. **Which sets of numbers can one equation describe?** 3 atoms.
   - *Needs, traced:* [When does it repeat?](numbers.md#continued) · [What do rings of beads know about prime numbers?](groups.md#fixed-points) · [What can a theory of arithmetic not prove about itself?](#one-argument) · [What does a program not know about programs?](#one-argument)
2. **What can a finite list of words hide?** 4 atoms.
   - *Needs, traced:* [What can a theory of arithmetic not prove about itself?](#one-argument) · [Which sets of numbers can one equation describe?](#undecidable-math)

## Infinite sets

How large, in what order, and at what price.

<a id="sizes"></a>

### When do two infinite sets have the same size?

1. **What fits into a list?** 7 atoms.
2. **How are two injections turned into a bijection?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice) · [What is missing between the fractions?](analysis.md#line-gaps) · [What fits into a list?](#sizes)
3. **What is always larger?** 3 atoms.
   - *Needs, traced:* [Do points see everything?](categories.md#arrows-first) · [What does it take to name a function?](categories.md#functions-objects) · [How are two injections turned into a bijection?](#sizes)

<a id="choice"></a>

### What does it cost to choose?

1. **In how many forms does choice appear?** 8 atoms.
2. **What does choice make that nobody can show?** 6 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice)
3. **Which theorems of other fields are choice in disguise?** *(bridge)* 4 atoms.
   - *Needs, traced:* [Why is there always a basis?](linear.md#basis) · [How do local facts become finite ones?](topology.md#compact) · [Can a space be found again in its ring of functions?](rings.md#ideal-points) · [What does a choice function give?](#maps)
   - Joins: [What does compactness let one do?](topology.md#compact) · [What shape do the prime ideals of a ring make?](rings.md#spectrum) · [What does a choice of basis let one say, and what does it hide?](linear.md#basis)

<a id="order-laws"></a>

### What can be said when things are only compared?

1. **What does every closed family of sets share?** 9 atoms.
2. **What are the parts and quotients of an order?** 8 atoms.

<a id="ordinals"></a>

### How does one count beyond the finite?

1. **What is an ordinal?** 5 atoms.
2. **What does an uncountable order allow?** 6 atoms.
   - *Needs, traced:* [What is an ordinal?](#ordinals)
3. **What do the axioms make of the continuum in the plane?** *(tangent)* 2 atoms.
   - *Needs, traced:* [How rigid is such a function?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What is an ordinal?](#ordinals)

<a id="real-sets"></a>

### Which sets of real numbers behave well, and why?

1. **How are Borel sets made?** 4 atoms.
   - *Needs, traced:* [What is an ordinal?](#ordinals)
2. **Do they have the size one hopes for?** 4 atoms.
   - *Needs, traced:* [How are two injections turned into a bijection?](#sizes)
3. **What do infinite games decide?** 3 atoms.

<a id="forcing"></a>

### How can a new set be added to a universe?

1. **What do dense sets ask of a filter?** 4 atoms.
   - *Needs, traced:* [What does choice make that nobody can show?](#choice)
2. **What does Martin's axiom decide?** 4 atoms.
   - *Needs, traced:* [What does choice make that nobody can show?](#choice) · [How does a condition decide a formula?](#forcing) · [What do dense sets ask of a filter?](#forcing) · [What is length for a complicated set?](analysis.md#measure)
3. **How does a condition decide a formula?** 6 atoms.
   - *Needs, traced:* [What do dense sets ask of a filter?](#forcing)
4. **Which universe holds nothing that it need not hold?** 2 atoms.
   - *Needs, traced:* [How large can models be?](#compactness) · [How are two injections turned into a bijection?](#sizes)
