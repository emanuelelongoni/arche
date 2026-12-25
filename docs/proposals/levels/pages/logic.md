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
   - *Leads to* [What is a sheaf?](topology.md#sheaves): On open pieces, continuous and differentiable functions can be glued like maps, and bounded functions cannot. The statement for sets is the model of the definition of a sheaf.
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

From counting. A first element, a next one for each, and no way back: this describes the natural numbers completely, and sums, products and order are defined from it. Integers are differences, written as pairs of natural numbers, and rational numbers are quotients, written as pairs of integers. In both cases pairs with the same value are declared equal. A real number is what a sequence of fractions approaches when its members come together, and sequences that approach the same are declared equal. Each step repairs something that could not be done before, and the last one closes the gaps in the line.

*What belongs here.* A reading belongs if it makes a number system or shows what a proof by induction may do. What the integers have to say about divisibility belongs to the numbers, and what follows from the absence of gaps to the inquiry on the line.

1. **What are the natural numbers, if all we know is what comes next?** **Exists:** `dev.set.numbers.recursion.postman`. 3 atoms.
   - *Answer:* A first element, a successor for each element, no return and nothing left over. These few postulates fix the natural numbers up to the names of the elements. They also allow to define a sequence by its first value and a rule for the next. This is less obvious than it looks: on a circle, induction holds and such a definition can contradict itself.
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
   - *Leads to* [In how many forms does choice appear?](#choice): Sets other than the natural numbers can be ordered so that every nonempty part has a least element. Then the same proofs work beyond the finite numbers.
   - *Leads to* [What does a choice function give?](#maps): A least element is a choice that needs no axiom.
   - *Leads to* [Why does one generator for every ideal make factorisation unique?](rings.md#unique-factorisation): To find a prime divisor one goes down from divisor to divisor, and must stop. For polynomials with rational exponents one need not stop: $X = X^{1/2}X^{1/2}$, and so on for ever. That page finds a condition under which every descent ends.
   - *For the writer:* The problem `x.set.numbers.stamps` carries the reading: do the first part together with the statement on strong induction, and let the reader find what is missing in part (c). Show each of the three forms on one example, that every number greater than $1$ is divisible by a prime. The false claim in the text is about numbers, and the birthdays are the same argument. Return to the birthdays when the mistake is found. It breaks at the step from one to two, where nobody is in the middle.
4. **What is a negative number, and what is a fraction?** **Exists:** `dev.set.numbers.pairs.minus-times-minus`. 2 atoms.
   - *Answer:* A class of pairs. The pair $(2, 5)$ stands for the difference $2 - 5$, and $(3, 6)$ for the same one. Fractions are made in the same way from pairs of integers. The rules of calculation are chosen so that the old laws stay true, and what has to be proved is that they do not depend on the pair. The rational numbers are the smallest number system in which one can add, subtract, multiply, divide and compare.
   - *Opening:* Why is minus times minus plus? Nobody can show you minus two apples, let alone multiply them. But if $-1$ is only a name for "$0 - 1$, or $1 - 2$, or $2 - 3$", the answer is a calculation with the numbers that you count with.
   - *Afterwards the reader can* calculate with integers and fractions as classes of pairs
   - *Afterwards the reader can* check that a rule for pairs gives a rule for numbers, and find rules that do not
   - *Afterwards the reader can* say why a denominator must not be zero, at the place in the proof where it matters
   - *Needs* [Why is $m + n = n + m$?](#numbers): The proofs cancel equal terms in sums of natural numbers.
   - *Needs* [What does a map forget?](#maps): Integers and rational numbers are classes, and the rules must be well defined.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): Among the natural numbers adding $1$ cannot be undone. The integers are made from pairs of natural numbers so that every number has a negative. With addition they satisfy all the laws of a group.
   - *For the writer:* One idea does both constructions: write down the question as a pair, and declare two questions equal if they should have the same answer. The picture is the grid of pairs $(m, n)$, where the integers are the diagonals, and the grid of pairs $(a, b)$, where the rational numbers are the lines through the origin, without the horizontal one. The laws of a ring and of a field are for proving a rule once and using it everywhere. Prove from them that $x \cdot 0 = 0$ and $(-x)(-y) = xy$. Give the check for sums of integers in full, the check for products as a computation to follow with a pencil, and leave the rest as routine. Problem to use: `x.set.numbers.wrong-sum`. That zero may be a denominator is refuted where the proof of transitivity cancels the middle denominator.
5. **What is missing between the fractions, and how is it added?** **Exists:** `dev.set.numbers.reals.three-dots`. 4 atoms.
   - *Answer:* Some sequences of fractions come closer and closer together and approach no fraction. If every such sequence is declared to be a number, and sequences that approach each other the same number, then the gaps are filled and no new ones appear. The result is an ordered field in which every nonempty set with an upper bound has a least one.
   - *Opening:* Is $0.999\ldots$ equal to $1$, or a little less? Most people have an opinion. Before one can decide, one has to say what the three dots stand for, and that means to say what a real number is.
   - *Afterwards the reader can* show that a set of rational numbers has no least upper bound among the rational numbers
   - *Afterwards the reader can* decide whether two sequences of fractions define the same real number
   - *Afterwards the reader can* calculate with real numbers through sequences, and say why one may divide
   - *Needs* [What is a negative number, and what is a fraction?](#numbers): The members of the sequences are rational numbers, and the laws of an ordered field are the same.
   - *Needs* [What does a map forget?](#maps): A real number is a class of sequences of fractions. Two of them are related if their differences tend to $0$. Sums and products are defined with representatives, so one has to show that the result does not depend on them.
   - *Needs* [What can a proof by induction use?](#numbers): The nearest fraction with a given denominator is found by a least element.
   - *Leads to* [When does repeating a step lead to a solution?](analysis.md#contraction): There one repeats a step that shrinks all distances by one factor $q<1$, and the places visited form a list that settles. Among the fractions the walk $2,\tfrac32,\tfrac53,\tfrac85,\dots$ closes in on a hole. In a complete space there is always a point to arrive at.
   - *For the writer:* The order of the page: $\sqrt2$, which is approached by fractions and is none; the set of fractions without a least upper bound, and what a least upper bound is for, namely to turn "approached from below" into a number; the construction; the answer to the opening; and only then the proofs. Speak of an ordered field first and of the real numbers when they have been made. The proof has two main points. A Cauchy sequence that is not a null sequence stays away from zero, so one can divide. And a sequence of real numbers can be followed by a sequence of fractions, so the process need not be repeated. That four descriptions of completeness agree has a long proof. The construction needs the part from (d) to (a), which halves an interval again and again. Show it, and put the rest at the end. An interval is closed if its ends belong to it, and intervals are nested if each lies in the one before. The argument for $0.999\ldots < 1$ breaks where it passes from all members to the limit.
6. **What must one remember about the real numbers?** **Exists:** `dev.set.numbers.unique.three-books`. 3 atoms.
   - *Answer:* Only that they are an ordered field in which every nonempty set with an upper bound has a least one. From this follow the square roots, the fact that no number is larger than all natural numbers, and the decimals. And two systems with this property differ only in the names of their elements. So one may forget how they were made.
   - *Opening:* One book makes the real numbers from sequences of fractions, another cuts the line of fractions into two parts, a third writes infinite decimals. Do the three books speak of the same numbers? How could one ever check?
   - *Afterwards the reader can* prove that a number exists by describing the set of numbers below it
   - *Afterwards the reader can* say which properties of the real numbers may be used without knowing how they were made
   - *Afterwards the reader can* find the numbers with two decimal expansions
   - *Needs* [What is missing between the fractions, and how is it added?](#numbers): There is a complete ordered field.
   - *Needs* [What is a negative number, and what is a fraction?](#numbers): Every ordered field contains the rational numbers.
   - *Helped by* [What are the natural numbers, if all we know is what comes next?](#numbers): There the same was shown for the natural numbers.
   - *Leads to* [What is missing between the fractions?](analysis.md#line-gaps): Two more things follow from the one line about least upper bounds. A rising sequence of real numbers with an upper bound converges, and closed intervals, each of which contains the next, have a common point. So both hold in all three books.
   - *Leads to* [What is compactness, and what does it build?](#compactness): There a structure is built that satisfies every sentence about single numbers that is true of $0,1,2,\dots$, and yet has an element above all of these. Our one line leaves no such freedom, because it speaks of sets of numbers.
   - *For the writer:* Mention the cuts of the fractions into two parts and the infinite decimals as two other ways to make the numbers, and say that the uniqueness theorem settles the question of the opening. For the square root of a, the picture is a square that is a little too small or a little too large. In the uniqueness proof a real number is known from the fractions below it. Square roots are needed at its end, to see that a map that respects sums and products also respects the order, since the positive numbers are the squares of the others. This is an idea that returns: what looks like an additional structure may be hidden in the calculation. Problem to use: `x.set.numbers.two-decimals`.

<a id="sentences"></a>

### What is a sentence, and when is it true?

A sentence is built from fixed symbols by fixed rules, and it says nothing until a structure gives the symbols a meaning. Then its truth can be computed from the truth of its parts. The same sentence may be true in one structure and false in another. What two structures with the same shape have in common, every sentence shares. And a proof is a chain of rules that lead from true sentences to true ones, whatever the structure is.

*What belongs here.* A reading belongs if it says what formulas, truth or proofs are, or what follows directly from these definitions. That every sentence without a counterexample has a proof belongs to the inquiry on truth and provability, and what can be built from the finiteness of proofs to the one on compactness.

1. **What do "and", "or", "if" and "not" mean?** **Exists:** `dev.logic.sentences.values.four-cards`. 1 atoms.
   - *Answer:* Each is a table. The value of a combined statement depends only on the values of its parts. An implication is false only if its first part is true and its second false, and so it is not the same as its converse. Whatever table one writes down, "and", "or" and "not" are enough to express it, and even a single sign is.
   - *Opening:* Four cards lie on the table: E, K, 4, 7. Each has a letter on one side and a number on the other. Someone says "if there is a vowel on one side, there is an even number on the other". Which cards must be turned to check this?
   - *Afterwards the reader can* compute the value of a formula, and show by a table that two formulas are equivalent
   - *Afterwards the reader can* deny an implication, and tell it from its converse
   - *Afterwards the reader can* find a formula for a given table
   - *Helped by* [What does a map do to the subsets of a set?](#maps): A statement about the elements of a set is a map to the set with the two truth values.
   - *Leads to* [What are the rules of proof?](#truth): For formulas without quantifiers a table decides what is true. The surprising theorem is that a few axioms and one rule produce exactly these formulas.
   - *Leads to* [Do its values determine a polynomial?](rings.md#polynomial-choices): Read $1$ and $0$ as numbers modulo $2$. Then the proof by halves writes every table as a polynomial, $pA_1 + (1-p)A_0$. There the same step shows that over any finite field every function is a polynomial, and why this fails over an infinite one.
   - *For the writer:* Return to the cards after the table for "if": only E and 7 can refute the claim, since only a true first part with a false second part does. The definition of "if" is for saying "for every n: if … then" with one meaning in all cases. Name the laws of De Morgan for the denial of "and" and "or", and let the reader check them by tables. Problem to use: `x.logic.sentences.one-sign`. The tempting step from an implication to its converse breaks in the row where the first part is false. That this is the most frequent error in proofs may be said.
2. **When is a sentence true?** **Exists:** `dev.logic.sentences.truth.square-is-two`. 2 atoms.
   - *Answer:* When the structure in which it is read makes it true. A language fixes the symbols, terms name elements, and formulas are statements about them. A structure gives the symbols a meaning, and truth is defined along the way in which the formula is built. It depends only on the variables that are free. A term may be put in place of a variable, if none of its variables gets caught.
   - *Opening:* "There is a number whose square is two." True or false? It is the wrong question, and saying why takes the whole page.
   - *Afterwards the reader can* read a formula, and tell its free variables from its bound ones
   - *Afterwards the reader can* decide whether a sentence is true in a given structure by following the definition
   - *Afterwards the reader can* insert a term into a formula without changing what is said
   - *Needs* [What do "and", "or", "if" and "not" mean?](#sentences): Formulas are combined with the same signs, by the same tables.
   - *Needs* [What can a proof by induction use?](#numbers): A formula is built from simpler ones in finitely many steps. A claim about all formulas is proved by strong induction on the number of steps. For each formula one may use that the claim holds for its parts.
   - *Leads to* [What do adding, shuffling and turning have in common?](groups.md#group-laws): The laws of a group are three sentences, and a group is a structure in which they are true.
   - *For the writer:* Draw one formula as a tree, with the terms at the leaves, and compute its truth from the leaves to the root. The signs $+$ in a formula and $+$ on the real numbers are different things: one is a mark on paper, the other a map. Say this once, clearly. The definition of truth looks as if it said nothing, since "and" is explained by "and". What it gives is that sentences become objects about which one can prove theorems. The two theorems have proofs of the same kind. Show the first in full and of the second only the step in which the condition is used. The integral with a caught variable is an example of the same accident that readers have met.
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
   - *Leads to* [What is compactness, and what does it build?](#compactness): The converse fails. There are structures with the same true sentences as the natural numbers that are not isomorphic to them.
   - *Leads to* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): A point that a symmetry moves cannot be singled out by a description. Shifts move every integer, so the order alone does not name a zero. Take a group with more than one element and remember only how it moves its own elements. Then no element can be singled out as the origin.
   - *For the writer:* Answer the telephone question with complex conjugation. The complex numbers may be used here as pairs of real numbers with the usual product. If the reader has not met them, take the ordered integers and ask for the number $0$. This is one of the ideas that return everywhere: the symmetries of a structure and what can be said in it determine each other as far as they can. In the false claim the counting argument is the one by which Cantor showed that there are more sets of numbers than numbers. The theorem on four squares is quoted.
5. **What is a proof?** **Exists:** `dev.logic.sentences.rules.every-number-is-zero`. 1 atoms.
   - *Answer:* A finite chain of lines, each obtained from earlier ones by a rule. For each sign there are rules to prove a statement with it and rules to use one, and there is the proof by contradiction. They are the steps that everybody makes in proofs. Each leads from true lines to true lines in every structure. So one structure in which a sentence fails shows that it has no proof.
   - *Opening:* Assume that $x$ is zero. Then $x$ is zero. As $x$ was arbitrary, every number is zero. Which word is wrong?
   - *Afterwards the reader can* write a short derivation, and say in words what each step does
   - *Afterwards the reader can* name the condition on variables that a wrong proof violates
   - *Afterwards the reader can* show that a sentence cannot be derived, by giving a structure
   - *Needs* [When is a sentence true?](#sentences): The rules for quantifiers insert terms, and soundness speaks of truth in structures.
   - *Needs* [What changes if "every" and "some" change places?](#sentences): The example derives one order of the quantifiers from the other.
   - *Leads to* [What are the rules of proof?](#truth): Are there enough rules? For formulas without quantifiers the inquiry on truth proves that whatever is true in all cases can be derived.
   - *Leads to* [Why does a consistent theory have a model?](#truth): The same for sentences with quantifiers is Gödel's completeness theorem.
   - *Leads to* [How does one show that an equation does not follow?](algebra.md#laws): The rules never lead from true to false, and the page reports the converse without proof. For sentences that are only equations the converse is proved there in a few lines. The terms themselves form a world in which exactly the derivable equations are true.
   - *For the writer:* Put each rule beside the sentence that one writes in a proof: "assume", "let x be arbitrary", "there is such an x, call it c", "we distinguish two cases". The rules are for checking a proof without understanding it, and for proving theorems about all proofs. The opening is the false claim. It breaks at "arbitrary": something had been assumed about $x$. The completeness theorem is stated and not proved. Problem to use: `x.logic.sentences.derivable`. Its third sentence is a famous one: in every room with somebody in it there is a person such that, if this person wears a hat, everybody does.

<a id="proof-objects"></a>

### What is a proof, when it is itself an object?

An element of a type. A statement is read as the type of its proofs. A proof of "and" is a pair, a proof of "or" names a side, and a proof of "if" is a function. "For every" becomes a function whose values lie in changing types, and "there is" a pair that contains the example. An equation is a type too, and it may have more than one element. So one may ask of two proofs whether they are equal.

*What belongs here.* A reading belongs if it explains a kind of type or what its elements prove. That typed computations end, and what this says about proofs, belongs to the inquiry on proofs and programs, and spaces read as types to topology.

1. **What does a proof of "and", "or" and "if" consist of?** **Exists:** `dev.logic.objects.evidence.name-the-numbers`. 2 atoms.
   - *Answer:* Of parts that can be used. From a pair one takes its members, from a proof of an alternative the side and its proof, and a function is applied. With this reading the rules of proof become rules for making and using terms. One classical rule has no term: nobody can hand over a proof of "p or not p" without knowing p. An order with a third value between false and true shows this.
   - *Opening:* There are irrational numbers $a$ and $b$ for which $a^b$ is rational. Look at $c=\sqrt2^{\sqrt2}$. If $c$ is rational, we are done. If not, $c^{\sqrt2}=2$ is rational, and we are done as well. Now name the two numbers.
   - *Afterwards the reader can* write a proof of a formula as a term, and say what formula a given term proves
   - *Afterwards the reader can* compute with pairs, choices of a side and functions
   - *Afterwards the reader can* show with values in a Heyting algebra that a formula has no proof without the excluded middle
   - *Needs* [What is a proof?](#sentences): The rules of proof for the signs are read here as rules for terms.
   - *Needs* [How is a map known by its parts?](#maps): Pairs and disjoint unions of sets have the same rules.
   - *Leads to* [What does an intuitionistic proof give?](#cut): There the values are replaced by states of knowledge that grow, and it is proved that every proof of an alternative decides it.
   - *Leads to* [When must a computation end?](#proofs-programs): If a proof is a program, does it stop? For simple types it always does.
   - *Leads to* [What is left of distance when only the open sets are kept?](topology.md#opens): The open sets of any space can serve as values of statements. "And" is the intersection, "or" is the union, and "if $U$, then $V$" is the largest open set whose intersection with $U$ lies in $V$. It is a union of open sets.
   - *For the writer:* The proof in the opening is correct and names no numbers. This is the use of the excluded middle that the reading is about. Return to it after the theorem, whose text has two numbers that do the same. Put the table of rules beside the rules of `logic.sentences.rules`. The definition of Heyting algebras is for one purpose here: to show that something has no proof. The three values are enough for two of the formulas, and the open sets are needed for the third. The words partial order, greatest lower bound and least upper bound are explained in one line each; lane w2 defines them in general. Of the proof of completeness show the first step in full and of the second only the line about "if". The tempting claim is that a formula which is true for all truth values has a proof by these rules. It is refuted by the third value; `logic.lambda.false-classical` says the same with states of knowledge. Problem to use: `x.logic.typed.which`.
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
   - *Leads to* [What does an intuitionistic proof give?](#cut): A theorem there says that a proof of existence without assumptions always contains an example.
   - *Leads to* [How many coordinates may an open set restrict?](topology.md#gluing-spaces): The machine that must answer after finitely many members can only sort sequences by sets that are open in the product. The set "a $1$ somewhere" is open, and "noughts only" is not. So no such machine tells them apart.
   - *For the writer:* The definition answers the opening: each answer lies in its own set, and the pairs of a number and its list form one set for all. Say that a proof for every number is a function on the numbers, and that induction is the rule for such functions. That a proof of "not all" gives no example is the point at which this logic and the classical one differ.
3. **In how many ways can two things be equal?** **Exists:** `dev.logic.objects.identity.finger-on-the-corner`. 2 atoms.
   - *Answer:* There is one rule for equations: what holds for x, x and the trivial proof holds for all x and y and all proofs that they are equal. From it follow symmetry, transitivity and the replacement of equals by equals. It does not follow that two proofs of the same equation are equal. The proofs may form any group.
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
   - *Leads to* [Which orders have no infinite bad sequence?](#strength): Induction over trees with infinitely many branches is much stronger than induction over numbers.
   - *Leads to* [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory): Each tree is a leaf, or a fork with two trees, in one way only. Read as a count this is an equation, $C = 1 + X C^2$, where $X$ marks a fork. Its solution counts the trees with $n$ forks.
   - *For the writer:* Answer the opening with the reading in which every type is empty or a point. All rules hold there, and zero and one are the same. Compare it with the circle in `numbers/counting-on`, on which induction holds as well. Then show what a universe adds. The first definition collects all rules, and here only the type of small types in it is new. The definition of inductive types is for having one rule instead of a new one for every type. The example with lists shows why the transport is needed in ordinary programs. Problem to use: `x.logic.typed.two`, whose second part surprises even people who write programs.
5. **Is there a type of all types?** **Exists:** `dev.logic.objects.universes.bound-into-itself`. 1 atoms.
   - *Answer:* No. If there were one, one could build a tree that has every tree as a branch, and so itself. But no tree is one of its own branches, as an induction shows. One therefore works with a sequence of universes, each an element of the next.
   - *Opening:* A catalogue may list catalogues, and among them itself: one only has to print its own title. A tree is built from its branches. Can a tree be one of its own branches?
   - *Afterwards the reader can* say what a universe is for, and write a family of types as a function
   - *Afterwards the reader can* prove by induction that no tree is its own branch
   - *Afterwards the reader can* explain why the types that speak about all types of a universe lie in the next one
   - *Needs* [Which types can be given by saying how their elements are made?](#proof-objects): The type of trees is given by its constructor.
   - *Leads to* [Why does a consistent theory have a model?](#truth): A reading of the rules in sets shows that they are free of contradiction, if there are large enough sets. What a model shows, and what it needs, is the subject there. The two situations are only alike.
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
   - *For the writer:* Say clearly what is a definition, what is an axiom and what is a theorem. The definition of univalence costs nothing, the axiom is an addition to the rules, and that it does not lead to a contradiction is a theorem of Voevodsky that is quoted. The witness ends with a small universe in which the axiom holds: sets of numbers with the bijections as equalities. It continues the groupoids of the reading on equality. The proof assistant that checked this library does not have the axiom, and in it any two proofs of an equation are equal.

## Languages and structures

What a sentence can and cannot see.

<a id="truth"></a>

### Why does everything that is true in every structure have a proof?

1. **What are the rules of proof?** 2 atoms.
2. **Why does a consistent theory have a model?** 3 atoms.
   - *Needs, traced:* [How does one go back and forth?](#categorical) · [In how many forms does choice appear?](#choice) · [How large can models be?](#compactness) · [What are the rules of proof?](#truth)

<a id="compactness"></a>

### What does the finiteness of proofs force on infinite structures?

1. **What is compactness, and what does it build?** 3 atoms.
   - *Needs, traced:* [Is the compactness of logic the compactness of spaces?](#compactness) · [How does an ultraproduct prove it again?](#compactness)
2. **How does an ultraproduct prove it again?** 3 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice) · [Is the compactness of logic the compactness of spaces?](#compactness)
3. **How large can models be?** 1 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness) · [How are two injections turned into a bijection?](#sizes)
4. **Why do injective polynomial maps hit everything?** *(bridge)* 3 atoms.
   - *Needs, traced:* [Is there a field where nothing is missing?](fields.md#adjoin) · [In how many forms does choice appear?](#choice) · [What is compactness, and what does it build?](#compactness) · [How are two injections turned into a bijection?](#sizes) · [Why does a consistent theory have a model?](#truth)
   - Joins: [How many free parameters does a field have?](fields.md#transcendence)
5. **Which properties of a group are decided by its finitely generated subgroups, and which cannot be said in sentences?** *(bridge)* 2 atoms.
   - *Needs, traced:* [What is compactness, and what does it build?](#compactness) · [What are the modules over a principal ideal domain?](rings.md#pid-modules)
   - Joins: [What do the laws of a group already force?](groups.md#group-laws) · [Why does everything that is true in every structure have a proof?](#truth)
6. **Is the compactness of logic the compactness of spaces?** *(bridge)* 8 atoms.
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
   - *Needs, traced:* [What does it take to name a function?](categories.md#functions-objects) · [How are two injections turned into a bijection?](#sizes) · [Do all the maps into a thing together determine it?](categories.md#through-maps)

<a id="choice"></a>

### What does it cost to choose?

1. **In how many forms does choice appear?** 8 atoms.
2. **What does choice make that nobody can show?** 6 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](#choice)
3. **Which theorems of other fields are choice in disguise?** *(bridge)* 4 atoms.
   - *Needs, traced:* [Why is there always a basis?](linear.md#basis) · [Is a limit of solvable problems solvable?](topology.md#compact) · [Can a space be found again in its ring of functions?](rings.md#ideal-points) · [What does a choice function give?](#maps)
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
   - *Needs, traced:* [How much of such a function decides all of it?](analysis.md#holomorphic) · [What does a circle know about its inside?](analysis.md#holomorphic) · [What is an ordinal?](#ordinals)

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
