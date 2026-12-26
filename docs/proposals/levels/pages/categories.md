<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Category theory

A turntable. It has few theorems of its own at the start; other trees are placed on it and turned.

## First words

Categories, functors and universal properties, from the beginning.

<a id="through-maps"></a>

### What can be seen of a thing through its maps?

Nothing that differs between isomorphic things. And if all maps into a thing are known, with their composition, then so is the thing, up to isomorphism. A category keeps the things, the maps between them and how maps are composed, and forgets what the things are made of. Being the same becomes a statement about maps: there is one that can be undone. Injective and surjective become statements about cancelling, which agree with the old ones for sets and not everywhere. A thing with only its maps to itself is a monoid, and a group if each of them can be undone.

*What belongs here.* A reading belongs if it needs no more than objects, arrows and composition, and shows what a familiar notion becomes in this language. Maps between categories belong to the next inquiry, and objects described by a best map belong to the one after it.

1. **What must maps do before one can reason with nothing else?** **Exists:** `dev.cat.products.arrows.one-after-another`. 5 atoms.
   - *Answer:* They must have ends, one must be able to put them after one another without brackets mattering, and each thing needs a map that changes nothing. That is a category. For sets with structure two checks are enough, and most subjects begin with such a category. But the arrows may also be matrices, relations or the comparisons of an order. How arrows are composed is part of the data and cannot be read off a list of arrows.
   - *Opening:* A birthday takes 2 cakes and 1 loaf, a cake takes 3 eggs and a loaf 1. How many eggs does a birthday take? Whoever answers has multiplied rows by columns, a rule that nobody would guess. It says which one table does the work of two, one after the other.
   - *Afterwards the reader can* decide whether given objects and arrows form a category, and name the condition that fails if they do not
   - *Afterwards the reader can* turn an order into a category, and say what its composition and identities are
   - *Afterwards the reader can* give two categories with the same objects, arrows and identities that differ in one composite
   - *Afterwards the reader can* prove that an object has only one identity arrow
   - *Needs* [What do adding, shuffling and turning have in common?](groups.md#group-laws): Composition of maps, and what a neutral element does.
   - *Helped by* [What does an isomorphism keep?](groups.md#homs): Groups and homomorphisms form a category, because one homomorphism after another respects products again. The isomorphisms of this category are the homomorphisms that are bijections.
   - *Leads to* [What must a construction do to maps?](#same-everywhere): Maps between categories.
   - *Leads to* [Why does every road lead to the same reduced matrix?](linear.md#elimination): Row operations turn a matrix $A$ over a field into $B$ exactly if $B = PA$ with an invertible matrix $P$. In the category of matrices this says that $B$ is $A$, followed by an isomorphism.
   - *Leads to* [What is a group, seen from further away?](#through-maps): What is a category with a single object?
   - *For the writer:* Facts from elsewhere that the page may use: functions between sets and their composition, what a homomorphism of groups is, and that a matrix acts on columns. For matrices take real numbers. The atom allows a commutative ring, a word that belongs to rings. Relations are composed through a middle element. The picture: three columns of points joined by lines, where a way through the middle column gives one line of the composite. Problems: x.cat.maps.is-it-a-category, and x.cat.group.one-object as a first look ahead, for which the word monoid is defined here. Of the statement on concrete categories the page shows only the first part. The other parts speak of functors, which come in the next inquiry. Leave the size of the collection of objects to one sentence with a link to the inquiry on size.
2. **When are two things the same?** **Exists:** `dev.cat.iso.concrete.there-and-back`. 5 atoms.
   - *Answer:* When an arrow between them can be undone on both sides. For sets and groups a bijective arrow is enough. For spaces and orders it is not, because the inverse function need not be allowed. A round trip that ends well in one direction only proves less.
   - *Opening:* Send the divisors 1, 2, 3, 6 of 6 to the divisors 1, 2, 4, 8 of 8. Every divisor is reached once, and whatever divides goes to what divides. Are the two orders the same? The way back sends 2 and 4 to 2 and 3. Can this happen to groups?
   - *Afterwards the reader can* prove that an arrow with a left inverse and a right inverse is an isomorphism, and that the inverse is unique
   - *Afterwards the reader can* decide whether a bijective arrow is an isomorphism in a given category of sets with structure
   - *Afterwards the reader can* explain why homomorphisms need no condition on the inverse, and continuous maps do
   - *Afterwards the reader can* find an arrow with a left inverse that is not an isomorphism
   - *Needs* [What must maps do before one can reason with nothing else?](#through-maps): Composition and identities, in which the definition is written.
   - *Helped by* [What does an isomorphism keep?](groups.md#homs): The case of groups, with what an isomorphism keeps.
   - *Helped by* [What is left of distance when only the open sets are kept?](topology.md#opens): Wind the interval $0 \le t < 1$ once round a circle. This map is a continuous bijection, but the way back is not continuous: the points with $t < \frac12$ form an open set of the interval, and their images form no open set of the circle.
   - *Leads to* [What is a group, seen from further away?](#through-maps): The isomorphisms between two isomorphic objects are as many as the symmetries of either. None of them is the first.
   - *Leads to* [Can one see without elements that a map is injective?](#through-maps): An isomorphism can be cancelled on both sides. Is the converse true?
   - *For the writer:* The opening is part 3 of cat.cancel.unbalanced-functions. The page may show the wrapped interval and prove the refuted claim with the two topologies on two points, which needs nothing but the definition of continuous. The picture: the interval wound round the circle, with a small arc through the joint whose inverse image falls into two pieces. The tempting argument for spaces breaks where the inverse function is said to be continuous because it is a function. For groups that step is a computation: $f(r(a)r(b))=ab$. If the wrapped interval is shown, say first which subsets of the interval and of the circle are open. Problems: x.cat.maps.two-out-of-six, and part (b) of x.cat.iso.composites-and-one-sided-inverses. Part (a) is proved on the page. The words vector space and linear occur in one example, which may be left out.
3. **Can one see without elements that a map is injective?** **Exists:** `dev.cat.cancel.iso-criteria.what-decides`. 9 atoms.
   - *Answer:* Among sets, yes: injective functions are those that can be cancelled when they come last, and surjective ones those that can be cancelled when they come first. The two definitions are one definition read in both directions, and this is the first duality. In other categories cancelling is its own notion. The whole numbers among the fractions can be cancelled on both sides although they are not all of them. For groups epic still means surjective, but this needs a construction.
   - *Opening:* Send each positive fraction to an element of a group, so that products go to products. The values at $1,2,3,\ldots$ decide all others, since the value at $\frac12$ must undo the value at $2$. So the inclusion of the whole numbers behaves like a surjective map, and it misses almost everything.
   - *Afterwards the reader can* prove that monic means injective and epic means surjective for sets
   - *Afterwards the reader can* decide which arrow of a composite inherits monic, and which inherits epic
   - *Afterwards the reader can* pass from a statement to its dual by reversing arrows, and say what that proves
   - *Afterwards the reader can* give arrows that are monic and epic and not isomorphisms
   - *Needs* [When are two things the same?](#through-maps): Isomorphisms, with which cancelling is compared.
   - *Helped by* [What must maps do before one can reason with nothing else?](#through-maps): The words monoid and concrete category.
   - *Leads to* [What does turning all the arrows round prove?](#forgetting): The exchange of monic and epic, made into a principle.
   - *Leads to* [Do all the maps into a thing together determine it?](#through-maps): Cancelling tests two arrows at a time. What do all arrows together know?
   - *For the writer:* Nine statements, but the page proves only four. The statement on epimorphisms of groups is quoted with its idea (let the group move the cosets of the image and leave one more point fixed, and compare with the same action after that point and the coset of the neutral element are exchanged) and a link, because its proof is a page of its own. Name duality here as an idea that returns with dual spaces, annihilators and polarities, and say that this one is exact: each proof in all categories has a mirror image. Of a monoid recall that it is like a group, but inverses are not required. The proof on isomorphisms uses the statement cat.cancel.loop. It is the dual of the one on retractions, so state it in the text as the first use of duality. A section goes from the target back to the source; keep the letter $s$ for the arrow that comes first. The picture: a fork of two parallel arrows before $f$, and the same picture in a mirror. The tempting argument for the first refuted claim breaks where a function that differs only outside the image is taken: in the category of monoids it is not an arrow. Problems: x.cat.cancel.epic-rules and x.cat.cancel.even-integers.
4. **Do all the maps into a thing together determine it?** **Exists:** `dev.cat.maps.known-by-maps.ask-the-identity`. 4 atoms.
   - *Answer:* Yes, up to isomorphism, if one knows not only the maps but also how they are composed. A matching of the maps that respects composition comes from exactly one isomorphism, the partner of the identity. If one knows only how many maps there are from each object, two objects that are not isomorphic may agree. Finite groups are a case where counting is enough after all.
   - *Opening:* A group with eight elements is hidden. You name groups, and are told how many homomorphisms go from each of them to the hidden one. From the integers there are eight, from the group with two elements there are six. That decides it. Can one always win, and from where does one have to look?
   - *Afterwards the reader can* build the isomorphism from a matching of maps, by asking for the image of the identity
   - *Afterwards the reader can* tell a matching that respects composition from a mere count
   - *Afterwards the reader can* say why one entry of the matching, the one at the identity, gives all the others
   - *Needs* [When are two things the same?](#through-maps): The conclusion is an isomorphism.
   - *Helped by* [Can one see without elements that a map is injective?](#through-maps): The language of testing an arrow by arrows put before it.
   - *Helped by* [What are all the homomorphisms out of a cyclic group?](groups.md#homs): The maps from the integers into a group are its elements.
   - *Leads to* [How much can a rule hide if it must agree with all maps?](#arrows-first): The same argument for every functor to sets. This is Yoneda's lemma.
   - *Leads to* [What does a product know of its factors?](#uniqueness): A product is described by the maps into it, and this theorem says why that is enough.
   - *Leads to* [May a common factor be cancelled?](groups.md#direct): For finite groups $A \times G \cong B \times G$ implies $A \cong B$. Count the homomorphisms from any finite group into both sides, and divide by the number of those into $G$. So $A$ and $B$ receive equally many, and these numbers determine a finite group.
   - *For the writer:* The proof of the theorem on counts is not given here. It stands with products of groups, and the page says only that it counts injective homomorphisms. The picture: an object in the middle, arrows arriving from all sides, and the loop of the identity drawn heavily. The tempting argument for the refuted claim breaks at one place: from equal numbers one may choose a bijection for each $X$, but the chosen bijections need not respect composition, so the arrow that belongs to the identity need not have an inverse. The hypothesis that all counts are finite makes the claim weaker and it still fails. Problem: x.cat.maps.matchings.
5. **What is a group, seen from further away?** **Exists:** `dev.cat.maps.isomorphisms-torsor.which-does-nothing`. 5 atoms.
   - *Answer:* A category with one object, in which every arrow can be undone. With several objects the same condition gives a groupoid: the objects are things of one kind, the arrows all the ways to match them. The ways to match two isomorphic things are a torsor under the symmetries of either. An action of a group gives such a groupoid, with the orbits as classes of isomorphic points and the stabilisers as symmetries.
   - *Opening:* Three cups fit on three saucers in six ways. Three cups can also change places in six ways. One of the changes of place does nothing. Which of the ways to put cups on saucers does nothing?
   - *Afterwards the reader can* read a monoid as a category with one object, and a group as one in which every arrow is an isomorphism
   - *Afterwards the reader can* find all isomorphisms between two things from one of them, and count them
   - *Afterwards the reader can* translate orbit, stabiliser and coset into the language of a groupoid
   - *Afterwards the reader can* explain why isomorphic things have isomorphic groups of symmetries, and why the converse fails
   - *Needs* [When are two things the same?](#through-maps): Isomorphisms, their composites and inverses.
   - *Needs* [Why are the fibres of an orbit map cosets?](groups.md#fibres): Orbits, stabilisers and the coset of all elements that carry one point to another.
   - *Helped by* [What can one do with points when none of them is zero?](geometry.md#affine): From each point of a plane to each point there leads exactly one shift, so the points form a torsor under the shifts. In the same way the isomorphisms from $A$ to $B$, if there are any, form a torsor under the symmetries of $B$.
   - *Helped by* [What is left of a group if we keep only how it moves itself?](groups.md#fibres): A group that has forgotten its identity.
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): The paths in a space, up to homotopy, form a groupoid. Its groups of symmetries are the fundamental groups, and a path from one base point to another gives a matching of their groups.
   - *Leads to* [What does one gain by choosing a point in every coset?](groups.md#fibres): Let $G$ act on a set, and let $H$ be the stabiliser of a point $x$. The elements that carry $x$ to a given point of its orbit form a coset $gH$. So choosing one for each point is choosing an element in every coset.
   - *Leads to* [Do all the maps into a thing together determine it?](#through-maps): With one object the theorem says which bijections of a group to itself respect multiplication from the right. They are the multiplications from the left.
   - *For the writer:* Torsors are met here for the second time, or for the first if the reader comes from sets. Say it: a set of matchings is a group that has forgotten its identity, and choosing one matching is choosing an origin. The arrows of the category made from a group are its elements, and composition is multiplication in the same order. Write arrows as in the first reading, with the source first, and mention that the atom on the action groupoid writes its triples with the target first. The picture: two sets of three points with the six matchings, and beside it the action groupoid of $S_3$ on three points, three dots with two loops at each and two arrows from each dot to each other one, $18$ arrows in all. The tempting argument in the refuted claim breaks where an arrow between two objects is wanted and only a map between two groups is there. State that finite sets with at least one element are an exception. Problems: x.cat.maps.count-arrows, x.cat.group.one-object.

<a id="same-everywhere"></a>

### When is a construction the same everywhere?

When it agrees with all maps. A construction that can be applied to maps as well as to things, and keeps composition and identities, is a functor. Two constructions are the same if there are isomorphisms between their results that fit together with every map. A choice made for each thing separately usually fails this test. A finite set has as many linear orders as rearrangements, and yet the two are not the same construction. Two categories are the same if one can go there and back up to such isomorphisms, even if one of them has far fewer objects.

*What belongs here.* A reading belongs if it asks what a construction does to maps. How an object is found by a best map belongs to the next inquiry, and adjoint functors and functors represented by an object belong to later ones.

1. **What must a construction do to maps?** **Exists:** `dev.cat.natural.preserves.through-and-back`. 6 atoms.
   - *Answer:* It must send each map to a map between the results, composites to composites, and identities to identities. Then it keeps every equation between composites, so it keeps isomorphisms and round trips. Making a group abelian is a functor. Taking the centre is not, whatever one tries. A functor may still lose what is not an equation: an injective homomorphism can become trivial.
   - *Opening:* Take a group with two elements, put it into the group of all rearrangements of three letters, and come back by the sign. Nothing has happened to it. Its centre has two elements. Where were they on the way?
   - *Afterwards the reader can* check that a rule on objects and arrows is a functor, and name the law that fails if it is not
   - *Afterwards the reader can* prove that no functor has given values on objects, by one well chosen arrow or composite
   - *Afterwards the reader can* decide which properties of an arrow survive every functor, and which can be read back from the image under a faithful one
   - *Afterwards the reader can* read a homomorphism, an action and a monotone map as functors
   - *Needs* [When are two things the same?](#through-maps): Isomorphisms and one-sided inverses, which functors keep.
   - *Needs* [What is a group, seen from further away?](#through-maps): Groups as categories with one object.
   - *Helped by* [Can one see without elements that a map is injective?](#through-maps): Monic arrows, which functors may lose.
   - *Leads to* [What can a functor prove about spaces?](#same-everywhere): A round trip of spaces becomes a round trip of groups. If the second is impossible, so is the first.
   - *Leads to* [Does the order of the factors matter, and how much?](groups.md#solvable): The largest commutative quotient of a group $G$ is $G/G'$, where the commutators $xyx^{-1}y^{-1}$ generate $G'$. A homomorphism sends commutators to commutators. This is why the construction works for maps too.
   - *For the writer:* Begin with the functor from groups to sets, cat.forget.underlying. Of the statement on abelian quotients show parts (a) and (b) here. Part (c) is about natural maps and waits for the next reading. Say what a functor is good for: if $F(A)$ and $F(B)$ are not isomorphic, then $A$ and $B$ are not, and it says something about maps that are not isomorphisms as well. With isomorphisms as the only arrows, the centre is a functor. The picture: two rows, a triangle of arrows above and its image below. The tempting argument for the centre breaks where a homomorphism is restricted to the centre: the image of a central element commutes with the image of the group, not with the whole target. For surjective homomorphisms the restriction works. Facts from elsewhere that the page may use: the sign of a permutation, the derived subgroup with the universal property of the quotient by it (grp.solvable.abelianisation-universal-property), and that $S_3$ has trivial centre and derived subgroup $A_3$. Problem: x.cat.natural.which-are-functors.
2. **What is a rule that works for all groups alike?** **Exists:** `dev.cat.natural.power-maps.a-rule-for-everyone`. 3 atoms.
   - *Answer:* One that agrees with all homomorphisms. Such a family of maps is a natural transformation. The condition is so strong that one can list all of them: only the powers $x\mapsto x^n$, one for each integer $n$. Two functors can give isomorphic results for every object, and still no isomorphism is natural. Rearrangements and linear orders of a finite set show it.
   - *Opening:* Someone wants a rule that sends each element of each group to an element of the same group, and that agrees with every homomorphism. The rule may be as complicated as one likes, and may look at the whole group. How many such rules are there?
   - *Afterwards the reader can* write the condition of naturality for one arrow and test it
   - *Afterwards the reader can* find all natural maps out of a functor for which one object gives all elements
   - *Afterwards the reader can* show that two functors with isomorphic values are not isomorphic, by an arrow that fixes something on one side only
   - *Afterwards the reader can* say why the inverses of natural isomorphisms are natural without a new check
   - *Needs* [What must a construction do to maps?](#same-everywhere): Functors, which are compared here.
   - *Needs* [What are all the homomorphisms out of a cyclic group?](groups.md#homs): A homomorphism from the integers is the choice of one element.
   - *Helped by* [What is a group, seen from further away?](#through-maps): Torsors, for the linear orders of a finite set.
   - *Leads to* [Why does only the second dual come for free?](linear.md#dual): For spaces of finite dimension, evaluation gives isomorphisms with the second dual that agree with all linear maps. Each space is isomorphic to its first dual too, but no choice of these isomorphisms agrees with all linear maps.
   - *Leads to* [How much can a rule hide if it must agree with all maps?](#arrows-first): The integers give all elements of all groups. In place of the second functor any functor to sets may stand. This is Yoneda's lemma.
   - *Leads to* [What is a species?](combinatorics.md#generating): A species gives each finite set a finite set of structures and carries them along bijections. For linear orders and for rearrangements there are $n!$ structures on $n$ elements, and still the two species are not naturally isomorphic.
   - *For the writer:* Say what naturality is and what it is not. It is a test that can be carried out: the family agrees with every arrow. A choice made separately for each object usually fails it, but not always, as the next reading shows with a connected groupoid. And a rule without any choice may fail it: send $x$ to $x$ in abelian groups and to $e$ in all others. Define linear order in the text: any two elements can be compared. The linear orders of a finite set are a torsor under its rearrangements, and a rearrangement of a set to itself has the origin that an order lacks. The Heisenberg group in the last step of the proof is given by its multiplication and needs no knowledge. The definitions cat.bidual.in (isomorphic naturally in $X$) and cat.bidual.functors (the category of functors) may be mentioned in the text. The page may leave out that step and quote part (c). From grp.actions.equivariant-map only the first paragraph is needed. The picture: a square with the two ways round it. The tempting argument for the refuted claim breaks where one isomorphism is chosen for each set: the chosen ones do not have to fit together. If the category has only identities as arrows the claim is true. Problems: x.cat.natural.square-roots and x.cat.natural.orders.
3. **When are two categories the same?** **Exists:** `dev.cat.adjunction.equivalence.what-a-computer-misses`. 4 atoms.
   - *Answer:* When there are functors both ways and each round trip is naturally isomorphic to doing nothing. It is not required that the round trip gives back the same object. So all real vector spaces of finite dimension are equivalent to the numbers $0,1,2,\ldots$ with matrices as arrows, and a connected groupoid is equivalent to one group. What can be said with arrows, without asking whether two objects are equal, is the same on both sides, and this gives a way to prove that two categories differ.
   - *Opening:* There are more real vector spaces of finite dimension than fit into any set. The numbers $0,1,2,\ldots$ can be written in a list. A course in linear algebra passes from one to the other and back all the time and loses nothing. In which sense?
   - *Afterwards the reader can* test an equivalence by three properties of one functor
   - *Afterwards the reader can* find a smaller category equivalent to a given one, by keeping one object of each kind
   - *Afterwards the reader can* name the choice that is needed to go back
   - *Afterwards the reader can* show that two categories are not equivalent, by a sentence about arrows that does not mention equality of objects
   - *Needs* [What is a rule that works for all groups alike?](#same-everywhere): Natural isomorphisms, which take the place of equality.
   - *Needs* [What is a group, seen from further away?](#through-maps): Groupoids and automorphism groups.
   - *Helped by* [Can one see without elements that a map is injective?](#through-maps): Monic and epic arrows and the opposite category.
   - *Leads to* [What does turning all the arrows round prove?](#forgetting): Sets are not equivalent to their mirror image, although every theorem about all categories has a mirror image.
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): Over a connected space that is simple enough near each point, the connected coverings correspond, up to isomorphism, to the subgroups of the fundamental group up to conjugation. Behind this is an equivalence between all coverings and all sets on which this group acts.
   - *Leads to* [Which measurements read off the coordinates?](linear.md#dual): Send a space of finite dimension to its dual space, and a linear map $T : V \to W$ to the map $f \mapsto f \circ T$ from $W^*$ to $V^*$. This is an equivalence with the category in which all arrows are turned round.
   - *For the writer:* The proof that a full, faithful and essentially surjective functor is an equivalence uses adjoints in the library. The page shows only the first two conditions, says that they are the definition by two functors, and gives the short argument: choose for each object $B$ an object $G(B)$ and an isomorphism $F(G(B))\to B$. Fullness and faithfulness say what $G$ must do to arrows. That a choice is needed for every object belongs in the text, with one sentence on collections too large to be a set. Define skeleton and full subcategory where they are used. Take real numbers as the field. The picture: islands of isomorphic objects, each drawn as a cloud, and beside it one dot for each cloud. The tempting argument for the mirror image breaks between two sentences: every theorem about all categories has a dual, but a sentence true in one category need not have a true dual there. Problem: x.cat.natural.partial. State the composition of partial functions, from cat.examples.partial-functions, beside it.
4. **What can a functor prove about spaces?** *(bridge)* 4 atoms.
   - *Answer:* That something does not exist. The fundamental group turns a space with a chosen point into a group and a continuous map into a homomorphism. If a disc could be pulled onto its rim with the rim fixed, the integers would pass through the trivial group and come back unchanged.
   - *Opening:* Can a drum skin be pulled onto its rim, without a tear, so that the rim does not move? Everyone sees that it cannot. No finite number of failed attempts proves it. Two groups do: the integers, and a group with one element.
   - *Afterwards the reader can* turn a question about continuous maps into one about homomorphisms, and say in which direction the conclusion goes
   - *Afterwards the reader can* prove that a subspace is no retract, by comparing two groups
   - *Afterwards the reader can* say what the functor forgets, so that equal groups prove nothing
   - *Needs* [What must a construction do to maps?](#same-everywhere): Functors keep round trips.
   - *Needs* [Why do loops form a group?](topology.md#loops-first): Loops, their classes and the group they form.
   - *Leads to* [What must a construction do to maps?](#same-everywhere): The centre of a group failed by the same composite of two maps.
   - *Leads to* [What can a turning number prove?](topology.md#loops-first): Fixed points, antipodes and other consequences.
   - *Leads to* [How do coverings match subgroups?](topology.md#coverings): What the group knows about the space beyond this.
   - *For the writer:* Quoted: the fundamental group of the circle is infinite cyclic, and that of the disc is trivial. Say that only the final place of each point counts, not a motion. A *retraction* of $X$ onto a subspace $A$ is a continuous map $r:X\to A$ with $r(x)=x$ on $A$, a left inverse of the inclusion as in the inquiry before this one. The two proofs of the statement on the disc in the library use degrees and a fixed point. Give the short one here from part (c) of the theorem: $i_*$ would be an injective homomorphism from the integers to a group with one element. The picture: the disc with a loop on its rim that shrinks, and below it the homomorphisms $\mathbb Z\to1\to\mathbb Z$. The tempting argument for the refuted claim breaks where injective is carried from maps to homomorphisms: the inclusion of the circle into the disc is injective. A retraction is the hypothesis that saves it. The change of the base point is the matching of two objects of a connected groupoid, and there is no first one, in a space where any two points are joined by a path. What the functor forgets: a disc and a point both have a group with one element. Problem: x.cat.natural.retracts.

<a id="best-solution"></a>

### What does it mean to be the best solution?

That every solution comes from it, and in exactly one way. The closure of a set, the subgroup generated by some elements, the largest abelian quotient and the polynomials in one letter are best solutions of different tasks. Between two best solutions of one task there is exactly one isomorphism that respects the task, although the object alone may have many symmetries. One such object can answer a question about all groups at once. For some tasks there is no best solution, and often one well chosen example refutes every candidate.

*What belongs here.* A reading belongs if it finds, compares or excludes a best solution of one task. That products leave nothing to choose is the subject of its own inquiry, which follows this one. Best solutions for every object at once are adjoint functors and belong to the inquiry on freedom.

1. **What makes a solution the best one?** **Exists:** `dev.cat.universal.unique.whole-euros`. 2 atoms.
   - *Answer:* Each other solution comes from it by exactly one map. In an ordered set this is the smallest element of a chosen kind above a given one, such as the closure of a set. In general the word is universal arrow. Two universal arrows for one task are joined by exactly one isomorphism that carries one arrow to the other. The object alone may still have symmetries: the integers can be turned round.
   - *Opening:* The largest abelian quotient of a group, the closure of a set of points, and the free group on two letters: one is a quotient, one is a set, one consists of words. In which sentence do all three have the same definition?
   - *Afterwards the reader can* write a construction as a universal arrow, naming the functor, the starting object and the arrow
   - *Afterwards the reader can* prove that two universal arrows are joined by exactly one isomorphism that respects them, by looking at both round trips
   - *Afterwards the reader can* show that every family of subsets that contains the whole set and is closed under intersections has closures, and that closures determine the family
   - *Afterwards the reader can* say what is unique about an object with a universal property, and what is not
   - *Needs* [What must a construction do to maps?](#same-everywhere): Functors, in which the task is written.
   - *Needs* [When are two things the same?](#through-maps): Isomorphisms.
   - *Helped by* [What does a set of elements generate?](groups.md#subgroups): Among the subgroups that contain a given set, the one that the set generates is the best: it lies in all the others. This is a universal arrow in an ordered set, where best means smallest.
   - *Helped by* [What must maps do before one can reason with nothing else?](#through-maps): Ordered sets as categories.
   - *Helped by* [What may one choose freely?](groups.md#free): The best group with two marked elements is the free group with generators $a$ and $b$: for any elements $x$ and $y$ of any group, exactly one homomorphism sends $a$ to $x$ and $b$ to $y$.
   - *Leads to* [Which questions about all groups does one group answer?](#best-solution): A task can also be a question whose answers are elements.
   - *Leads to* [What does a product know of its factors?](#uniqueness): The same with arrows into the best object, for two objects at once.
   - *Leads to* [What does it mean to be free on something?](#free-forget): A best solution for every object at once. This is an adjoint functor.
   - *Leads to* [What does any relation between two sets give?](#adjoint-order): Closures from a relation between two sets, always in pairs.
   - *Leads to* [What is a completion?](rings.md#completion): Let $I$ be a finitely generated ideal of a commutative ring. The map from a module $M$ to its completion $\widehat M$ is a best solution: each homomorphism from $M$ to an $I$-complete module comes from it, in exactly one way.
   - *For the writer:* Do not use the letter $G$ for a group beside a functor $G$, and say what the derived subgroup is. Begin with closures, where uniqueness costs nothing, and let the word universal arrow come after two examples. Facts from elsewhere that the page may use: the abelianisation with its universal property (grp.solvable.abelianisation-universal-property), the free group with its universal property (grp.free.universal-property), and that intersections of subgroups are subgroups and intersections of closed sets are closed. Name the idea *universal property* here, and *closure* as its case in ordered sets. If there is a universal arrow with a given object, all of them with this object are a torsor under its symmetries, as the matchings of cups with saucers were. The picture: one arrow $u$ to the left, a fan of arrows $f$ from the same point, and one dotted arrow to the end of each. The tempting argument for the refuted claim breaks where "unique" is read without its condition: only the isomorphism that keeps $u$ is unique. Problem: x.cat.universal.closure-operators.
2. **Which questions about all groups does one group answer?** **Exists:** `dev.cat.universal.represented.ask-one-group`. 3 atoms.
   - *Answer:* Those whose answers are the homomorphisms from it. The integers answer "give me an element", the integers modulo $n$ answer "give me a solution of $x^n=e$", and pairs of integers answer "give me two elements that commute". One answer in the object itself is the pattern for all others, and it is called universal. The question "give me an element of finite order" has no such object.
   - *Opening:* A question is put to every group: which pairs of your elements commute? Nobody can ask all groups. But there are a group and a pair in it from which every commuting pair in every group is copied, in one way only. Which?
   - *Afterwards the reader can* find the object and the universal element for a question given by equations
   - *Afterwards the reader can* pass between a universal element and a natural isomorphism
   - *Afterwards the reader can* prove that a question has no universal element, by an example that is one step larger
   - *Afterwards the reader can* turn the symmetries of the object into natural changes of the answers
   - *Needs* [What makes a solution the best one?](#best-solution): Universal arrows, of which this is the case of one point.
   - *Needs* [What is a rule that works for all groups alike?](#same-everywhere): Natural isomorphisms.
   - *Needs* [What are all the homomorphisms out of a cyclic group?](groups.md#homs): Homomorphisms from the integers and from the integers modulo $n$.
   - *Leads to* [How much can a rule hide if it must agree with all maps?](#arrows-first): Part (b) of the theorem is Yoneda's lemma.
   - *Leads to* [What is a polynomial ring for?](rings.md#kill): The letter $T$ in $\mathbb{Z}[T]$ is an unknown element: for each element $r$ of a commutative ring, exactly one homomorphism that sends $1$ to $1$ sends $T$ to $r$. So one can put anything for $T$.
   - *Leads to* [When is there no best solution?](#best-solution): The refutation given here works again for finite groups.
   - *For the writer:* Homomorphisms of rings send $1$ to $1$ on this page. Use one notation for the arrows out of an object, $\mathcal D(X,-)$; the older atoms write $H_X$. The commuting pairs come first and are found by the reader. The statement cat.natural.power-maps was proved in the inquiry before this one. Show it again as the case of the functor represented by the integers, without its proof. The words *representable* and *locally small* occur in the terms. For the second say only that the arrows from one object to another form a set. The picture: one group on the left with a marked pair, many groups on the right, and the marked pair sent to each commuting pair. The tempting argument for the refuted claim breaks at the change of $n$: for each $n$ there is an answering group, but no group answers for all $n$ at once. Problem: x.cat.universal.symmetries.
3. **Where is the best solution simply the first one?** **Exists:** `dev.cat.universal.initial.write-it-once`. 3 atoms.
   - *Answer:* In the category whose objects are the solutions. An arrow there is a map that turns one solution into another. The best solution is the initial object. So all proofs of uniqueness are one proof, given once for initial objects. With the arrows turned round the best solution is the terminal object. A product is terminal among the pairs of arrows to its two factors.
   - *Opening:* Three proofs of uniqueness, for quotients, for free groups and for products, have the same four lines with other letters. How does one write them once, so that they need not be written again?
   - *Afterwards the reader can* describe the category of solutions of a task, with its arrows
   - *Afterwards the reader can* prove uniqueness for a new construction by naming the category in which it is initial
   - *Afterwards the reader can* read a product as a universal element, and a greatest common lower bound as a product
   - *Needs* [What makes a solution the best one?](#best-solution): Universal arrows.
   - *Helped by* [Can one see without elements that a map is injective?](#through-maps): Initial and terminal objects.
   - *Helped by* [Which questions about all groups does one group answer?](#best-solution): Universal elements, for the problem on products.
   - *Leads to* [What is an end of a category?](#uniqueness): Initial and terminal objects in many categories.
   - *Leads to* [What does a product know of its factors?](#uniqueness): Products, with the arrows into the best object.
   - *Leads to* [How many constructions are needed for all limits?](#matching): Limits, the best solutions for whole diagrams.
   - *Leads to* [What are slices, products and quotients of categories?](#build-cats): Other categories whose objects are arrows.
   - *For the writer:* Short. Two steps are not in an atom and belong in the text. An isomorphism of the category of solutions is an isomorphism of the objects that keeps the arrows. And with the arrows turned round, the uniqueness of initial objects is the uniqueness of terminal ones, and so of products. For the classes of an equivalence relation, name the category of the maps from $A$ that agree on related elements. The main step is to see the category of solutions, not to prove something hard. The explanation cat.limits.universal-property holds a table of cases and may be linked at the end. For the set of classes of an equivalence relation the page may use what is known of quotients of sets. The picture: a cloud of solutions with arrows between them, and one of them from which exactly one arrow goes to each. Problem: x.cat.universal.product.
4. **When is there no best solution?** **Exists:** `dev.cat.universal.best-quotient.no-best-clock`. 2 atoms.
   - *Answer:* For quotients of groups there is a clear answer. Take a class that contains with a group all isomorphic ones. Every group has a best quotient in the class exactly when the class contains the subgroups and the products of its members, also infinite products and the empty one. The finite groups fail at infinite products. Among fields there is not even a free one with one generator, because a homomorphism of fields sends only zero to zero, so the generator could not go to zero in one field and to one in another.
   - *Opening:* Every group has a largest abelian quotient. Has every group a largest finite quotient? The integers have a quotient with two elements, one with three, one with four.
   - *Afterwards the reader can* decide for a class of groups whether all groups have best quotients in it
   - *Afterwards the reader can* build the best quotient as an intersection of kernels
   - *Afterwards the reader can* refute a best solution by one example that no candidate can serve
   - *Afterwards the reader can* find the condition in a definition that is not an equation and spoils free objects
   - *Needs* [What makes a solution the best one?](#best-solution): Universal arrows and their uniqueness.
   - *Needs* [What does dividing out the kernel leave?](groups.md#homs): Put all allowed quotients of $G$ side by side. This is a homomorphism from $G$ to a product, and its image is isomorphic to $G/N$, where $N$ is its kernel. So the best quotient is found as an image.
   - *Needs* [What does a product receive, and what does it send?](groups.md#direct): Homomorphisms into a product.
   - *Leads to* [When does a functor have an adjoint?](#free-forget): The general theorem. Products are replaced by limits, and a condition on size is added.
   - *Leads to* [Does the order of the factors matter, and how much?](groups.md#solvable): The best abelian quotient, described from within by commutators.
   - *Leads to* [Why do the isomorphism theorems hold everywhere?](algebra.md#varieties): If a class of groups contains all subgroups and products of its members, every group has a best quotient in it. If it contains all quotients of its members too, then by Birkhoff's theorem it is given by equations.
   - *For the writer:* Name what the finite groups have instead: a whole system of finite quotients, whose limit is again a group. The picture: arrows from $G$ to many quotients, all of them passing through one group $G/N$ that sits inside the product. For the finite groups the product may be infinite and leave the class. The tempting argument for finite groups breaks where the intersection of all kernels is formed: each quotient is finite and the quotient by the intersection need not be. The tempting argument for fields breaks at the word "inverse": maps of rings keep equations, and "not zero" is not an equation. Say that *class* means here a collection of groups. A best quotient is a universal arrow that is surjective, and part (c) of the theorem says that for a class with all subgroups every universal arrow is. State this part, since the problem needs it. Problem: x.cat.universal.which-classes.

## Arrows

Thinking with arrows only.

<a id="arrows-first"></a>

### Is an object anything more than the arrows into it?

No, up to isomorphism, if all arrows into it are known and one knows how they are composed. One place to look from can be enough to tell arrows apart, and still not enough to know the object. For a group a free group on two letters is enough, with its maps to itself. For all topological spaces no set of places is enough. A rule that agrees with all arrows is known from one answer, the one it gives to the identity. And there are lists of arrows, complete and without contradiction, behind which no object stands.

*What belongs here.* A reading belongs if it asks what can be found out about an object from the arrows into it: from one place, from several, or from all. How such lists are glued from objects that exist belongs to the inquiry on presheaves, and what all this looks like from behind belongs to the next inquiry.

1. **Do points see everything?** 5 atoms.
   - *Answer:* Among sets yes: two functions that agree at all points are equal. Among groups the group with one element sees nothing. A group $S$ misses no difference between homomorphisms exactly if it has a homomorphism onto the integers. For directed graphs no single graph is enough, but one vertex and one edge together are.
   - *Opening:* From a set with one element one reaches every element of every set. The group with one element reaches only the neutral element, whatever group one looks at. So take a larger place, all fractions with addition, and look at the integers from there. There is still only one homomorphism. An infinite group, and it sees nothing of $\mathbb Z$.
   - *Afterwards the reader can* decide whether a group is a separator, by looking for a homomorphism onto the integers
   - *Afterwards the reader can* give two different arrows that a bad place cannot tell apart
   - *Afterwards the reader can* say why monic means injective on points wherever points tell arrows apart
   - *Afterwards the reader can* read the vertices and the edges of a graph as arrows into it, and find its points
   - *Needs* [Can one see without elements that a map is injective?](#through-maps): Monic and epic arrows, and testing an arrow by arrows put before it.
   - *Needs* [What are all the homomorphisms out of a cyclic group?](groups.md#homs): A homomorphism from the integers is the choice of one element.
   - *Helped by* [What is an end of a category?](#uniqueness): Terminal objects, from which one speaks of points.
   - *Leads to* [If I know every element and all its powers, do I know the group?](#arrows-first): A place that misses no difference between arrows may still not show the thing.
   - *Leads to* [Do its values determine a polynomial?](rings.md#polynomial-choices): A polynomial that is not zero can have only zeros as values in a finite field. There too one place misses something. All commutative rings together miss nothing, since $X$ itself is an element of one of them.
   - *For the writer:* The wrong turn is "the first place was too small". The fractions break it: what counts is not how much there is in $S$, but whether an arrow leaves $S$ for the thing. The proof that teaches most is the first half of the criterion for groups, where a candidate is tried on one well chosen pair. The word *look* for an arrow into the middle and *place* for its source come from the page [ask the identity](dev.cat.maps.known-by-maps.ask-the-identity). A point of a graph is a loop with its vertex, because the terminal graph has one loop. Of the statement comparing points with cancelling only parts 2 and 3 are used. The picture: the line of integers seen from the fractions, with one arrow to $0$, and from the integers, with a full fan. Beside it two vertices with two edges, which no vertex can tell apart. Problem: x.cat.looks.which-places.
2. **If I know every element and all its powers, do I know the group?** 3 atoms.
   - *Answer:* No. A product takes two elements at once, so one must look from a place where two elements live and nothing is said about them. That is the free group on two letters. The pairs of elements, and what becomes of a pair when the letters are replaced by words, decide the group.
   - *Opening:* Here is a dictionary between two groups with $27$ elements. Both consist of the triples modulo $3$. In the first $(a,b,c)(a',b',c')=(a+a',b+b',c+c'+ab')$, and in the second one simply adds. The dictionary goes from the first to the second and translates $(a,b,c)$ as $(a,b,c+ab)$. Every element has one translation, and every power of every element is translated correctly. In the first group the order of the factors matters and in the second it does not.
   - *Afterwards the reader can* show by an example that equal numbers of elements of each order, even with all powers matched, do not make groups isomorphic
   - *Afterwards the reader can* rebuild the multiplication of a group from the homomorphisms out of the free group on two letters
   - *Afterwards the reader can* explain why a rule that is right for all pairs that commute need not come from a homomorphism
   - *Afterwards the reader can* carry the proof over to commutative rings, with polynomials in two variables
   - *Needs* [Do points see everything?](#arrows-first): The integers tell all homomorphisms apart, and one expects that they show everything.
   - *Needs* [What may one choose freely?](groups.md#free): A homomorphism from the free group on two letters is any pair of elements.
   - *Needs* [Do all the maps into a thing together determine it?](#through-maps): Matchings of arrows that respect composition.
   - *Helped by* [What is the freest algebra with given laws?](algebra.md#laws): Free algebras for other laws.
   - *Leads to* [From how many places must one look to know a space?](#arrows-first): One place with its maps to itself is enough for groups. For spaces no set of places is.
   - *Leads to* [Why do loops form a group?](topology.md#loops-first): The product comes from one arrow, which sends a generator of the integers to the word $ab$. For loops this arrow is a circle that is pinched to a figure eight. The functor $\pi_1$ carries the one to the other, once the group of the figure eight is known to be free.
   - *Leads to* [What is the freest algebra with given laws?](algebra.md#laws): If all operations of a kind of algebra take at most $n$ elements and $n\ge1$, the free algebra on $n$ letters is such a place. The proof is the same, but no statement in the library says it.
   - *For the writer:* The wrong turn: "then look from $\mathbb Z\times\mathbb Z$, where two elements live". From there one sees only pairs that commute. In every group the map $x\mapsto x^{-1}$ respects all of these with their products, and in $S_3$ it is no homomorphism. This shows that such a rule need not come from a homomorphism. It does not show that two groups look alike from there, so do not say so. It breaks at the relation $ab=ba$, which holds in the place itself. In the dictionary the products that are translated correctly are exactly those of two elements that commute, $297$ of $729$. State from the free group only what is used: any two elements of any group are the images of the two letters under exactly one homomorphism. Of the statement on the free group show part 1, and of the one on the group with $27$ elements the formula for powers. The picture: a place with two marked dots and three arrows to itself, and the pair $(x,y)$ that becomes $(x,x)$, $(y,y)$ and $(xy,xy)$. Problem: x.cat.looks.two-variables.
3. **From how many places must one look to know a space?** 1 atoms.
   - *Answer:* No set of places is enough. For any given set of test spaces there are two different topologies on one set, one inside the other, which all maps from the test spaces take for the same. From outside it is easy: whether a given map is a homeomorphism can be seen from the maps into two spaces with two points.
   - *Opening:* In a certain space a sequence converges only if in the end it stands still. The same is true if every single point is open. Yet in this space there is a point that is not open. If sequences cannot see the difference, send curves, or balls. Make a list of test spaces as long as you like, and then I choose my space. Will one of yours see it?
   - *Afterwards the reader can* build, for a given set of test spaces, a topology that they mistake for the discrete one
   - *Afterwards the reader can* say what a map into the space with two points of which one is open tells
   - *Afterwards the reader can* show that for a metric space as target one convergent sequence with its limit is enough
   - *Afterwards the reader can* tell apart three tasks, telling maps apart, recognising a homeomorphism, and knowing a space
   - *Needs* [If I know every element and all its powers, do I know the group?](#arrows-first): Missing no difference between arrows is not yet knowing the thing.
   - *Needs* [What is left of distance when only the open sets are kept?](topology.md#opens): Open sets and continuous maps.
   - *Needs* [When are two spaces the same?](topology.md#without-distance): Homeomorphisms, and that a continuous bijection need not be one.
   - *Needs* [What is always larger?](logic.md#sizes): There is a set larger than all given ones, by Cantor's theorem.
   - *Needs* [How are two injections turned into a bijection?](logic.md#sizes): Sizes are compared, and an infinite set and a smaller one have together the size of the first.
   - *Helped by* [What can sequences see?](topology.md#convergence): Convergence without distances, and spaces in which sequences are not enough.
   - *Leads to* [What is an arrow in the mirror image of sets?](#forgetting): From outside, maps into two spaces recognise every homeomorphism. They do not yet determine the space. So it is worth asking what a thing looks like when all arrows are turned round.
   - *Leads to* [How does one converge without counting?](topology.md#convergence): Nets do see every topology. Their directed sets are not taken from a set that was fixed beforehand.
   - *For the writer:* Say in one sentence what it means that a sequence converges when there are no distances. Begin with the uncountable set and one more point whose neighbourhoods miss only countably many points. Sequences are blind there, and then the reader enlarges the list of test spaces and sees the proof repeat itself. The wrong turn is to add places until it is enough. It breaks because the list must be finished before the space is chosen. What is needed of sizes: there is an infinite set $M$ larger than all test spaces, and the union of two sets smaller than $M$ is smaller than $M$. The picture: the point $\infty$ with a neighbourhood that swallows nearly everything, and the small image of a test space that keeps away from it. For part (b) draw the two spaces with two points. A map into the first is an open set, and a map into the second is any subset. In part (b) a map between the two spaces is given. Without it the two test spaces can take different spaces for the same, already with three points. This is the second problem. End with a bridge: no set of places is enough, so from now on all places are allowed. Problems: x.cat.looks.sequences and x.cat.looks.three-points.
4. **How much can a rule hide if it must agree with all maps?** 2 atoms.
   - *Answer:* One answer, the one that it gives to the identity. Everything else follows from this by composition. So the natural rules that turn arrows into $A$ into arrows into $B$ are the arrows from $A$ to $B$. This is Yoneda's lemma, and it holds for any sets of values that can be carried backwards along arrows, in place of the arrows into $B$.
   - *Opening:* A machine takes any table of numbers with three rows, of any width, and returns a table of the same width with two rows. You are told only this: adding columns, multiplying a column by any number, repeating, striking out and exchanging columns may be done before the machine or after it, with the same result. Nobody says that the machine calculates at all. How many experiments show everything that it will ever do?
   - *Afterwards the reader can* find the matrix behind a rule on tables from one experiment, or a column operation that excludes one
   - *Afterwards the reader can* explain why the row operations that turn $A$ into the identity turn the identity into $A^{-1}$
   - *Afterwards the reader can* state Yoneda's lemma for arrows into an object and prove it
   - *Afterwards the reader can* find all rules of a given kind, also when their values are not arrows
   - *Afterwards the reader can* name the one arrow that a proof by looking at the identity needs
   - *Needs* [If I know every element and all its powers, do I know the group?](#arrows-first): There one place with its maps to itself was enough. Now all places are allowed.
   - *Needs* [Do all the maps into a thing together determine it?](#through-maps): The value at the identity decides a matching that respects composition.
   - *Needs* [What is a rule that works for all groups alike?](#same-everywhere): Natural transformations, which the lemma counts.
   - *Needs* [Can one see without elements that a map is injective?](#through-maps): The opposite of a category.
   - *Needs* [How many solutions does a system of linear equations have?](linear.md#elimination): Tables of numbers, their products and row operations.
   - *Helped by* [Which questions about all groups does one group answer?](#best-solution): The mirror image, with arrows out of an object.
   - *Leads to* [May one calculate with elements where points are not enough?](#arrows-first): An arrow can now be constructed by saying what it does to every look.
   - *Leads to* [Why does every road lead to the same reduced matrix?](linear.md#elimination): A sequence of row operations is one matrix, and one reads it off from the identity matrix. This is a theorem here.
   - *Leads to* [What does Cayley's embedding look like among all permutations?](groups.md#coset-actions): For a group as a category with one object the lemma says that the maps of the group to itself which respect multiplication from the right are the multiplications from the left. Cayley's theorem follows.
   - *For the writer:* The opening is answered at once by the reader who puts the table itself in the place of the column operation, $A=I\cdot A$. Then write the same line with letters for objects and let the reader see that nothing was added. The wrong turn: "it is enough to test the column operations that can be undone". The rule that multiplies each table by its rank agrees with all of them and is no matrix. The proof breaks where $A$ itself is used as the operation. Combining columns means multiplying by any matrix from the right, also one that changes the width. The wrong turn uses a machine with two rows in and two rows out, so say that the machine is changed. The category behind the tables has the widths $0,1,2,\dots$ as objects, and an arrow from $l$ to $k$ is a table with $k$ rows and $l$ columns. A presheaf needs one sentence: a set $P(S)$ for each $S$, and for $h:S\to T$ a map $x\mapsto x\cdot h$ from $P(T)$ to $P(S)$, with $x\cdot1=x$ and $(x\cdot h)\cdot w=x\cdot(h\circ w)$. Show one whose values are no tables: the subspaces of the space of columns of height $k$, where a table $Q$ sends $V$ to all $q$ with $Qq\in V$. The solutions of $Aq=0$ are one rule with such values. Which others there are is left to the last problem. The mirror image, for arrows out of an object, is one sentence with a link. Do not tell the story of the identity a fourth time as if it were new: it was met with matchings and with powers. New are two things, that the rules need not be matchings and that the values need not be arrows. That a sequence of row operations is one matrix is known from elimination. New is the reason. The picture: the machine, a wide table going in, the identity table beside it, and $M$ coming out. Problems: x.cat.looks.machines after the first half, and x.cat.looks.kernels at the end.
5. **Can one know all the arrows into something that does not exist?** 3 atoms.
   - *Answer:* Yes. A list of arrows from every object, complete and with all composites, may have no object behind it. There is an object exactly if one arrow in the list gives every other one as a composite, and each in only one way. Without an object one can still use the list in its place, since by Yoneda's lemma the arrows into it are what the list promises.
   - *Opening:* I have hidden an abelian group, and I say that it is finite. You name a cyclic group with $n$ elements, and I answer: there are $n$ homomorphisms from it. Whatever numbers you choose, some finite group fits all my answers so far. So you can never catch me. And no finite group fits all my answers.
   - *Afterwards the reader can* decide whether a list of arrows has an object behind it, by looking for one arrow from which each other comes in exactly one way
   - *Afterwards the reader can* read a graph as a list of vertices and edges with two rules
   - *Afterwards the reader can* read a cut in the fractions as such a list, and say when a fraction stands behind it
   - *Afterwards the reader can* name a larger category in which a missing object exists
   - *Needs* [How much can a rule hide if it must agree with all maps?](#arrows-first): The lemma, for lists that are not the arrows into an object.
   - *Needs* [Which questions about all groups does one group answer?](#best-solution): Universal elements, and a question that no object answers.
   - *Needs* [What is missing between the fractions?](analysis.md#line-gaps): The fractions below the square root of two, and least upper bounds for the last part of the problem.
   - *Helped by* [Do points see everything?](#arrows-first): The vertices and the edges of a graph as arrows into it.
   - *Leads to* [What are presheaves for?](#yoneda-density): How such lists are glued from objects that are there.
   - *Leads to* [What is a scheme known by?](geometry.md#schemes): A scheme is known from its arrows from the spectra of rings. This is a theorem there, and one often writes down the list first and looks for the scheme afterwards.
   - *Leads to* [How many characters has a finite abelian group?](groups.md#duality-ab): The hidden list consists of the characters of finite abelian groups, up to the way of writing roots of unity. That there are as many as elements is proved there.
   - *For the writer:* The wrong turn: "answers that never contradict each other come from something". Ask the hidden group about itself. Its identity would be one of the arrows, and all others would come from it, so all of them would be killed by its order. The arrow from the cyclic group with one element more is not. Use the statement on universal elements with the arrows turned round, and say so: here an element $x\in P(X)$ is universal if each $z\in P(S)$ is $x\cdot h$ for exactly one $h:S\to X$. Name the missing group at the end: the fractions modulo $1$. It does not exist among finite groups only. Over the field with two elements the subspaces are a list without an object too, as the problem of the page on the lemma shows. The picture: arrows arriving from all sides at an empty middle, and below it the line of fractions with everything to the left of $\sqrt2$ coloured and no last point. Problem: x.cat.looks.cut.
6. **May one calculate with elements where points are not enough?** 2 atoms.
   - *Answer:* Yes, if arrows from every place are taken as elements. Injective, bijective, pair and every law keep their meaning. Surjective does not: it becomes the much stronger condition to have a section. And if a multiplication $M\times M\to M$ turns the arrows from every place into a group, then the inverse is an arrow, without any check.
   - *Opening:* Take the real line, but let a set already count as a neighbourhood of $x$ if it contains $x$ and a short piece to the right of it. Addition is still continuous. Each number has its opposite. And the change of sign is not continuous. Every law of a group holds at every point. What has gone wrong?
   - *Afterwards the reader can* translate monic, isomorphism, product and section into statements on arrows from all places, and back
   - *Afterwards the reader can* prove an equation between arrows by calculating with generalised elements
   - *Afterwards the reader can* show that the inverse in a group object is an arrow, by looking from the object itself
   - *Afterwards the reader can* tell an equation, which points can test among spaces, from the existence of an inverse, which they cannot
   - *Needs* [How much can a rule hide if it must agree with all maps?](#arrows-first): An arrow is a rule on arrows from all places that agrees with every change of place.
   - *Needs* [How does one calculate with products that nobody has built?](#uniqueness): Pairs of arrows and how they are composed.
   - *Needs* [What is an end of a category?](#uniqueness): Terminal objects, from which the neutral element comes.
   - *Needs* [What is left of distance when only the open sets are kept?](topology.md#opens): Open sets, for the line of the opening.
   - *Needs* [Can one see without elements that a map is injective?](#through-maps): Monic and epic arrows, and sections.
   - *Leads to* [What is a group inside a category?](#internal): A group inside a category is the same as a group of arrows from every place, with products that agree with every change of place. Here the multiplication was given as an arrow. If only the products are given, it is the product of the two projections. No statement there says this yet.
   - *Leads to* [What is an image without elements?](#factorise): Surjective needs another translation. One allows the place to be changed before an element is lifted. No statement there says this yet.
   - *For the writer:* The idea of the page is the inverse. The dictionary is a table with four lines. Three of them are definitions read aloud or known from earlier pages, so prove only the line on surjective, by looking from $S=Y$, where the identity would have to come from $X$. The map from the integers to the integers modulo $2$ is a pause there: epic, and yet not surjective on arrows from all places. The wrong turn is already taken in the opening: the existence of inverses was tested from the space with one point only. An equation between continuous maps may be tested at points, and all equations of the line are true. What fails is that something exists. Resolve it by the look of the line at itself: the identity has no inverse among the continuous maps. Say what an open set in the product of two spaces is. Prove the uniqueness and the two formulas of the statement on inverses, quote that the five equations hold, and state the converse, which the problem uses. The words for a group inside a category may be explained as "the group laws written with arrows". The picture: the half-open neighbourhood of $0$ and its mirror image, which is no neighbourhood. Problem: x.cat.looks.inverse-of-product.

<a id="forgetting"></a>

### What is seen when all arrows are turned round?

Every theorem about all categories a second time, for nothing. The mirror image of a fact about one category may be false there, unless the category is like its own mirror image, as finite abelian groups are and all abelian groups together are not. The mirror image itself is a real thing. Sets turned round are the algebras of all questions that can be put to a set, and finite orders turned round are lattices of lower sets.

*What belongs here.* A reading belongs if it turns arrows round and asks what is proved by this, or what the turned arrows are. Pairs of functors that answer each other belong to adjoint functors, and the characters of a group and the dual of a vector space have their own inquiries.

1. **What does turning all the arrows round prove?** 4 atoms.
   - *Answer:* If a sentence about objects and arrows is true in every category, so is its mirror image. The opposite of a category is a category, and the sentence is true there. If the sentence is only known in one category, its mirror image may be false in that category.
   - *Opening:* $2\cdot(3+4)=2\cdot3+2\cdot4$. Exchange plus and times: $2+3\cdot4=14$, but $(2+3)\cdot(2+4)=30$. Nobody is surprised. But for sets the sum $A+B$, both put side by side, and the product are mirror images of each other, arrow for arrow. The law $A\times(B+C)\cong(A\times B)+(A\times C)$ is true. So why is its mirror image $A+(B\times C)\cong(A+B)\times(A+C)$ false, when that of $A\times B\cong B\times A$ is true?
   - *Afterwards the reader can* write the mirror image of a statement about arrows, and leave "for all", "there is" and "if" in their places
   - *Afterwards the reader can* get the rules for epic arrows from those for monic ones without a new proof
   - *Afterwards the reader can* say for a given fact whether its mirror image is free, or must be proved or refuted
   - *Needs* [Can one see without elements that a map is injective?](#through-maps): Opposite categories, and monic and epic as mirror images.
   - *Needs* [What does a product know of its factors?](#uniqueness): Products, whose mirror images are sums.
   - *Helped by* [When are two categories the same?](#same-everywhere): Sets are not equivalent to their mirror image, by another sentence.
   - *Leads to* [May one turn proofs round inside a smaller subject?](#forgetting): All categories, or nothing? There is something between.
   - *Leads to* [What does it cost to force an agreement?](#gluing-cats): What is proved about limits in all categories is free for gluing. What gluing gives for groups or for spaces is not.
   - *For the writer:* Say at the start what *mirror image* means here: the sentence with all arrows turned round, true or false. Later it is also used for a category turned round. The wrong turn is the opening: "sum and product are mirror images, so each law for sets has a mirror law". It breaks at one word. The principle uses the sentence in the opposite category, and we knew it in the category of sets only. The law $A\times B\cong B\times A$, and likewise $(A\times B)\times C\cong A\times(B\times C)$, hold in every category that has the products. The care of the proof is all in "every". The formal language of [[cat.duality.language]] is linked and not taught. A sentence speaks about objects, arrows, sources, targets, identities and composites, and nothing else. In Yoneda's lemma only the category is turned round, and the sets of arrows remain sets. The picture: a diagram on a sheet of glass, seen from the front and from behind. A second sheet carries the word "sets", and from behind it is no longer the category of sets. Problem: x.cat.duality.epic-rules, posed in words: write both facts with "for all", "if" and arrows, turn them round, and say which arrow is epic. So do not show that proof on the page.
2. **What is an arrow in the mirror image of sets?** 4 atoms.
   - *Answer:* A function from $X$ to $Y$ turns every question about $Y$ into a question about $X$ and respects "and", "or" and "not", for any number of questions at once. Every translation of this kind comes from exactly one function. So sets turned round are the algebras of all questions about a set, up to isomorphism.
   - *Opening:* $X$ is two people and $Y$ is three towns. Somebody translates each yes-or-no question about towns into one about people, eight questions into four, and promises only that "and" goes to "and", "or" to "or" and "not" to "not". There are $4^8=65536$ ways to send eight questions to four. How many keep the promise? Guess before you read on. Nine.
   - *Afterwards the reader can* find the function behind a translation of questions
   - *Afterwards the reader can* say why inverse images respect intersections and complements and images need not
   - *Afterwards the reader can* translate a fact about functions into one about complete atomic Boolean algebras
   - *Afterwards the reader can* explain what goes wrong if the promise is kept only for finitely many questions at a time
   - *Needs* [What does turning all the arrows round prove?](#forgetting): The opposite category of sets.
   - *Needs* [When are two categories the same?](#same-everywhere): Equivalences of categories, for the last statement.
   - *Helped by* [What if a filter decides about every set?](topology.md#convergence): Ultrafilters, for the claim that the promise for two questions at a time is enough.
   - *Helped by* [From how many places must one look to know a space?](#arrows-first): The maps into two spaces with two points recognised every homeomorphism.
   - *Leads to* [What is an arrow in the mirror image of finite orders?](#forgetting): The same with an order on the points.
   - *Leads to* [Can a space be found again in its ring of functions?](rings.md#ideal-points): A maximal ideal in the ring of all functions from a set to a field is again a consistent way to answer questions, and for a finite set it comes from a point. In general there are more.
   - *For the writer:* The algebras need a word that is new: a Boolean algebra is explained by the subsets of a set with "and", "or" and "not". The nine are the ways to give each of the two people one town. The translator has a town for each person in mind, whether this is said or not. The proof that teaches most: the questions "is it this town?" cut the set of people into pieces, and a cutting into pieces with names is a function. The wrong turn: keep the promise only for two questions at a time. It breaks where $Y$ is put together from its points. All the questions "is it $n$?" may be answered by no, although "is it a number?" is answered by yes. Existence of the ultrafilter uses a form of the axiom of choice, and the page says so. The other two statements are quoted with their ideas: an element is the join of the atoms below it. The picture: a table with the people as rows, the subsets of towns as columns and a mark where the town of the person is in the subset. Read by columns it is the translation, and read by rows it says of each person which questions get the answer yes.
3. **May one turn proofs round inside a smaller subject?** 4 atoms.
   - *Answer:* Yes, if the subject contains with each of its categories the opposite one. It is enough to prove the mirror images of the axioms, once. After that a proof is turned round line by line, and only a line that quotes an axiom needs care.
   - *Opening:* Recall $14$ and $30$: the mirror image of the distributive law failed. Now put the greatest common divisor for times and the least common multiple for plus. Then $\gcd(a,\operatorname{lcm}(b,c))=\operatorname{lcm}(\gcd(a,b),\gcd(a,c))$ is true, and now its mirror image is true as well, for all numbers. For $2$, $3$, $4$ both sides of the mirror law are $2$. So here the law and its mirror image are both true. What do divisors have that sets lack?
   - *Afterwards the reader can* decide for a short list of axioms whether duality may be used
   - *Afterwards the reader can* prove the mirror image of an axiom by hand, for the distributive law
   - *Afterwards the reader can* find in a proof the line that cannot be turned round
   - *Needs* [What does turning all the arrows round prove?](#forgetting): The principle for all categories.
   - *Needs* [When does every set have a best bound?](algebra.md#two-orders): Greatest lower and least upper bounds, and lattices.
   - *Leads to* [What is needed to do linear algebra without vectors?](#factorise): The axioms of an abelian category are their own mirror images. So half of the diagram lemmas are free. Modules over one ring are not enough for this argument.
   - *Leads to* [When do blocks multiply?](groups.md#quotient-group): The opposite of a group is a group, so a theorem on left cosets in all groups holds for right cosets. Inside one group the map $g\mapsto g^{-1}$ does more, since it matches $gH$ with $Hg^{-1}$. Both are theorems, the second in [[grp.cosets.left-right-bijection]].
   - *Leads to* [What does any relation between two sets give?](#adjoint-order): In an ordered set upper and lower bounds are mirror images. This is the principle for orders, since an order upside down is an order.
   - *For the writer:* Say first how arrows come in: an order is a category, with one arrow from $a$ to $b$ if $a$ divides $b$, and there the greatest common divisor is the product and the least common multiple the sum. Of the statement on distributive lattices show part 1 with its proof. It is a calculation in a few lines, and it is the whole price for duality in this subject. Of the axioms of a category say that associativity read backwards is associativity and that the two laws for identities change places. The wrong turn is to add an axiom and go on turning. Take "every arrow into an initial object is an isomorphism", true for sets. It follows that whatever has an arrow to an initial object is initial. The mirror image is false for sets. The turned proof breaks at the line that quotes the axiom. The picture: a proof as a column of lines on glass, all of them legible from behind except one, in red. Problems: x.cat.mirror.closed-or-not and x.cat.mirror.broken-line.
4. **What is an arrow in the mirror image of finite orders?** 2 atoms.
   - *Answer:* It is a map between lattices of lower sets. A monotone map between finite partially ordered sets is the same as a map backwards between lower sets that keeps unions, intersections, nothing and everything. For points in a row the lower sets are the cuts, and there is one more cut than there are points.
   - *Opening:* Walk to a point two steps to the right and three steps up, on squared paper. Write down the height of each step to the right: two numbers from $0$ to $3$ that do not fall. Or write down the position of each step up: three numbers from $0$ to $2$ that do not fall. There are ten walks, so ten lists of either kind. The first list is a monotone map from two points to four, the second one from three points to three. How does a map from two points to four become a map that starts among the four?
   - *Afterwards the reader can* read a monotone map backwards, as a map of cuts or of lower sets
   - *Afterwards the reader can* find the point that a map of lower sets assigns to a given point
   - *Afterwards the reader can* say which maps of lower sets belong to surjective maps, and which to an order inside another
   - *Afterwards the reader can* find a finite partially ordered set again from its lattice of lower sets
   - *Needs* [What is an arrow in the mirror image of sets?](#forgetting): The same theorem without an order, for finite sets.
   - *Needs* [What must maps do before one can reason with nothing else?](#through-maps): Orders and monotone maps as a category.
   - *Needs* [May one turn proofs round inside a smaller subject?](#forgetting): Lattices, with greatest common divisors and least common multiples.
   - *Leads to* [Which pictures are forbidden?](algebra.md#lattices): Every nonempty finite distributive lattice is the lattice of lower sets of its irreducible elements. So these lattices, with the maps that also keep the least and the greatest element, are the finite orders turned round.
   - *Leads to* [What does a diagram show?](combinatorics.md#partitions): A partition has a diagram, and reflecting it in the diagonal gives another. For diagrams inside a rectangle this is the correspondence of the opening, if one writes for each step up how many steps to the right are still to come, instead of how many are done.
   - *Leads to* [What does any relation between two sets give?](#adjoint-order): Which is the last point $p$ with $u(p)\le q$? For points in a row the map backwards sends the cut up to $q$ to the cut of all $p$ with $u(p)\le q$. If this is not empty, its last point is the answer. Between the cuts there is always such a pair of maps that answer each other.
   - *For the writer:* One order, read as a category, is turned upside down. Here the category of all finite orders is turned round, and the wrong turn is to confuse the two: "to turn orders round, turn each upside down". It breaks at the first map. A monotone map from $P$ to $Q$ is also monotone from $P$ upside down to $Q$ upside down, in the same direction. Turning the objects is not turning the arrows. The proof that teaches most is the second step: the smallest lower set that $p$ accepts is everything below one point. Without any comparisons the theorem is the one for finite sets, but the proof is another one: single points are not lower sets, and the sets below two points may overlap. Say also that "not" is gone, since the complement of a lower set need not be a lower set. Do the ten walks before the general count: the heights $1,3$ give for the five lower sets the numbers $0,0,1,1,2$, and the three in the middle are the positions of the steps up. Finiteness is used for the intersection of all accepted sets and for the union of the sets below points. Antisymmetry is needed for uniqueness. Birkhoff's theorem is quoted. The divisors of $12$ are an example, with the irreducible elements $2$, $3$ and $4$. The picture: the walk as a staircase, and the table of "$u(p)\in U$" for the same map, in which the staircase is the border of the marked part. Problem: x.cat.mirror.embeddings.
5. **What is its own mirror image?** 3 atoms.
   - *Answer:* Relations are, because a relation can be read from either end. Finite abelian groups are, by their characters. In such a category every fact that can be said with arrows, without asking whether two objects are equal, has a true mirror image, and not only every general theorem. All abelian groups together are not, since an infinite sum of nonzero groups does not fill the product.
   - *Opening:* The group $C_4\times C_2$ has eight elements. It has three subgroups with two elements, and three with four. The quaternion group also has eight elements, but one subgroup with two and three with four. For every finite abelian group the number of subgroups with $d$ elements is the number of subgroups of index $d$. What do small subgroups know of large ones?
   - *Afterwards the reader can* use the equivalence for finite abelian groups to turn a statement about quotients into one about subgroups
   - *Afterwards the reader can* show that a category is not equivalent to its opposite, by one sentence about arrows
   - *Afterwards the reader can* explain why no cleverer dual can work for all abelian groups at once
   - *Afterwards the reader can* give a monoid that differs from its mirror image, and say why a group cannot
   - *Needs* [What does turning all the arrows round prove?](#forgetting): What duality proves for all categories, and what it leaves open for one.
   - *Needs* [When are two categories the same?](#same-everywhere): Equivalences, and what they keep.
   - *Needs* [Why does the double dual give the group back?](groups.md#duality-ab): A finite abelian group is naturally its own double dual.
   - *Needs* [How many characters has a finite abelian group?](groups.md#duality-ab): A finite abelian group is isomorphic to its group of characters, though not naturally.
   - *Needs* [What does a product know of its factors?](#uniqueness): Products and sums, here also of infinitely many groups.
   - *Helped by* [Why does only the second dual come for free?](linear.md#dual): The same for vector spaces of finite dimension.
   - *Helped by* [From how many places must one look to know a space?](#arrows-first): Two test spaces, for a second proof that spaces are not their own mirror image.
   - *Leads to* [Which measurements read off the coordinates?](linear.md#dual): Vector spaces of finite dimension are equivalent to their mirror image by the dual, and a matrix becomes its transpose. This follows from [[cat.bidual.variance]] and [[cat.bidual.natural]]. That row rank equals column rank is a theorem, [[lin.rank.row-is-column]], and one of its proofs uses the dual.
   - *For the writer:* Begin with what the reader has: tables are like their mirror image, by exchanging rows and columns. Relations get one paragraph: the empty set is initial and terminal there. For finite abelian groups say that monic means injective and epic means surjective, and leave the proof to the problem. The count of subgroups answers the opening. It follows in one line from the matching of each subgroup with the characters that are trivial on it, known from the double dual, and from the isomorphism of a group with its characters. The equivalence says more: it turns homomorphisms round, not only groups. The problem on two generators practises this. Its results also follow from the theorem on subgroups and quotients, and the page says so. The wrong turn: "then all abelian groups are their own mirror image, and one only has to find a better dual". It breaks at infinite families. The arrow from the sum to the product is always injective, so in the mirror image it would always be surjective, and the sequence $1,1,1,\dots$ is not reached. The sentence that worked for sets, on arrows to an initial object, says nothing here, since the trivial group is initial and terminal. Say what an infinite sum and an infinite product are, by their arrows. That an equivalence keeps them is new here and takes three lines: a full and faithful functor that reaches every object up to isomorphism carries the test over and back. The point of this proof is that it excludes every equivalence at once. Spaces are a pause: the old sentence settles them in two lines. Of the theorem on subgroups and quotients quote only the count. That each character of a subgroup extends to the group is the mirror image of "an inclusion is injective". This is a new proof only if the double dual was treated through cyclic factors, since the other proof of it uses the extension. The picture: the subgroups of $C_4\times C_2$ in four rows of $1,3,3,1$ on glass, turned upside down onto themselves, and beside them those of the quaternion group, $1,1,3,1$, which do not fit. Problems: x.cat.mirror.two-generators to close, and x.cat.mirror.monoid.

<a id="size"></a>

### How large may a category be?

1. **Which collections are too large to be sets?** 6 atoms.

<a id="build-cats"></a>

### How are new categories made from old ones?

1. **What are slices, products and quotients of categories?** 10 atoms.

## Universal constructions

One pattern, met as product, kernel, gluing and limit.

<a id="uniqueness"></a>

### Why does a universal property leave nothing to choose?

Because it says that every competitor has exactly one arrow to the object, or from it. Two objects with the property then have an arrow each way, and there and back must be the identity, since there is only one arrow. A product is the first case. The greatest common divisor, the intersection and the pairs of elements are products, each in its own category. The object is fixed up to one isomorphism, and it always comes with its arrows.

*What belongs here.* A reading belongs if it describes an object by the arrows into it or out of it and draws conclusions from this alone. How all limits are built from a few belongs with matching, and functors that have a best approximation belong with adjoints.

1. **What does a product know of its factors?** **Exists:** `dev.cat.products.comparison.known-by-arrows`. 1 atoms.
   - *Answer:* Taken with its two projections, a product knows exactly how things map into it: by one arrow to each factor. This decides it up to one isomorphism that respects the projections. It decides that pairs of group elements are multiplied entry by entry and which sets of pairs are open. The factors can be recovered from the projections, unless one of them is empty.
   - *Opening:* A number from 0 to 5 is known by its remainders by 2 and by 3. A number from 0 to 11 is not known by its remainders by 2 and by 6, though there are twelve pairs for twelve numbers.
   - *Afterwards the reader can* decide whether an object with two arrows is a product, and say whether existence or uniqueness fails
   - *Afterwards the reader can* find products among numbers, subsets, groups and spaces from the definition
   - *Afterwards the reader can* prove that two products are isomorphic in exactly one way that respects the projections, and say where each half of "exactly one" is used
   - *Afterwards the reader can* state the definition with all arrows reversed and find what it describes
   - *Needs* [What must maps do before one can reason with nothing else?](#through-maps): What a category is.
   - *Needs* [When are two things the same?](#through-maps): What an isomorphism is.
   - *Leads to* [What is an end of a category?](#uniqueness): The second proof, made into a subject of its own.
   - *Leads to* [What is left of distance when only the open sets are kept?](topology.md#opens): The open sets of a space correspond to its continuous maps to $\{0, 1\}$, where $\{1\}$ is open and $\{0\}$ is not. So these maps out of a space determine its open sets, as the maps into a product determine the product.
   - *For the writer:* What a category and an isomorphism are is recalled in the margin and not defined again (the owner, 24 December 2026).
2. **What is an end of a category?** **Exists:** `dev.cat.quotients.initial-iso.counting-through-everything`. 9 atoms.
   - *Answer:* An object with exactly one arrow to every object, or from every object. Two such objects are isomorphic in exactly one way. In sets the ends are the empty set and the sets with one element. For groups they coincide. Rings start with the integers. An order may have no end, or many copies of one.
   - *Opening:* Name a start and a rule for the next step: Monday and the next day, or 1 and doubling. There is exactly one way from the counting numbers into this, since nought goes to the start and a step to a step. So the numbers can be told from all other things with a start and a rule, and nobody has to say what a number is.
   - *Afterwards the reader can* find the initial and terminal objects of a given category, or prove that there are none
   - *Afterwards the reader can* prove uniqueness once for all constructions of this kind
   - *Afterwards the reader can* recognise when both ends coincide, and what this gives
   - *Helped by* [What does a product know of its factors?](#uniqueness): The first object found in this way.
3. **How does one calculate with products that nobody has built?** **Exists:** `dev.cat.families.regroup.brackets`. 9 atoms.
   - *Answer:* By comparing composites with the projections. An arrow into a product is the pair of its components, pairs are composed component by component, and two arrows are equal as soon as their components are. So the product of several factors does not depend on their order or on brackets, up to one isomorphism each time, and the product of no factors is a terminal object.
   - *Opening:* $(X \times Y) \times Z$ and $X \times (Y \times Z)$ have not one element in common, if pairs are taken literally. Everyone writes $X \times Y \times Z$. By which right?
   - *Afterwards the reader can* prove an identity between arrows into a product by checking components
   - *Afterwards the reader can* keep $\langle f, g \rangle$ and $f \times g$ apart
   - *Afterwards the reader can* pass from two factors to finitely many, and to none
   - *Needs* [What does a product know of its factors?](#uniqueness): The definition, and the comparison of two products.
   - *Helped by* [What is an end of a category?](#uniqueness): The product of no factors.
4. **What does a product look like in twelve places?** *(tangent)* **Exists:** `dev.cat.product-examples.slice.twelve-places`. 9 atoms.
   - *Answer:* In sets with structure it is the set of pairs, with the structure that the projections force. In an order it is the greatest lower bound, among sentences it is "and", and over a fixed object it is the set of matching pairs. Reversed, it is the disjoint union, the least upper bound, "or" and the sum of numbers. In some categories it is missing.
   - *Opening:* "It rains and it is cold" follows from the same sentences as "it rains" and "it is cold" together. This is the definition of a product, word for word.
   - *Afterwards the reader can* compute products and sums in a new category from the definition
   - *Afterwards the reader can* show that a category lacks a product
   - *Needs* [What does a product know of its factors?](#uniqueness): The definition, which is only translated here.
5. **What can a pair encode?** *(tangent)* **Exists:** `dev.cat.pairing.cantor.one-number-two-answers`. 8 atoms.
   - *Answer:* Two things in one, so that a function of two arguments becomes a function of one. Any code will do if both entries can be read off it. Single numbers can encode all pairs of numbers, and sets can encode pairs of sets. The code itself has properties that nobody asked for, and no theorem should use them.
   - *Opening:* List all pairs of natural numbers along the diagonals, $(0,0), (0,1), (1,0), (0,2), \dots$ Each pair gets a number, and no number is left over.
   - *Afterwards the reader can* compute the number of a pair and find the pair from its number
   - *Afterwards the reader can* tell which properties belong to the code and which to the pair
   - *Afterwards the reader can* replace a function of two arguments by one of one argument, and back
   - *Needs* [What does a product know of its factors?](#uniqueness): What is asked of a product, so that one sees what a code adds.

<a id="matching"></a>

### From which few constructions do all limits come?

From products and equalisers. A diagram is a list of equations between entries, and one equation between two maps can hold all of them. For finite diagrams a terminal object and pullbacks are enough. The construction gives the object of all solutions, and does not promise that there is a solution. In an endless chain of finite sets that are not empty there always is one.

*What belongs here.* A reading belongs if it describes a thing by conditions that its entries must satisfy together. Things made by setting entries equal belong to gluing. What a functor with an adjoint keeps belongs to adjoint functors.

1. **Which parts of a thing can be described by an equation?** 7 atoms.
   - *Answer:* In this inquiry a limit is a best solution of a system of equations, and has nothing to do with sequences. The parts are those on which two maps $f$ and $g$ agree. Such a part, with its inclusion, is an equaliser: every map $k$ with $f\circ k=g\circ k$ passes through it in exactly one way. Every subset of a set and every subgroup of a group can be described like this. Among monoids the natural numbers in the integers cannot, because two homomorphisms that agree there agree everywhere.
   - *Opening:* In the group $S_3$ the elements $e$ and $(1\,2)$ form a subgroup that is not normal. So it is not the kernel of a homomorphism, and no equation $f(x)=e$ describes it. Is there an equation $f(x)=g(x)$ that does? Let $S_3$ permute the numbers $1,2,3$ and leave $4$ alone. Or let it do the same with $4$ in the place of $3$, and leave $3$ alone. These are two homomorphisms from $S_3$ to $S_4$. Where do they agree?
   - *Afterwards the reader can* find an equaliser of two given maps of sets, groups, monoids or spaces
   - *Afterwards the reader can* describe a subgroup that is not normal by an equation between two homomorphisms
   - *Afterwards the reader can* show that an inclusion is no equaliser by showing that it is epic and no isomorphism
   - *Needs* [Can one see without elements that a map is injective?](#through-maps): Monic and epic arrows, and an example among monoids that is both and no isomorphism.
   - *Needs* [Where is the best solution simply the first one?](#best-solution): A best solution is an end of a category of solutions, so it is unique up to one isomorphism.
   - *Needs* [How is normality tested without testing everything?](groups.md#quotient-group): Normal subgroups, and that kernels are normal.
   - *Leads to* [What do an inverse image, an intersection, a fibre and a kernel have in common?](#matching): Two maps from different things into one place.
   - *Leads to* [When do blocks multiply?](groups.md#quotient-group): One homomorphism against the trivial one describes exactly the normal subgroups. Two homomorphisms describe all subgroups. Both are in [[cat.match.subgroup]].
   - *Leads to* [What classifies the parts?](#toposes): For sets one of the two maps can always be the map that says yes everywhere. Which other categories have such a map is a question of its own.
   - *For the writer:* The page does not begin with the board of the next reading, because a subgroup that no kernel describes is the greater surprise. The two maps of the opening agree exactly at $e$ and $(1\,2)$, since every other element moves $3$ in the first action and fixes it in the second. The proof of [[cat.match.subgroup]] is the same idea with cosets in the place of the three numbers. The wrong turn: a part is a monic arrow, so every monic arrow is an equaliser. For sets that is true, by yes and no. For the natural numbers in the integers it breaks at once, since the inclusion is epic, so $f\circ i=g\circ i$ gives $f=g$, and then the equaliser is all of the integers. The proof that teaches most is that of [[cat.equalisers.epic]], and it uses that equalisers are monic, [[cat.pullback.cancel]]. That the natural numbers in the integers are epic is shown here in one line. The value at $-n$ must be inverse to the value at $n$, and an inverse is unique, [[cat.group.nat-int]]. The picture: $1,2,3,4$ in a row, with two curtains, one that hides $4$ and one that hides $3$. The page ends with x.cat.match.equations, whose number line with two ones is a hint worth a drawing.
2. **What do an inverse image, an intersection, a fibre and a kernel have in common?** 7 atoms.
   - *Answer:* Each can be written as the set of the pairs $(x,y)$ with $f(x)=g(y)$ for two maps $f$ and $g$ into one place, where $x$ determines $y$. For an inverse image $g$ is the inclusion of a part, for a fibre the inclusion of a point, and for a kernel the inclusion of the neutral element. For an intersection both maps are inclusions. The set of such pairs with its two projections is the pullback. A map into it is a map to each side, such that the two meet.
   - *Opening:* Somebody has divided a number by $4$ and by $6$ and tells you the two remainders. There are $4\cdot6=24$ answers. Without knowing the number you can prove that some are lies. The answer $(1,2)$ is one, because the number would be odd and even. Draw a board with $4$ rows and $6$ columns, one square for each answer, and colour the squares black whose answers can be true.
   - *Afterwards the reader can* recognise a pullback of sets or groups and write it as pairs
   - *Afterwards the reader can* count matching pairs, and say for homomorphisms of finite groups when the number is the product of two sizes divided by the third
   - *Afterwards the reader can* say why a pullback depends on the two arrows and not only on the three objects
   - *Needs* [Which parts of a thing can be described by an equation?](#matching): Equalisers.
   - *Needs* [What does a product know of its factors?](#uniqueness): Products and their projections.
   - *Needs* [What can one still do when only remainders are kept?](numbers.md#division): Calculating with remainders.
   - *Needs* [What does a map forget?](logic.md#maps): Fibres of a map.
   - *Helped by* [What does a product look like in twelve places?](#uniqueness): Products over a fixed object are pullbacks.
   - *Leads to* [What does a map pass on when it is pulled back?](#matching): The board, read one row at a time.
   - *Leads to* [Which subgroups does a product have besides the obvious ones?](groups.md#direct): Each subgroup of $G\times H$ that has every element of $G$ and every element of $H$ as an entry consists of the pairs that match over a common quotient. This is the theorem [[grp.products.subdirect-is-fibre-product]].
   - *Leads to* [Which pairs of remainders occur?](rings.md#split-ring): The board for two ideals of a ring in the place of $4$ and $6$. Here too a theorem says which pairs occur.
   - *For the writer:* The board is the picture of the whole inquiry. All $24$ squares are the product. The black squares turn out to be those where row and column have the same parity, so the board is an ordinary chessboard. One row of it is a fibre, which is the bridge to the question. The $12$ black squares are an equaliser of two homomorphisms from $\mathbb Z/4\times\mathbb Z/6$ to $\mathbb Z/2$ and a pullback of $\mathbb Z/4\to\mathbb Z/2\leftarrow\mathbb Z/6$. A bishop that starts at $(0,0)$ and goes one row and one column further each time, and comes in at the opposite edge when it leaves the board, is back after $12$ steps and has visited each black square once on the way. That it reaches all of them is part 1 of [[grp.products.crt-general-gcd]]. The wrong turn is to read from the board that the number of pairs is $|X||Y|/|Z|$. With $2$ red and $3$ blue balls against $4$ red and $1$ blue it would be $25/2$, and the truth is $11$. It breaks because in neither bag the colours are equally frequent. The proof that teaches most is that of [[cat.pullback.square]], first on the board and then with arrows only. A word that beginners need is *corner*, two arrows with a common target. The page ends with x.cat.match.colours, which gives the true rule for groups. It uses the number of elements of a product of two subgroups, [[grp.cosets.product-formula]], and part (c) of [[cat.match.fibres]], which is the count on the balls, so do it by hand here.
3. **What does a map pass on when it is pulled back?** 5 atoms.
   - *Answer:* Pull a map $g:Y\to Z$ back along $f:X\to Z$. For sets the new map to $X$ has over $x$ a copy of the fibre of $g$ over $f(x)$. So surjective, injective and bijective maps of sets pass on these properties, and so do monic arrows and isomorphisms in every category. Epic arrows in general do not. Pulling back in two steps gives the same as pulling back once along the composite.
   - *Opening:* Take the row of the board for the remainder $1$ modulo $4$. It has three black squares, and they stand for $1$, $3$ and $5$, the odd remainders modulo $6$. Every row is a copy of one of the two fibres of the map from remainders modulo $6$ to odd and even. That map is onto, and so no row is empty. For maps of sets, are being onto and being one-to-one always handed on in this way? And in any category, being monic, epic, or an isomorphism? One of these last three is lost in some categories. Which?
   - *Afterwards the reader can* say what the fibres of a pulled back map are, and which properties pass on for this reason
   - *Afterwards the reader can* find the kernel of a projection of matching pairs without computing the group
   - *Afterwards the reader can* use the pullback lemma in both directions, and show by an example that the second direction can fail if the right-hand square is no pullback
   - *Needs* [What do an inverse image, an intersection, a fibre and a kernel have in common?](#matching): Pullbacks and the board.
   - *Needs* [Can one see without elements that a map is injective?](#through-maps): Monic and epic arrows.
   - *Needs* [What does turning all the arrows round prove?](#forgetting): What a theorem on all categories gives when the arrows are turned round. The page tries this argument for epic arrows, and it fails.
   - *Leads to* [How many constructions are needed for all limits?](#matching): More than two maps, and more than one place where they meet.
   - *Leads to* [What can be lifted?](topology.md#coverings): A covering pulled back along a path has over each moment a copy of a fibre. For the points this is [[cat.match.fibres]]. That the result is again a covering needs the topology and is another theorem.
   - *Leads to* [What is left of two things when they are glued along a third?](#gluing-cats): Turned round, the theorem on monic arrows says that epic arrows pass along pushouts.
   - *For the writer:* The wrong turn: monic arrows pass on, in three lines that the page shows, so by turning the arrows round epic arrows do too. The counterexample comes after it. A homomorphism of monoids from the integers is known from its values at $0,1,2,\dots$, so the inclusion of $\mathbb N$ in $\mathbb Z$ is epic. Pull it back along the inclusion of the numbers $0,-1,-2,\dots$, that is, ask which of them are natural numbers. Only $0$ is left, and the value at $0$ decides nothing, [[cat.match.false-epic]]. Say that surjective homomorphisms of groups do pass on. The mirror image of the theorem is true, but it is about pushouts, [[cat.pushouts.dual]], and says nothing about pullbacks. A pushout is defined here in one line, as a pullback in the opposite category. The use of the pullback lemma is prepared by the board. Pull the map from remainders modulo $9$ to those modulo $3$ back along the map from the group of the twelve black squares through remainders modulo $6$. Each fibre has three elements, so there are $12\cdot3=36$ lists, and this returns on the next page. For the kernel without calculation take the projection of the black squares to the rows. Its kernel is a copy of the kernel of $\mathbb Z/6\to\mathbb Z/2$ and has three elements. The proof that teaches most is that of the pullback lemma, [[cat.pullback-laws.pasting]]. A test over the outer rectangle is exchanged for a test over the left square. In sets it says that the fibre over $x$ of the twice pulled back map is the fibre over $j(h(x))$. The example in the statement of the lemma shows that for the second direction one cannot simply leave out the hypothesis on the right-hand square. The picture: the fibres of $g$ hang as threads from the points of a line $Z$, and $f$ tells each point of $X$ which thread to hang below itself. A point without a thread is an empty fibre. Keep the board beside it, with its rows as threads. The page ends with x.cat.match.inherit. Its last part, on sections, is a proof with arrows only, and it explains the word *section*.
4. **How many constructions are needed for all limits?** 5 atoms.
   - *Answer:* Two. Take all families with one entry for each object of the diagram, and keep those that satisfy the equation of every arrow. All these equations are one equation between two maps into a second product. So products and equalisers give all limits. For finite diagrams a terminal object and pullbacks are enough.
   - *Opening:* Put further boards beside the first one. A number has been divided by $4$, $2$, $6$, $3$ and $9$, and the five remainders come on five slips of paper. There are $1296$ possible lists. Four conditions tie them together, along $\mathbb Z/4\to\mathbb Z/2\leftarrow\mathbb Z/6\to\mathbb Z/3\leftarrow\mathbb Z/9$. How many tests does a list need? One is enough. Send the list to four boxes, one for each arrow. Once read in each box what stands at the end of the arrow, and once calculate it from its beginning. Compare.
   - *Afterwards the reader can* write the limit of a diagram of sets or groups as families with equations
   - *Afterwards the reader can* decide from a short list whether a category has all finite limits
   - *Afterwards the reader can* say which entries and which boxes of a diagram can be saved
   - *Needs* [Which parts of a thing can be described by an equation?](#matching): Equalisers.
   - *Needs* [What do an inverse image, an intersection, a fibre and a kernel have in common?](#matching): Pullbacks.
   - *Needs* [How does one calculate with products that nobody has built?](#uniqueness): Products of several factors, and that arrows into a product are compared entry by entry.
   - *Needs* [Where is the best solution simply the first one?](#best-solution): A limit is the best cone, the end of a category.
   - *Leads to* [Can every condition be easy to satisfy, and all of them together impossible?](#matching): The construction gives an object. It does not say that the object has elements.
   - *Leads to* [How does one see that a functor keeps all finite limits?](#matching): What survives when everything is sent into another category.
   - *Leads to* [How do gluing and matching work with spaces?](topology.md#gluing-spaces): A limit of spaces is a part of a product with the topology that this part inherits, by [[cat.complete.standard]].
   - *Leads to* [What does a right adjoint preserve?](#free-forget): A functor that has a left adjoint keeps all limits, whatever they are built from.
   - *Leads to* [How is a whole diagram glued into one thing?](#gluing-cats): With all arrows turned round, sums and coequalisers give all colimits. For sets the sums are disjoint unions.
   - *For the writer:* The bridge from the slips to the question: one test means one equation between two maps into one product, so one equaliser. Say what a diagram is, places joined by arrows, and that two places may carry the same thing. A reader who first throws away the slips for $2$ and $3$, since the others determine them, is right. This saves entries, and there are two conditions left. The page greets this at the end. A terminal object and pullbacks are two constructions as well, but only for finite diagrams. The size of a diagram is a set, and universes stand in a margin note. The wrong turn: to match $f:X\to Z$ and $g:Y\to Z$ take triples from $X\times Y\times Z$ and ask only that $f(x)=g(y)$. The entry in $Z$ is then tied to nothing. It breaks as soon as $Z$ has more than one point and there is a matching pair, since each pair is then counted once for each point of $Z$, [[cat.complete.free-coordinate]]. On the board there are $24$ triples in the place of $12$ pairs. If the entry in $Z$ is kept, each of the two arrows into it needs its own box. The proof that teaches most is step 2 of [[cat.complete.equaliser-of-products]]. Fields show that the terminal object cannot be left out. The surprise in this example is that the matching pairs of two fields form a field, while all pairs together never do. [[cat.complete.standard]] is a table of six categories with one formula. Do the rows for sets and groups and give the others. The theorem on finite limits is proved in words, with links to the steps. The picture: five clocks in a zigzag above, four boxes below, and two lines into each box, one that reads and one that calculates. The page ends with x.cat.match.zigzag. Its number of lists and the two maps are in the opening, so the work is in part (b), and part (c) is the wrong turn once more. Add the question which slips can be thrown away and how many boxes are then needed, and how many can go. Without the slips for $2$ and $3$ two boxes are left. One can go further. The slips for $4$ and $9$ alone are enough, without any box, since the remainder modulo $6$ is known from its parity and its class modulo $3$, and every pair of remainders modulo $4$ and $9$ occurs. The first step works in every diagram of this shape, and the second is the Chinese remainder theorem. The last line: the object has been built, and has it any elements?
5. **How does one see that a functor keeps all finite limits?** 2 atoms.
   - *Answer:* By two checks, if it goes out of a category that has a terminal object and all pullbacks. If it sends terminal objects to terminal objects and pullback squares to pullback squares, it sends the limit of every finite diagram to a limit. Nothing is asked of the category to which it goes.
   - *Opening:* Make groups abelian, by setting all commutators equal to $e$. This sends the product of two groups to the product of the two results. So it keeps products of two groups. Does it keep the other finite limits too? The rotations of a triangle form the place in $S_3$ where the sign and the trivial homomorphism agree. Make all abelian. The three rotations are still there, and in $S_3$ they have become $e$.
   - *Afterwards the reader can* show by two checks that a functor keeps all finite limits
   - *Afterwards the reader can* find a small diagram whose limit a given functor destroys
   - *Afterwards the reader can* get an equaliser as a pullback along a diagonal
   - *Needs* [How many constructions are needed for all limits?](#matching): Every finite limit is an equaliser between two products.
   - *Needs* [What do an inverse image, an intersection, a fibre and a kernel have in common?](#matching): Pullbacks, and products as pullbacks over a terminal object.
   - *Needs* [What must a construction do to maps?](#same-everywhere): Functors, and making a group abelian as an example.
   - *Leads to* [Can every condition be easy to satisfy, and all of them together impossible?](#matching): Back to the limits themselves, and to the question whether they have elements.
   - *Leads to* [What does a right adjoint preserve?](#free-forget): Another way to see it, for functors that have a left adjoint. They keep all limits, also infinite ones.
   - *For the writer:* The word *keep* means that the image of a limit with its legs is a limit. The wrong turn: a functor that keeps products of two objects keeps all finite limits, since everything is built from products. It breaks at the equaliser, by the opening. Part (b) of x.cat.match.abelianise is the opening said with arrows. The proof that teaches most is that of [[cat.match.preserve]]. It follows the construction of the last page, and each step quotes one theorem in the first category and the same theorem in the second. The step from two factors to finitely many uses [[cat.families.one-more-factor]], recalled in a sentence. The hypothesis on the first category is needed. The numbers with $\le$ have all pullbacks and no terminal object. The functor that sends every number to the set $\{0,1\}$ keeps all pullbacks, and it does not send the product of two numbers, the smaller one, to a product. The picture: the zigzag with its four boxes, and beside it the image of everything. The page ends with x.cat.match.abelianise, whose part (c) asks for a pullback square that is destroyed, as there must be one.
6. **Can every condition be easy to satisfy, and all of them together impossible?** 3 atoms.
   - *Answer:* Yes. A limit of sets that are not empty can be empty. Among the reasons are two maps that never meet, a loop, and endless length. In an endless chain of finite sets that are not empty, each with a map to the one before, there is always a family that fits as a whole.
   - *Opening:* On the board every row has a black square, so a first remainder that is chosen freely can always be completed. Now four landings of a staircase, from each to the next one step up, and from the fourth one step up to the first. Any three of the flights can be built. Can you build all four? As a diagram these are four copies of the integers in a circle, and each arrow adds $1$. Every arrow is a bijection, so no single condition is hard to satisfy.
   - *Afterwards the reader can* show that a given system has no solution, and recognise two maps that never meet, a loop, or endless length as the reason in examples
   - *Afterwards the reader can* prove from its finite parts that a system whose entries can be listed one after the other has a solution, if each entry has finitely many possible values
   - *Afterwards the reader can* say why a limit of groups is never empty
   - *Needs* [How many constructions are needed for all limits?](#matching): The limit of sets as the set of matching families.
   - *Helped by* [What happens if the digits go on to the left?](numbers.md#approximations): Numbers that are known by their remainders modulo all powers of $10$ or of $p$.
   - *Helped by* [What happens in infinite sets?](combinatorics.md#ramsey): König's lemma on trees, and the theorem of this page on endless chains of finite sets, say the same.
   - *Leads to* [Which conditions follow from the others?](#matching): Some conditions of a system may be left out without any loss.
   - *Leads to* [When does an approximate root become a root?](numbers.md#hasse): An equation with integer coefficients that can be solved modulo every power of $p$ has a solution in the $p$-adic integers. The solutions modulo $p^n$ are finite sets in a chain, so [[cat.match.chain]] gives a proof. The proof in [[nt.padic.equations-modulo-powers]] uses convergent sequences instead.
   - *Leads to* [Is the compactness of logic the compactness of a space?](logic.md#compactness): The colouring of a graph from its finite parts is one case of the compactness of logic, which holds for sentences about any number of things.
   - *For the writer:* A height would satisfy $h=h+4$, and this is said only after a pause. The wrong turn has three steps. First: ask that any two maps into one place meet, [[cat.pullback.empty]]. The staircase refutes it. The three reasons are not all. The parts $\{0,1\}$, $\{1,2\}$ and $\{0,2\}$ of one set meet two by two and have no common point. Then: forbid loops. The sets $X_n=\{n,n+1,\dots\}$ with their inclusions have no loop, every finite part of the system has solutions, and a whole solution would be a number that is larger than all numbers. Then: ask for finite sets. With a loop this fails too, since two points that change places have no fixed point. What works is finite sets in a chain. In a circle of remainders modulo $3$ the staircase still has no solution, so the shape matters and not only the size. The proof that teaches most is that of [[cat.match.chain]]. The first partial solution that one finds may have no continuation, so one steps only on elements that are reached from arbitrarily far. It is written without trees. It chooses infinitely often, and a line says so. Show the easy case of surjective maps, part (b), first, since it explains the rows of the board. Readers who know König's lemma can compare. A limit of groups contains the family of neutral elements, so there the question is which partial solutions can be continued. The picture: the staircase, and then the chain as a tree with dead ends, where the good elements are drawn in black. The staircase resembles a loop in a space that cannot be drawn together. No theorem of this page connects the two, so do not claim it. A chain with a dead end to draw: $X_0=\{0,1\}$, and all later sets have one element, which goes to $0$. The page ends with x.cat.match.towers, whose last part colours a graph with the vertices $0,1,2,\dots$
7. **Which conditions follow from the others?** *(tangent)* 5 atoms.
   - *Answer:* Always those that belong to identities, and to composites of arrows that stay. Adding them or leaving them out changes no limit. Others can follow for special reasons. If a diagram consists of one object with one arrow to each other object, that object is the limit. In a system of remainders for all moduli it is enough to keep some moduli such that every number divides one of them.
   - *Opening:* Imagine a list with a remainder modulo $1$, modulo $2$, modulo $3$ and so on without end. The remainder modulo $m$ must be the one that the remainder modulo $n$ gives whenever $m$ divides $n$. You may erase entries, as long as the whole list can be recovered. Keep only the moduli $1,2,6,24,120,\dots$, the factorials, and nothing is lost. Keep the powers of $2$, which are also endlessly many, and the remainder modulo $3$ is lost. Can one do with entries none of which is divisible by $6$?
   - *Afterwards the reader can* leave out arrows of a diagram without changing its limit
   - *Afterwards the reader can* show that a set of stages of a directed system is enough, because every stage has a later one in the set
   - *Afterwards the reader can* distinguish a set of moduli that determines a list from one on which every compatible choice extends
   - *Needs* [How many constructions are needed for all limits?](#matching): Limits as families with equations.
   - *Needs* [When does every set have a best bound?](algebra.md#two-orders): Greatest lower bounds.
   - *Needs* [What does turning all the arrows round prove?](#forgetting): The theorem on moduli that suffice is written for arrows out of a system and is used here with the arrows turned round. This is the theorem [[cat.cofinal.restriction]].
   - *Leads to* [What are all automorphisms of the algebraic closure of a finite field?](fields.md#infinite-galois): An automorphism of an algebraic closure of a finite field that fixes the finite field is exactly such a list of remainders, one for each degree. This is the theorem [[fld.infinite-galois.absolute-finite]].
   - *Leads to* [How does one converge without counting?](topology.md#convergence): Stages of which any two have a common later one, for points of a space in the place of remainders.
   - *For the writer:* The wrong turn: a diagram matters only through the objects and arrows in it, so it may be replaced by the subcategory that they generate. Two places that carry the same $X$, with no arrow between them, have the limit $X\times X$. In the subcategory $X$ stands once, and the limit is $X$. One may leave out several arrows at once only if each is a composite of arrows that are kept. Of two equal arrows side by side one can go, not both. Places matter, and not only what stands there, [[cat.diagram-size.subcategory]]. The proof that teaches most is that of [[cat.diagram-size.same-cones]], an induction along a path. The two theorems on cofinal parts are written for cocones in any category. For remainders use them in the opposite category, and show the direct proof for the factorials in one line: $m$ divides $m!$. The lost remainder: the list of zeros and the list that is $0$ modulo each $2^a$ and $1$ modulo each odd number agree at all powers of $2$. The picture: the divisors as a net, and the factorials as a path that comes above every point. The last question of the opening is answered by the powers of primes, in x.cat.match.enough. They determine the list although not every number divides one of them. So the theorem on cofinal parts is enough and not necessary, and for remainders the Chinese remainder theorem does the work. The last part of the problem keeps $6$ and throws its divisor $2$ away. Then a choice can fit on all moduli that are kept and still come from no list. An example of a condition that follows for a special reason: if $m$ is injective and $h=m\circ k$, then the conditions for $h$ and $m$ give the one for $k$.

<a id="gluing-cats"></a>

### How is something made by setting things equal?

One asks for the best map out under which the things agree. What this gives depends on the category. More may become equal than was asked, and something new may arise that was not there before. Two things are glued along a third by putting them side by side and setting equal. In the same way every diagram is glued, in each category that has the sums and the quotients.

*What belongs here.* A reading belongs if something is described by the maps out of it that respect certain equations. Things described by the maps into them belong to matching. How single spaces and rings are glued has inquiries of its own.

1. **What does it cost to force an agreement?** 5 atoms.
   - *Answer:* One looks for a map $q$ out of $Y$ with $q\circ f=q\circ g$, through which every other such map passes in exactly one way. It is called the coequaliser of $f$ and $g$. The price is everything that follows from the request in the given category, and nothing else. Two things stay different as soon as one allowed map keeps them apart.
   - *Opening:* Take the numbers $0,1,2,\dots$ with their addition, and let $2=5$. Then also $3=6$ and $4=7$, since one may add. How many different numbers are left? On a clock with three hours it would be three. But there are five. The numbers $0$ and $1$ keep to themselves, and the others go round in a circle of three. You have met this in school. Divide $1$ by $148$. After $k$ steps the remainder is that of $10^k$, and $10^2$ and $10^5$ have the same. The remainders are $1,10,100,112,84,100,112,84,\dots$, two before the circle and three on it, and $\frac1{148}=0.00\,675\,675\dots$
   - *Afterwards the reader can* find a coequaliser of sets, groups or monoids that is given by a few equations, in simple cases
   - *Afterwards the reader can* prove by one map that two elements remain different
   - *Afterwards the reader can* say why the same request has different answers in different categories
   - *Needs* [Where is the best solution simply the first one?](#best-solution): A best solution, here among the maps that agree on given pairs.
   - *Needs* [What does a map forget?](logic.md#maps): Equivalence relations and their classes.
   - *Needs* [When do blocks multiply?](groups.md#quotient-group): Normal subgroups and quotient groups.
   - *Helped by* [What is the largest group that obeys given relations?](groups.md#presentations): Each relation in a presentation is such a request.
   - *Leads to* [Can something new arise when things are set equal?](#gluing-cats): Here numbers disappeared. It can also go the other way.
   - *Leads to* [What is the largest group that obeys given relations?](groups.md#presentations): A group given by generators and relations is a free group in which certain words are set equal. It is a coequaliser of two homomorphisms between free groups.
   - *Leads to* [When does a power return to 1?](numbers.md#division): The powers of $10$ modulo $148$ come back to $100$ and never to $1$. When a power returns to $1$ is the question for numbers without a common divisor.
   - *For the writer:* The page begins with the numbers and not with a definition, because the five is a surprise that everybody can check. The wrong turn: $2=5$, so $0=3$. It breaks at the word subtract. Send $0$ to *none* and each other number to *some*, where some and some is some. This map respects addition, makes $2$ and $5$ equal, and keeps $0$ and $3$ apart. A second one, shorter: make everything equal. This is an agreement, but no finer map passes through it, [[cat.forks.discount]]. The proof that teaches most is step 1 of the proof of [[cat.coequalisers.groups]]. A homomorphism agrees on $f$ and $g$ exactly if its kernel contains the smallest normal subgroup with all $f(x)g(x)^{-1}$. For sets put beside it that "has the same value" is itself an equivalence relation. Of [[cat.cocomplete.monoids]] take parts 1 and 2. A congruence is explained here, on the five classes, and not by normal subgroups, because the classes have different sizes. For groups say that congruences are the cosets of normal subgroups. The price is counted in things that become equal. The picture for the whole inquiry is a string of beads $0,1,2,\dots$, bent so that bead $5$ lies on bead $2$. Draw it once for each part of [[cat.glue.two-is-five]]. Among sets only two beads touch. Among partial orders the beads from $2$ to $5$ are pressed together. Among monoids the rest of the string is wound round the circle. Among groups the string has no beginning, and all of it lies on the circle. The page ends with x.cat.glue.how-many-left.
2. **Can something new arise when things are set equal?** 2 atoms.
   - *Answer:* Yes. If the two ends of an arrow become one object, the arrow can follow itself, and one arrow gives infinitely many. Still nothing is there without need. All that is new in the examples is composed of old arrows. A functor out of the result is always known from its values on the old arrows.
   - *Opening:* A category has two objects $A$ and $B$ and three arrows, the two identities and one arrow $a$ from $A$ to $B$. Now let $A=B$. How many arrows are there? Two, one thinks, since the two identities become one and nobody has added anything. But now $a$ ends where it begins. So $a$ can follow $a$, and there are $a\circ a$, $a\circ a\circ a$ and so on without end.
   - *Afterwards the reader can* find the category that arises when objects of a small category are made equal, in simple cases
   - *Afterwards the reader can* distinguish epic from surjective for a map out of which something new was made
   - *Afterwards the reader can* say how the free group on two letters comes from gluing
   - *Needs* [What does it cost to force an agreement?](#gluing-cats): Coequalisers.
   - *Needs* [What must a construction do to maps?](#same-everywhere): Functors, the arrows between small categories.
   - *Needs* [What is a group, seen from further away?](#through-maps): Groups and monoids as categories with one object.
   - *Needs* [What may one choose freely?](groups.md#free): Homomorphisms out of a free group are free choices of values, for the last case.
   - *Leads to* [Why must one also say that $x=x$?](#gluing-cats): When is a quotient a set of classes after all?
   - *Leads to* [What is the largest group that obeys given relations?](groups.md#presentations): Separate arrows, each with an inverse, whose ends are all made one point give the free group on them, by part (c) of [[cat.glue.loop]]. Relations are set equal afterwards.
   - *Leads to* [What if the overlap is in two pieces?](topology.md#van-kampen): The circle is an interval whose ends are made equal, and its loops up to deformation are counted by the integers, as in part (b) of [[cat.glue.loop]]. Here the two are only alike. That the likeness has a reason is a theorem on spaces, which needs a proof of its own.
   - *For the writer:* The wrong turn: a quotient consists of classes of old things, so it is never larger. For sets, groups, monoids and spaces this is right. It breaks because the values of a functor need not be closed under composition. Two arrows that did not meet before can meet afterwards. In the old category $a\circ a$ does not exist, so nothing goes to it. Small categories are themselves objects here, with functors as arrows, and the page says this in a paragraph. To make $A$ and $B$ equal is a coequaliser of the two functors from a category with one arrow that choose $A$ and $B$. That the powers of $a$ are different is seen from the functor that sends $a$ to $1$. Every coequaliser is epic, [[cat.coequalisers.epic]], with its proof of two lines, and here the reader sees that epic does not mean surjective. That all arrows of a coequaliser are composed of values is true in general. For it, factor the coequaliser through the category that its values generate and use that it is epic. This is not in an atom and can be left out. The proof that teaches most is part (a) of [[cat.glue.loop]]. A functor that closes the arrow is one arrow from an object to itself, and its powers are determined. Part (b) follows with the same words, and the lead to the circle uses it. Part (c) is told in words and needs no new idea. Take $J$ not empty, since otherwise there is no object to make equal. In part (d) the same request in the world of preorders gives a single point, because there is no room for a second arrow. The picture: an arrow whose head is bent to its tail. The powers of $a$ are the string of beads $0,1,2,\dots$ itself, so the numbers with which the inquiry began are made by gluing. The page ends with x.cat.glue.small-category. Give a hint for its part (c), that words may only alternate.
3. **Why must one also say that $x=x$?** 2 atoms.
   - *Answer:* Because an equation is used inside products, next to elements that stay as they are. If a list of pairs contains $(x,x)$ for every $x$ and is closed under products and inverses, then for groups it is already an equivalence relation that respects products. The quotient of the set is then the quotient group. Each request can be completed in this way, and the homomorphisms that satisfy it stay the same.
   - *Opening:* In the group $S_3$ let the exchange $t=(1\,2)$ be the same as $e$. As a set, five elements are left. As a group only one is left. Both counts are right. What does the second use that the first does not? No second equation about $t$ has been given. The equations that make the difference say $g=g$, and nobody would write them down.
   - *Afterwards the reader can* complete a list of equations in a group by the trivial ones, form all products and inverses, and read off the quotient
   - *Afterwards the reader can* say why groups need no chains once the list contains the trivial equations and is closed under products and inverses, and why monoids may need them
   - *Afterwards the reader can* recognise a congruence as such a list of pairs
   - *Needs* [What does it cost to force an agreement?](#gluing-cats): Coequalisers of sets and of groups.
   - *Needs* [When do blocks multiply?](groups.md#quotient-group): Which equivalence relations respect products.
   - *Needs* [How do the cosets form a group?](groups.md#quotient-group): The classes form a group.
   - *Helped by* [How is normality tested without testing everything?](groups.md#quotient-group): Why conjugates appear as soon as something is set equal to $e$.
   - *Leads to* [What is left of two things when they are glued along a third?](#gluing-cats): So far one thing was glued to itself. Now two.
   - *Leads to* [Which subgroups does a product have besides the obvious ones?](groups.md#direct): The normal subgroups of $G$ belong to the subgroups of $G\times G$ that contain all $(g,g)$. So a group with more than one element is simple exactly if the subgroup of all $(g,g)$ is maximal. This is the theorem [[grp.products.diagonal-subgroup]].
   - *For the writer:* The question is meant seriously, and the opening must show this before the reader smiles. The answer to the opening: multiply $g=g$, $t=e$ and $g^{-1}=g^{-1}$, and you get $gtg^{-1}=e$. So the other two exchanges are $e$ as well, and all rotations are products of two exchanges. The first count uses $g=g$ only to leave $g$ where it is. It never multiplies by it. The wrong turn: take the pairs, close them to an equivalence relation, and multiply classes. It comes directly after the opening. It breaks at the first product. The elements $e$ and $t$ are in one class. For $s=(1\,3)$ the products $se$ and $st$ should be in one class too, but each of them is alone in its class, [[cat.coequalisers.groups-and-sets]]. The proof that teaches most is part (a) of [[cat.glue.reflexive]]. Two products of three factors give the way back and the chain. The atom speaks of two homomorphisms with a common section. The proof uses only that the pairs form a subgroup with all $(y,y)$ in it, so state it like this and mention the section as the usual source. How a list is completed: take the subgroup of $Y\times Y$ generated by the given pairs and all $(y,y)$. For a homomorphism $k$ the pairs with $k(a)=k(b)$ form a subgroup that contains all $(y,y)$, so $k$ respects the old list exactly if it respects the new one. The classes are then the cosets of the smallest normal subgroup of the first page. Part (c) of the atom does the same with a sum and stands in a margin note. Of part (b) show the example of the beads and state the rest. The picture: the board $S_3\times S_3$ with $36$ squares and its diagonal filled. Add the one square $(t,e)$ and generate, and the board is full. Add $(c,e)$ with a rotation $c$ instead, and $18$ squares are filled, two blocks of nine if the elements are ordered by sign. The string of beads returns in x.cat.glue.congruence, which ends the page. Part 1 of [[grp.products.diagonal-subgroup]] is what the picture shows in general. Its other parts are not needed. That every equivalence relation on a set is given by its own pairs is [[cat.forks.kernel-pair]]. That for a congruence these pairs are such a list is part (d) of the last problem. Before it pose the rotation $c$ in $S_3$ as a short drill.
4. **What is left of two things when they are glued along a third?** 5 atoms.
   - *Answer:* The third thing $Z$ has a map to each of the two. Put $X$ and $Y$ side by side and set the two images of each point of $Z$ equal. The result is the pushout, and a map out of it is a pair of maps that agree on $Z$. Whether $X$ and $Y$ survive in it depends on the category and on the two maps.
   - *Opening:* Glue a group with two elements to a group with three along the integers, by making a generator of one equal to a generator of the other. Nothing is left, since $g^2=e$ and $g^3=e$ give $g=e$. Now glue a cyclic group with four elements to one with six along a group with two elements, by making their elements of order two equal. Nobody says that elements of the two groups commute. This time both survive whole, and the result is infinite. It is the group of all $2\times2$ matrices with integer entries and determinant $1$.
   - *Afterwards the reader can* describe the maps out of a glued set, group or ring as pairs that agree
   - *Afterwards the reader can* find the pushout of small sets and of cyclic groups
   - *Afterwards the reader can* decide whether a part survives, for sets if one map is injective, for groups if both are, and in examples otherwise
   - *Needs* [What does it cost to force an agreement?](#gluing-cats): Coequalisers, the second step of gluing.
   - *Needs* [What does a product look like in twelve places?](#uniqueness): Sums as products with the arrows turned round.
   - *Needs* [What may one choose freely?](groups.md#free): Words, and homomorphisms given by free choices.
   - *Helped by* [How do gluing and matching work with spaces?](topology.md#gluing-spaces): The same for spaces, with pictures.
   - *Leads to* [How is a whole diagram glued into one thing?](#gluing-cats): Three things and more, and rows without end.
   - *Leads to* [What does a product over a common subgroup look like?](groups.md#trees): The group glued from two groups along a common subgroup acts on a tree. The normal forms that are only quoted here are proved there, and they show that a certain graph is a tree.
   - *Leads to* [What is the group of a union?](topology.md#van-kampen): Under the hypotheses stated there the loops of a union form such a glued group. This is a theorem.
   - *Leads to* [What changes over a ring?](linear.md#tensors): The ring glued from two commutative rings along a third is their tensor product. Whether a part survives is then a question about tensor products. This is a theorem that no atom states yet.
   - *For the writer:* The sum of two groups is their free product, introduced here by its property, a homomorphism out of it is a pair of homomorphisms, and as words in which elements of the two groups alternate. The wrong turn before the main one: glue inside the product of the two groups, which would give $12$ elements. There the two groups commute, which nobody asked for. The main wrong turn: the first case failed because the maps from $\mathbb Z$ to the two groups are not injective. So if $Z$ lies in both, both survive. It is true for sets, by [[cat.glue.survives]], where one injective map is enough to save the other side. It is true for groups, which is a theorem with normal forms, [[grp.trees.amalgam-normal-form]], quoted with its idea. It breaks for commutative rings. Where $2$ has an inverse, $y=\frac12\cdot2y=0$, [[cat.glue.false-survive]]. The proof that teaches most is step 2 of the proof of [[cat.pushouts.from-coproduct]]. Pairs that agree on $Z$ are the same as maps out of the sum that agree on two arrows, so nothing new has to be found. That the matrices are glued from four and six elements is quoted from [[grp.trees.eg-sl2z]]. The picture: two strings of beads that share some beads. Under it three verdicts, for sets, groups and rings. The page ends with x.cat.glue.two-groups. The older problem x.cat.pushouts.sets gives practice before it.
5. **How is a whole diagram glued into one thing?** 5 atoms.
   - *Answer:* Put all things of the diagram side by side, and set each $x$ equal to its image along each arrow. A second sum, with one part for each arrow, turns all these requests into one. So two sums and one coequaliser do it, in every category that has them. The recipe is the mirror image of the recipe for limits. What it gives must be found anew in each category.
   - *Opening:* Take endlessly many copies of the integers and nothing else. Set each number $n$ of the first copy equal to $2n$ in the second, each $n$ of the second equal to $3n$ in the third, then to $4n$ in the fourth, and so on. What have you got? All fractions. The number $n$ in the copy with number $k$ is $\frac n{k!}$. The number $1$ of the second copy was there from the beginning. By the gluing it has become one half of the first $1$.
   - *Afterwards the reader can* write the colimit of a diagram of sets as the islands of a graph
   - *Afterwards the reader can* find the colimit of a row of copies of the integers
   - *Afterwards the reader can* give a category that has all finite limits and not all finite colimits
   - *Needs* [What does it cost to force an agreement?](#gluing-cats): Coequalisers.
   - *Needs* [What is left of two things when they are glued along a third?](#gluing-cats): Sums followed by a coequaliser.
   - *Needs* [How many constructions are needed for all limits?](#matching): The recipe for limits, which is turned round here.
   - *Needs* [What does turning all the arrows round prove?](#forgetting): What the turning proves, and what it does not.
   - *Leads to* [What does a right adjoint preserve?](#free-forget): Which functors keep all that is made in this way? Those that have a right adjoint do.
   - *Leads to* [What can a ring map do to units and identities?](rings.md#kill): A ring map out of the fractions is known from the integers. Here the fractions are made from integers, and only their addition is used.
   - *Leads to* [Which abelian groups can always be divided?](groups.md#infinite-abelian): A homomorphism from the fractions to $T$ is a sequence in $T$ in which every member is divided further and further. If every element of $T$ can be divided by every positive integer, each element begins such a sequence.
   - *For the writer:* Directly after the opening come the easiest case, the example with a loop in [[cat.cocomplete.standard]], drawn as four points with two islands, and the recipe carried out once on the row of the opening, for sets. To add elements of two copies one moves both to a later copy, and this is why sets and groups give the same here and not for $S_3$. Claim it only for this row. The wrong turn comes last: limits have been built, everything is mirrored, so whoever has all finite limits has all finite colimits. It breaks at the word whoever. The mirror image of a theorem on a category speaks of the opposite category. The integers $n\le0$ in their order have a greatest element and all minima of two, but no least element, [[cat.cocomplete.from-limits]]. So the empty diagram has no colimit, and the sum of nothing counts too. The proof that teaches most: tell [[cat.cocomplete.few-colimits]] first directly, in three lines. A map out of the sum that agrees on the two arrows is a family of maps that fits every arrow of the diagram. Then show the proof by duality as the reason why nothing had to be done. Of [[cat.cocomplete.disjoint-unions]] use part 1. The table in [[cat.cocomplete.standard]] is shown with the rows for sets and abelian groups filled. In a sum of infinitely many abelian groups only finitely many entries are not zero, a sentence. The picture: a row of strings of beads, each bead of the first string lying on every second bead of the next, then on every third. The page ends with x.cat.glue.other-factors, whose last part turns a colimit into a limit of maps out.

<a id="factorise"></a>

### When is a map a quotient followed by an inclusion?

1. **What is an image without elements?** 8 atoms.
   - *Needs, traced:* [Can one see without elements that a map is injective?](#through-maps)
2. **What is needed to do linear algebra without vectors?** 7 atoms.
3. **What can be ignored?** 2 atoms.
   - *Needs, traced:* [What is needed to do linear algebra without vectors?](#factorise)
4. **Are there enough objects that catch every map?** 4 atoms.
   - *Needs, traced:* [In how many forms does choice appear?](logic.md#choice) · [What is needed to do linear algebra without vectors?](#factorise) · [Which abelian groups can always be divided?](groups.md#infinite-abelian)

## Adjunction

The one pattern behind free groups, closures and function spaces.

<a id="adjoint-order"></a>

### What does an adjunction look like when there is at most one arrow each way?

1. **What does any relation between two sets give?** 16 atoms.
   - *Needs, traced:* [When is there a smallest closed set around every set?](algebra.md#two-orders)
2. **Where has this been met before?** 7 atoms.
   - *Needs, traced:* [When is there a smallest closed set around every set?](algebra.md#two-orders)

<a id="free-forget"></a>

### What do free groups, discrete spaces and function sets have in common?

1. **What does it mean to be free on something?** 6 atoms.
   - *Needs, traced:* [How much can a rule hide if it must agree with all maps?](#arrows-first) · [What does a set of elements generate?](groups.md#subgroups)
2. **What does a right adjoint preserve?** 3 atoms.
   - *Needs, traced:* [What does it mean to be free on something?](#free-forget) · [What is an algebra for a monad?](#monads)
3. **When does a functor have an adjoint?** 2 atoms.
   - *Needs, traced:* [What does it mean to be free on something?](#free-forget) · [What does a right adjoint preserve?](#free-forget)

<a id="monads"></a>

### What does a round trip leave behind?

1. **What is an algebra for a monad?** 5 atoms.
   - *Needs, traced:* [What does it mean to be free on something?](#free-forget)
2. **How does one recognise a category of algebras?** 4 atoms.
   - *Needs, traced:* [What replaces sequences when sequences are not enough?](topology.md#opens)
3. **What does an algebra of a monad have to do with descent?** *(tangent)* 3 atoms.
   - *Needs, traced:* [How does one recognise a category of algebras?](#monads)

<a id="yoneda-density"></a>

### How is every set-valued functor glued from representable ones?

1. **What are presheaves for?** 4 atoms.
   - *Needs, traced:* [How much can a rule hide if it must agree with all maps?](#arrows-first) · [Which questions about all groups does one group answer?](#best-solution) · [What does it mean to be free on something?](#free-forget) · [What does a right adjoint preserve?](#free-forget)
2. **What is the best way to extend a functor beyond where it was defined?** 4 atoms.
   - *Needs, traced:* [What does it mean to be free on something?](#free-forget) · [What does a right adjoint preserve?](#free-forget) · [What is adjoint to restriction?](groups.md#induction)
3. **Which limits commute with which colimits?** 1 atoms.

## Categories as places to do mathematics

What sets supply, and which categories supply it.

<a id="functions-objects"></a>

### When can functions themselves be an object?

1. **What does it take to name a function?** 9 atoms.
   - *Needs, traced:* [What does a product look like in twelve places?](#uniqueness) · [How does one calculate with products that nobody has built?](#uniqueness)
2. **Which laws of exponents survive?** 8 atoms.
   - *Needs, traced:* [What does it take to name a function?](#functions-objects) · [What is an end of a category?](#uniqueness) · [What does a product look like in twelve places?](#uniqueness) · [How does one calculate with products that nobody has built?](#uniqueness)
3. **Which spaces have function spaces?** *(bridge)* 11 atoms.
   - Joins: [When do the maps between two spaces form a space?](topology.md#function-spaces)
4. **Why does one diagonal argument prove so much?** *(bridge)* 6 atoms.
   - *Needs, traced:* [What does it take to name a function?](#functions-objects)
   - Joins: [When do two infinite sets have the same size?](logic.md#sizes) · [What one argument do Cantor, Russell, Gödel and Turing share?](logic.md#one-argument) · [How large may a category be?](#size)

<a id="toposes"></a>

### What must a category have to do the work of sets?

1. **What is a part of an object?** 7 atoms.
   - *Needs, traced:* [Can one see without elements that a map is injective?](#through-maps)
2. **What classifies the parts?** 8 atoms.
   - *Needs, traced:* [What do an inverse image, an intersection, a fibre and a kernel have in common?](#matching) · [Can one see without elements that a map is injective?](#through-maps) · [What is an end of a category?](#uniqueness)
3. **What is a power object?** 9 atoms.
   - *Needs, traced:* [What does a map pass on when it is pulled back?](#matching) · [How does one calculate with products that nobody has built?](#uniqueness)
4. **What logic lives inside a category?** *(bridge)* 10 atoms.
   - Joins: [In what sense is a proof a program?](logic.md#proofs-programs) · [What does a proof contain besides its theorem?](logic.md#cut)

<a id="numbers-cat"></a>

### Can the numbers be defined by what one can do with them?

1. **What is a natural numbers object?** 8 atoms.
   - *Needs, traced:* [Can one see without elements that a map is injective?](#through-maps)
2. **When do the numbers collapse?** 7 atoms.

<a id="internal"></a>

### Can a group be made of something other than elements?

1. **What is a group inside a category?** 9 atoms.
2. **What do groups inside groups turn out to be?** 4 atoms.
   - *Needs, traced:* [What does a product receive, and what does it send?](groups.md#direct) · [What happens when two compositions share a unit?](topology.md#interchange) · [What is a group inside a category?](#internal)

## More than arrows

Tensor products, weights and shapes.

<a id="monoidal"></a>

### Why may brackets be ignored?

1. **What does coherence say?** 4 atoms.
   - *Needs, traced:* [What do groups inside groups turn out to be?](#internal) · [When are two categories the same?](#same-everywhere)
2. **What does it mean for an object to have a dual?** 3 atoms.
   - *Needs, traced:* [What is a braiding?](algebra.md#yang-baxter)
3. **What if the arrows form a number?** *(tangent)* 2 atoms.

<a id="simplicial-cats"></a>

### How does a category become a space?

1. **What is a simplicial set?** 3 atoms.
2. **What are groups and modules among simplicial sets?** 2 atoms.
3. **When do two worlds have the same homotopy theory?** 3 atoms.
   - *Needs, traced:* [What do all the homotopy groups together know about a space?](topology.md#fibrations) · [When are two categories the same?](#same-everywhere) · [What is a simplicial set?](#simplicial-cats)
4. **What lies between two functors?** 2 atoms.
