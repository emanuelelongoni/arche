<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# What things are made of

A cabinet of bottles: what is inside is inferred from what can be done with them.

## Molecules

How one knows what a molecule looks like.

<a id="count-isomers"></a>

### How can one know the shape of a molecule that nobody has seen?

By counting the substances that a shape allows, and comparing with those that are found. The count sorts the places of a molecule by its symmetries. It tells which of three bottles holds which molecule, it takes the four neighbours of a carbon out of the plane, and exactly two forms with two equal changes would force an octahedron round a metal. Two things limit it. Shapes with the same symmetries have the same counts, so benzene could be a hexagon or a prism as long as one did not tell left from right. And a substance that has not been found may only have been overlooked. The strong arguments are those that need nothing but what was found: three products from one bottle, or a left and a right form of a molecule.

*What belongs here.* A reading belongs if it draws a conclusion about the shape of a molecule from the number of its forms, and says whether the conclusion rests on something found or on something missing. How a shape is seen with X-rays, and why a molecule has the shape it has, stand elsewhere. The general theorem on counting orbits is in *How does one count things that a group confuses?*

1. **Which of three bottles holds which molecule?** **Exists:** `dev.chem.shapes.third-change.three-bottles`. 2 atoms.
   - *Answer:* Change a third place and count the products. The neighbours give two, the pair with one place between three, the opposite pair one. Since a product may be overlooked, only the findings three and two settle all names. Körner had them in 1874, one of the three by a detour.
   - *Opening:* Three bottles stand on a shelf. Analysis finds the same elements in the same proportions in all three. Nobody can see a molecule. How does one find out in which bottle the two bromines are neighbours?
   - *Afterwards the reader can* sort the places that are left by the symmetries that keep the pair
   - *Afterwards the reader can* tell a lower bound from a number
   - *Afterwards the reader can* plan tests within a budget, and say "not yet" when the findings do not settle the matter
   - *Helped by* [How many necklaces, bracelets and coloured cubes are there?](groups.md#orbit-counting): The same ring of six, with a formula that counts all colourings at once.
   - *Leads to* [Which shapes pass the same test?](#count-isomers): The hexagon was used only for its symmetries. Other shapes have the same.
   - *For the writer:* Körner's paper was read in the reprint of 1910. His words ortho, meta and para stand for other pairs than today. The bench is a virtual lab: the counting is exact, amounts and melting points are invented, and it says so.
2. **Which shapes pass the same test?** **Exists:** `dev.chem.shapes.six-alike.ladenburgs-prism`. 2 atoms.
   - *Answer:* The hexagon, the prism and six places in two planes move their numbered places in the same twelve ways, so all counts agree if left and right are not told apart. If they are, the hexagon has fewer forms than the two others, and these two agree for ever. That no benzene turns the light speaks for the hexagon, but it is an argument from something missing.
   - *Opening:* Two years after Körner, Ladenburg shows that all his conclusions hold just as well for a prism. Will anybody ever find a number that tells the two shapes apart?
   - *Afterwards the reader can* find the ring of six in the distances of a prism
   - *Afterwards the reader can* decide by symmetries whether a form is handed
   - *Afterwards the reader can* ask of a successful test which other pictures would have passed it
   - *Needs* [Which of three bottles holds which molecule?](#count-isomers): The numbers two, three and one for the ring.
   - *Helped by* [Which maps keep distances?](geometry.md#plane-motions): What a map that keeps distances can be.
   - *Leads to* [Why must carbon reach out of the plane?](#count-isomers): Left and right, used for four places.
   - *Leads to* [Which finite groups turn a sphere?](groups.md#rotations): The six turns of the prism are one of the groups in that list.
   - *For the writer:* Ladenburg's book and van 't Hoff's remark were read in the original. The papers of Lonsdale and of Katz and Acton were not, and the page says so.
3. **Why must carbon reach out of the plane?** **Exists:** `dev.chem.shapes.one-form.out-of-the-plane`. 1 atoms.
   - *Answer:* If there is only one form with two equal changes, all six distances between the four places are equal, and they are the corners of a regular tetrahedron. This is far-reaching but rests on a second form that was not found. A left and a right form exclude only what is flat, and that firmly.
   - *Opening:* Everybody draws carbon with its four neighbours as a cross. The drawing promises two substances with two hydrogens and two chlorines. Only one is known.
   - *Afterwards the reader can* turn the statement "all choices give the same" into equal distances
   - *Afterwards the reader can* compare two arguments by what they exclude and by what they rest on
   - *Afterwards the reader can* count left and right forms with two handed places
   - *Helped by* [Which shapes pass the same test?](#count-isomers): What a handed form is, and why nothing flat has one.
   - *Helped by* [Which regular solids are there, and why no others?](geometry.md#plane-motions): The tetrahedron among the regular solids.
   - *Leads to* [How do six neighbours sit round a metal?](#count-isomers): For more than four places one form alone is impossible.
   - *For the writer:* Van 't Hoff looked for a figure that fits. The theorem says that no other does. Keep the two apart. The third tartaric acid is reported, not read in the original.
4. **How do six neighbours sit round a metal?** **Exists:** `dev.chem.shapes.two-forms.green-and-violet`. 2 atoms.
   - *Answer:* If six equal places have exactly two forms with two equal changes, they are the corners of a regular octahedron. Werner had two forms in many cases and never a third. That is weaker than exactly two, and the violet salt that was missing for fifty years shows how much can be overlooked.
   - *Opening:* Two salts of cobalt, one green and one violet, are made of the same parts. In 1893 Werner puts the six neighbours of the metal at the corners of an octahedron and asks what follows.
   - *Afterwards the reader can* find a shape from two kinds of pairs by drawing the rarer kind
   - *Afterwards the reader can* separate "exactly two" from "two were found"
   - *Afterwards the reader can* use a clamp to decide which form is which
   - *Needs* [Which shapes pass the same test?](#count-isomers): The three shapes with three forms.
   - *Needs* [Why must carbon reach out of the plane?](#count-isomers): At most four points have equal distances.
   - *Leads to* [What settled the octahedron?](#count-isomers): A finding that the octahedron promises and its rivals forbid.
   - *For the writer:* Werner's papers of 1893 and his book of 1911 were read in the original. The theorem is stronger than what he claims, and it seems not to be in the literature that we have seen. We have not searched for it systematically.
5. **What settled the octahedron?** **Exists:** `dev.chem.shapes.three-clamps.left-and-right`. 1 atoms.
   - *Answer:* Three equal clamps that cannot reach the farthest places make a left and a right form on an octahedron, and no handed form on a hexagon or a prism. Werner separated the two in 1911. This excludes the hexagon and the prism. A stretched octahedron it does not exclude: there one still needs the third form that was never found.
   - *Opening:* Stick three bent wires into an apple, each joining two neighbouring ones of six points. Make a second apple with the other choice. Can one be turned into the other?
   - *Afterwards the reader can* look for a finding that one picture promises and all its rivals forbid
   - *Afterwards the reader can* prove that a form is handed by counting the symmetries that keep it
   - *Afterwards the reader can* say which rivals an experiment leaves standing
   - *Needs* [How do six neighbours sit round a metal?](#count-isomers): What the two forms prove and what they do not.
   - *Needs* [Which shapes pass the same test?](#count-isomers): When a form is handed.
   - *Leads to* [Which finite groups turn a sphere?](groups.md#rotations): The rotations of the octahedron and the six that keep a propeller.
   - *For the writer:* Werner's papers of 1911 and 1912 were read in the original, the numbers are his. That the first separation, with two clamps, does not exclude the prism is our own calculation. The rhenium compound with three clamps on a prism is reported, not read.
