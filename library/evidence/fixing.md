# Who left the product alone?

M044/F.p116-119/fixing/eight · #207 under #170 · Roman IV 2.0.0 · drafts

[Start at the product](../study/fixing.html#diamond) ·
[Try the order question](../study/fixing.html#order) ·
[Exercise 5.3](../study/fixing.html#one) ·
[Change the base](../study/fixing.html#base)

## Which information survives?

A product can forget two signs at once. In ℚ(ζ), with ζ of order eight,
the two factors r = ζ − ζ³ and i = ζ² give three different questions
to ask of the same four automorphisms. The group fixing ri is neither
of the groups fixing the factors. Moving the base to ℚ(i) changes which
questions can distinguish the allowed maps. The final cancellation is
a way to check that change without trusting the drawing.

The [source map](../sources/F.p116-119.fixing.json) anchors this original
task to Roman’s progression. Page pairs below count PDF then print.

* Figure 5.3 on 103/106 gives the two maps. Theorem 5.9 on 104/107
  reverses the order. Theorem 5.10 on 105/108 gives closure operations.
  We extract only extensivity from its first part.
* [The existing field input](../atoms/order-transport/order.transport.field-input.yaml)
  locates 5.14 on 107/110 and 5.24(3) on 113/116. In the first,
  the correspondence uses closed elements. Invoke the second for
  all intermediate fields and subgroups of a finite Galois extension.
  Neither closedness nor surjectivity follows from antitonicity.
* The Examples heading and 5.35 start on 119/122. Figure 5.10 and the
  fixed fields are on 120/123. Roman uses distinct primes and an earlier
  degree calculation. Our example takes one negative radicand and uses
  the cyclotomic description over ℚ. The labels 3, 5, 7 are exponents
  on ζ, independent of Roman’s subscripts. The combined diagram pairs
  the two nodes at each position. Every line means field inclusion
  upwards and subgroup inclusion downwards. Neither this calculation
  nor the binary bound rule proves the restriction theorem in 5.33.
* In the [exercise map](../sources/F.x5.3.json), printed 137 is PDF
  134. The blue 2 at height 352.5 gives generators after problem 2.
  Black 3 at 364.5 asks for two equality tests. The **next** blue 2,
  at 441.3, tests a single vector and a single coset, in that order.
  Its reference to a quotient group is unnecessary. Use the coset
  set, with I ≤ J arbitrary. Both converse arguments are supplied
  in this lesson. Exercise 4 starts at 502.1. No renumbering of the
  printed answers or extra exercise start is inferred.

## What to bring, and where

* The first prediction assumes field arithmetic, a least generated
  field and the order of an element. The guided entry supplies the
  pointwise interpretation. The short entry keeps both symbols.
  Hint 1 asks for a square root of one. Hint 2 needs substitution
  in a field expression. No completed column is assumed. The given
  facts about ζ are quoted separately from Galois recovery. Use the
  former to construct the maps and list the subgroups, the latter
  to identify the fixed fields and exclude an extra field.
* The order question starts afresh with maps on an arbitrary extension.
  Hint 1 restricts a universal quantifier, hint 2 uses reflexivity.
  The two-element chain needs neither a field nor normality.
  M093 supplies [the notation](../atoms/tower-return/fld.return.fixing.yaml)
  and [the comparison](../atoms/tower-return/fld.return.comparison.proof.yaml).
  Its f is Fix here and its g is H. Its Krull theorem is specific to
  the indicated directed finite-field tower. The paired constant
  maps here defeat an abstract inference even when the comparison
  holds. The witness is not a field counterexample.
* The [bound detour](../study/order-return.html?practice=F.x5.13#fixing)
  uses M095’s [binary result](../atoms/order-transport/x.order.transport.fields.solution.yaml).
  Return to the unfinished drawing by closing the new tab. M095’s
  non-surjective comparison example concerns reflection and missing
  bounds. Keep its failure distinct from our constant maps.
* Exercise 5.3 needs M042’s [degree notation](../atoms/tower-basis/fld.tower.degree-notation.yaml)
  for the one-vector test and the [left coset](../atoms/cosets/grp.cosets.coset.yaml)
  for the single-coset test. Both hints are local. Only the solution
  uses the coset equality criterion. The index-one conclusion is
  already a clause of `grp.cosets.index`. Isolate this clause and
  avoid making the whole index discussion a prerequisite of the
  question. M042’s quadratic argument concerns specified complex
  numbers. Here the index formula computes the degree in an abstract
  cyclotomic field.
* The base task restates the labels and both elements. The first
  hint asks for one generator, the second offers power reduction
  and finite Galois recovery. Cancellation uses i ≠ 0.
  M043’s [embedding test](../study/root-choices.html#maps) explains
  how to constrain one image. Its normality and splitting definitions
  clarify the hypothesis of recovery. No cubic or inseparable example
  is needed here. M047’s [finite stages](../study/finite-towers.html)
  use fixed points of Frobenius powers in a specified closure of a
  finite field. Neither such a stage nor its degree is being used
  for the rational extension.

The [cluster](../clusters/fixing.json) owns the local claims.
The [atoms](../atoms/fixing/) name the exact outgoing dependencies.
The archived order examples, group crosswalk and pending names provide
no replacement for the four labelled automorphisms on this field.
Keep `grp.order.galois-connection` and
`grp.order.galois-closed-elements-correspond` for the general order
theory. The pointwise restriction proof here works directly on field
elements. The original catalogue, pending group work and owner statuses
are unchanged.
