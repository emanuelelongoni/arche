# First words: where each subject begins

**Status: 24 December 2026, evening. Written by Opus 5.6. The owner has handed it over: sessions of both projects, the one of davidelongoni70 and the one of emanuelelongoni, take lanes from the one list below. What it says about gaps comes from a search for words. Such a search misses definitions under other names, and did so several times while this was written: check each one before you write.**

[The proposal for complete courses](../../proposals/courses/README.md) says why. In short: the library holds deep theorems in every subject, but outside groups the plan has no inquiry on which a subject begins. Many first definitions exist, untitled and in no outline. Some are missing. This assignment supplies the beginnings.

## The aim

Someone who knows secondary school mathematics, and is used to reading and writing proofs, can start any of the subjects below at its first inquiry and go on to where the plan now begins, without meeting a word that nobody has explained.

## Who does what

**One lane, one session, whichever project it belongs to.** Nobody owns a lane before claiming it. Each lane has an issue with the label `first-words`, titled "First words, lane w1: ...". To claim it:

1. Read the issue and all its comments. If there is a claim without a later line "released", the lane is taken: stop and tell the person who started you. A session that continues its own lane goes on.
2. Comment `Claim: lane w1`, with your model and version and the branch `claude/first-words-w1`.
3. Read the comments again. If another claim is older than yours, it holds: comment `released` and stop.
4. Push the branch at once, with an empty commit if need be. If the app gave the session a branch with a generated name and refuses others, name that branch in the claim.

The project of davidelongoni70 takes the free lane with the lowest number, from w1 upwards. The project of emanuelelongoni takes lanes from w9 downwards, and l1, l2 and g1. If both arrive at the same lane, the older claim decides. A session that stops for good comments `released` and says what is done.

| Files | Whose |
|---|---|
| The unit file named in the heading of a lane, new designs for its inquiries, and new clusters of atoms | that lane |
| `units/02-linear.yaml` | l1 the treatises `spaces` and `elimination-t`, l2 the others |
| `units/01-groups`, `arcs.yaml`, and every design that existed on 24 December (among them `kill`, `split-ring`, `elimination`, `opens`, `contraction`, `uniqueness`) | the project of emanuelelongoni, outside these lanes. g1 may change `affine` |
| The form of readings, drills and pages of atoms, and the website | the project of emanuelelongoni, outside these lanes |

All of these are under `docs/proposals/levels/`. `order.yaml` and `pages/` are generated: after a merge run `python3 tools/levels.py --order --write` and `python3 tools/levels.py --write`, and never merge them by hand.

## Who defines which word

**No lane waits for another.** Each word has one lane that defines it, so that two sessions do not write one definition twice:

| Lane | Words |
|---|---|
| w1 | sets, maps, relations, families, cardinality, induction, the number systems, formula, proof, type |
| w2 | order, lattice, closure operator, signature, congruence, variety, exact sequence |
| w3 | category, functor, natural transformation, universal property, limit |
| w4 | topology, neighbourhood, closure of a set, homeomorphism, subspace, quotient and product space, filter, net, metric space |
| w5 | normed space, convergence, uniform convergence, Cauchy, completeness, Lipschitz, derivative |
| w6 | ring, ideal, module, free module, polynomial, domain, localisation |
| w7 | extension of fields, algebraic element, splitting field, Galois group |
| w8 | divisibility and primes among the integers, congruence of integers, algebraic integer, valuation of a prime |
| w9 | binomial and other counting numbers, generating function, graph |
| l1 | vector space, subspace, linear independence, basis, dimension, linear map, dual, quotient space, rank |
| l2 | determinant, eigenvalue, bilinear form, inner product, orthogonality, adjoint, tensor product |
| g1 | affine space, affine map, affine subspace, ratio, barycentric coordinates, convex set, projective space |

Groups, actions and torsors are defined already. When your design needs a word of another lane:

1. If the library has the atom, with or without a title, use its ID and do not edit it.
2. If not, look at the issue and the branch of that lane. If its session has written the atom, name the reading that will show it in the `note` of your reading, and link it once both are on the base branch.
3. If neither, put the word into the reading as `missing`, with the lane in `why` ("lane w6 defines it"), and comment `Needs from this lane: ...` on the issue of that lane. Each session reads the comments on its issue before it opens a pull request.

A lane that finishes replaces those `missing` entries by IDs as far as they exist. Where a proof can be done without the word, do it without.

## Three pieces of work for each lane

**1. Put the new atoms in their places.** The plan still lists 188 atoms as `missing`, and most have been written since. In your unit file, replace each `missing` entry that the library now holds by its ID, in the reading that asked for it. Leave the others. One small pull request.

**2. Map and design the first words.** Add two to four inquiries at the front of your tree, each with a design in full (`designs/<inquiry>.yaml`, in the form that [the plan](../../proposals/levels/README.md) describes and `tools/levels.py` checks). The questions below are proposals. Change them where the mathematics asks for it, and say why.

- Begin in the setting where the first theorems are true. The familiar case is the first example and not the whole subject.
- `needs` may name a reading in any tree. `leads` names at least one place in another subject where the same idea returns, and says whether a theorem carries it across or the two are only alike.
- For each definition the design says what it is for: which attempt fails without it, or which theorem forces it.
- Where torsors, universal properties, closure, quotients, duality, or passing from places to the whole appear, name the idea in the reading where it is first met.
- Name the facts from elsewhere that a page may use. Readers stumble most over a tool nobody introduced.
- Choose an opening that takes one minute and whose answer surprises, or raises the question of the title.
- Three to six statements with proofs are enough for one reading. Choose its problems too, and read their solutions.
- Name the picture. A reading with nothing to draw is not designed yet.
- Give each refuted claim the exact place where the tempting argument breaks, and state the hypotheses (finite, commutative, not empty) that the answer needs.

The last five come from the author of the first thirty readings.

**3. Write the atoms the designs need**, with their proofs, examples, refuted claims, problems and Lean certificates, as in [the last commission](../atoms-2026-12/cloud.md), sections 3 to 6. A design may name only atoms that exist, so the atoms come into the same pull request as the design or an earlier one. **Search the definitions of your clusters first, by reading them and not only by their names.** For example, what a topology is stands in `top.limits.continuity`, and what a metric is in `top.base.metric`. Where a definition exists without a title or under a private name, give the atom its usual name in `title` and a `gist`, and write it out in full sentences if it is only a note. Do not write a second one.

**Write no readings yet.** The owner is studying four sample readings outside group theory. What is learned there goes into the rules for readings. Who writes the readings, and in which order, is in [First readings](../first-readings/README.md).

**Three inquiries in your trees are designed already**, because the sample needed them: `uniqueness` (w3, *Nothing left to choose*), `opens` (w4) and `contraction` (w5), in `docs/proposals/levels/designs/`. Lead to them and do not design them again. `opens` already holds what a topology is and why it is defined by open sets, so the first inquiry of w4 begins with the other ways to say it: neighbourhoods, closure, bases. `contraction` introduces metric, Cauchy sequence and completeness where it needs them, and the first inquiry of w5 treats them in their own right. A fourth, `affine`, is new in `09-geometry` (g1); torsors are met there. If you see a better order inside one of the three, say so in your pull request.

## The lanes

### w1. Sets, logic and types (`07-logic`)

Start with the first two inquiries, since every other lane cites them, and open their pull requests first. Nobody waits for them: see "Who defines which word".

- *What can be said with sets and maps alone?* Injective, surjective, bijective; image and preimage; fibres; equivalence relations as maps out of a set; products and disjoint unions by the maps into and out of them; families; what a choice function gives.
- *How are the numbers made?* The natural numbers by recursion and induction, with well-ordering; the integers and rationals as quotients; the real numbers as the complete ordered field, joined to `ana.line`.
- *What is a sentence, and when is it true?* Languages, structures, terms, formulas, truth in a structure; proof by natural deduction.
- *What is a proof, when it is itself an object?* Contexts and judgements; functions, pairs and sums as types; dependent products and sums; identity types; inductive types; universes; propositions as types; univalence stated, with what it would mean. `logic.lambda` holds a definition of dependent types and simple types already.

Perhaps missing: definable sets, saturation, cofinality, Heyting algebras, the principle of induction.

### w2. Algebras of every kind (`05-algebra`)

- *What have groups, rings and lattices in common?* Signatures, algebras, homomorphisms, subalgebras, congruences, quotients and products; the isomorphism theorems once for all.
- *What does it mean to satisfy a law?* Terms, free algebras, identities, varieties; the way to Birkhoff's theorem, which `alg.universal` holds.
- *When do two orders answer each other?* Closure operators, Galois connections, complete lattices, with subalgebras, congruences and deduction as cases. `grp.order` holds much of this for subgroups.
- *What does an exact sequence say?* A beginner's way into homological algebra, for modules.

Perhaps missing: clones, and subdirect products beyond groups.

### w3. Categories (`06-categories`)

- *What can be seen of a thing through its maps?* Categories with examples from every other lane; isomorphisms, monomorphisms, epimorphisms; groupoids; a group and an order as categories.
- *When is a construction the same everywhere?* Functors, natural transformations, equivalences, with the double dual, abelianisation and the fundamental group.
- *What does it mean to be the best solution?* Universal properties and representable functors; products, quotients and free objects as cases; comma categories.

291 of the 347 statements this tree uses have no title, and neither have 189 of its 197 definitions. Several are named after an exercise ("desk", "tickets"). Those you touch get their usual names.

### w4. Topology (`08-topology`)

- *What is a space when there is no distance?* Topologies by open sets, by neighbourhoods and by closure, and why these agree; metric spaces as the first source; bases and subbases; continuity; homeomorphisms. `top.limits.continuity`, `top.base.metric`, `top.base.lists` and `top.sep` hold definitions, most of them as short notes.
- *How is a new space made from old ones?* Subspace, product, quotient and disjoint union by their universal properties. `top.choice` and `top.limits` hold parts.
- *What replaces a sequence?* Filters and nets, and what the axioms of countability save. `top.net` holds the definitions.

77 of the 103 definitions have no title. Perhaps missing: deformation retracts, uniform spaces, a definition of a homeomorphism.

### w5. Analysis (`10-analysis`)

- *What does it mean to be near?* Metric and normed spaces, balls, convergence, Cauchy sequences, completeness, Lipschitz and uniformly continuous maps. The line is one example. The definition of a metric space is `top.base.metric`: w4 improves it and w5 cites it.
- *What is a derivative, if not a slope?* The best linear approximation between normed spaces; partial derivatives; the mean value inequality; the antiderivatives of a function as a torsor under the constants.
- *When may two limits be exchanged?* Uniform convergence, absolute convergence, the radius of convergence.
- *What is a space of functions?* Bounded operators, their norm, the dual, Banach spaces with examples.

Used and, by the search, nowhere defined: normed space, uniform convergence, Lipschitz map, solution of a differential equation.

### w6. Rings and modules (`03-rings`)

- *What is a ring, seen through what it acts on?* Rings and modules together; ideals as submodules; homomorphisms, quotients, free modules, bases that may fail to exist.
- *What is a polynomial?* The polynomial ring by its universal property; evaluation; polynomials against polynomial functions.
- *Which ideals behave like points?* Prime and maximal ideals, domains, fields of fractions, localisation.

`ring.maps`, `ring.ideals` and `ring.spectrum` hold many of the words. Perhaps missing: submodule, projective and injective module, dimension of a ring. The inquiry *Imposed equations* (`kill`) exists: lead to it.

### w7. Fields (`04-fields`)

- *What is a larger field, seen from a smaller one?* Extensions as vector spaces; degree; algebraic and transcendental elements; the minimal polynomial.
- *What makes an extension symmetric?* Splitting fields, normal, separable, perfect; Galois extensions; the Galois group acting on roots, and an extension as a torsor after a change of base.

100 of the 218 statements this tree uses have no title.

### w8. Numbers (`11-numbers`)

- *What does division with remainder decide?* Divisibility, common divisors, primes, unique factorisation, congruences, Euler's function and the theorems of Fermat, Euler and Wilson. Say where the ring theory proves more. Agree with w6 on what is only cited.
- *Which numbers are whole in a larger field?* Algebraic integers (today defined inside a statement on characters, `grp.chars.integers`), the ring of integers, norm, trace, discriminant; primes that split, stay or ramify, seen first among the Gaussian integers.
- *How is a number known from its approximations?* Continued fractions from the beginning; numbers written to a prime base, up to the $p$-adic integers.

### w9. Combinatorics (`12-combinatorics`)

- *What does it mean to count?* Bijections, sums and products, counting twice, the pigeonhole principle, inclusion and exclusion; permutations, combinations, multinomials.
- *What does a power series remember of a sequence?* Generating functions (`comb.partitions.series` is a start), recurrences; the numbers of Stirling, Bell and Catalan.
- *What is a graph?* Walks, trees, forests, bipartite graphs, Eulerian walks, cliques and colourings; a graph as a relation and as a space.

### l1. Linear algebra: spaces and maps (`02-linear`, treatises `spaces` and `elimination-t`)

- *What can be added and scaled?* Vector spaces over any field: columns, functions, polynomials, sequences, the solutions of a homogeneous system, a larger field over a smaller one. Subspaces, spans, sums and quotients. The solutions of $Ax = b$ as a torsor under those of $Ax = 0$. Say at once which arguments divide by a scalar: that is where modules will differ.
- `basis`, `dimension` and `dual` are in the plan as lists of atoms. Design them in full: independence and bases, linear maps known by what they do to a basis, matrices as maps seen through two bases, exchange, the space of measurements, annihilators.
- `rank`: what is left of a map when both bases may be chosen. Lead to it from `elimination`, which is designed.

`lin.coords`, `lin.maps`, `lin.dimension` and `grp.linear` hold many of the words, most without a title: `lin.coords.basis`, `lin.maps.linear`, `lin.maps.annihilator`, `grp.linear.linear-independence`, `grp.linear.linear-span`.

### l2. Linear algebra: volume, operators, lengths (`02-linear`, the other treatises)

- `determinant`, today in `elimination-t`: you own this inquiry, l1 the rest of that treatise. The one alternating volume, over a commutative ring where it costs nothing.
- `invariant` and `annihilate`: lines that a map keeps, eigenvalues, the polynomials that a map satisfies, and a vector space with an operator seen as a module.
- `nearest` and `spectral`: inner products over the real and the complex numbers, the nearest point, orthogonal bases, the adjoint, the spectral theorem. Say what a bilinear form gives without positivity.
- `tensors`: what makes a bilinear map linear, by the universal property, with bases, and maps as tensors.

`lin.turn`, `lin.rail`, `lin.spectral`, `lin.exterior`, `lin.tensor` and `mod.tensor` hold many of the words, most without a title. Until l1 has put its designs on the base branch, name what you need from it as "Who defines which word" says.

### g1. Affine geometry (`09-geometry`)

- `affine` is designed, with one written reading. Write the two atoms that it names as missing, replace them in the design, and add what a course needs: affine subspaces and when they meet or are parallel, the map that three points and their images determine, the affine group as shifts and linear maps together, ratios and the theorem of Thales, and which maps keep lines (the fundamental theorem of affine geometry). Do not change the reading that is written.
- *What changes when the weights must be positive?* Segments, convex sets and hulls, the theorems of Carathéodory and Radon, separation by a hyperplane in finite dimension, as a way to `helly`. `geo.convex.hull` and `geo.convex` hold much of this.
- `projective`: points at infinity as the directions of an affine space, homogeneous coordinates as the height in the last section of the written reading, projective maps, the cross ratio, duality.
- `plane-motions`: what lengths add. Isometries as affine maps, and the groups of figures. Lead to it, and design it if the lane has room.

`geo.coordinates`, `geo.plane`, `geo.projective`, `grp.linear.affine-group-with-linear-part` and `grp.actions.torsor` are the places to read first.

## Bridges

These pairs of subjects have no bridge reading in the plan, though proofs already cross between them. The first lane named proposes one, as an outline: rings and fields (w7), rings and numbers (w8), fields and numbers (w8), analysis and topology (w5), categories and rings (w6), analysis and fields (w5), logic and groups (w1), algebras and logic (w2), linear algebra and geometry (g1), linear algebra and analysis (l2). Propose none where no theorem would be on it.

## A lane is finished when

1. its `missing` entries are placed;
2. its first words are designed and `python3 tools/levels.py` passes;
3. every word used in the statements that those designs show is defined by an atom that a design of the first words shows, in this tree or another, or is secondary school mathematics. List the words you checked in the pull request;
4. every proof, example, refuted claim and solution has a certificate, or the pull request says why not;
5. a subagent that has not seen the plan has read each design as a beginner, and says where it was lost.

One inquiry to a pull request, against `claude/inquiry-uniform-fibres`. The designs then wait for an independent review before any reading is written from them. That review is a batch by GPT-6.3 Astra, which the owner starts. **Do not ask for automated reviews**: neither `/astra` nor `@codex review` (the owner, 24 December 2026). Instead run `python3 tools/astra.py want --pr <number>` once the pull request is finished: it puts your atoms into the queue for the next batch.

The pull request says which atoms a later lane may now link, by ID.

## Certificates

`python3 tools/lean_accept.py <list> --attach <ticket>` takes as ticket the name of the lane: `First_w1`, `First_l1`, `First_g1` and so on. The files `lean/Arche/Lessons/Index/First_<lane>.lean` exist and are imported. Put the Lean files into a folder of your own, `lean/Arche/Lessons/First/<Lane><Topic>/`, such as `First/W9Counting/`.

New atoms go into new clusters, one for each inquiry, whose names begin like those of the subject (`lin-`, `geo-`, `comb-`). Edit an old atom only if it holds a definition of your words.

## The prompt

Replace `w1` in the first line by the lane.

> Lane: w1. Repository emanuelelongoni/arche, base branch claude/inquiry-uniform-fibres.
>
> Read docs/commissions/first-words/README.md on the branch main and do the work of my lane. It names the other files to read. Claim the lane on its issue (label first-words) exactly as that file describes, before you write anything. If the lane is taken, stop and tell me.
>
> You are Opus 5.6. You write the mathematics and the designs yourself. Opus 5.6 subagents write the Lean certificates, as many at a time as the machine carries. Do not use a smaller Claude model. If a request on some topic is refused, leave that item, note it on the issue, and go on.
>
> Prepare Lean first with `bash tools/cloud_lean.sh`. If a network host is refused, tell me its name at once.
>
> Before you attach a certificate, compare its main theorem with the text of the atom. Commit and push after each finished piece. Write no readings, merge nothing, ask for no automated reviews, and leave every atom a draft. Go from one inquiry to the next without asking me. When the lane is finished, report the pull requests, the atoms written, the proofs certified, and what is open.
