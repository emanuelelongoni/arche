# First words: where each subject begins

**Status: 24 December 2026. Written by Opus 5.6 for the project of davidelongoni70. It is an assignment once the owner hands it over. What it says about gaps comes from a search for words. Such a search misses definitions under other names, and did so several times while this was written: check each one before you write.**

[The proposal for complete courses](../../proposals/courses/README.md) says why. In short: the library holds deep theorems in every subject, but outside groups the plan has no inquiry on which a subject begins. Many first definitions exist, untitled and in no outline. Some are missing. This assignment supplies the beginnings.

## The aim

Someone who knows secondary school mathematics, and is used to reading and writing proofs, can start any of nine subjects at its first inquiry and go on to where the plan now begins, without meeting a word that nobody has explained.

## Who does what

| Files | Whose |
|---|---|
| `units/03` to `08` and `10` to `12`, and new designs for them | this assignment |
| `units/01-groups`, `02-linear`, `09-geometry`, `arcs.yaml`, and every design that exists already (among them `kill`, `split-ring`, `elimination`) | the other project |
| The form of readings, drills and pages of atoms, and the website | the other project |

All of these are under `docs/proposals/levels/`. `order.yaml` and `pages/` are generated: after a merge run `python3 tools/levels.py --order --write` and `python3 tools/levels.py --write`, and never merge them by hand.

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

**Write no readings yet.** The owner is about to study four sample readings outside group theory. What is learned there goes into the rules for readings, and then the same lanes write theirs.

**Three inquiries in your trees are designed already**, because the sample needed them: `uniqueness` (w3, *Nothing left to choose*), `opens` (w4) and `contraction` (w5), in `docs/proposals/levels/designs/`. Lead to them and do not design them again. `opens` already holds what a topology is and why it is defined by open sets, so the first inquiry of w4 begins with the other ways to say it: neighbourhoods, closure, bases. `contraction` introduces metric, Cauchy sequence and completeness where it needs them, and the first inquiry of w5 treats them in their own right. A fourth, `affine`, is new in `09-geometry`, which is not yours; torsors are met there. If you see a better order inside one of the three, say so in your pull request.

## The lanes

### w1. Sets, logic and types (`07-logic`)

Start with the first two inquiries, since every other lane cites them. Open their pull requests first and ask the owner to merge them early. Until then other lanes name their atoms in the pull request text.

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

## Bridges

These pairs of subjects have no bridge reading in the plan, though proofs already cross between them. The first lane named proposes one, as an outline: rings and fields (w7), rings and numbers (w8), fields and numbers (w8), analysis and topology (w5), categories and rings (w6), analysis and fields (w5), logic and groups (w1), algebras and logic (w2). Propose none where no theorem would be on it.

## A lane is finished when

1. its `missing` entries are placed;
2. its first words are designed and `python3 tools/levels.py` passes;
3. every word used in the statements that those designs show is defined by an atom that a design of the first words shows, in this tree or another, or is secondary school mathematics. List the words you checked in the pull request;
4. every proof, example, refuted claim and solution has a certificate, or the pull request says why not;
5. a subagent that has not seen the plan has read each design as a beginner, and says where it was lost.

One inquiry to a pull request, against `claude/inquiry-uniform-fibres`. The designs then wait for an independent review before any reading is written from them.

## The prompt

Replace `w1` in the first line by the lane.

> Lane: w1. Repository emanuelelongoni/arche, base branch claude/inquiry-uniform-fibres.
>
> Read docs/commissions/first-words/README.md on the branch main (until pull request 1235 is merged, on the branch claude/project-thread-jnfpfn) and do the work of my lane. It names the other files to read. Open one issue for the lane with your model and version, branch and scope, unless there is one: then continue it.
>
> You are Opus 5.6. You write the mathematics and the designs yourself. Opus 5.6 subagents write the Lean certificates, as many at a time as the machine carries. Do not use a smaller Claude model. If a request on some topic is refused, leave that item, note it on the issue, and go on.
>
> Prepare Lean first with `bash tools/cloud_lean.sh`. If a network host is refused, tell me its name at once.
>
> Before you attach a certificate, compare its main theorem with the text of the atom. Commit and push after each finished piece. Write no readings, merge nothing, and leave every atom a draft. Go from one inquiry to the next without asking me. When the lane is finished, report the pull requests, the atoms written, the proofs certified, and what is open.
